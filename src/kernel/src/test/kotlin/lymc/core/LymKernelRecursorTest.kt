package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LymKernelRecursorTest {

    @Test
    fun generatedRecursorNameConflictsWithConstructor() {
        val kernel = kernelWithTestData()
        val clash = LName("KernelRecursor.Clash")

        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(clash.value, lccTerm { type(0) }) {
                    constructor(clash.child("rec").value, lccTerm { const(clash) })
                },
            )
        }
    }

    @Test
    fun generatedRecursorAcceptsPositiveNestedRecursiveFields() {
        val kernel = kernelWithTestData().apply { installSigmaFixture() }
        val nested = LName("KernelRecursor.Nested")
        val leaf = nested.child("leaf")
        val mk = nested.child("mk")
        val rec = nested.child("rec")

        kernel.checkInductive(
            lccInductive(nested.value, lccTerm { type(0) }) {
                constructor(leaf.value, lccTerm { const(nested) })
                constructor(
                    mk.value,
                    lccTerm {
                        pi("nested", sigma(nat, lam("n", nat) { const(nested) })) {
                            const(nested)
                        }
                    },
                )
            },
        )

        assertNotNull(kernel.environment.lookupRecursorByName(rec))
        val family = lccTerm { lam("n", nat) { const(nested) } }
        val pair = lccTerm { sigmaPair(nat, family, zero, const(leaf)) }
        val target = lccTerm { const(mk)(pair) }
        val motive = lccTerm { lam("value", const(nested)) { nat } }
        val term = lccTerm { const(rec, level(1))(motive, zero, lam("nested", sigma(nat, family)) { succ(zero) }, target) }

        kernel.checkTerm(CoreContext.empty, term, lccTerm { nat })
        assertEquals(compactNat(1), kernel.whnf(CoreContext.empty, term))

        val strongBranch = lccTerm { lam("nested", sigma(nat, family)) { lam("ih", nat) { "ih".v } } }
        val unearnedHypothesis = lccTerm { const(rec, level(1))(motive, zero, strongBranch, target) }
        assertFailsWith<CoreKernelException> { kernel.checkTerm(CoreContext.empty, unearnedHypothesis, lccTerm { nat }) }
    }

    @Test
    fun nestedRecursorTraversesACheckedContainerInItsActualConstructorOrder() {
        val kernel = kernelWithTestData()
        val sequence = LName("KernelRecursor.Spine")
        val link = sequence.child("link")
        val empty = sequence.child("empty")
        kernel.checkInductive(lccInductive(sequence.value, lccTerm { type(0) to type(0) }, parameterCount = 1) {
            constructor(link.value, lccTerm {
                pi("A", type(0)) { "A".v to (const(sequence)("A".v) to const(sequence)("A".v)) }
            })
            constructor(empty.value, lccTerm { pi("A", type(0)) { const(sequence)("A".v) } })
        })

        val tree = LName("KernelRecursor.RecursiveTree")
        val node = tree.child("node")
        val children = lccTerm { const(sequence)(const(tree)) }
        kernel.checkInductive(lccInductive(tree.value, lccTerm { type(0) }) {
            constructor(node.value, lccTerm { children to const(tree) })
        })
        val family = assertNotNull(kernel.environment.lookupInductive(tree))
        val nested = assertNotNull(family.nestedRecursor)
        assertTrue(family.recursor.constructorCases.single().recursiveFields.isEmpty())
        assertEquals(1, nested.nestedSpines.size)
        assertEquals(6, nested.fixedArgumentCount)

        val scalar = lccTerm { nat }
        val treeMotive = lccTerm { lam("node", const(tree)) { nat } }
        val childrenMotive = lccTerm { lam("children", children) { nat } }
        val visitNode = lccTerm { lam("children", children) { lam("result", nat) { succ("result".v) } } }
        val visitCons = lccTerm {
            lam("child", const(tree)) { lam("childResult", nat) {
                lam("rest", children) { lam("restResult", nat) { succ("childResult".v) } }
            } }
        }
        val leaf = lccTerm { const(node)(const(empty)(const(tree))) }
        val target = lccTerm { const(node)(const(link)(const(tree), leaf, const(empty)(const(tree)))) }
        val count = lccTerm { const(nested.recursorName, level(1))(treeMotive, childrenMotive, visitNode, zero, visitCons, target) }
        kernel.checkTerm(CoreContext.empty, count, scalar)
        val computed = kernel.whnf(CoreContext.empty, count)
        kernel.checkTerm(CoreContext.empty, computed, scalar)
        assertEquals(compactNat(3), kernel.normalize(CoreContext.empty, scalar, computed))
    }

    @Test
    fun vecRecursorComputesIndexedConstructorIotaWithInductionHypothesis() {
        val kernel = kernelWithTestData()
        val vec = LName("KernelRecursor.Vec")
        val nil = vec.child("nil")
        val cons = vec.child("cons")
        val rec = vec.child("rec")
        kernel.checkInductive(vecInductive(vec, nil, cons))
        val metadata = assertNotNull(kernel.environment.lookupRecursorByName(rec))
        assertEquals(1, metadata.parameterCount)
        assertEquals(1, metadata.indexCount)
        assertEquals(6, metadata.fixedArgumentCount)
        assertEquals(listOf(1, 2, 4, 5), argumentOffsets(metadata))
        val consMetadata = metadata.constructorCases[1]
        assertEquals(cons, consMetadata.constructorName)
        assertEquals(vec, consMetadata.inductiveName)
        assertEquals(3, consMetadata.fieldCount)
        assertEquals(CoreRecursiveField(2, 3, vec, listOf(bound(1))), consMetadata.recursiveFields.single())

        val nilNat = lccTerm { const(nil)(nat) }
        val consNat = lccTerm { const(cons)(nat, zero, zero, nilNat) }
        val motive = lccTerm {
            lam("n", nat) {
                lam("xs", const(vec)(nat, "n".v)) {
                    nat
                }
            }
        }
        val nilCase = lccTerm { zero }
        val consCase = lccTerm {
            lam("n", nat) {
                lam("head", nat) {
                    lam("tail", const(vec)(nat, "n".v)) {
                        lam("ih", nat) {
                            succ("ih".v)
                        }
                    }
                }
            }
        }
        val recNil = lccTerm { const(rec, level(1))(nat, motive, nilCase, consCase, zero, nilNat) }
        val recCons = lccTerm { const(rec, level(1))(nat, motive, nilCase, consCase, succ(zero), consNat) }

        kernel.checkTerm(CoreContext.empty, recNil, lccTerm { nat })
        kernel.checkTerm(CoreContext.empty, recCons, lccTerm { nat })
        assertEquals(lccTerm { zero }, kernel.whnf(CoreContext.empty, recNil))
        assertEquals(
            lccTerm { succ(recNil) },
            kernel.whnf(CoreContext.empty, recCons),
        )
        assertEquals(compactNat(1), kernel.normalize(CoreContext.empty, kernel.infer(CoreContext.empty, recCons), recCons))
    }

    @Test
    fun recursorIotaPassesMultipleRecursiveFieldHypotheses() {
        val kernel = kernelWithTestData()
        val tree = LName("KernelRecursor.Tree")
        val leaf = tree.child("leaf")
        val node = tree.child("node")
        val rec = tree.child("rec")
        kernel.checkInductive(treeInductive(tree, leaf, node))

        val leafTerm = lccTerm { const(leaf) }
        val target = lccTerm { const(node)(leafTerm, leafTerm) }
        val motive = lccTerm { lam("tree", const(tree)) { nat } }
        val leafCase = lccTerm { zero }
        val nodeCase = lccTerm {
            lam("left", const(tree)) {
                lam("leftSize", nat) {
                    lam("right", const(tree)) {
                        lam("rightSize", nat) {
                            succ(succ("rightSize".v))
                        }
                    }
                }
            }
        }
        val recLeaf = lccTerm { const(rec, level(1))(motive, leafCase, nodeCase, leafTerm) }
        val recNode = lccTerm { const(rec, level(1))(motive, leafCase, nodeCase, target) }

        kernel.checkTerm(CoreContext.empty, recNode, lccTerm { nat })
        assertEquals(
            lccTerm { succ(succ(recLeaf)) },
            kernel.whnf(CoreContext.empty, recNode),
        )
        assertEquals(compactNat(2), kernel.normalize(CoreContext.empty, kernel.infer(CoreContext.empty, recNode), recNode))
    }

    @Test
    fun mutualInductiveBlockRegistersRecursorsAndComputesAcrossFamilies() {
        val kernel = kernelWithTestData()
        val even = LName("KernelRecursor.Even")
        val odd = LName("KernelRecursor.Odd")
        val evenZero = even.child("zero")
        val evenSucc = even.child("succ")
        val oddSucc = odd.child("succ")
        val evenRec = even.child("rec")
        val oddRec = odd.child("rec")

        kernel.checkInductiveBlock(
            lccInductiveBlock(
                lccInductive(even.value, lccTerm { type(0) }) {
                    constructor(evenZero.value, lccTerm { const(even) })
                    constructor(evenSucc.value, lccTerm { pi("pred", const(odd)) { const(even) } })
                },
                lccInductive(odd.value, lccTerm { type(0) }) {
                    constructor(oddSucc.value, lccTerm { pi("pred", const(even)) { const(odd) } })
                },
            ),
        )

        assertNotNull(kernel.environment.lookupRecursorByName(evenRec))
        assertNotNull(kernel.environment.lookupRecursorByName(oddRec))
        val checkedEven = assertNotNull(kernel.environment.lookupInductive(even))
        val checkedOdd = assertNotNull(kernel.environment.lookupInductive(odd))
        assertSame(kernel.environment.lookupRecursorByName(evenRec), checkedEven.recursor)
        assertSame(kernel.environment.lookupRecursorByName(oddRec), checkedOdd.recursor)
        assertEquals(listOf(even, odd), checkedEven.recursor.blockInductiveNames)
        assertEquals(listOf(even, odd), checkedOdd.recursor.blockInductiveNames)
        assertEquals(listOf(
            CoreRecursorCase(even, evenZero, 0, emptyList()),
            CoreRecursorCase(even, evenSucc, 1, listOf(CoreRecursiveField(0, 0, odd, emptyList()))),
            CoreRecursorCase(odd, oddSucc, 1, listOf(CoreRecursiveField(0, 0, even, emptyList()))),
        ), checkedEven.recursor.constructorCases)
        val evenZeroTerm = lccTerm { const(evenZero) }
        val oddOne = lccTerm { const(oddSucc)(evenZeroTerm) }
        val evenTwo = lccTerm { const(evenSucc)(oddOne) }
        val evenMotive = lccTerm { lam("value", const(even)) { nat } }
        val oddMotive = lccTerm { lam("value", const(odd)) { nat } }
        val evenZeroCase = lccTerm { zero }
        val evenSuccCase = lccTerm { lam("pred", const(odd)) { lam("ih", nat) { succ("ih".v) } } }
        val oddSuccCase = lccTerm { lam("pred", const(even)) { lam("ih", nat) { succ("ih".v) } } }
        val term = lccTerm {
            const(evenRec, level(1))(evenMotive, oddMotive, evenZeroCase, evenSuccCase, oddSuccCase, evenTwo)
        }

        kernel.checkTerm(CoreContext.empty, term, lccTerm { nat })
        assertEquals(compactNat(2), kernel.normalize(CoreContext.empty, kernel.infer(CoreContext.empty, term), term))
    }

    @Test
    fun iotaSpecializesUniverseParametersInHigherOrderEvidence() {
        val kernel = kernelWithTestData()
        val tag = LName("KernelRecursor.Tag")
        val tree = LName("KernelRecursor.PolymorphicTree")
        val leaf = tree.child("leaf")
        val branch = tree.child("branch")
        val universe = universeParam(7)
        kernel.checkInductive(lccInductive(tag.value, lccTerm { type(universe) to type(universe) },
            parameterCount = 1, universeParameters = listOf(7)) {
            constructor(tag.child("intro").value, lccTerm { pi("A", type(universe)) { const(tag, universe)("A".v) } })
        })
        kernel.checkInductive(lccInductive(tree.value, lccTerm { type(universe) to type(CoreLevel.Succ(universe)) },
            universeParameters = listOf(7)) {
            constructor(leaf.value, lccTerm { pi("A", type(universe)) { const(tree, universe)("A".v) } })
            constructor(branch.value, lccTerm {
                pi("children", pi("A", type(universe)) { const(tree, universe)(const(tag, universe)("A".v)) }) {
                    const(tree, universe)(const(tag, universe)(nat))
                }
            })
        })

        val specialized = level(1)
        val index = lccTerm { const(tag, specialized)(nat) }
        val childrenType = lccTerm { pi("A", type(1)) { const(tree, specialized)(const(tag, specialized)("A".v)) } }
        val children = lccTerm { lam("A", type(1)) { const(leaf, specialized)(const(tag, specialized)("A".v)) } }
        val target = lccTerm { const(branch, specialized)(children) }
        val result = lccTerm { type(1) to nat }
        val motive = lccTerm { lam("A", type(1)) { lam("node", const(tree, specialized)("A".v)) { result } } }
        val leafCase = lccTerm { lam("A", type(1)) { lam("ignored", type(1)) { zero } } }
        val branchCase = lccTerm {
            lam("children", childrenType) {
                lam("ih", type(1) to result) { lam("A", type(1)) { succ("ih".v("A".v, "A".v)) } }
            }
        }
        val term = lccTerm { const(tree.child("rec"), specialized, level(3))(motive, leafCase, branchCase, index, target) }
        val context = CoreContext.empty
        kernel.checkTerm(context, term, result)
        val reduced = kernel.whnf(context, term)
        assertEquals(-1, reduced.maxUniverseParameterId)
        kernel.checkTerm(context, reduced, result)
        val natType = lccTerm { nat }
        assertEquals(compactNat(1), kernel.normalize(context, natType, reduced.app(natType)))
    }

    @Test
    fun nestedParametersMustRemainStrictlyPositiveThroughWrappers() {
        val kernel = kernelWithNat()
        fun wrapper(name: String, payload: LccTermScope.(LymTerm) -> LymTerm) {
            kernel.checkInductive(lccInductive(name, lccTerm { type() to type() }, parameterCount = 1) {
                constructor("$name.mk", pi("A", type()) { payload("A".v) to const(name)("A".v) })
            })
        }
        fun nested(name: String, container: String) = lccInductive(name, type(0)) {
            constructor("$name.mk", const(container)(const(name)) to const(name))
        }

        wrapper("Contra") { it to nat }
        wrapper("WrappedContra") { const("Contra")(it) }
        wrapper("DoubleNegative") { (it to nat) to nat }
        for (container in listOf("WrappedContra", "DoubleNegative")) {
            assertFailsWith<CorePositivityException> { kernel.checkInductive(nested("Bad", container)) }
            assertEquals(null, kernel.environment.lookupInductive(LName("Bad")))
        }

        kernel.checkInductive(lccInductive("Chain", lccTerm { type() to type() }, parameterCount = 1) {
            constructor("Chain.empty", pi("A", type()) { const("Chain")("A".v) })
            constructor("Chain.cons", pi("A", type()) {
                val chain = const("Chain")("A".v)
                "A".v to (chain to chain)
            })
        })
        wrapper("WrappedChain") { const("Chain")(it) }
        kernel.checkInductive(nested("Tree", "WrappedChain"))
        assertNotNull(kernel.environment.lookupRecursorForInductive(LName("Tree")))
    }

    @Test
    fun strictPositivityRejectsNegativeHigherOrderAndNonPositiveNestedArguments() {
        val kernel = kernelWithTestData()
        val contra = LName("KernelRecursor.Contra")
        kernel.checkInductive(
            lccInductive(
                name = contra.value,
                type = lccTerm { pi("A", type(0)) { type(0) } },
                parameterCount = 1,
            ) {
                constructor(
                    contra.child("mk").value,
                    lccTerm {
                        pi("A", type(0)) {
                            pi("consume", "A".v to nat) {
                                const(contra)("A".v)
                            }
                        }
                    },
                )
            },
        )

        val badNested = LName("KernelRecursor.BadNested")
        assertFailsWith<CorePositivityException> {
            kernel.checkInductive(
                lccInductive(badNested.value, lccTerm { type(0) }) {
                    constructor(
                        badNested.child("mk").value,
                        lccTerm {
                            pi("payload", const(contra)(const(badNested))) {
                                const(badNested)
                            }
                        },
                    )
                },
            )
        }

        val badHigher = LName("KernelRecursor.BadHigher")
        assertFailsWith<CorePositivityException> {
            kernel.checkInductive(
                lccInductive(badHigher.value, lccTerm { type(0) }) {
                    constructor(
                        badHigher.child("mk").value,
                        lccTerm {
                            pi("payload", (nat to const(badHigher)) to nat) {
                                const(badHigher)
                            }
                        },
                    )
                },
            )
        }

        val typeFunction = LName("KernelRecursor.TypeFunction")
        kernel.checkDeclaration(
            lccTrustedAxiom(
                typeFunction.value,
                lccTerm { type(0) to type(0) },
            ),
        )
        val badUnknownNested = LName("KernelRecursor.BadUnknownNested")
        assertFailsWith<CorePositivityException> {
            kernel.checkInductive(
                lccInductive(badUnknownNested.value, lccTerm { type(0) }) {
                    constructor(
                        badUnknownNested.child("mk").value,
                        lccTerm {
                            pi("payload", const(typeFunction)(const(badUnknownNested))) {
                                const(badUnknownNested)
                            }
                        },
                    )
                },
            )
        }
    }

    @Test
    fun failedMutualInductiveBlockDoesNotPolluteEnvironment() {
        val kernel = kernelWithTestData()
        val good = LName("KernelRecursor.RollbackGood")
        val bad = LName("KernelRecursor.RollbackBad")

        assertFailsWith<CorePositivityException> {
            kernel.checkInductiveBlock(
                lccInductiveBlock(
                    lccInductive(good.value, lccTerm { type(0) }) {
                        constructor(good.child("mk").value, lccTerm { const(good) })
                    },
                    lccInductive(bad.value, lccTerm { type(0) }) {
                        constructor(
                            bad.child("mk").value,
                            lccTerm {
                                pi("contra", const(bad) to nat) {
                                    const(bad)
                                }
                            },
                        )
                    },
                ),
            )
        }

        assertEquals(null, kernel.environment.lookup(good))
        assertEquals(null, kernel.environment.lookup(bad))
        assertEquals(null, kernel.environment.lookupRecursorByName(good.child("rec")))
        assertEquals(null, kernel.environment.lookupRecursorByName(bad.child("rec")))
    }

    @Test
    fun identityLikePropRecursorAllowsLargeTransportShape() {
        val kernel = kernelWithTestData()
        val rec = CorePrelude.EQ_REC
        val motive = lccTerm {
                lam("left", nat) {
                    lam("right", nat) {
                    lam("proof", eq(nat, "left".v, "right".v)) {
                        nat to nat
                    }
                }
            }
        }
        val reflCase = lccTerm {
            lam("x", nat) {
                lam("value", nat) {
                    "value".v
                }
            }
        }
        val transport = lccTerm {
            const(rec, level(1), level(1))(nat, motive, reflCase, zero, zero, refl(nat, zero))(zero)
        }

        kernel.checkTerm(CoreContext.empty, transport, lccTerm { nat })
        assertEquals(compactNat(0), kernel.normalize(CoreContext.empty, kernel.infer(CoreContext.empty, transport), transport))
    }

    @Test
    fun mutualSingletonLikePropBlockDoesNotGetSingletonLargeElimination() {
        val kernel = kernelWithTestData()
        val left = LName("KernelRecursor.MutualLeft")
        val leftIntro = left.child("intro")
        val right = LName("KernelRecursor.MutualRight")
        val rightIntro = right.child("intro")

        kernel.checkInductiveBlock(
            lccInductiveBlock(
                lccInductive(left.value, lccTerm { prop }) {
                    constructor(leftIntro.value, lccTerm { const(left) })
                },
                lccInductive(right.value, lccTerm { prop }) {
                    constructor(rightIntro.value, lccTerm { const(right) })
                },
            ),
        )
        val leftRec = left.child("rec")
        assertEquals(CoreRecursorMotivePolicy.PROP_ONLY, assertNotNull(kernel.environment.lookupRecursorByName(leftRec)).motivePolicy)

        val leftMotive = lccTerm { lam("proof", const(left)) { nat } }
        val rightMotive = lccTerm { lam("proof", const(right)) { nat } }
        assertFailsWith<CoreKernelException> {
            kernel.infer(
                CoreContext.empty,
                lccTerm { const(leftRec)(leftMotive, rightMotive, zero, zero, const(leftIntro)) },
            )
        }
    }

    private fun LymKernel.installSigmaFixture() {
        val name = CorePrelude.name("Sigma")
        val u = universeParam(0)
        val v = universeParam(1)
        val result = lccTerm { pi("A", type(u)) { pi("B", "A".v to type(v)) { type(u.max(v)) } } }
        checkInductive(lccInductive(name.value, result, universeParameters = listOf(0, 1), parameterCount = 2) {
            constructor(name.child("intro").value, pi("A", type(u)) {
                pi("B", "A".v to type(v)) {
                    pi("first", "A".v) { "B".v("first".v) to const(name, u, v)("A".v, "B".v) }
                }
            })
        })
    }

    private fun LccTermScope.sigma(carrier: LymTerm, family: LymTerm): LymTerm =
        const(CorePrelude.name("Sigma"), level(0), level(0))(carrier, family)

    private fun LccTermScope.sigmaPair(carrier: LymTerm, family: LymTerm, first: LymTerm, second: LymTerm): LymTerm =
        const(CorePrelude.name("Sigma.intro"), level(0), level(0))(carrier, family, first, second)

    private fun vecInductive(vec: LName, nil: LName, cons: LName): UncheckedInductive =
        lccInductive(
            name = vec.value,
            type = lccTerm {
                pi("A", type(0)) {
                    pi("n", nat) {
                        type(0)
                    }
                }
            },
            parameterCount = 1,
        ) {
            constructor(
                name = nil.value,
                type = pi("A", type(0)) {
                    const(vec)("A".v, zero)
                },
            )
            constructor(
                name = cons.value,
                type = pi("A", type(0)) {
                    pi("n", nat) {
                        pi("head", "A".v) {
                            pi("tail", const(vec)("A".v, "n".v)) {
                                const(vec)("A".v, succ("n".v))
                            }
                        }
                    }
                },
            )
        }

    private fun treeInductive(tree: LName, leaf: LName, node: LName): UncheckedInductive =
        lccInductive(tree.value, lccTerm { type(0) }) {
            constructor(leaf.value, lccTerm { const(tree) })
            constructor(
                node.value,
                lccTerm {
                    pi("left", const(tree)) {
                        pi("right", const(tree)) {
                            const(tree)
                        }
                    }
                },
            )
        }

    private fun argumentOffsets(recursor: CoreRecursor): List<Int> = listOf(
        recursor.motiveArgumentOffset, recursor.caseArgumentOffset, recursor.indexArgumentOffset, recursor.targetArgumentOffset,
    )
}
