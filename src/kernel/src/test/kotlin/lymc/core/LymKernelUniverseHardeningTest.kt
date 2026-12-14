package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LymKernelUniverseHardeningTest {
    @Test fun sharingInADeclarationPreservesTheFirstUndeclaredUniverse() {
        var shared: LymTerm = LymTerm.Sort(CoreLevel.Param(3))
        repeat(40) { shared = LymTerm.Pi(null, shared, shared) }
        val both = LymTerm.Pi(null, shared, LymTerm.Sort(CoreLevel.Param(7)))
        assertEquals(listOf(3, 7), both.universeParameterIds().toList())
        assertEquals(7, both.firstUniverseParameterOutside(listOf(3)))
        assertEquals(3, both.firstUniverseParameterOutside(emptyList()))
        assertEquals(null, both.firstUniverseParameterOutside(listOf(7, 3)))
        assertEquals(null, both.firstUniverseParameterOutside((0..7).toList()))
        // Length and maximum alone cannot establish that the used ids are bound.
        assertEquals(3, both.firstUniverseParameterOutside(listOf(0, 1, 2, 4, 5, 6, 7, 8)))
    }

    @Test
    fun typeValuedFunctionsAreCumulativeOnlyInTheResult() {
        val kernel = LymKernel.create()
        val context = CoreContext.empty
        val small = LymTerm.Pi("A", type(0), type(0))
        val large = LymTerm.Pi("A", type(0), type(1))
        val typeFamily = LymTerm.Lam("A", type(0), LymTerm.BVar(0))
        kernel.checkTerm(context, typeFamily, large)
        assertFalse(kernel.isTypeDefEq(context, small, large))

        val ascribed = LymTerm.Lam("A", type(0), LymTerm.Let("up", type(1), LymTerm.BVar(0), LymTerm.BVar(0)))
        kernel.checkTerm(context, kernel.normalize(context, large, ascribed), large)

        val largerTypeFamily = LymTerm.Lam("A", type(0), type(0))
        kernel.checkTerm(context, largerTypeFamily, large)
        assertFailsWith<CoreKernelException> { kernel.checkTerm(context, largerTypeFamily, small) }
        val changedDomain = LymTerm.Pi("A", type(1), type(1))
        assertFailsWith<CoreKernelException> { kernel.checkTerm(context, typeFamily, changedDomain) }
    }

    @Test
    fun propImpredicativityAndTypePredicativityAreFixedByKernel() {
        val kernel = kernelWithNat().apply { installTestFalse() }

        val propOverType = lccTerm {
            pi("A", type(0)) {
                falseProp
            }
        }
        val propOverTerm = lccTerm {
            pi("n", nat) {
                falseProp
            }
        }
        val predicateType = lccTerm {
            pi("n", nat) {
                prop
            }
        }

        assertEquals(prop(), kernel.infer(CoreContext.empty, propOverType))
        assertEquals(prop(), kernel.infer(CoreContext.empty, propOverTerm))
        assertEquals(type(0), kernel.infer(CoreContext.empty, predicateType))
    }

    @Test
    fun declarationsRejectUndeclaredUniverseParametersEverywhere() {
        val kernel = LymKernel.create()

        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkDeclaration(
                    lccTrustedAxiom("KernelUniverse.BadTypeLevel", lccTerm { type(universe(0)) }),
                )
            },
            "declaration 'KernelUniverse.BadTypeLevel' type",
            "?u0",
            "declared universe parameters []",
        )
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkDeclaration(
                    lccDefinition(
                        name = "KernelUniverse.BadValueLevel",
                        type = lccTerm { type(0) },
                        value = lccTerm { type(universe(1)) },
                        universeParameters = listOf(0),
                    ),
                )
            },
            "declaration 'KernelUniverse.BadValueLevel' value",
            "?u1",
            "declared universe parameters [?u0]",
        )
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkDeclaration(
                    lccTrustedAxiom(
                        name = "KernelUniverse.BadMaxLevel",
                        type = lccTerm { sort(CoreLevel.Max(universe(0), universe(2))) },
                        universeParameters = listOf(0),
                    ),
                )
            },
            "declaration 'KernelUniverse.BadMaxLevel' type",
            "?u2",
            "declared universe parameters [?u0]",
        )
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkDeclaration(
                    lccTrustedAxiom(
                        name = "KernelUniverse.BadIMaxLevel",
                        type = lccTerm { sort(CoreLevel.IMax(universe(0), universe(3))) },
                        universeParameters = listOf(0),
                    ),
                )
            },
            "declaration 'KernelUniverse.BadIMaxLevel' type",
            "?u3",
            "declared universe parameters [?u0]",
        )

        kernel.checkDeclaration(
            lccTrustedAxiom(
                name = "KernelUniverse.GoodLevel",
                type = lccTerm { type(universe(0)) },
                universeParameters = listOf(0),
            ),
        )
    }

    @Test
    fun duplicateUniverseParameterDiagnosticsMentionDeclaredList() {
        val kernel = LymKernel.create()

        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkDeclaration(
                    lccTrustedAxiom(
                        name = "KernelUniverse.DuplicateDeclarationLevel",
                        type = lccTerm { type(universe(0)) },
                        universeParameters = listOf(0, 0),
                    ),
                )
            },
            "declaration 'KernelUniverse.DuplicateDeclarationLevel'",
            "duplicate universe parameter ?u0",
            "declared universe parameters [?u0, ?u0]",
        )
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkInductive(
                    lccInductive(
                        name = "KernelUniverse.DuplicateInductiveLevel",
                        type = lccTerm { type(universe(0)) },
                        universeParameters = listOf(0, 0),
                    ) {},
                )
            },
            "inductive 'KernelUniverse.DuplicateInductiveLevel'",
            "duplicate universe parameter ?u0",
            "declared universe parameters [?u0, ?u0]",
        )
    }

    @Test
    fun inductivesRejectUndeclaredUniverseParametersInFamilyAndConstructors() {
        val kernel = LymKernel.create()
        val badFamily = LName("KernelUniverse.BadFamily")
        val badConstructor = LName("KernelUniverse.BadConstructor")

        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkInductive(
                    lccInductive(
                        name = badFamily.value,
                        type = lccTerm { type(universe(1)) },
                        universeParameters = listOf(0),
                    ) {},
                )
            },
            "inductive 'KernelUniverse.BadFamily' type",
            "?u1",
            "declared universe parameters [?u0]",
        )
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkInductive(
                    lccInductive(
                        name = badConstructor.value,
                        type = lccTerm { type(universe(0)) },
                        universeParameters = listOf(0),
                    ) {
                        constructor(
                            badConstructor.child("mk").value,
                            lccTerm { const(badConstructor, universe(1)) },
                        )
                    },
                )
            },
            "constructor 'KernelUniverse.BadConstructor.mk' type",
            "?u1",
            "declared universe parameters [?u0]",
        )

        assertEquals(null, kernel.environment.lookupInductive(badFamily))
        assertEquals(null, kernel.environment.lookupInductive(badConstructor))
    }

    @Test
    fun universePolymorphicInductiveRecursorChecksAndReducesAtInstances() {
        val kernel = kernelWithNat()
        val box = LName("KernelUniverse.Box")
        val mk = box.child("mk")
        val rec = box.child("rec")

        kernel.checkInductive(
            lccInductive(
                name = box.value,
                type = lccTerm {
                    pi("A", type(universe(0))) {
                        type(universe(0))
                    }
                },
                parameterCount = 1,
                universeParameters = listOf(0),
            ) {
                constructor(
                    name = mk.value,
                    type = pi("A", type(universe(0))) {
                        pi("value", "A".v) {
                            const(box, universe(0))("A".v)
                        }
                    },
                )
            },
        )

        val recursor = assertNotNull(kernel.environment.lookup(rec))
        assertEquals(listOf(0, 1), recursor.universeParameters)

        val target = lccTerm { const(mk, level(0))(nat, zero) }
        val motive = lccTerm { lam("value", const(box, level(0))(nat)) { nat } }
        val mkCase = lccTerm { lam("value", nat) { "value".v } }
        val term = lccTerm { const(rec, level(0), level(1))(nat, motive, mkCase, target) }

        kernel.checkTerm(CoreContext.empty, term, lccTerm { nat })
        assertEquals(CorePrelude.natLiteral(0), kernel.normalize(CoreContext.empty, kernel.infer(CoreContext.empty, term), term))
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.infer(CoreContext.empty, lccTerm { const(rec, level(0))(nat, motive, mkCase, target) })
            },
            "recursor KernelUniverse.Box.rec",
            "expects 2 universe argument(s), found 1",
            "declared universe parameters [?u0, ?u1]",
            "inductive KernelUniverse.Box",
            "motivePolicy LARGE",
        )
    }

    private fun assertMessageContains(error: Throwable, vararg fragments: String) {
        val message = error.message.orEmpty()
        fragments.forEach { fragment ->
            assertTrue(message.contains(fragment), "Expected error message to contain '$fragment', got: $message")
        }
    }
}
