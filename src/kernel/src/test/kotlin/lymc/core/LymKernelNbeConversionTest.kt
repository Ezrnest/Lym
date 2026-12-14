package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LymKernelNbeConversionTest {
    private val pointType = LymTerm.Const(LName("KernelNbe.Point"))
    private val point = LymTerm.Const(pointType.name.child("point"))

    private fun kernelWithPoint() = LymKernel.create().apply {
        checkInductive(lccInductive(pointType.name.value, type(0)) {
            constructor(point.name.value, pointType)
            constructor(pointType.name.child("other").value, pointType)
        })
    }

    @Test
    fun betaLetAndTransparentDefinitionsComputeButOpaqueBodiesRemainSealed() {
        val kernel = kernelWithPoint()
        val signature = lccTerm { pointType to pointType }
        val identity = lccTerm { lam("x", pointType) { "x".v } }
        for (transparency in listOf(CoreTransparency.TRANSPARENT, CoreTransparency.OPAQUE)) {
            val name = LName("KernelNbe.id" + transparency.name)
            kernel.checkDeclaration(lccDefinition(name.value, signature, identity, transparency))
            val call = lccTerm { let_("arg", pointType, point) { const(name)("arg".v) } }
            kernel.checkTerm(CoreContext.empty, call, pointType)
            assertEquals(
                transparency == CoreTransparency.TRANSPARENT,
                kernel.isDefEq(CoreContext.empty, pointType, call, point),
            )
        }
        assertTrue(kernel.isDefEq(CoreContext.empty, signature, identity,
            lccTerm { lam("renamed", pointType) { "renamed".v } }))
    }

    @Test
    fun proofsOfTheSamePropositionAreInterchangeableAndDataRemainDistinct() {
        val kernel = kernelWithPoint()
        val proofs = lccContext {
            bind("P", prop)
            bind("first", "P".v)
            bind("second", "P".v)
        }
        assertTrue(kernel.isDefEq(proofs, bound(2), bound(1), bound(0)))
        val data = CoreContext.empty.extend("first", pointType).extend("second", pointType)
        assertFalse(kernel.isDefEq(data, pointType, bound(1), bound(0)))
    }

    @Test
    fun polymorphicCongruenceUsesTheInstantiatedParameterSort() {
        val kernel = kernelWithPoint()
        val function = LName("KernelNbe.observeArgument")
        val signature = lccTerm { pi("A", sort(universe(0))) { "A".v to pointType } }
        kernel.checkDeclaration(lccTrustedAxiom(function.value, signature, universeParameters = listOf(0)))

        val proofs = lccContext {
            bind("P", prop)
            bind("first", "P".v)
            bind("second", "P".v)
        }
        fun call(sort: Int, carrier: LymTerm, argument: LymTerm): LymTerm =
            LymTerm.Const(function, listOf(level(sort))).app(carrier).app(argument)

        assertTrue(kernel.isDefEq(proofs, pointType, call(0, bound(2), bound(1)), call(0, bound(2), bound(0))))
        val other = LymTerm.Const(pointType.name.child("other"))
        assertFalse(kernel.isDefEq(CoreContext.empty, pointType, call(1, pointType, point), call(1, pointType, other)))
        assertTrue(kernel.isDefEq(proofs, pointType, call(1, bound(2), bound(1)), call(1, bound(2), bound(0))))
    }

    @Test
    fun proofArgumentsFollowTheZeroConditionsOfSparseUniverseParameters() {
        val kernel = kernelWithPoint()
        val name = LName("KernelNbe.observeGuarded")
        val sort = CoreLevel.IMax(universeParam(7), CoreLevel.Max(universeParam(9), universeParam(3)))
        val signature = LymTerm.Pi(LymTerm.Sort(sort), LymTerm.Pi(bound(0), pointType))
        kernel.checkDeclaration(lccTrustedAxiom(name.value, signature, universeParameters = listOf(7, 3, 9)))

        val proofs = lccContext {
            bind("P", prop)
            bind("first", "P".v)
            bind("second", "P".v)
        }
        val other = LymTerm.Const(pointType.name.child("other"))
        // imax ignores its left operand exactly when both right-hand levels are zero.
        val proofCall = LymTerm.Const(name, listOf(level(1), level(0), level(0))).app(bound(2))
        assertTrue(kernel.isDefEq(proofs, pointType, proofCall.app(bound(1)), proofCall.app(bound(0))))
        for (levels in listOf(listOf(0, 1, 0), listOf(0, 0, 1))) {
            val dataCall = LymTerm.Const(name, levels.map(::level)).app(pointType)
            assertFalse(kernel.isDefEq(CoreContext.empty, pointType, dataCall.app(point), dataCall.app(other)))
        }
    }

    @Test
    fun typedNormalizeProducesEtaLongFunctions() {
        val kernel = kernelWithPoint()
        val function = LName("KernelNbe.etaLongFunction")
        val type = lccTerm { pointType to pointType }
        kernel.checkDeclaration(lccTrustedAxiom(function.value, type))

        assertEquals(
            lccTerm { lam("x", pointType) { const(function)("x".v) } },
            kernel.normalize(CoreContext.empty, type, lccTerm { const(function) }),
        )
    }

    @Test
    fun openFunctionEtaDoesNotCaptureVariables() {
        val kernel = kernelWithPoint()
        val context = lccContext {
            bind("A", type(0))
            bind("f", pointType to pointType)
        }
        val expectedType = lccTerm { pointType to pointType }
        val etaExpanded = lccTerm {
            lam("x", pointType) {
                bound(1, "f")("x".v)
            }
        }

        assertTrue(kernel.isDefEq(context, expectedType, bound(0, "f"), etaExpanded))
    }

    @Test
    fun typedNormalizeProducesEtaLongRecords() {
        val kernel = kernelWithPoint()
        val box = LName("KernelNbe.Box")
        val mk = box.child("mk")
        val field = box.child("field")
        val value = LName("KernelNbe.boxValue")
        kernel.checkInductive(
            lccInductive(box.value, lccTerm { type(0) }) {
                constructor(mk.value, lccTerm { pointType to const(box) })
                record("field")
            },
        )
        kernel.checkDeclaration(lccTrustedAxiom(value.value, lccTerm { const(box) }))

        val projection = kernel.environment.lookup(field)
        assertEquals(LDeclarationOrigin.KERNEL_GENERATED, projection?.origin)
        assertEquals(CoreTransparency.OPAQUE, projection?.transparency)
        assertEquals(null, projection?.value)
        val checkedRecord = kernel.environment.lookupInductive(box) as? LRecordClass
            ?: error("record-like inductive should materialize as LRecordClass")
        assertEquals(mk, checkedRecord.constructorName)
        assertEquals(listOf("field"), checkedRecord.fieldNames)
        assertEquals(listOf(field), checkedRecord.projectionNames)
        val projected = lccTerm { const(field)(const(mk)(point)) }
        assertEquals(projected, kernel.normalize(CoreContext.empty, pointType, projected))
        assertFalse(kernel.isDefEq(CoreContext.empty, pointType, projected, point))

        val boxType = LymTerm.Const(box)
        val neutral = LymTerm.Const(value)
        val expanded = lccTerm { const(mk)(const(field)(neutral)) }
        assertEquals(expanded, kernel.normalize(CoreContext.empty, boxType, neutral))
        assertTrue(kernel.isDefEq(CoreContext.empty, boxType, neutral, expanded))
    }

    @Test
    fun comparingNestedNeutralRecordsDoesNotRetryTheSameFailedApplications() {
        val kernel = kernelWithPoint()
        val box = LName("KernelNbe.FunctionBox")
        val boxType = LymTerm.Const(box)
        val make = box.child("mk")
        val get = box.child("get")
        kernel.checkInductive(lccInductive(box.value, type(0)) {
            constructor(make.value, lccTerm { (pointType to pointType) to boxType })
            record("get")
        })
        val context = CoreContext.empty.extend("x", boxType).extend("y", boxType)
        val wrap = LymTerm.Const(LName("KernelNbe.wrap"))
        kernel.checkDeclaration(lccTrustedAxiom(wrap.name.value, lccTerm { boxType to boxType }))
        fun nested(value: LymTerm) = (1..16).fold(value) { term, _ -> wrap.app(term) }
        val left = nested(bound(1))
        val right = nested(bound(0))
        val expanded = lccTerm { const(make)(lam("p", pointType) { const(get)(left.weaken(1), "p".v) }) }
        assertTrue(kernel.isDefEq(context, boxType, left, expanded))
        assertFalse(kernel.withSpeculativeNormalizationLimit(10_000, 20_000) {
            kernel.isDefEq(context, boxType, left, right)
        })
        assertFailsWith<CoreKernelException> { kernel.isDefEq(context, boxType, left, wrap.app(point)) }

        // Failure of congruence is inconclusive when reduction can discard the argument.
        val ignore = LymTerm.Const(LName("KernelNbe.ignore"))
        kernel.checkDeclaration(lccDefinition(ignore.name.value, lccTerm { boxType to pointType },
            lccTerm { lam("unused", boxType) { point } }))
        assertTrue(kernel.isDefEq(context, pointType, ignore.app(left), ignore.app(right)))
    }

    @Test
    fun typedNormalizeKeepsConcreteFieldsAtConvertibleRecordParameters() {
        val kernel = kernelWithPoint()
        val box = LName("KernelNbe.ParameterBox")
        val make = box.child("mk")
        kernel.checkInductive(lccInductive(box.value, lccTerm { type(0) to type(0) }, parameterCount = 1) {
            constructor(make.value, lccTerm { pi("A", type(0)) { "A".v to const(box)("A".v) } })
            record("field")
        })

        val alternate = lccTerm { let_("payload", type(0), pointType) { "payload".v } }
        val expected = lccTerm { const(box)(pointType) }
        val instance = lccTerm { const(make)(alternate, point) }
        val normalized = kernel.normalize(CoreContext.empty, expected, instance)
        assertEquals(lccTerm { const(make)(pointType, point) }, normalized)
        kernel.checkTerm(CoreContext.empty, normalized, expected)
    }

    @Test
    fun generatedRecordProjectionTypesCanDependOnPreviousFields() {
        val kernel = kernelWithPoint()
        val family = LName("KernelNbe.DepFamily")
        val box = LName("KernelNbe.DepBox")
        val mk = box.child("mk")
        val first = box.child("first")
        val second = box.child("second")
        val value = LName("KernelNbe.depBoxValue")

        kernel.checkDeclaration(
            lccDefinition(
                name = family.value,
                type = lccTerm { pointType to type(0) },
                value = lccTerm { lam("n", pointType) { pointType } },
            ),
        )
        kernel.checkInductive(
            lccInductive(box.value, lccTerm { type(0) }) {
                constructor(
                    mk.value,
                    lccTerm {
                        pi("first", pointType) {
                            pi("second", const(family)("first".v)) {
                                const(box)
                            }
                        }
                    },
                )
                record("first", "second")
            },
        )
        kernel.checkDeclaration(lccTrustedAxiom(value.value, lccTerm { const(box) }))

        val secondProjection = lccTerm { proj(box.value, "second", const(value)) }
        val expectedType = lccTerm { const(family)(const(first)(const(value))) }

        assertEquals(expectedType, kernel.infer(CoreContext.empty, secondProjection))
        kernel.checkTerm(CoreContext.empty, secondProjection, lccTerm { pointType })
        assertEquals(
            lccTerm { const(mk)(const(first)(const(value)), const(second)(const(value))) },
            kernel.normalize(CoreContext.empty, lccTerm { const(box) }, lccTerm { const(value) }),
        )
    }

    @Test
    fun recordLikeMetadataRejectsInvalidShapes() {
        val kernel = kernelWithPoint()
        val two = LName("KernelNbe.Two")
        val left = two.child("left")
        val right = two.child("right")
        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(two.value, lccTerm { type(0) }) {
                    constructor(left.value, lccTerm { const(two) })
                    constructor(right.value, lccTerm { const(two) })
                    record()
                },
            )
        }

        val indexed = LName("KernelNbe.Indexed")
        val indexedMk = indexed.child("mk")
        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(
                    indexed.value,
                    lccTerm { pointType to type(0) },
                ) {
                    constructor(indexedMk.value, lccTerm { const(indexed)(point) })
                    record()
                },
            )
        }

        val recursive = LName("KernelNbe.Recursive")
        val recursiveMk = recursive.child("mk")
        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(recursive.value, lccTerm { type(0) }) {
                    constructor(recursiveMk.value, lccTerm { const(recursive) to const(recursive) })
                    record("field")
                },
            )
        }

        val missing = LName("KernelNbe.MissingProjection")
        val missingMk = missing.child("mk")
        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(missing.value, lccTerm { type(0) }) {
                    constructor(missingMk.value, lccTerm { pointType to const(missing) })
                    record()
                },
            )
        }

        val spoofed = LName("KernelNbe.SpoofedProjection")
        val spoofedMk = spoofed.child("mk")
        val spoofedProjection = spoofed.child("field")
        kernel.checkDeclaration(
            lccDefinition(
                name = spoofedProjection.value,
                type = lccTerm { pointType to pointType },
                value = lccTerm { lam("n", pointType) { point } },
            ),
        )
        val spoofedError = assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(spoofed.value, lccTerm { type(0) }) {
                    constructor(spoofedMk.value, lccTerm { pointType to const(spoofed) })
                    record("field")
                },
            )
        }
        assertTrue(spoofedError.message.orEmpty().contains("conflicts"))

        val poly = LName("KernelNbe.Poly")
        val polyMk = poly.child("mk")
        val polyField = poly.child("field")
        kernel.checkInductive(
            lccInductive(
                name = poly.value,
                type = lccTerm { pi("A", type(universe(0))) { type(universe(0)) } },
                parameterCount = 1,
                universeParameters = listOf(0),
            ) {
                constructor(
                    polyMk.value,
                    lccTerm {
                        pi("A", type(universe(0))) {
                            pi("field", "A".v) {
                                const(poly, universe(0))("A".v)
                            }
                        }
                    },
                )
                record("field")
            },
        )
        val polyProjection = kernel.environment.lookup(polyField)
        assertEquals(LDeclarationOrigin.KERNEL_GENERATED, polyProjection?.origin)
        assertEquals(listOf(0), polyProjection?.universeParameters)
    }
}
