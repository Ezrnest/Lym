package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LymKernelInductiveUniverseConstraintTest {
    @Test
    fun constructorFieldSortCannotExceedNonPropFamilySort() {
        val kernel = kernelWithTestData()
        val small = LName("KernelUniverseConstraint.Small")
        val mk = small.child("mk")

        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkInductive(
                    lccInductive(small.value, lccTerm { type(0) }) {
                        constructor(
                            mk.value,
                            lccTerm {
                                pi("payload", type(0)) {
                                    const(small)
                                }
                            },
                        )
                    },
                )
            },
            "constructor 'KernelUniverseConstraint.Small.mk'",
            "field 'payload'",
            "inductive 'KernelUniverseConstraint.Small'",
            "above family sort",
        )
        assertEquals(null, kernel.environment.lookupInductive(small))
        assertEquals(null, kernel.environment.lookup(mk))
    }

    @Test
    fun higherFamilySortCanCarryLowerTypeFields() {
        val kernel = kernelWithTestData()
        val large = LName("KernelUniverseConstraint.Large")
        val mk = large.child("mk")

        kernel.checkInductive(
            lccInductive(large.value, lccTerm { type(1) }) {
                constructor(
                    mk.value,
                    lccTerm {
                        pi("payload", type(0)) {
                            const(large)
                        }
                    },
                )
            },
        )

        assertNotNull(kernel.environment.lookupInductive(large))
        assertNotNull(kernel.environment.lookup(mk))
    }

    @Test
    fun polymorphicConstructorFieldSortMustStayWithinFamilyUniverse() {
        val kernel = kernelWithTestData()
        val bad = LName("KernelUniverseConstraint.BadPoly")
        val badMk = bad.child("mk")
        val good = LName("KernelUniverseConstraint.GoodPoly")
        val goodMk = good.child("mk")

        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.checkInductive(
                    lccInductive(
                        name = bad.value,
                        type = lccTerm { type(universe(0)) },
                        universeParameters = listOf(0),
                    ) {
                        constructor(
                            badMk.value,
                            lccTerm {
                                pi("payload", type(universe(0))) {
                                    const(bad, universe(0))
                                }
                            },
                        )
                    },
                )
            },
            "constructor 'KernelUniverseConstraint.BadPoly.mk'",
            "field 'payload'",
            "inductive 'KernelUniverseConstraint.BadPoly'",
            "above family sort",
        )

        kernel.checkInductive(
            lccInductive(
                name = good.value,
                type = lccTerm {
                    pi("A", type(universe(0))) {
                        type(universe(0))
                    }
                },
                parameterCount = 1,
                universeParameters = listOf(0),
            ) {
                constructor(
                    goodMk.value,
                    lccTerm {
                        pi("A", type(universe(0))) {
                            pi("value", "A".v) {
                                const(good, universe(0))("A".v)
                            }
                        }
                    },
                )
            },
        )

        assertEquals(null, kernel.environment.lookupInductive(bad))
        assertNotNull(kernel.environment.lookupInductive(good))
    }

    @Test
    fun propFamiliesMayCarryTypePayloadButDoNotGetSingletonLargeElimination() {
        val kernel = kernelWithTestData()
        val existsLike = LName("KernelUniverseConstraint.ExistsLike")
        val intro = existsLike.child("intro")
        val rec = existsLike.child("rec")

        kernel.checkInductive(
            lccInductive(
                name = existsLike.value,
                type = lccTerm {
                    pi("A", type(0)) {
                        pi("P", "A".v to prop) {
                            prop
                        }
                    }
                },
                parameterCount = 2,
            ) {
                constructor(
                    intro.value,
                    lccTerm {
                        pi("A", type(0)) {
                            pi("P", "A".v to prop) {
                                pi("witness", "A".v) {
                                    pi("proof", "P".v("witness".v)) {
                                        const(existsLike)("A".v, "P".v)
                                    }
                                }
                            }
                        }
                    },
                )
            },
        )

        assertEquals(CoreRecursorMotivePolicy.PROP_ONLY, assertNotNull(kernel.environment.lookupRecursorByName(rec)).motivePolicy)
        val typeMotive = lccTerm {
            lam("proof", const(existsLike)(nat, lam("n", nat) { eq(nat, "n".v, "n".v) })) {
                nat
            }
        }
        val predicate = lccTerm { lam("n", nat) { eq(nat, "n".v, "n".v) } }
        val target = lccTerm { const(intro)(nat, predicate, zero, refl(nat, zero)) }
        assertMessageContains(
            assertFailsWith<CoreKernelException> {
                kernel.infer(CoreContext.empty, lccTerm { const(rec)(nat, predicate, typeMotive, zero, zero, target) })
            },
            "recursor KernelUniverseConstraint.ExistsLike.rec",
            "motive argument",
            "inductive KernelUniverseConstraint.ExistsLike",
            "motivePolicy PROP_ONLY",
        )
    }

    private fun assertMessageContains(error: Throwable, vararg fragments: String) {
        val message = error.message.orEmpty()
        fragments.forEach { fragment ->
            assertTrue(message.contains(fragment), "Expected error message to contain '$fragment', got: $message")
        }
    }
}
