package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LymKernelComputedSortTest {
    @Test
    fun computedKindsAreReducedAtEveryTypeFormationBoundary() {
        val kernel = kernelWithTestData()
        // The application typeAt(Zero) has a beta-redex as its inferred kind, rather than a literal Sort.
        kernel.checkDeclaration(lccDefinition(
            "Computed.typeAt",
            lccTerm { pi("n", nat) { lam("ignored", nat) { type(0) }("n".v) } },
            lccTerm { lam("n", nat) { nat } },
        ))
        val computed = lccTerm { const("Computed.typeAt")(zero) }
        val nat = lccTerm { nat }
        val zero = lccTerm { zero }
        val identity = LymTerm.Lam("x", computed, LymTerm.BVar(0))
        val arrow = LymTerm.Pi("x", computed, computed)
        assertEquals(lccTerm { type(0) }, kernel.infer(CoreContext.empty, arrow))
        kernel.checkTerm(CoreContext.empty, identity, arrow)
        kernel.checkTerm(CoreContext.empty, LymTerm.Let("x", computed, zero, LymTerm.BVar(0)), nat)
        val context = CoreContext.empty.extend("x", computed)
        assertEquals(computed, kernel.infer(context, LymTerm.BVar(0)))
        kernel.checkTerm(context, LymTerm.BVar(0), nat)
        kernel.checkDeclaration(lccDefinition("Computed.zero", computed, zero))
        assertEquals(nat, kernel.normalizeType(CoreContext.empty, computed))
        kernel.normalize(CoreContext.empty, computed, zero)
    }

    @Test
    fun sortConversionStillChecksTermsAndRejectsDataAsTypesOrLowerUniverses() {
        val kernel = kernelWithTestData()
        val zero = lccTerm { zero }
        val nat = lccTerm { nat }
        val badArgument = lccTerm { lam("n", nat) { type(0) }(trueValue) }
        for (badType in listOf(zero, badArgument)) {
            assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, LymTerm.Pi("x", badType, nat)) }
            assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, LymTerm.Pi("x", nat, badType)) }
            assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, LymTerm.Lam("x", badType, LymTerm.BVar(0))) }
            assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, LymTerm.Let("x", badType, zero, LymTerm.BVar(0))) }
            assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty.extend("x", badType), LymTerm.BVar(0)) }
            assertFailsWith<CoreKernelException> { kernel.checkDeclaration(lccDefinition("Computed.bad", badType, zero)) }
            assertFailsWith<CoreKernelException> { kernel.normalizeType(CoreContext.empty, badType) }
        }
        assertFailsWith<CoreKernelException> { kernel.checkTerm(CoreContext.empty, nat, lccTerm { prop }) }
        assertFailsWith<CoreKernelException> { kernel.checkTerm(CoreContext.empty, lccTerm { type(0) }, lccTerm { type(0) }) }
    }

    @Test
    fun computedConstructorFieldKindsPreserveUniverseBoundsAndLiteralFamilyHeaders() {
        val kernel = kernelWithTestData()
        kernel.checkDeclaration(lccDefinition(
            "Computed.smallTypeAt",
            lccTerm { pi("n", nat) { lam("ignored", nat) { type(0) }("n".v) } },
            lccTerm { lam("n", nat) { nat } },
        ))
        kernel.checkDeclaration(lccDefinition(
            "Computed.largeTypeAt",
            lccTerm { pi("n", nat) { lam("ignored", nat) { type(1) }("n".v) } },
            lccTerm { lam("n", nat) { type(0) } },
        ))
        val smallField = lccTerm { const("Computed.smallTypeAt")(zero) }
        val largeField = lccTerm { const("Computed.largeTypeAt")(zero) }
        fun family(name: String, level: Int, fieldType: LymTerm) =
            lccInductive(name, lccTerm { type(level) }) {
                constructor("$name.mk", lccTerm { pi("payload", fieldType) { const(name) } })
            }
        kernel.checkInductive(family("Computed.Small", 0, smallField))
        kernel.checkInductive(family("Computed.Large", 1, largeField))
        kernel.checkTerm(CoreContext.empty, lccTerm { const("Computed.Small.mk")(zero) }, lccTerm { const("Computed.Small") })
        kernel.checkTerm(CoreContext.empty, lccTerm { const("Computed.Large.mk")(nat) }, lccTerm { const("Computed.Large") })
        val error = assertFailsWith<CoreKernelException> {
            kernel.checkInductive(family("Computed.TooSmall", 0, largeField))
        }
        assertTrue(error.message.orEmpty().contains("above family sort"))
        assertEquals(null, kernel.environment.lookupInductive(LName("Computed.TooSmall")))
        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(lccInductive("Computed.BadHeader", smallField) {})
        }
    }

    @Test
    fun singletonEliminationDistinguishesComputedProofKindsFromDataKinds() {
        val kernel = kernelWithTestData()
        kernel.checkDeclaration(lccDefinition(
            "Computed.propAt",
            lccTerm { pi("n", nat) { lam("ignored", nat) { prop }("n".v) } },
            lccTerm { lam("n", nat) { eq(nat, zero, zero) } },
        ))
        kernel.checkDeclaration(lccDefinition(
            "Computed.dataAt",
            lccTerm { pi("n", nat) { lam("ignored", nat) { type(0) }("n".v) } },
            lccTerm { lam("n", nat) { nat } },
        ))
        val proofType = lccTerm { const("Computed.propAt")(zero) }
        val dataType = lccTerm { const("Computed.dataAt")(zero) }
        for ((name, fieldType) in listOf("Computed.ProofBox" to proofType, "Computed.DataBox" to dataType)) {
            kernel.checkInductive(lccInductive(name, lccTerm { prop }) {
                constructor("$name.mk", lccTerm { pi("payload", fieldType) { const(name) } })
            })
        }
        assertEquals(CoreRecursorMotivePolicy.LARGE, assertNotNull(
            kernel.environment.lookupRecursorByName(LName("Computed.ProofBox.rec")),
        ).motivePolicy)
        assertEquals(CoreRecursorMotivePolicy.PROP_ONLY, assertNotNull(
            kernel.environment.lookupRecursorByName(LName("Computed.DataBox.rec")),
        ).motivePolicy)
        val proofElimination = lccTerm {
            const("Computed.ProofBox.rec", level(1))(
                lam("box", const("Computed.ProofBox")) { nat },
                lam("proof", proofType) { zero },
                const("Computed.ProofBox.mk")(refl(nat, zero)),
            )
        }
        kernel.checkTerm(CoreContext.empty, proofElimination, lccTerm { nat })
        assertEquals(compactNat(0), kernel.normalize(CoreContext.empty, lccTerm { nat }, proofElimination))
        val dataElimination = lccTerm {
            const("Computed.DataBox.rec")(
                lam("box", const("Computed.DataBox")) { nat },
                lam("value", dataType) { "value".v },
                const("Computed.DataBox.mk")(zero),
            )
        }
        val error = assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, dataElimination) }
        assertTrue(error.message.orEmpty().contains("motivePolicy PROP_ONLY"))
    }
}
