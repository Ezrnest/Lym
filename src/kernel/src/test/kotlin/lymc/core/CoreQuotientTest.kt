package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CoreQuotientTest {
    private val truth = lccTerm { pi("P", prop) { "P".v to "P".v } }
    private val name = LName("test.classes.ByRelation")
    private val signature = UncheckedDeclaration(name, lccTerm {
        val u = universeParam(4)
        pi("Carrier", sort(u)) { pi("rel", "Carrier".v to ("Carrier".v to prop)) { sort(u) } }
    }, universeParameters = listOf(4))

    @Test
    fun registrationChecksTheFamilyAndIsAtomic() {
        val kernel = LymKernel.create()
        assertNull(kernel.environment.quotientPrimitives)
        assertFailsWith<CoreKernelException> { kernel.checkQuotient(signature.copy(type = sort(level(1)))) }
        assertTrue(kernel.environment.allDeclarations().isEmpty())
        kernel.checkDeclaration(UncheckedDeclaration(name.child("lift"), sort(level(1)), prop()))
        assertFailsWith<CoreKernelException> { kernel.checkQuotient(signature) }
        assertNull(kernel.environment.lookup(name))
        assertNull(kernel.environment.lookup(name.child("mk")))
        assertNull(kernel.environment.quotientPrimitives)
    }

    @Test
    fun closedSignaturesAndCrossUniverseComputation() {
        val kernel = LymKernel.create()
        kernel.checkQuotient(signature)
        val quotient = assertNotNull(kernel.environment.quotientPrimitives)
        assertEquals(name, quotient.type.name)
        for (declaration in quotient.declarations) {
            assertTrue(kernel.infer(CoreContext.empty, declaration.type) is LymTerm.Sort)
        }
        val identity = lccTerm { lam("x", sort(1)) { "x".v } }
        val higher = lccTerm { lam("x", sort(1)) { sort(1) } }
        val respects = lccTerm {
            lam("a", sort(1)) {
                lam("b", sort(1)) {
                    lam("related", truth) {
                        lam("P", sort(2) to prop) {
                            lam("proof", "P".v(sort(1))) { "proof".v }
                        }
                    }
                }
            }
        }
        val lift = LymTerm.Const(quotient.lift.name, listOf(level(2), level(3)))
        val actualRelation = lccTerm { lam("a", sort(1)) { lam("b", sort(1)) { truth } } }
        val mk = LymTerm.Const(quotient.make.name, listOf(level(2))).apps(listOf(sort(level(1)), actualRelation))
        val withRespect = lift.apps(listOf(sort(level(1)), actualRelation, sort(level(2)), higher, respects))
        val openCtx = CoreContext.empty.extend("x", sort(level(1)))
        val computed = withRespect.app(mk.app(LymTerm.BVar(0)))
        assertTrue(kernel.isDefEq(openCtx, computed, sort(level(1))))
        assertEquals(sort(level(1)), kernel.normalize(CoreContext.empty, sort(level(2)), withRespect.app(mk.app(prop()))))
        assertFailsWith<CoreKernelException> {
            kernel.infer(CoreContext.empty, lift.apps(listOf(sort(level(1)), actualRelation, sort(level(2)), higher, identity)))
        }
        assertFailsWith<CoreKernelException> {
            kernel.infer(CoreContext.empty, LymTerm.Const(name.child("rec")))
        }
    }

    @Test
    fun inductionOnlyEliminatesIntoPropositions() {
        val kernel = LymKernel.create()
        kernel.checkQuotient(signature)
        val rules = assertNotNull(kernel.environment.quotientPrimitives)
        val a = sort(level(1))
        val relation = lccTerm { lam("a", a) { lam("b", a) { truth } } }
        val quotient = LymTerm.Const(rules.type.name, listOf(level(2))).apps(listOf(a, relation))
        val induction = LymTerm.Const(rules.ind.name, listOf(level(2))).apps(listOf(a, relation))
        val dataMotive = LymTerm.Lam("q", quotient, a)
        assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, induction.app(dataMotive)) }
    }
}
