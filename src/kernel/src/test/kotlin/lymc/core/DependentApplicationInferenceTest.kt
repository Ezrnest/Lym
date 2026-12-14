package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class DependentApplicationInferenceTest {
    @Test
    fun anOpenBindingTypeIsWeakenedByItsActualDistance() {
        val kernel = LymKernel.create()
        val scope = lccContext { bind("P", prop); bind("p", "P".v) }
        val extended = scope.extend("Q", prop())
        assertEquals(bound(1), kernel.infer(scope, bound(0)))
        assertEquals(bound(2), kernel.infer(extended, bound(1)))
        assertEquals(bound(1), kernel.infer(scope, bound(0)))
        assertFailsWith<CoreKernelException> { kernel.infer(extended, bound(3)) }
    }

    @Test
    fun aParameterUsesAnActualWhileTheResultRefersOutsideTheTelescope() {
        val scope = lccContext {
            bind("P", prop)
            bind("Q", prop)
            bind("q", "Q".v)
            bind("f", pi("R", prop) { pi("r", "R".v) { "P".v } })
        }
        val kernel = LymKernel.create()
        assertEquals(bound(3), kernel.infer(scope, bound(0).app(bound(2)).app(bound(1))))
        assertFailsWith<CoreKernelException> { kernel.infer(scope, bound(0).app(bound(3)).app(bound(1))) }
    }

    @Test
    fun openArgumentsSurvivePartialApplicationAndAComputedFunctionType() {
        val kernel = LymKernel.create()
        val signature = lccTerm { pi("A", type(0)) { pi("x", "A".v) { "A".v } } }
        val body = lccTerm { lam("A", type(0)) { lam("x", "A".v) { "x".v } } }
        kernel.checkDeclaration(lccDefinition("id", signature, body))
        val callable = lccTerm { pi("P", prop) { pi("p", "P".v) { "P".v } } }
        kernel.checkDeclaration(lccDefinition("Callable", type(0), callable))
        val alias = LymTerm.Const(LName("Callable"))
        val scope = lccContext {
            bind("P", prop)
            bind("p", "P".v)
            bind("Q", prop)
            bind("q", "Q".v)
            bind("g", alias)
        }
        val applied = LymTerm.Const(LName("id")).app(alias).app(bound(0))
        assertEquals(alias, kernel.infer(scope, applied))
        val partial = applied.app(bound(4))
        // Only the shorter application is cached. Both new operands still need checking.
        assertFailsWith<CoreKernelException> { kernel.infer(scope, partial.app(bound(1))) }
        assertEquals(bound(4), kernel.infer(scope, partial.app(bound(3))))
        assertEquals(LymTerm.Pi(bound(4), bound(5)), kernel.infer(scope, partial))
    }
}
