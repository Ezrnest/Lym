package lymc.core

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ClosureConversionTest {
    private val domain = prop()

    private fun equal(left: LymTerm, right: LymTerm, fuel: Int = 1024): Boolean =
        ClosureConversion({ null }, { null }, { _, _ -> false }, fuel, { error("unexpected projection") }) {}.equal(left, right)

    @Test
    fun freeVariablesKeepTheirAmbientIdentityAfterBetaAndUnderBinders() {
        val pair = LymTerm.Const(LName("pair"))
        val callback = LymTerm.Lam("outer", domain, LymTerm.Lam("inner", domain,
            pair.app(bound(1)).app(bound(0))))
        // Substituting ambient variable 1 must weaken it past the inner lambda.
        val applied = callback.app(bound(1))
        assertTrue(equal(applied, LymTerm.Lam("inner", domain, pair.app(bound(2)).app(bound(0)))))
        assertFalse(equal(applied, LymTerm.Lam("inner", domain, pair.app(bound(1)).app(bound(0)))))
        assertFalse(equal(applied, LymTerm.Lam("inner", domain, pair.app(bound(2)).app(bound(2)))))
    }

    @Test
    fun aSharedBodyIsComparedInItsOwnClosure() {
        val shared = LymTerm.Lam("left", domain, LymTerm.Lam("right", domain, bound(1)))
        val pair = LymTerm.Const(LName("pair"))
        val falseValue = LymTerm.Const(LName("false"))
        val trueValue = LymTerm.Const(LName("true"))
        val left = pair.app(shared.app(falseValue)).app(shared.app(trueValue))
        val right = pair.app(shared.app(falseValue)).app(shared.app(falseValue))
        assertFalse(equal(left, right))
        val boundInsideLet = LymTerm.Let("value", domain, trueValue, shared.app(bound(0)))
        assertTrue(equal(left, pair.app(shared.app(falseValue)).app(boundInsideLet)))
    }

    @Test
    fun aPartialTelescopeLeavesOlderAmbientVariablesOpen() {
        val pair = LymTerm.Const(LName("pair"))
        val actuals = listOf(bound(8), bound(5), bound(2))
        val parameter = LymTerm.Pi(domain, pair.app(bound(2)).app(bound(0)).app(bound(3)))
        fun compare(left: LymTerm): Boolean =
            ClosureConversion({ null }, { null }, { _, _ -> false }, 128, { error("unexpected projection") }) {}
                .equal(left, parameter, actuals, 1, 3)
        // The outermost actual is excluded. Under the Pi, index 2 resolves to
        // the earlier included actual (ambient 5), while index 3 resolves to ambient 0.
        assertTrue(compare(LymTerm.Pi(domain, pair.app(bound(6)).app(bound(0)).app(bound(1)))))
        assertFalse(compare(LymTerm.Pi(domain, pair.app(bound(3)).app(bound(0)).app(bound(1)))))
    }

    @Test
    fun repeatedComparisonsGetFreshFuelAndRespectChangesInVisibility() {
        val pair = LymTerm.Const(LName("pair"))
        val alias = LymTerm.Const(LName("alias"))
        val value = LymTerm.Const(LName("value"))
        val left = pair.app(alias).app(alias)
        val right = pair.app(value).app(value)
        var visible = true
        val conversion = ClosureConversion(
            { if (visible && it == alias) value else null }, { null }, { _, _ -> false }, 16,
            { error("unexpected projection") },
        ) {}
        assertTrue(conversion.equal(left, right))
        assertTrue(conversion.equal(left, right))
        visible = false
        assertFalse(conversion.equal(left, right))
    }

    @Test
    fun aTelescopeIndexesItsActualsAndLeavesOlderVariablesOpen() {
        val actuals = List(100) { bound(it) }
        val conversion = ClosureConversion({ null }, { null }, { _, _ -> false }, 8, { error("unexpected projection") }) {}
        assertTrue(conversion.equal(bound(99), bound(0), actuals, 0, 100))
        assertFalse(conversion.equal(bound(98), bound(0), actuals, 0, 100))
        assertTrue(conversion.equal(bound(1), bound(98), actuals, 0, 100))
        assertTrue(conversion.equal(bound(0), bound(100), actuals, 0, 100))
        assertFalse(conversion.equal(bound(1), bound(100), actuals, 0, 100))
        assertFalse(equal(LymTerm.Lam(domain, bound(0)), LymTerm.Lam(domain, LymTerm.Const(LName("value")))))
    }

    @Test
    fun directActualsAndLocallyBoundBodiesKeepTheirSharing() {
        val head = LymTerm.Const(LName("F"))
        var shared: LymTerm = bound(0)
        repeat(1000) { shared = head.app(shared) }
        val conversion = ClosureConversion({ null }, { null }, { _, _ -> false }, 16, { error("unexpected projection") }) {}
        assertTrue(conversion.equal(head.app(shared), head.app(bound(0)), listOf(shared), 0, 1))
        assertFalse(conversion.equal(head.app(shared), head.app(bound(0)), listOf(head), 0, 1))
        assertTrue(conversion.equal(LymTerm.Pi(domain, shared), LymTerm.Pi(bound(0), shared), listOf(domain), 0, 1))
        // Index 1 under the Pi refers to distinct outer scopes on the two sides.
        assertFalse(conversion.equal(LymTerm.Pi(domain, bound(1)), LymTerm.Pi(bound(0), bound(1)), listOf(domain), 0, 1))
    }

    @Test
    fun aSharedSubtermNeedsOnlyItsOwnBindings() {
        val head = LymTerm.Const(LName("F"))
        var shared: LymTerm = bound(0)
        repeat(1000) { shared = head.app(shared) }
        val conversion = ClosureConversion({ null }, { null }, { _, _ -> false }, 24, { error("unexpected projection") }) {}
        // A sibling reads the outer actual, but the shared subtree only reads the Pi binder.
        val left = LymTerm.Pi(domain, head.app(domain).app(shared))
        val right = LymTerm.Pi(domain, head.app(bound(1)).app(shared))
        assertTrue(conversion.equal(left, right, listOf(domain), 0, 1))
        assertFalse(conversion.equal(left, right, listOf(head), 0, 1))
        // Let and beta bindings at the same level can hold distinct values.
        val body = head.app(bound(0))
        assertFalse(equal(LymTerm.Let(domain, head, body), LymTerm.Lam(domain, body).app(domain)))
        assertFalse(equal(LymTerm.Lam(domain, body), LymTerm.Lam(domain, LymTerm.Let(domain, head, body))))
    }

    @Test
    fun aSharedBodyCanUseAWholeLocalTelescopeButNotItsOuterActual() {
        val head = LymTerm.Const(LName("F"))
        var shared: LymTerm = head.app(bound(2)).app(bound(0))
        repeat(1000) { shared = head.app(shared) }
        fun underThree(sibling: LymTerm, body: LymTerm): LymTerm =
            LymTerm.Pi(domain, LymTerm.Lam(domain, LymTerm.Lam(domain, head.app(sibling).app(body))))
        val conversion = ClosureConversion({ null }, { null }, { _, _ -> false }, 48, { error("projection") }) {}
        fun compare(left: LymTerm, right: LymTerm, actual: LymTerm = domain) =
            conversion.equal(underThree(domain, left), underThree(bound(3), right), listOf(actual), 0, 1)
        assertTrue(compare(shared, shared))
        assertFalse(compare(shared, shared, head))
        assertFalse(compare(bound(3), bound(3)))
        assertFalse(compare(bound(2), bound(0)))
        val nested = LymTerm.Lam(domain, bound(1))
        assertFalse(equal(LymTerm.Let(domain, head, nested), LymTerm.Let(domain, domain, nested)))
    }

    @Test
    fun aSharedReductionIsReusedEvenWhenItsResultIsAtomic() {
        val pair = LymTerm.Const(LName("pair"))
        val value = LymTerm.Const(LName("value"))
        var shared: LymTerm = value
        repeat(24) { shared = LymTerm.Let(domain, value, shared) }
        // Enough for one traversal of the let chain, but not two.
        assertTrue(equal(pair.app(shared).app(shared), pair.app(value).app(value), 40))
    }

    @Test
    fun anUnusedArgumentCostsNoReductionStepsRegardlessOfItsSize() {
        val value = LymTerm.Const(LName("value"))
        var argument: LymTerm = value
        repeat(1000) { argument = LymTerm.App(argument, argument) }
        assertTrue(equal(LymTerm.Lam("unused", domain, value).app(argument), value, 16))
    }

    @Test
    fun recursorCaseKeepsCapturedFieldsBeforeFurtherArguments() {
        val kernel = LymKernel.create().apply { installTestBooleanFamily() }
        val box = LName("ClosureConversion.Box")
        val pack = box.child("pack")
        kernel.checkInductive(lccInductive(box.value, lccTerm { type(0) to type(0) }, parameterCount = 1) {
            constructor(pack.value, lccTerm {
                pi("A", type(0)) { "A".v to ("A".v to const(box)("A".v)) }
            })
        })

        val bool = CorePrelude.boolType()
        val observer = LName("ClosureConversion.observeOrder")
        val observerType = lccTerm { bool to (bool to (bool to (bool to bool))) }
        kernel.checkDeclaration(lccTrustedAxiom(observer.value, observerType))
        val observe = LymTerm.Const(observer)
        val context = lccContext {
            bind("first", bool)
            bind("second", bool)
            bind("later", bool)
            bind("last", bool)
        }
        val boxType = LymTerm.Const(box).app(bool)
        val target = LymTerm.Lam(bool, LymTerm.Const(pack).apps(listOf(bool, bound(4), bound(3)))).app(bound(1))
        val recursor = checkNotNull(kernel.environment.lookupRecursorForInductive(box))
        val motive = LymTerm.Lam(boxType, LymTerm.Pi(bool, LymTerm.Pi(bool, bool)))
        val handler = lccTerm {
            lam("x", bool) {
                lam("y", bool) {
                    lam("later", bool) {
                        lam("last", bool) { const(observer)("x".v, "y".v, "later".v, "last".v) }
                    }
                }
            }
        }
        val eliminate = LymTerm.Const(recursor.recursorName, listOf(level(1)))
        val application = LymTerm.Let(boxType, target,
            eliminate.apps(listOf(bool, motive, handler, bound(0), bound(2), bound(1))))
        kernel.checkTerm(context, application, bool)
        fun compare(actuals: List<LymTerm>): Boolean =
            ClosureConversion({ null }, kernel.environment::lookupRecursorByName, { _, _ -> false }, 1024,
                { error("unexpected projection") }) {}.equal(application, observe.apps(actuals))

        assertTrue(compare(listOf(bound(3), bound(2), bound(1), bound(0))))
        assertFalse(compare(listOf(bound(2), bound(3), bound(1), bound(0))))
        assertFalse(compare(listOf(bound(3), bound(2), bound(0), bound(1))))
    }
}
