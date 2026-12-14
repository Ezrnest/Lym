package lymc.elab

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.type

internal class BoundPatternTest {
    private val a = LymTerm.Const(LName("A"))
    private val b = LymTerm.Const(LName("B"))
    private val c = LymTerm.Const(LName("C"))
    private fun app(f: LymTerm, x: LymTerm) = LymTerm.App(f, x)

    @Test fun reorderIndependentParametersAndStrengthenTheCallersLocals() {
        val old = listOf(a, b, c)
        val inputs = listOf(bound(0), bound(2))
        val body = app(app(bound(3), bound(2)), bound(0))
        var cost = 0
        assertEquals(LymTerm.Lam(c, LymTerm.Lam(a, app(app(bound(2), bound(0)), bound(1)))),
            abstractBoundPattern(old, inputs, body) { cost++ })
        assertTrue(cost >= old.size)
        assertNull(abstractBoundPattern(old, inputs, app(bound(1), bound(0))) {})
        assertNull(abstractBoundPattern(old, listOf(bound(2), bound(2)), body) {})
        assertNull(abstractBoundPattern(old, listOf(bound(3)), body) {})
        assertNull(abstractBoundPattern(old, listOf(app(a, bound(1))), body) {})
        assertNull(abstractBoundPattern(listOf(null), listOf(bound(0)), bound(0)) {})
    }

    @Test fun aSelectedVariableNeedsTheBindersOfItsOwnTypeInOrder() {
        val domain = app(b, bound(0))
        val old = listOf(a, domain)
        assertEquals(LymTerm.Lam(a, LymTerm.Lam(domain, bound(0))),
            abstractBoundPattern(old, listOf(bound(1), bound(0)), bound(0)) {})
        assertNull(abstractBoundPattern(old, listOf(bound(0)), bound(0)) {})
        assertNull(abstractBoundPattern(old, listOf(bound(0), bound(1)), bound(0)) {})
        val skipped = listOf(c, a, app(app(bound(2), bound(1)), bound(0)))
        val retained = app(app(bound(1), bound(0)), bound(0))
        assertNull(abstractBoundPattern(skipped, listOf(bound(1), bound(0)), retained) {})
        val projected = listOf(c, a, app(bound(2), bound(0)))
        assertEquals(LymTerm.Lam(a, LymTerm.Lam(app(bound(1), bound(0)), retained)),
            abstractBoundPattern(projected, listOf(bound(1), bound(0)), retained) {})
    }

    @Test fun onlyRuleMatchingMayAbstractAndRepeatedOccurrencesMustAgree() {
        val pattern = LymTerm.Pi(a, app(bound(1), bound(0)))
        val target = LymTerm.Pi(a, app(bound(1), app(c, bound(0))))
        val scopes = BoundPatternScope {}
        val plain = TelescopeInference(1, emptyList())
        val rule = TelescopeInference(1, emptyList(), boundPatterns = scopes)
        assertFalse(plain.match(pattern, target, 1))
        assertTrue(rule.match(pattern, target, 1))
        assertEquals(LymTerm.Lam(a, target.codomain), rule.arguments.single())
        assertTrue(rule.match(pattern, target, 1))
        assertFalse(rule.match(pattern, LymTerm.Pi(a, type(0)), 1))
        assertEquals(LymTerm.Lam(a, target.codomain), rule.arguments.single())

        // An existing partially applied head stays intact across a fresh binder.
        val next = TelescopeInference(1, emptyList(), boundPatterns = scopes)
        val alreadyApplied = LymTerm.Pi(a, app(app(c, bound(1)), bound(0)))
        assertTrue(next.match(pattern, alreadyApplied, 1))
        assertEquals(app(c, bound(0)), next.arguments.single())
    }

    @Test fun anOuterPermutationRevealsBothInputsAndRetiresTheEarlierGuess() {
        // Slots are P, F, x. Under the first binder compare P(F(x), F(i))
        // with R(g(i,i), g(z,z)). Only the second occurrence P(j,k) = R(k,j)
        // determines which actual belongs to each occurrence of F.
        val r = LymTerm.Const(LName("R"))
        val g = LymTerm.Const(LName("g"))
        val z = LymTerm.Const(LName("z"))
        fun call(f: LymTerm, x: LymTerm, y: LymTerm) = app(app(f, x), y)
        fun both(first: LymTerm, second: LymTerm) = call(c, LymTerm.Pi(a, first), LymTerm.Pi(a, LymTerm.Pi(a, second)))
        val pattern = both(call(bound(3), app(bound(2), bound(1)), app(bound(2), bound(0))),
            call(bound(4), bound(1), bound(0)))
        val actual = both(call(r, call(g, bound(0), bound(0)), call(g, z, z)), call(r, bound(0), bound(1)))
        val predicate = LymTerm.Lam(a, LymTerm.Lam(a, call(r, bound(0), bound(1))))
        val duplicate = LymTerm.Lam(a, call(g, bound(0), bound(0)))
        var cost = 0
        fun infer(scope: BoundPatternScope) = TelescopeInference(3, emptyList(), { cost++ }, boundPatterns = scope)
        val first = BoundPatternScope { cost++ }
        assertFalse(infer(first).match(pattern, actual, 3))
        val outer = checkNotNull(first.retry())
        assertEquals(predicate, outer.solution(0))
        assertNull(outer.solution(1))
        assertNull(outer.solution(2))
        val firstCost = cost
        assertFalse(infer(outer).match(pattern, actual, 3))
        val inner = checkNotNull(outer.retry())
        assertEquals(predicate, inner.solution(0))
        assertEquals(duplicate, inner.solution(1))
        assertNull(inner.solution(2))
        assertTrue(cost > firstCost)
        val solved = infer(inner)
        assertTrue(solved.match(pattern, actual, 3))
        assertEquals(listOf(predicate, duplicate, z), solved.arguments.toList())
        assertNull(inner.retry())
    }

    @Test fun recoveredArgumentsRespectDepthMissingInputsAndPartiallyAppliedHeads() {
        var cost = 0
        val scope = BoundPatternScope { cost++ }
        val function = LymTerm.Lam(a, LymTerm.Lam(b, app(app(bound(2), bound(0)), bound(0))))
        val repeated = app(app(bound(1), bound(0)), bound(0))
        scope.under(LymTerm.Pi(a, a)) {
            assertEquals(listOf(null, bound(0)), scope.inputs(function, 2, 1, repeated)?.toList())
            assertNull(scope.inputs(function, 2, 1, app(app(bound(1), bound(0)), c)))
            assertNull(scope.inputs(function, 2, 1, app(app(bound(0), bound(0)), bound(0))))
            val prefix = app(c, bound(0))
            val applied = app(app(app(c, bound(1)), bound(0)), a)
            assertEquals(listOf(bound(0), a), scope.inputs(prefix, 2, 1, applied)?.toList())
            val partial = LymTerm.Lam(a, app(bound(1), bound(0)))
            assertEquals(listOf(bound(0), b),
                scope.inputs(partial, 2, 1, app(app(bound(1), bound(0)), b))?.toList())
            true
        }
        assertTrue(cost > 10)
    }
}
