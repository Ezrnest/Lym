package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertSame

class CoreTelescopeSubstitutionTest {
    @Test
    fun removingFieldsUnderAnIndexTelescopeCannotCaptureAnOuterOrLocalBinder() {
        val source = LymTerm.Lam(bound(1), LymTerm.Pi(bound(0), LymTerm.App(bound(2), bound(8))))
        for (under in 0..5) for (count in 0..5) {
            val extended = source.weaken(count, under)
            assertEquals(source, extended.withoutBinders(count, under))
            for (slot in under until under + count) {
                assertNull(LymTerm.Lam(extended, bound(slot + 1)).withoutBinders(count, under))
            }
        }
        assertSame(source, source.withoutBinders(2, 8))
        assertFailsWith<IllegalArgumentException> { source.withoutBinders(1, -1) }
    }

    @Test
    fun closedConstantsUseEachOccurrencesUniverseArgumentsWithoutCapturingBinders() {
        val name = LName("helpers.choose")
        val retained = LName("helpers.other")
        fun body(u: CoreLevel, v: CoreLevel) = LymTerm.Lam(LymTerm.Sort(u),
            LymTerm.App(LymTerm.Const(retained, listOf(v)), bound(0)))
        val original = body(CoreLevel.Param(7), CoreLevel.Param(2))
        val helper = UncheckedDeclaration(name, prop(), original, universeParameters = listOf(7, 2))
        val also = UncheckedDeclaration(retained, prop(), prop(), universeParameters = listOf(5))
        val first = LymTerm.Const(name, listOf(level(0), level(3)))
        val second = LymTerm.Const(name, listOf(CoreLevel.Param(2), level(0)))
        val source = LymTerm.Lam(first, LymTerm.App(second, first))
        val actual = source.substituteConstants(mapOf(name to helper, retained to also)) as LymTerm.Lam
        assertEquals(body(level(0), level(3)), actual.domain)
        assertEquals(body(CoreLevel.Param(2), level(0)), (actual.body as LymTerm.App).function)
        assertSame(actual.domain, actual.body.argument)
        for (invalid in listOf(helper.copy(value = null), helper.copy(value = bound(0)),
            helper.copy(universeParameters = listOf(2)), helper.copy(name = retained))) {
            assertFailsWith<IllegalArgumentException> { source.substituteConstants(mapOf(name to invalid)) }
        }
    }

    @Test
    fun substitutesBelowRetainedBindersWithoutOpeningUnusedArguments() {
        val shared = LymTerm.App(bound(1), bound(4))
        val source = LymTerm.App(shared, LymTerm.Lam(shared, LymTerm.Pi(shared, shared)))
        for (arguments in listOf(emptyList(), listOf(bound(1)), listOf(shared, bound(0)))) {
            for (under in 0..5) {
                val preserved = (under - 1 downTo 0).map(::bound)
                val expected = source.instantiateArguments(arguments.map { it.weaken(under) } + preserved, under)
                assertEquals(expected, source.instantiateArgumentsUnder(arguments, under))
            }
        }
        val unused = object : AbstractList<LymTerm>() {
            override val size = 1
            override fun get(index: Int): LymTerm = error("unused telescope argument")
        }
        assertSame(source, source.instantiateArgumentsUnder(unused, 5))
    }

    @Test
    fun opensATelescopeUnderNewBindersWithoutCapturingOuterLocals() {
        val shared = LymTerm.App(bound(0), bound(3))
        val source = LymTerm.App(shared, LymTerm.Lam(shared, LymTerm.Pi(shared, shared)))
        for (arguments in listOf(emptyList(), listOf(bound(4)), listOf(shared, bound(1)))) {
            for (extra in listOf(0, 1, 2, 5)) {
                val expected = source.weaken(extra, under = arguments.size).instantiateArguments(arguments)
                assertEquals(expected, source.instantiateArguments(arguments, extra))
            }
        }
    }

    @Test
    fun specializesAnOpenExpressionUnderBindersAndPreservesShadowing() {
        val head = LymTerm.Const(LName("P"))
        val pattern = LymTerm.App(head, bound(0))
        val replacement = LymTerm.App(bound(1), bound(0))
        val source = LymTerm.App(pattern, LymTerm.Lam(bound(1), LymTerm.App(pattern.weaken(1), pattern)))
        val expected = LymTerm.App(replacement, LymTerm.Lam(bound(3), LymTerm.App(replacement.weaken(1), pattern)))
        assertEquals(expected, CoreOccurrenceSpecialization(pattern, replacement, 2)(source))
        assertNull(LymTerm.Lam(prop(), pattern).abstractOccurrences(pattern))

        val closed = LymTerm.Lam(prop(), LymTerm.App(head, bound(0)))
        assertEquals(LymTerm.Lam(prop(), LymTerm.App(replacement.weaken(1), bound(0))),
            CoreOccurrenceSpecialization(head, replacement, 2)(closed))
    }

    @Test
    fun simultaneousSpecializationPrefersTheEnclosingTermAndNeverRewritesReplacements() {
        val head = LymTerm.Const(LName("P"))
        val pattern = LymTerm.App(head, bound(0))
        val source = LymTerm.Pi(bound(1), LymTerm.App(pattern.weaken(1), LymTerm.App(bound(1), pattern)))
        val expected = LymTerm.Pi(bound(3), LymTerm.App(bound(1), LymTerm.App(bound(2), pattern)))
        val occurrences = listOf(bound(0) to bound(1), pattern to bound(0))
        assertEquals(expected, CoreOccurrenceSpecialization(occurrences, 2)(source))
        assertEquals(expected, CoreOccurrenceSpecialization(occurrences.reversed(), 2)(source))
        assertEquals(source.weaken(2), CoreOccurrenceSpecialization(emptyList(), 2)(source))
        assertEquals(bound(1), CoreOccurrenceSpecialization(occurrences + (pattern to bound(3)), 2)(bound(0)))
        assertEquals(bound(0), CoreOccurrenceSpecialization(occurrences + (pattern to bound(3)), 2)(pattern))
    }

    @Test
    fun liftsFollowBinderDepthAndBudgetAcrossApplicationDomains() {
        val constant = LymTerm.Const(LName("Indexed"), listOf(universeParam(7)))
        val actual = LymTerm.App(bound(1), constant)
        val arguments = CoreTelescopeSubstitution(listOf(bound(9), actual, bound(0)))
        val lambda = LymTerm.Lam(prop(), bound(1))
        val pi = LymTerm.Pi(prop(), bound(1))

        val shallow = (arguments.apply(lambda, 1, 2, null) as LymTerm.Lam).body
        val sameDepth = (arguments.apply(pi, 1, 2, null) as LymTerm.Pi).codomain
        assertEquals(LymTerm.App(bound(2), constant), shallow)
        assertSame(shallow, sameDepth)
        assertSame(constant, (shallow as LymTerm.App).argument)

        val nested = LymTerm.Lam(prop(), LymTerm.Pi(prop(), bound(2)))
        assertEquals(LymTerm.Lam(prop(), LymTerm.Pi(prop(), LymTerm.App(bound(3), constant))),
            arguments.apply(nested, 1, 2, null))
        // Both cold and warmed speculative calls must account for the original traversal.
        assertFailsWith<CoreTransformBudgetExceeded> { arguments.apply(pi, 1, 2, CoreTransformBudget(4)) }
        val coldBudget = CoreTransformBudget(12)
        val cold = (arguments.apply(lambda, 1, 2, coldBudget) as LymTerm.Lam).body
        val originalVisits = 12 - coldBudget.remaining
        val insufficient = CoreTransformBudget(originalVisits - 1)
        assertFailsWith<CoreTransformBudgetExceeded> { arguments.apply(pi, 1, 2, insufficient) }
        assertEquals(0, insufficient.remaining)
        val exact = CoreTransformBudget(originalVisits)
        val replay = (arguments.apply(pi, 1, 2, exact) as LymTerm.Pi).codomain
        assertEquals(shallow, replay)
        assertSame(cold, replay)
        assertEquals(0, exact.remaining)
    }

    @Test
    fun smallSubstitutionsPreserveRepeatedApplicationsOnlyAtTheSameDepth() {
        val shared = bound(0).app(bound(1))
        val pair = shared.app(shared)
        val argument = bound(2).app(prop())
        val result = instantiate(LymTerm.Pi(pair, pair), argument) as LymTerm.Pi
        val outside = result.domain as LymTerm.App
        val inside = result.codomain as LymTerm.App
        assertSame(outside.function, outside.argument)
        assertSame(inside.function, inside.argument)
        assertEquals(argument.app(bound(0)), outside.function)
        assertEquals(bound(0).app(argument.weaken(1)), inside.function)
    }

    @Test
    fun levelInstantiationAndBetaPreserveTheSameSharedCall() {
        val name = LName("polymorphic")
        val call = LymTerm.Const(name, listOf(universeParam(7))).app(bound(0))
        val specialized = call.app(call).instantiateLevels(mapOf(7 to level(1))) as LymTerm.App
        assertSame(specialized.function, specialized.argument)
        val applied = instantiate(specialized, prop()) as LymTerm.App
        assertSame(applied.function, applied.argument)
        assertEquals(LymTerm.Const(name, listOf(level(1))).app(prop()), applied.function)
    }

    @Test
    fun aSharedTermAtManyBinderDepthsKeepsItsOwnSubstitution() {
        val height = 180
        val shared = LymTerm.App(bound(height), bound(height + 1))
        var term: LymTerm = shared
        repeat(height) { term = LymTerm.Pi(prop(), LymTerm.App(shared, LymTerm.App(term, term))) }
        fun openArgument(index: Int): LymTerm {
            var value = LymTerm.App(bound(index), prop())
            repeat(140) { value = LymTerm.App(prop(), value) }
            return value
        }
        val substitution = CoreTelescopeSubstitution(listOf(openArgument(3)))
        val coldBudget = CoreTransformBudget(4096)
        var result = substitution.apply(term, 0, 1, coldBudget)
        val replayBudget = CoreTransformBudget(4096 - coldBudget.remaining)
        var replay = substitution.apply(term, 0, 1, replayBudget)
        var changed = term.substituteTelescope(listOf(openArgument(5)), 0, 1, CoreTransformBudget(4096))
        val shrunk = LymTerm.App(bound(height - 1), bound(height))
        val substituted = LymTerm.App(openArgument(height + 3), bound(height))
        repeat(height) { index ->
            val body = (result as LymTerm.Pi).codomain as LymTerm.App
            assertEquals(if (index + 1 == height) substituted else shrunk, body.function)
            val pair = body.argument as LymTerm.App
            assertSame(pair.function, pair.argument)
            result = pair.function
            val replayBody = (replay as LymTerm.Pi).codomain as LymTerm.App
            replay = (replayBody.argument as LymTerm.App).function
            val changedBody = (changed as LymTerm.Pi).codomain as LymTerm.App
            changed = (changedBody.argument as LymTerm.App).function
        }
        assertEquals(substituted, result)
        assertSame((result as LymTerm.App).function, (replay as LymTerm.App).function)
        assertEquals(0, replayBudget.remaining)
        assertEquals(LymTerm.App(openArgument(height + 5), bound(height)), changed)
    }
}
