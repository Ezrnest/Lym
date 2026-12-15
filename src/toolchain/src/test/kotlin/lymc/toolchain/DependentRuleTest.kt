package lymc.toolchain

import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits

internal class DependentRuleTest : RuleQueryFixture() {
    @Test fun recoveredFunctionsExposeTheArgumentsOfOtherRuleSlotsOneLayerAtATime() {
        val inputs = listOf(publish("decide/Single.lymx"), publish("stages/Image.lymx"))
        val client = copy("client/Image.lymx")
        val original = client.readText()
        fun check(limits: TacticLimits = TacticLimits()) = CompilationSession(limits, inputs).use { session ->
            val traces = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(client), roots, traces)
            for (name in listOf("manual", "selected", "automatic", "higher")) {
                val target = LName("client.$name")
                val replay = checked.selectExport(target.value).owner.replayDependencies(target)
                assertEquals(setOf(LName("stages.image")), replay.opaqueTheorems)
                assertEquals(emptySet(), replay.axioms)
            }
            checkNotNull(traces.tacticTrace)
        }
        val trace = check()
        assertEquals(2, trace.size)
        for (call in trace) {
            assertEquals(listOf("matchRules", "apply", "assumption"), call.events.map { it.operation })
            assertEquals(listOf("stages.image"), call.events.first().rules)
            assertEquals(1, call.events.last().goalCount)
        }
        val generation = trace.maxOf { it.generation }
        val execution = trace.maxOf { it.execution }
        assertEquals(trace, check(TacticLimits(generation = generation, execution = execution)))
        for (limit in listOf(TacticLimits(generation = generation - 1), TacticLimits(execution = execution - 1))) {
            val failure = assertFailsWith<LogicDiagnostic> { check(limit) }
            assertContains(failure.message.orEmpty(), "budget exhausted")
        }
        for ((before, after) in listOf(
            "two(label(i, v), label(i, v))" to "two(label(i, v), label(a, v))",
            "two(j, j)" to "two(j, label(a, v))",
            "@apply(image)" to "@apply(afterZero)",
        )) {
            client.writeText(original.replaceFirst(before, after))
            val failure = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(failure.message.orEmpty(), "does not match")
        }
    }

    @Test fun aTentativeOuterHeadCannotFixTheWrongInnerFunction() {
        val original = """
            package stacked
            import lym.core.*
            import lym.logic.*
            import lym.math.nat.*

            private theorem carry(P: Nat -> Prop, f: Nat -> Nat, a: Nat, h: P(f(a))):
                And<P(f(a)), And<Exists<Nat, { i: Nat -> P(f(i)) }>,
                    Exists<Nat, { j: Nat -> P(j) }>>> by proof {
                @exact(And(h, And(Exists<Nat, { i: Nat -> P(f(i)) }>(a, h),
                    Exists<Nat, { j: Nat -> P(j) }>(f(a), h))))
            }

            public theorem twice(a: Nat, q: Nat -> Prop, g: Nat -> Nat, h: q(g(a))):
                And<q(g(a)), And<Exists<Nat, { i: Nat -> q(g(i)) }>,
                    Exists<Nat, { j: Nat -> q(g(j)) }>>> by proof {
                @apply(carry)
                @exact(h)
            }

            private theorem trim(P: Nat -> Prop, f: Nat -> Nat, a: Nat, rank: (Prop, Nat -> Prop, Nat -> Prop) -> Nat):
                rank(P(f(a)), { i: Nat -> P(f(i)) }, { j: Nat -> P(j) }) + 0 ==
                rank(P(f(a)), { i: Nat -> P(f(i)) }, { j: Nat -> P(j) }) by proof {
                @exact(plusZeroRight(rank(P(f(a)), { i: Nat -> P(f(i)) }, { j: Nat -> P(j) })))
            }
            public theorem measured(a: Nat, q: Nat -> Prop, g: Nat -> Nat, rank: (Prop, Nat -> Prop, Nat -> Prop) -> Nat):
                rank(q(g(a)), { i: Nat -> q(g(i)) }, { j: Nat -> q(g(j)) }) + 0 ==
                rank(q(g(a)), { i: Nat -> q(g(i)) }, { j: Nat -> q(g(j)) }) by proof {
                @rewrite(trim)
                @exact(refl)
            }
        """.trimIndent()
        val path = source("stacked/Images.lymx", original)
        CompilationSession().use { session ->
            val checked = session.check(listOf(path), roots)
            for ((target, rule) in mapOf("twice" to "carry", "measured" to "trim")) {
                val name = LName("stacked.$target")
                val replay = checked.selectExport(name.value).owner.replayDependencies(name)
                assertTrue(replay.certificates.keys.any { it.value.endsWith(".$rule") })
            }
            path.writeText(original.replace("j: Nat -> q(g(j)) }) +", "j: Nat -> q(g(g(j))) }) +"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(path), roots) }
            assertContains(failure.message.orEmpty(), "pattern did not match")
        }
    }

    @Test fun repeatedPredicateApplicationsRecoverDependentWitnessesAndFilterEarlierRules() {
        val search = publish("decide/Single.lymx")
        val rule = publish("verified/Certify.lymx")
        val client = copy("client/Certify.lymx")
        val base = client.readText()
        CompilationSession(listOf(search, rule)).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), roots)
            }
            val compilation = check(base)
            for (name in listOf("pick", "selected", "automatic", "higher")) {
                val target = LName("client.$name")
                val replay = compilation.selectExport(target.value).owner.replayDependencies(target)
                assertEquals(setOf(LName("verified.certify")), replay.opaqueTheorems)
                assertEquals(emptySet(), replay.axioms)
            }
            fun reject(before: String, after: String, reason: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(base.replaceFirst(before, after)) }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("@apply(certify)", "@apply(following)", "does not match")
            reject("lookup(i, j) == value", "value == lookup(i, j)", "does not match")
            reject("h: lookup(a, b) == value", "h: value == lookup(a, b)", "type mismatch")
            reject("lookup(i, j) == Nat", "lookup(i, j) == Bool", "expected one rule")
            reject("h: lookup(a, b) == Nat", "h: lookup(a, b) == Bool", "missing evidence")
            check(base)
        }
    }

    @Test fun anExplicitFunctionOverridesTheHeadInferredFromAnEarlierOccurrence() {
        val original = """
            package anchor

            import lym.core.*
            import lym.logic.*

            private theorem general(P: Nat -> Prop, h: (i: Nat) -> P(i)):
                And<(i: Nat) -> P(i), Exists<Nat, P>> by proof {
                @exact(And(h, Exists<Nat, P>(0, h(0))))
            }

            public theorem full(Q: Nat -> Prop, h: (i: Nat) -> Q(i)):
                And<(i: Nat) -> Q(i), Exists<Nat, { i: Nat -> Q(i) }>> by proof {
                @apply(general)
                @exact(h)
            }
        """.trimIndent()
        val path = source("anchor/Laws.lymx", original)
        CompilationSession().use { session ->
            val checked = session.check(listOf(path), roots)
            checked.selectExport("anchor.full").owner.replay(LName("anchor.full"))
            path.writeText(original.replace("i: Nat -> Q(i)", "i: Nat -> Q(Nat.Succ(i))"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(path), roots) }
            assertContains(failure.message.orEmpty(), "does not match")
        }
    }

    @Test fun aBarePredicateAndARewriteEndpointUseTheSameInferredArguments() {
        val original = """
            package forms
            import lym.core.*
            import lym.logic.*
            import lym.math.nat.*

            private theorem last(P: Nat -> Prop, a: Nat, h: P(a)): And<Exists<Nat, P>, P(a)> by proof {
                @exact(And(Exists<Nat, P>(a, h), h))
            }

            public theorem reversed(a: Nat, f: Nat -> Nat, value: Nat, h: f(a) == value):
                And<Exists<Nat, { i: Nat -> f(i) == value }>, f(a) == value> by proof {
                @apply(last)
                @exact(h)
            }

            private theorem discard(P: Nat -> Prop, a: Nat, score: (Prop, Nat -> Prop) -> Nat):
                score(P(a), { i: Nat -> P(i) }) + 0 == score(P(a), { i: Nat -> P(i) }) by proof {
                @exact(plusZeroRight(score(P(a), { i: Nat -> P(i) })))
            }

            public theorem measured(a: Nat, f: Nat -> Nat, value: Nat, score: (Prop, Nat -> Prop) -> Nat):
                score(f(a) == value, { i: Nat -> f(i) == value }) + 0 ==
                    score(f(a) == value, { i: Nat -> f(i) == value }) by proof {
                @rewrite(discard)
                @exact(refl)
            }
        """.trimIndent()
        val path = source("forms/Repeat.lymx", original)
        CompilationSession().use { session ->
            val checked = session.check(listOf(path), roots)
            for ((target, rule) in mapOf("reversed" to "last", "measured" to "discard")) {
                val name = LName("forms.$target")
                val replay = checked.selectExport(name.value).owner.replayDependencies(name)
                assertTrue(replay.certificates.keys.any { it.value.endsWith(".$rule") })
            }
            path.writeText(original.replace("i: Nat -> f(i) == value }) +", "i: Nat -> value == f(i) }) +"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(path), roots) }
            assertContains(failure.message.orEmpty(), "pattern did not match")
        }
    }

    @Test fun anIndependentPlanCanReplaceBothWitnessesWithoutReapplyingTheRule() {
        val search = publish("decide/Pairs.lymx")
        val rule = publish("dependent/Select.lymx")
        val client = copy("client/Dependent.lymx")
        val base = client.readText()
        CompilationSession(listOf(search, rule)).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), roots)
            }
            val compilation = check(base)
            for (name in listOf("pick", "selected", "automatic", "higher")) {
                val target = LName("client.$name")
                val replay = compilation.selectExport(target.value).owner.replayDependencies(target)
                assertEquals(setOf(LName("dependent.choose")), replay.opaqueTheorems)
                assertEquals(emptySet(), replay.axioms)
            }
            fun reject(before: String, after: String, reason: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(base.replaceFirst(before, after)) }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("    @exact(a)", "    @onGoal(2) { @exact(b) }", "depends on an earlier unresolved premise")
            reject("    @exact(a)", "    @exact(Nat.Succ(a))", "type mismatch")
            reject("h: lookup(a, b) == value", "h: value == lookup(a, b)", "type mismatch")
            reject("a, b, c, d)", "a, b, c, b)", "neither pair")
            reject("h: lookup(c, d) == value", "h: value == lookup(c, d)", "neither pair")
            check(base)
        }
    }

    @Test fun permutedPatternsAndRewriteRulesUseTheTargetsActualVariables() {
        val original = """
            package patterns
            import lym.logic.Exists
            import lym.math.nat.*
            private theorem swapped(P: (Nat, Nat) -> Prop, a: Nat, b: Nat, h: P(b, a)):
                Exists<Nat, { i: Nat -> Exists<Nat, { j: Nat -> P(j, i) }> }> by proof {
                @exact(Exists(a, Exists<Nat, { j: Nat -> P(j, a) }>(b, h)))
            }
            public theorem ordered(a: Nat, b: Nat, f: (Nat, Nat) -> Nat, h: f(a, b) == a):
                Exists<Nat, { i: Nat -> Exists<Nat, { j: Nat -> f(i, j) == i }> }> by proof {
                @apply(swapped)
                @exact(a)
                @exact(b)
                @exact(h)
            }
            private theorem discard(P: Nat -> Prop, rank: (Nat -> Prop) -> Nat):
                rank({ i: Nat -> P(i) }) + 0 == rank({ i: Nat -> P(i) }) by proof {
                @exact(plusZeroRight(rank({ i: Nat -> P(i) })))
            }
            public theorem transport(rank: (Nat -> Prop) -> Nat, f: Nat -> Nat, a: Nat, b: Nat,
                h: rank({ x: Nat -> f(x) == a }) == b):
                rank({ i: Nat -> f(i) == a }) + 0 == b by proof {
                @rewrite(discard)
                @exact(h)
            }
        """.trimIndent()
        val path = source("patterns/Laws.lymx", original)
        CompilationSession().use { session ->
            val checked = session.check(listOf(path), roots)
            for ((target, rule) in mapOf("ordered" to "swapped", "transport" to "discard")) {
                val name = LName("patterns.$target")
                val replay = checked.selectExport(name.value).owner.replayDependencies(name)
                assertTrue(replay.certificates.keys.any { it.value.endsWith(".$rule") })
            }
            for ((term, bad) in mapOf("f(a, b) == a" to "f(b, a) == b", "f(x) == a" to "a == f(x)")) {
                path.writeText(original.replace(term, bad))
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(path), roots) }
                assertContains(failure.message.orEmpty(), "type mismatch")
            }
        }
    }

    @Test fun aRuleCannotAbstractAnUnlistedVariableEvenWhenTheTwoDomainsCoincide() {
        val original = """
            package local
            import lym.logic.Exists
            private theorem constant(P: Nat -> Prop, a: Nat, b: Nat, h: P(a)):
                Exists<Nat, { i: Nat -> Exists<Nat, { _: Nat -> P(i) }> }> by proof {
                @exact(Exists(a, Exists<Nat, { _: Nat -> P(a) }>(b, h)))
            }
            public theorem selected(a: Nat, b: Nat, f: (Nat, Nat) -> Nat, h: f(a, b) == a):
                Exists<Nat, { i: Nat -> Exists<Nat, { j: Nat -> f(i, b) == a }> }> by proof {
                @apply(constant)
                @exact(a)
                @exact(b)
                @exact(h)
            }
        """.trimIndent()
        val path = source("local/Binders.lymx", original)
        CompilationSession().use { session ->
            session.check(listOf(path), roots).selectExport("local.selected").owner.replay(LName("local.selected"))
            path.writeText(original.replace("f(i, b)", "f(i, j)"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(path), roots) }
            assertContains(failure.message.orEmpty(), "does not match")
        }
    }
}
