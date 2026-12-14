package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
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

internal val heuristicFixtures: Path = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
    .map { it.resolve("tests/installed-toolchain/heuristic") }.first { Files.isDirectory(it) }

internal abstract class RuleQueryFixture : ReplayCacheFixture() {
    protected val roots get() = listOf(root.resolve("sources"))
    protected fun copy(path: String) = source(path, heuristicFixtures.resolve(path).readText())

    protected fun publish(path: String): LogicLibraryInput {
        val file = copy(path)
        val module = path.substringBefore('/')
        val output = root.resolve("$module.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), roots, output, module) }
        Files.delete(file)
        return LogicLibraryInput(output, publication.sha256)
    }
}

internal class RuleQueryTest : RuleQueryFixture() {
    @Test fun independentLibrariesSupplyOnlyTheSelectedRulesAndRestoreFailedWitnesses() {
        val inputs = listOf(publish("search/Select.lymx"), publish("one/Choose.lymx"), publish("zero/Choose.lymx"))
        val client = copy("client/Select.lymx")
        val source = client.readText()
        CompilationSession(inputs).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), roots)
            }
            val checked = check(source)
            fun used(name: String, law: String) {
                val replay = checked.selectExport("client.$name").owner.replayDependencies(LName("client.$name"))
                assertEquals(setOf(LName(law)), replay.opaqueTheorems, name)
                assertEquals(emptySet(), replay.axioms)
            }
            used("onlyFirst", "zero.atZero")
            used("tied", "zero.atZero")
            used("reversed", "one.atOne")
            used("reconsider", "one.atOne")
            used("higher", "zero.reflexive")
            fun reject(changed: String, call: String, why: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(changed) }
                assertContains(failure.message.orEmpty(), why)
                assertEquals(changed.lines().indexOfFirst { call in it } + 1, failure.span.start.line)
            }
            reject(source.replaceFirst("p: P(0), ", ""), "@useOnly(initial)", "no candidate closed its premises")
            reject(source.substringBeforeLast("@useBoth") + "@useOnly(successor)\n}", "@useOnly(successor)", "no matching rule")
        }
        client.writeText(source)
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(generation = 20), inputs).use { it.check(listOf(client), roots) }
        }
        assertContains(failure.message.orEmpty(), "generation budget exhausted")
    }

    @Test fun ruleOccurrencesConstrainUniversesThroughTheCategoryAndItsMorphisms() {
        fun resource(path: String) = source(path, checkNotNull(javaClass.getResource("/$path")).readText())
        val search = publish("search/Select.lymx")
        val files = listOf(resource("category/Category.lymx"), resource("category/Units.lymx"))
        val archive = root.resolve("category.lymlib")
        val category = CompilationSession().use { it.publishInterface(files, roots, archive, "category") }
        files.forEach(Files::delete)
        val client = resource("client/Units.lymx")
        val source = client.readText()
        CompilationSession(listOf(search, LogicLibraryInput(archive, category.sha256))).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), roots)
            }
            val checked = check(source)
            fun uses(law: String, vararg names: String) {
                for (name in names) {
                    val target = LName("client.$name")
                    val replay = checked.selectExport(target.value).owner.replayDependencies(target)
                    assertEquals(setOf(LName("category.$law")), replay.opaqueTheorems, name)
                    assertEquals(emptySet(), replay.axioms)
                }
            }
            uses("removeLeft", "applied", "explicit", "underComposition", "searched")
            uses("removeRight", "guarded", "simplified")
            uses("changeLeft", "changed")
            fun reject(original: String, replacement: String, reason: String) {
                val changed = source.replaceFirst(original, replacement)
                val failure = assertFailsWith<LogicDiagnostic> { check(changed) }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("@exact(removeLeft.{w, z}(C, x, y, f))", "@apply(removeLeft)", "does not match")
            reject("2, 1", "1, 2", "does not match")
            reject("2, 1", "2, 2", "does not match")
            reject("w + 1, w + 1 + 1", "w, imax(w + 1, w)", "no matching rule")
            reject("w + 1, w + 1 + 1", "0, 0", "no matching rule")
            reject("h: f == g", "h: g == f", "no candidate closed")
            check(source)
        }
    }

    @Test fun observationsRepeatTheSearchWithoutBorrowingAClosedProofOrPublishingTheTrial() {
        val inputs = listOf(publish("search/Select.lymx"), publish("one/Choose.lymx"), publish("zero/Choose.lymx"))
        val client = copy("client/Select.lymx")
        val files = listOf(client)
        CompilationSession(inputs).use { session ->
            session.check(files, roots)
            fun traces() = LogicObservations(recordTactics = true).let { observations ->
                session.inspect(files, roots, observations)
                checkNotNull(observations.tacticTrace)
            }
            val log = traces()
            assertEquals(5, log.size)
            assertEquals(log, traces())
            assertTrue(log.all { it.generation > 0 && it.output > 0 && it.execution > 0 && it.result == "closed" })
            assertEquals(listOf("zero.initial"), log[0].events.first().groups.map { it.name })
            assertEquals(listOf("zero.atZero"), log[0].events.first().rules)
            assertEquals(listOf("zero.atZero", "one.atOne"), log[1].events.first().rules)
            assertEquals(listOf("one.atOne", "zero.atZero"), log[2].events.first().rules)
            assertEquals(listOf("zero.reflexive"), log[4].events.first().rules)
            val retry = log[3].events
            assertEquals(listOf("zero.reflexive", "zero.atZero"), retry.first().groups.first().members)
            assertEquals(listOf("matchRules", "apply", "assumption", "rollback", "apply", "assumption"),
                retry.map { it.operation })
            assertEquals(listOf("zero.atZero", "one.atOne"), retry.filter { it.operation == "apply" }.flatMap { it.rules })
            assertEquals(retry[2].target, retry[3].target)
            assertEquals(retry[1].target, retry[4].target)
            assertTrue(retry[2].target != retry[5].target)
            assertTrue(log[3].execution > log[1].execution)
            val original = client.readText()
            client.writeText(original.replaceFirst("p: P(0), ", ""))
            val failed = LogicObservations(recordTactics = true)
            assertFailsWith<LogicDiagnostic> { session.inspect(files, roots, failed) }
            assertEquals("failed", failed.tacticTrace!!.single().result)
            client.writeText(original)
            assertEquals(log, traces())

            val charged = TacticLimits(log.maxOf { it.generation }, log.maxOf { it.output }, log.maxOf { it.execution })
            CompilationSession(charged, inputs).use { it.check(files, roots) }
            fun underBudget(limits: TacticLimits, label: String) {
                val observation = LogicObservations(recordTactics = true)
                CompilationSession(limits, inputs).use { limited ->
                    val failure = assertFailsWith<LogicDiagnostic> { limited.check(files, roots) }
                    val traced = assertFailsWith<LogicDiagnostic> { limited.inspect(files, roots, observation) }
                    assertEquals(failure.span, traced.span)
                    assertEquals(failure.message, traced.message)
                }
                assertEquals(label, observation.tacticTrace!!.last().result)
            }
            underBudget(charged.copy(generation = charged.generation - 1), "generationExhausted")
            underBudget(charged.copy(output = charged.output - 1), "outputExhausted")
            underBudget(charged.copy(execution = charged.execution - 1), "executionExhausted")
        }
    }

    @Test fun scoresUseTheNewPremiseAndHoistingThePrefixStillReplaysTheWitness() {
        val inputs = listOf(publish("planner/Schedule.lymx"), publish("one/Choose.lymx"), publish("zero/Choose.lymx"))
        val client = copy("client/Schedule.lymx")
        val original = client.readText()
        val files = listOf(client)
        val observations = LogicObservations(recordTactics = true)
        val checked = CompilationSession(inputs).use { it.inspect(files, roots, observations) }
        val traces = checkNotNull(observations.tacticTrace)
        fun actions(index: Int, operation: String) = traces[index].events.filter { it.operation == operation }
        fun verify(index: Int, theorem: String, vararg attempts: String, selected: String = attempts.last()) {
            assertEquals(attempts.toList(), actions(index, "apply").flatMap { it.rules })
            val name = LName("client.$theorem")
            val replay = checked.selectExport(name.value).owner.replayDependencies(name)
            assertEquals(setOf(LName(selected)), replay.opaqueTheorems)
            assertEquals(emptySet(), replay.axioms)
        }
        val a = "zero.atZero"
        val b = "one.atOne"
        verify(0, "favorFirst", a)
        verify(1, "favorSecond", a, b)
        assertEquals(actions(0, "assumption").single().target, actions(1, "rollback").single().target)
        verify(2, "replayFirst", a, b, a)
        verify(3, "replaySecond", a, b, a, b)
        verify(4, "repeatRoot", a, b, a, b, a)
        verify(5, "repeatFork", a, b, a, b, a)
        assertEquals(20, actions(4, "intro").size)
        assertEquals(4, actions(5, "intro").size)
        assertEquals(5, actions(4, "matchRules").size)
        assertEquals(1, actions(5, "matchRules").size)
        assertTrue(traces[4].execution > traces[5].execution)
        assertEquals(actions(4, "assumption").single().target, actions(5, "assumption").single().target)

        verify(6, "savedFirst", a, b, selected = a)
        verify(7, "savedSecond", a, b)
        verify(8, "repeatSaved", a, b, selected = a)
        verify(9, "savedFavorFirst", a)
        verify(10, "savedFavorSecond", a, b)
        verify(11, "longReplay", a, b, a, b, a, b, a, b, a)
        verify(12, "longSaved", a, b, selected = a)
        assertEquals(2, traces[12].peakSavedBranches)
        assertEquals(8, actions(12, "restore").size)
        assertEquals(actions(2, "assumption").single().target, actions(6, "restore").last().target)
        assertEquals(actions(3, "assumption").map { it.target }, actions(7, "restore").drop(1).map { it.target })
        assertEquals(actions(5, "assumption").single().target, actions(8, "restore").last().target)
        assertEquals(2, traces[8].peakSavedBranches)
        fun isolate(theorem: String) {
            client.writeText(original.substringBefore("public theorem") + "public theorem $theorem" +
                original.substringAfter("public theorem $theorem").substringBefore("public theorem"))
        }
        CompilationSession(TacticLimits(execution = 100), inputs).use { limited ->
            for (name in listOf("repeatRoot", "repeatFork", "longReplay")) {
                isolate(name)
                val failure = assertFailsWith<LogicDiagnostic> { limited.check(files, roots) }
                assertContains(failure.message.orEmpty(), "execution budget exhausted")
            }
            isolate("repeatSaved")
            limited.check(files, roots)
            isolate("longSaved")
            limited.check(files, roots)
        }
        client.writeText(original.replaceFirst("p: P(0), q: P(1)", "q: P(2)"))
        val unrelated = assertFailsWith<LogicDiagnostic> { CompilationSession(inputs).use { it.check(files, roots) } }
        assertContains(unrelated.message.orEmpty(), "no premise closed")
    }

    @Test fun retriesRestoreAnEntireSearchAndDoNotReuseOldHandlesOrBudget() {
        val inputs = listOf("planner/Schedule.lymx", "strategies/Retry.lymx", "one/Choose.lymx", "zero/Choose.lymx")
            .map(::publish)
        val client = copy("client/Budget.lymx")
        val original = client.readText()
        val files = listOf(client)
        val observations = LogicObservations(recordTactics = true)
        val checked = CompilationSession(inputs).use { it.inspect(files, roots, observations) }
        val traces = checkNotNull(observations.tacticTrace)
        assertEquals(4, traces.size)
        assertTrue(traces.all { it.tactic == "retry" && it.result == "closed" && it.peakSavedBranches == 2 })
        val generous = traces.first()
        for ((i, phase) in listOf("Generation", "Output", "Execution").withIndex()) {
            val trace = traces[i + 1]
            val exhausted = trace.events.single { it.operation.endsWith("Exhausted") }
            assertEquals(phase.replaceFirstChar { it.lowercase() } + "Exhausted", exhausted.operation)
            val split = trace.events.indexOf(exhausted)
            val before = trace.events.take(split)
            val after = trace.events.drop(split + 1)
            assertTrue(before.any { it.operation == "restore" })
            assertEquals(generous.events.map { it.copy(savedBranch = null) }, after.map { it.copy(savedBranch = null) })
            assertTrue(before.mapNotNull { it.savedBranch }.intersect(after.mapNotNull { it.savedBranch }.toSet()).isEmpty())
            assertTrue(trace.generation > generous.generation && trace.output > generous.output && trace.execution > generous.execution)
            val name = LName("client.limit$phase")
            val replay = checked.selectExport(name.value).owner.replayDependencies(name)
            assertEquals(setOf(LName("one.atOne")), replay.opaqueTheorems)
            assertEquals(emptySet(), replay.axioms)
        }
        val last = traces.last()
        client.writeText(original.substringBefore("public theorem") + "public theorem limitExecution" +
            original.substringAfter("public theorem limitExecution"))
        val limited = LogicObservations(recordTactics = true)
        val error = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(execution = last.execution - 1), inputs).use { it.inspect(files, roots, limited) }
        }
        val failed = limited.tacticTrace!!.single()
        assertEquals("executionExhausted", failed.result)
        assertEquals(last.execution - 1, failed.execution)
        val restore = failed.events.last { it.operation == "restore" }
        assertContains(error.message.orEmpty(), "in restored branch #${restore.savedBranch}")
        assertContains(error.message.orEmpty(), "Nat(1)")
        assertEquals(failed.span, error.span)
    }

    @Test fun dependencyEdgesDescribeMissingSlotsAndAnExplicitArgumentRenumbersThem() {
        val caller = source("scope/Graph.lymx", """
            package scope
            import lym.core.*
            import lym.proof.plan.*
            import lym.math.nat.compare.natEqual
            private theorem other(x: Nat): x == x by proof { @exact(refl) }
            private theorem mixed(n: Nat, k: Nat, same: n == k, zero: k == 0): true == true by proof { @exact(refl) }
            private rulegroup rules { other, mixed }

            private fun reject(): ProofStep<Bool, ProofPlan> =
                ProofStep.fail<Bool, ProofPlan>("unexpected dependencies or positions")
            private fun after(rule: ProofRef, n: ProofRef, result: Option<ProofPreview>): ProofStep<Bool, ProofPlan> =
                when (result) {
                    case Option.some(ProofPreview.details(_, List.cons(ProofDependency.requires(a, b),
                        List.cons(ProofDependency.requires(c, d), List.nil())))) =>
                        if (natEqual(a, 2) && natEqual(b, 1) && natEqual(c, 3) && natEqual(d, 1))
                            ProofStep.perform<Bool, ProofPlan>(ProofAction.applyWith(rule, [n]), true)
                        else reject()
                    case _ => reject()
                }
            private fun before(n: ProofRef, found: List<ProofRuleMatch>): ProofStep<Bool, ProofPlan> = when (found) {
                case List.cons(ProofRuleMatch.matched(group, member, rule, ProofPreview.details(_,
                    List.cons(ProofDependency.requires(a, b), List.cons(ProofDependency.requires(c, d),
                    List.cons(ProofDependency.requires(e, f), List.nil()))))), List.nil()) =>
                    if (natEqual(group, 1) && natEqual(member, 2) && natEqual(a, 3) && natEqual(b, 1) &&
                        natEqual(c, 3) && natEqual(d, 2) && natEqual(e, 4) && natEqual(f, 2))
                        ProofStep.previewWithDependencies<Bool, ProofPlan>(ProofAction.applyWith(rule, [n]),
                            { result -> after(rule, n, result) })
                    else reject()
                case _ => reject()
            }
            @tactic private fun inspect(group: ProofRuleGroup, n: ProofRef): ProofPlan =
                proofStepping(false, { applied: Bool -> { _: ProofGoal ->
                    if (applied) ProofStep.finish<Bool, ProofPlan>
                    else ProofStep.matchRules<Bool, ProofPlan>([group], { found -> before(n, found) })
                } })
            public theorem verified(n: Nat, h: n == 0): true == true by proof {
                @inspect(rules, n)
                @exact(0)
                @exact(h)
                @exact(refl)
            }
        """)
        val name = LName("scope.verified")
        compileClient(caller).selectExport(name.value).owner.replay(name)
        val original = caller.readText()
        caller.writeText(original.replace("same: n == k", "same: n == n"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(caller) }.message.orEmpty(), "unexpected dependencies")
    }

    @Test fun editingAnEmptyQueryOrAnUnselectedGroupAgreesWithFreshElaboration() {
        val caller = source("client/Query.lymx", """
            package client
            import zero.initial
            import one.successor
            import lym.logic.Exists
            import lym.core.*
            import lym.proof.plan.*
            private fun select(found: List<ProofRuleMatch>): ProofStep<Unit, ProofPlan> = when (found) {
                case List.cons(ProofRuleMatch.matched(_, _, rule, _), List.nil()) =>
                    ProofStep.perform<Unit, ProofPlan>(ProofAction.sequence([ProofAction.apply(rule), ProofAction.assumption]), unit)
                case _ => ProofStep.fail<Unit, ProofPlan>("expected one rule from the active group")
            }
            @tactic private fun pick(active: ProofRuleGroup, inactive: ProofRuleGroup): ProofPlan =
                proofStepping(unit, { _: Unit -> { _: ProofGoal -> ProofStep.matchRules<Unit, ProofPlan>([active], select) } })
            public theorem result(P: Nat -> Prop, p: P(0), q: P(1)): Exists<Nat, P> by proof {
                @pick(initial, successor)
            }
        """)
        val zero = copy("zero/Choose.lymx")
        val one = copy("one/Choose.lymx")
        val ready = zero.readText()
        val empty = ready.replace("reflexive, atZero", "reflexive")
        val name = LName("client.result")
        val files = listOf(caller, zero, one)
        clientSession().use { incremental ->
            fun assertResult(expected: String?) {
                fun inspect(session: CompilationSession) {
                    if (expected == null) {
                        assertContains(assertFailsWith<LogicDiagnostic> { session.check(files, roots) }.message.orEmpty(),
                            "expected one rule from the active group")
                    } else {
                        val owner = session.check(files, roots).selectExport(name.value).owner
                        assertEquals(setOf(name, LName(expected)), owner.replayDependencies(name).certificates.keys)
                    }
                }
                inspect(incremental)
                clientSession().use(::inspect)
            }
            zero.writeText(empty)
            assertResult(null)
            zero.writeText(ready)
            assertResult("zero.atZero")
            one.writeText(one.readText().replace("atOne", "renamed"))
            assertResult("zero.atZero")
            caller.writeText(caller.readText().replace("@pick(initial, successor)", "@pick(successor, initial)"))
            assertResult("one.renamed")
            caller.writeText(caller.readText().replace("@pick(successor, initial)", "@pick(initial, successor)"))
            zero.writeText(empty)
            assertResult(null)
        }
    }

    @Test fun aRuleReferenceExpiresAfterAFocusChangeEvenWhenTheTargetIsUnchanged() {
        val rules = copy("zero/Choose.lymx")
        val caller = source("scope/Expire.lymx", """
            package scope
            import lym.core.*
            import lym.proof.plan.*
            import zero.initial

            private fun select(found: List<ProofRuleMatch>): ProofStep<Option<ProofRef>, ProofPlan> = when (found) {
                case List.cons(ProofRuleMatch.matched(_, _, rule, _), List.nil()) =>
                    ProofStep.focus<Option<ProofRef>, ProofPlan>(1, Option.some(rule))
                case _ => ProofStep.fail<Option<ProofRef>, ProofPlan>("expected one unique candidate")
            }
            private fun step(group: ProofRuleGroup, state: Option<ProofRef>): ProofStep<Option<ProofRef>, ProofPlan> =
                when (state) {
                    case Option.none => ProofStep.matchRules<Option<ProofRef>, ProofPlan>([group, group], select)
                    case Option.some(old) => ProofStep.perform<Option<ProofRef>, ProofPlan>(ProofAction.apply(old), state)
                }
            @tactic public fun expired(group: ProofRuleGroup): ProofPlan =
                proofStepping(Option.none<ProofRef>, { state: Option<ProofRef> -> { _: ProofGoal -> step(group, state) } })
            public theorem attempted(n: Nat): n == n by proof { @expired(initial) }
        """)
        val failure = assertFailsWith<LogicDiagnostic> { compileClient(rules, caller) }
        assertContains(failure.message.orEmpty(), "outside the current tactic step")
    }
}
