package lymc.toolchain

import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits

internal class ProofBranchTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun restoringAnApplicationRecoversWaitingSlotsAndTheSelectedWitness() {
        val text = """
            package scoped
            import lym.core.*
            import lym.proof.plan.*
            import lym.logic.Exists

            private theorem witness(P: Nat -> Prop, n: Nat, p: P(n)): Exists<Nat, P> by proof { @exact(Exists(n, p)) }
            private inductive class Stage: Type {
                case begin: Stage
                case applied: Stage
                case first(root: ProofBranch): Stage
                case saveFirst(root: ProofBranch): Stage
                case switch(root: ProofBranch, left: ProofBranch): Stage
                case second(left: ProofBranch): Stage
                case saveSecond(left: ProofBranch): Stage
                case back(left: ProofBranch, right: ProofBranch): Stage
                case closeLeft(right: ProofBranch): Stage
                case retry(right: ProofBranch): Stage
                case closeRight: Stage
            }
            @tactic private fun pick(rule: ProofRef, a: ProofRef, b: ProofRef): ProofPlan =
                proofStepping(Stage.begin, { stage: Stage -> { _: ProofGoal -> when (stage) {
                    case Stage.begin => ProofStep.perform<Stage, ProofPlan>(ProofAction.apply(rule), Stage.applied)
                    case Stage.applied => ProofStep.save<Stage, ProofPlan>({ root -> Stage.first(root) })
                    case Stage.first(root) => ProofStep.perform<Stage, ProofPlan>(ProofAction.exact(a), Stage.saveFirst(root))
                    case Stage.saveFirst(root) => ProofStep.save<Stage, ProofPlan>({ left -> Stage.switch(root, left) })
                    case Stage.switch(root, left) => ProofStep.restore<Stage, ProofPlan>(root, Stage.second(left))
                    case Stage.second(left) => ProofStep.perform<Stage, ProofPlan>(ProofAction.exact(b), Stage.saveSecond(left))
                    case Stage.saveSecond(left) => ProofStep.save<Stage, ProofPlan>({ right -> Stage.back(left, right) })
                    case Stage.back(left, right) => ProofStep.restore<Stage, ProofPlan>(left, Stage.closeLeft(right))
                    case Stage.closeLeft(right) => ProofStep.runPlan<Stage, ProofPlan>(
                        ProofPlan.sequence([ProofAction.assumption]), Stage.closeRight, Stage.retry(right))
                    case Stage.retry(right) => ProofStep.restore<Stage, ProofPlan>(right, Stage.closeRight)
                    case Stage.closeRight => ProofStep.perform<Stage, ProofPlan>(ProofAction.assumption, Stage.closeRight)
                } } })
            public theorem first(P: Nat -> Prop, a: Nat, b: Nat, given: P(a)): Exists<Nat, P> by proof { @pick(witness, a, b) }
            public theorem second(P: Nat -> Prop, a: Nat, b: Nat, given: P(b)): Exists<Nat, P> by proof { @pick(witness, a, b) }
        """.trimIndent()
        val file = source("scoped/Choose.lymx", text)
        val observations = LogicObservations(recordTactics = true)
        CompilationSession().use { session ->
            session.inspect(listOf(file), roots, observations)
            val (first, second) = checkNotNull(observations.tacticTrace)
            assertEquals(2, first.peakSavedBranches)
            assertEquals(2, second.peakSavedBranches)
            val goals = second.events.filter { it.operation == "restore" }
            assertEquals(listOf(0, 1, 2), goals.map { it.savedBranch })
            assertEquals(listOf(2, 1, 1), goals.map { it.goalCount })
            assertContains(goals[0].target, "Nat")
            assertContains(goals[1].target, "a#2")
            assertContains(goals[2].target, "b#1")
            assertEquals(listOf(goals[1].target), first.events.filter { it.operation == "assumption" }.map { it.target })
            file.writeText(text.replace("given: P(b)", "given: P(2)"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(failure.message.orEmpty(), "no local evidence")
        }
        file.writeText(text)
        val limit = observations.tacticTrace!!.last().execution - 1
        val error = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(execution = limit)).use { it.check(listOf(file), roots) }
        }
        assertContains(error.message.orEmpty(), "execution budget exhausted")
        assertContains(error.message.orEmpty(), "in restored branch #2")
        assertContains(error.message.orEmpty(), "b#1")
    }

    @Test fun restoringAnEarlierFocusReopensASiblingAndRestoresItsBinder() {
        val file = source("scoped/Focus.lymx", """
            package scoped
            import lym.core.*
            import lym.proof.plan.*
            private theorem split(left: True, right: (p: True) -> True): Nat.Zero == Nat.Zero by proof { @exact(refl) }
            private inductive class Stage: Type {
                case start: Stage
                case select: Stage
                case save: Stage
                case switch(branch: ProofBranch): Stage
                case solve(branch: ProofBranch): Stage
                case load(branch: ProofBranch): Stage
                case enter: Stage
                case finish: Stage
            }
            @tactic private fun revisit(rule: ProofRef): ProofPlan = proofStepping(Stage.start,
                { stage: Stage -> { _: ProofGoal -> when (stage) {
                    case Stage.start => ProofStep.perform<Stage, ProofPlan>(ProofAction.apply(rule), Stage.select)
                    case Stage.select => ProofStep.focus<Stage, ProofPlan>(2, Stage.save)
                    case Stage.save => ProofStep.save<Stage, ProofPlan>({ branch -> Stage.switch(branch) })
                    case Stage.switch(branch) => ProofStep.focus<Stage, ProofPlan>(1, Stage.solve(branch))
                    case Stage.solve(branch) => ProofStep.perform<Stage, ProofPlan>(ProofAction.assumption, Stage.load(branch))
                    case Stage.load(branch) => ProofStep.restore<Stage, ProofPlan>(branch, Stage.enter)
                    case Stage.enter => ProofStep.perform<Stage, ProofPlan>(ProofAction.intro, Stage.finish)
                    case Stage.finish => ProofStep.perform<Stage, ProofPlan>(ProofAction.assumption, Stage.finish)
                } } })
            public theorem proved(p: True): Nat.Zero == Nat.Zero by proof { @revisit(split) }
        """.trimIndent())
        val log = LogicObservations(recordTactics = true)
        CompilationSession().use { it.inspect(listOf(file), roots, log) }
        val events = log.tacticTrace!!.single().events
        val save = events.single { it.operation == "save" }
        val restored = events.single { it.operation == "restore" }
        assertEquals(2, restored.position)
        assertEquals(2, restored.goalCount)
        assertEquals(save.target, restored.target)
        assertEquals(save.savedBranch, restored.savedBranch)
        assertEquals(3, events.count { it.operation == "assumption" })
    }

    @Test fun handlesAreSingleUseAndCannotCrossSteppingFramesOrReviveLocalReferences() {
        val header = """
            package scoped
            import lym.core.*
            import lym.proof.plan.*
            private inductive class Stage: Type {
                case start: Stage
                case held(branch: ProofBranch, local: ProofRef): Stage
                case back(branch: ProofBranch, local: ProofRef): Stage
                case done: Stage
            }
            private fun nested(parent: ProofBranch): ProofPlan =
                proofStepping(false, { entered: Bool -> { _: ProofGoal -> if (entered)
                    ProofStep.restore<Bool, ProofPlan>(parent, false)
                else ProofStep.save<Bool, ProofPlan>({ _ -> true }) } })
        """.trimIndent()
        val original = header + "\n" + """
            @tactic private fun scoped(): ProofPlan = proofStepping(Stage.start, { stage: Stage -> { goal: ProofGoal ->
                when (stage) {
                    case Stage.start => ProofStep.matchLocals<Stage, ProofPlan>(ProofTypePattern.goal, { matches ->
                        when (matches) {
                            case List.cons(ProofLocalMatch.matched(local, _), _) =>
                                ProofStep.save<Stage, ProofPlan>({ branch -> Stage.held(branch, local) })
                            case _ => ProofStep.fail<Stage, ProofPlan>("missing evidence")
                        }
                    })
                    case Stage.held(branch, local) => ProofStep.restore<Stage, ProofPlan>(branch, Stage.back(branch, local))
                    case Stage.back(branch, local) => ProofStep.perform<Stage, ProofPlan>(ProofAction.assumption, Stage.done)
                    case Stage.done => ProofStep.finish<Stage, ProofPlan>
                }
            } })
            public theorem scopedProof(P: Prop, p: P): P by proof {
                @first() { @try() { @scoped() } @try() { @assumption() } }
            }
        """.trimIndent()
        val file = source("scoped/Test.lymx", original)
        CompilationSession().use { session ->
            val traces = LogicObservations(recordTactics = true)
            session.inspect(listOf(file), roots, traces)
            assertEquals("closed", traces.tacticTrace!!.single().result)
            fun rejected(before: String, after: String, why: String) {
                file.writeText(original.replace(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), why)
            }
            val close = "perform<Stage, ProofPlan>(ProofAction.assumption, Stage.done)"
            rejected(close, "restore<Stage, ProofPlan>(branch, Stage.done)", "branch was consumed")
            rejected("restore<Stage, ProofPlan>(branch, Stage.back(branch, local))",
                "runPlan<Stage, ProofPlan>(nested(branch), Stage.done, Stage.done)", "another stepping plan")
            rejected("ProofAction.assumption", "ProofAction.exact(local)", "outside the current tactic step")
        }
    }
}
