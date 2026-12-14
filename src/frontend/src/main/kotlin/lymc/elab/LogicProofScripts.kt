package lymc.elab

import lymc.core.CheckedCoreImplementation
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.prop
import lymc.core.renderDiagnostic
import lymc.core.weaken
import lymc.elab.proof.Equality
import lymc.elab.proof.InteractiveRuleApplication
import lymc.elab.proof.LogicalEquivalence
import lymc.elab.proof.LocalTypeCandidate
import lymc.elab.proof.LocalTypeMatcher
import lymc.elab.proof.ProofExecution
import lymc.elab.proof.ProofGoal
import lymc.elab.proof.ProofGoalId
import lymc.elab.proof.ProofProgress
import lymc.elab.proof.RewrittenGoal
import lymc.elab.proof.RewriteDirection
import lymc.elab.proof.RewriteRule
import lymc.elab.proof.RewriteRuleFailure
import lymc.elab.proof.RuleApplication
import lymc.elab.proof.RuleApplicationMatcher
import lymc.elab.proof.RuleSearch
import lymc.elab.proof.RuleSearchFailure
import lymc.elab.proof.SelectedRuleGroup
import lymc.elab.proof.SimplificationFailure
import lymc.elab.proof.SourcePlan
import lymc.elab.proof.SourcePlanAction
import lymc.elab.proof.SourcePlanContinuation
import lymc.elab.proof.SourcePlanResult
import lymc.elab.proof.SourceProofPlan
import lymc.elab.proof.SourceRuleEvidence
import lymc.elab.proof.SourceStepInput
import lymc.elab.proof.SourceTacticStep
import lymc.elab.proof.SourceTypePattern
import lymc.elab.proof.TacticRecording
import lymc.elab.proof.checkedLogicalHelper
import lymc.elab.proof.rewriteByRule
import lymc.elab.proof.simplifyByRules
import lymc.elab.proof.theoremRule
import lymc.elab.proof.withRuleNormalizationBudget
import lymc.frontend.SourceSpan
import lymc.frontend.TacticLimits
import lymc.frontend.TacticTrace
import lymc.frontend.ast.Expr
import lymc.frontend.ast.ProofBlock
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.builtinProofActionNames
import lymc.frontend.ast.proofArgumentPattern

internal data class SourceTacticCall(
    val plan: SourcePlan, val references: Map<Int, LymTerm>, val deferred: Int?, val implementation: CheckedCoreImplementation?,
    val groups: Map<Int, SelectedRuleGroup>,
)

private typealias TacticReference = (Int, CoreContext) -> LymTerm?

internal class InvalidTacticReference(span: SourceSpan, message: String) : LogicDiagnostic(span, message)

/** Elaborate existing proof syntax within the frontend's lexical scope. */
internal class LogicProofScripts(
    private val queries: CoreTypeQueries,
    private val elimination: LogicElimination,
    private val term: (Expr, LogicScope, LymTerm?) -> LymTerm,
    private val rule: (Expr, LogicScope) -> RewriteRule,
    private val ruleGroup: (Expr, LogicScope) -> SelectedRuleGroup?,
    private val visibleNames: Set<LName>,
    private val observeGoal: ((SourceSpan, List<CoreBinding>, LymTerm) -> Unit)?,
    private val proofCheckpoint: () -> (() -> Unit),
    private val sourceTactic: (ProofStmt.Action, LogicScope, SourceProofPlan) -> SourceTacticCall,
    private val tacticLimits: TacticLimits,
    private val onTactic: ((TacticTrace) -> Unit)?,
    private val visibleProofName: (LName) -> LName?,
    private val recordField: (LymTerm, String, SourceSpan) -> ResolvedProjection?,
) {
    fun prove(script: ProofBlock, initialScope: LogicScope, goal: LymTerm): LymTerm =
        prove(script, initialScope, goal, ProofExecution())

    private fun prove(
        script: ProofBlock, scope: LogicScope, goal: LymTerm, execution: ProofExecution, depth: Int = 0, speculative: Boolean = false,
        evaluator: SourceProofPlan? = null,
    ): LymTerm {
        val result = advance(script, ProofProgress.Open(scope, ProofGoal(scope.context, goal)), execution, depth, speculative, evaluator)
        return (result as? ProofProgress.Closed)?.evidence ?: throw LogicDiagnostic(script.span, "logical proof has an open goal")
    }

    private fun advance(
        script: ProofBlock, initial: ProofProgress.Open<LogicScope>, execution: ProofExecution, depth: Int, speculative: Boolean,
        evaluator: SourceProofPlan?,
    ): ProofProgress<LogicScope> {
        val statements = sequenceStatements(script, depth)
        observeGoal?.invoke(script.span, initial.scope.bindings, initial.goal.proposition)
        var state = initial
        for ((index, statement) in statements.withIndex()) {
            if (evaluator != null) {
                evaluator.focus = state.diagnosticFocus()
                evaluator.chargeGeneration(1)
                execution.spend()
            }
            val scope = state.scope
            val target = state.goal.proposition
            observeGoal?.invoke(statement.span, scope.bindings, target)
            fun finish(evidence: LymTerm, check: Boolean = speculative || state.requiresEvidence): ProofProgress<LogicScope> =
                try {
                    if (check) queries.checkTerm(state.goal.context, evidence, target)
                    state.close(evidence, execution)
                } catch (error: CoreKernelException) {
                    if (execution.exhausted) throw error
                    error.missingDeclaration?.let { throw LogicPendingDeclaration(it, statement.span) }
                    throw LogicDiagnostic(statement.span, error.message ?: "proof candidate did not check")
                }
            fun checkLast(label: String) {
                if (index != statements.lastIndex) throw LogicDiagnostic(statement.span, "$label closes the goal")
            }
            if (statement is ProofStmt.When) {
                when (val next = finish(elimination.proofMatch(statement, scope, target) { branch, local, expected ->
                    prove(branch, local, expected, execution, depth, speculative, evaluator)
                })) {
                    is ProofProgress.Open -> state = next
                    is ProofProgress.Closed -> {
                        checkLast("proof when")
                        return next
                    }
                }
                continue
            }
            val action = statement as? ProofStmt.Action
                ?: throw LogicDiagnostic(statement.span, "unsupported statement in logical bootstrap proof")
            if (action.name == "induct") {
                val branches = action.caseBlock?.takeIf { action.body == null }
                    ?: throw LogicDiagnostic(action.span, "@induct requires a case block")
                when (val next = finish(elimination.induct(singleArgument(action), branches, scope, target, action.span) { branch, local, expected ->
                    prove(branch, local, expected, execution, depth, speculative, evaluator)
                })) {
                    is ProofProgress.Open -> state = next
                    is ProofProgress.Closed -> {
                        checkLast("@induct")
                        return next
                    }
                }
                continue
            }
            if (action.caseBlock != null || (action.body != null && action.name in builtinProofActionNames &&
                    action.name != "have" && action.name != "first" && action.name != "onGoal" && action.name != "unreachable")) {
                throw LogicDiagnostic(action.span, "@${action.name} does not accept a proof block here")
            }
            fun rest(local: LogicScope, expected: LymTerm): LymTerm = prove(
                ProofBlock(statements.subList(index + 1, statements.size), SourceSpan(action.span.end, script.span.end)),
                local, expected, execution, depth, speculative, evaluator,
            )
            val next = when (action.name) {
                "first" -> first(action, state, execution, depth, evaluator)
                "onGoal" -> {
                    val position = action.args.singleOrNull() as? Expr.IntLiteral
                    val body = action.body
                    if (position == null || position.value.signum() <= 0 || position.value.bitLength() > 31 || body == null) {
                        throw LogicDiagnostic(action.span, "@onGoal expects one positive integer position and a proof block")
                    }
                    onGoal(state, goalAt(state, position.value.toInt(), action.span), execution, action.span) { selected ->
                        advance(body, selected, execution, depth + 1, speculative = true, evaluator = evaluator)
                    }
                }
                "exact" -> {
                    val argument = singleArgument(action)
                    val evidence = if (argument is Expr.Name && argument.value == "refl") {
                        equalityReflexivity(queries.whnf(scope.context, target), argument.span)
                    } else term(argument, scope, target)
                    finish(evidence)
                }
                "apply" -> applyRule(state, execution, action.span) { matcher ->
                    matcher.match(rule(singleArgument(action), scope), target)
                }
                "intro" -> {
                    if (action.args.size > 1) throw LogicDiagnostic(action.span, "@intro expects at most one argument")
                    val argument = action.args.singleOrNull()
                    val binder = queries.whnf(scope.context, target) as? LymTerm.Pi
                        ?: throw LogicDiagnostic(action.span, "@intro requires a function or quantified goal")
                    if (argument != null && argument !is Expr.Name) {
                        if (argument is Expr.Hole) throw LogicDiagnostic(argument.span, "@intro needs a binder or constructor pattern")
                        val pattern = argument.proofArgumentPattern(::patternError)
                        val premise = scope.extend(null, binder.domain)
                        val proof = elimination.destruct(bound(0), pattern, premise, binder.codomain, action.span, ::rest)
                        return finish(LymTerm.Lam(binder.domain, proof))
                    }
                    introduce(state, binder, argument?.value)
                }
                "destruct" -> {
                    if (action.args.size !in 1..2) throw LogicDiagnostic(action.span, "@destruct expects a subject and an optional pattern")
                    val subject = term(action.args.first(), scope, null)
                    val pattern = action.args.getOrNull(1)?.proofArgumentPattern(::patternError)
                    return finish(elimination.destruct(subject, pattern, scope, target, action.span, ::rest))
                }
                "exfalso", "contradiction", "unreachable" -> {
                    val falseType = CorePrelude.falseType()
                    val proof = when (action.name) {
                        "exfalso" -> term(singleArgument(action), scope, falseType)
                        "contradiction" -> {
                            if (action.args.isNotEmpty()) throw LogicDiagnostic(action.span, "@contradiction expects no arguments")
                            localContradiction(state, execution) ?: throw LogicDiagnostic(action.span,
                                "@contradiction could not find local evidence of False or a matching premise and refutation")
                        }
                        else -> {
                            val body = action.body
                            if (action.args.isNotEmpty() || body == null) {
                                throw LogicDiagnostic(action.span, "@unreachable expects a proof block establishing False")
                            }
                            prove(body, scope, falseType, execution, depth + 1, speculative, evaluator)
                        }
                    }
                    finish(elimination.eliminateFalse(scope, target, proof).term, check = true)
                }
                "have" -> {
                    if (action.args.size != 2) throw LogicDiagnostic(action.span, "@have expects a name and a proposition")
                    val binder = action.args[0] as? Expr.Name
                        ?: throw LogicDiagnostic(action.args[0].span, "@have needs a fact name")
                    val body = action.body ?: throw LogicDiagnostic(action.span, "@have requires a proof block")
                    val proposition = term(action.args[1], scope, prop())
                    val evidence = try {
                        queries.checkTerm(scope.context, proposition, prop())
                        val candidate = prove(body, scope, proposition, execution, depth, evaluator = evaluator)
                        queries.checkTerm(scope.context, candidate, proposition)
                        candidate
                    } catch (error: CoreKernelException) {
                        error.missingDeclaration?.let { throw LogicPendingDeclaration(it, action.span) }
                        throw LogicDiagnostic(action.span, "@have failed: ${error.message}")
                    }
                    val entered = scope.extend(binder.value, proposition)
                    state.advance(entered, ProofGoal(entered.context, target.weaken(1))) { proof ->
                        LymTerm.Let(binder.value, proposition, evidence, proof)
                    }
                }
                "assumption" -> {
                    if (action.args.size > 1 || action.args.firstOrNull()?.let { it !is Expr.Name } == true) {
                        throw LogicDiagnostic(action.span, "@assumption expects at most one local name")
                    }
                    val evidence = assume(state, execution, (action.args.singleOrNull() as? Expr.Name)?.value, action.span)
                    finish(evidence, check = false)
                }
                "solve" -> {
                    val rules = action.args.flatMap { argument -> selectedRules(argument, scope, execution) }
                    solve(state, rules, execution, action.span)
                }
                "rewrite", "rewriteBack" -> {
                    val argument = singleArgument(action)
                    val direction = if (action.name == "rewrite") RewriteDirection.FORWARD else RewriteDirection.BACKWARD
                    rewrite(state, rule(argument, scope), direction, execution, argument.span)
                }
                "calc" -> calc(action, state, execution)
                "simp", "simpOnly" -> {
                    if (action.name == "simpOnly" && action.args.isNotEmpty()) {
                        val spans = mutableListOf<SourceSpan>()
                        val rules = action.args.flatMap { argument ->
                            selectedRules(argument, scope, execution).onEach { selected ->
                                if (selected.sourceName == null) {
                                    throw LogicDiagnostic(argument.span, "@simpOnly expects a named rule or local fact")
                                }
                                spans += argument.span
                            }
                        }
                        simplify(state, rules, execution, evaluator) { spans[it] }
                    } else {
                        if (action.args.isNotEmpty()) {
                            throw LogicDiagnostic(action.span, "@${action.name} expects no arguments")
                        }
                        finish(reflexiveGoal(scope, target, action.span))
                    }
                }
                else -> {
                    if (action.name in builtinProofActionNames) throw LogicDiagnostic(action.span, "unsupported proof action @${action.name}")
                    executeSourceTactic(action, state, execution, evaluator, depth)
                }
            }
            when (next) {
                is ProofProgress.Open -> state = next
                is ProofProgress.Closed -> {
                    checkLast("@${action.name}")
                    return next
                }
            }
        }
        return state
    }

    private fun introduce(state: ProofProgress.Open<LogicScope>, binder: LymTerm.Pi, nameHint: String?): ProofProgress.Open<LogicScope> {
        val name = nameHint ?: binder.nameHint
        val entered = state.scope.extend(name, binder.domain)
        return state.advance(entered, ProofGoal(entered.context, binder.codomain)) { proof -> LymTerm.Lam(name, binder.domain, proof) }
    }

    private fun assume(state: ProofProgress.Open<LogicScope>, execution: ProofExecution, name: String?, span: SourceSpan): LymTerm {
        val (context, target) = state.goal
        val candidates = if (name == null) state.scope.localEvidence {
            val sort = queries.whnf(context, queries.infer(context, target))
            sort is LymTerm.Sort && sort != prop()
        } else sequenceOf(state.scope.local(name)).filterNotNull()
        return localAssumption(state.scope, state.goal, execution, candidates)
            ?: throw LogicDiagnostic(span, "no local evidence proves the goal")
    }

    private fun localContradiction(state: ProofProgress.Open<LogicScope>, execution: ProofExecution): LymTerm? {
        val context = state.goal.context
        val falseType = CorePrelude.falseType()
        val candidates = mutableListOf<LocalTypeCandidate>()
        for (evidence in state.scope.localEvidence()) {
            execution.spend()
            val type = queries.whnf(context, queries.infer(context, evidence))
            if (type == falseType) return evidence
            candidates += LocalTypeCandidate(evidence, type)
        }
        return execution.first(candidates) { negative ->
            val function = negative.type as? LymTerm.Pi ?: return@first null
            execution.first(candidates) { positive ->
                if (positive.evidence != negative.evidence &&
                    (positive.type == function.domain || queries.isTypeDefEq(context, positive.type, function.domain)) &&
                    queries.whnf(context, function.codomain.instantiateArguments(listOf(positive.evidence))) == falseType) {
                    LymTerm.App(negative.evidence, positive.evidence)
                } else null
            }
        }
    }

    private fun applyRule(
        start: ProofProgress.Open<LogicScope>, execution: ProofExecution, span: SourceSpan,
        select: (RuleApplicationMatcher) -> RuleApplication?,
    ): ProofProgress<LogicScope> = queries.withRuleNormalizationBudget {
        val (context, target) = start.goal
        val application = select(RuleApplicationMatcher(queries, context, execution::spend))
            ?: throw LogicDiagnostic(span, "@apply rule conclusion does not match the goal")
        val prepared = application.start(queries, context, target, execution::spend)
            ?: throw LogicDiagnostic(span, "@apply could not instantiate the rule at the goal")
        start.apply(prepared, execution)
    }

    private fun withinGoal(
        start: ProofProgress.Open<LogicScope>, execution: ProofExecution,
        run: (ProofProgress.Open<LogicScope>) -> ProofProgress<LogicScope>,
    ): ProofProgress<LogicScope> {
        val selected = start.isolate()
        return start.rejoin(selected, run(selected), execution)
    }

    private fun goalAt(open: ProofProgress.Open<LogicScope>, position: Int, span: SourceSpan): ProofGoalId =
        open.goalIds.getOrNull(position - 1) ?: throw LogicDiagnostic(span, "no subgoal at position $position")

    private fun selectGoal(open: ProofProgress.Open<LogicScope>, id: ProofGoalId, span: SourceSpan): ProofProgress.Open<LogicScope> =
        open.focus(id) ?: throw LogicDiagnostic(span, "subgoal depends on an earlier unresolved premise")

    private fun onGoal(
        open: ProofProgress.Open<LogicScope>, id: ProofGoalId, execution: ProofExecution, span: SourceSpan,
        run: (ProofProgress.Open<LogicScope>) -> ProofProgress<LogicScope>,
    ): ProofProgress<LogicScope> {
        execution.spend()
        val reached = withinGoal(selectGoal(open, id, span), execution, run)
        return if (reached is ProofProgress.Open) reached.restoreSelection(open) else reached
    }

    private fun ProofProgress.Open<LogicScope>.diagnosticFocus() =
        SourceProofPlan.Focus(position, count, scope.proofBranch, goal.proposition)

    private fun executeSourceTactic(
        action: ProofStmt.Action, start: ProofProgress.Open<LogicScope>, execution: ProofExecution, activeEvaluator: SourceProofPlan?,
        depth: Int,
    ): ProofProgress<LogicScope> {
        val evaluator = activeEvaluator ?: SourceProofPlan(queries, tacticLimits, start.diagnosticFocus(),
            onTactic?.let { TacticRecording(visibleNames) })
        val tacticExecution = if (activeEvaluator == null) ProofExecution(tacticLimits.execution) else execution
        var result = "failed"
        fun report(error: RuntimeException): Nothing {
            if (activeEvaluator == null && (tacticExecution.exhausted || evaluator.exhaustion != null)) {
                val focus = evaluator.focus
                val branch = focus.branch?.takeIf { it in visibleNames }?.let { " in branch $it" }.orEmpty()
                val restored = evaluator.restoredAtFocus?.let { " in restored branch #$it" }.orEmpty()
                throw InvocationExhausted(action.span, "@${action.name} failed: ${error.message} " +
                    "at goal ${focus.position}/${focus.count}$branch$restored: ${focus.target.renderDiagnostic()}")
            }
            if (error is LogicDiagnostic) throw error
            throw LogicDiagnostic(action.span, "@${action.name} failed: ${error.message}")
        }
        try {
            val tactic = sourceTactic(action, start.scope, evaluator)
            val deferred = tactic.deferred?.let { DeferredProof(it, checkNotNull(action.body), start.scope) }
            val run = TacticRun(evaluator, tacticExecution, action.span, deferred, tactic.implementation, tactic.groups)
            val reached = executeSourcePlan(start, tactic.plan, run, depth) { index, context ->
                if (context.extends(start.goal.context)) {
                    tactic.references[index]?.weaken(context.size - start.goal.context.size)
                } else null
            }
            result = when {
                reached is ProofProgress.Closed -> "closed"
                reached === start -> "unchanged"
                else -> "open"
            }
            return reached
        } catch (error: CoreKernelException) {
            error.missingDeclaration?.let {
                result = "pending"
                throw LogicPendingDeclaration(it, action.span)
            }
            report(error)
        } catch (error: LogicDiagnostic) {
            if (error is LogicPendingDeclaration) {
                result = "pending"
                throw error
            }
            report(error)
        } finally {
            if (activeEvaluator == null && onTactic != null) {
                val outcome = evaluator.exhaustion?.constructor ?: if (tacticExecution.exhausted)
                    SourcePlanResult.EXECUTION_EXHAUSTED.constructor else result
                val trace = checkNotNull(evaluator.trace)
                onTactic(TacticTrace(action.span, action.name, outcome, evaluator.generationUsed, evaluator.outputUsed,
                    tacticExecution.used, trace.peakSavedBranches, trace.events.toList()))
            }
        }
    }

    private class InvocationExhausted(span: SourceSpan, message: String) : LogicDiagnostic(span, message)

    private data class DeferredProof(val identity: Int, val body: ProofBlock, val scope: LogicScope)

    private class ScopedTerm(val context: CoreContext, val value: LymTerm) {
        fun at(current: CoreContext): LymTerm? =
            if (current.extends(context)) value.weaken(current.size - context.size) else null
    }

    private class InvalidProofBranch(span: SourceSpan) :
        LogicDiagnostic(span, "source tactic branch was consumed or belongs to another stepping plan")

    private class SavedBranch(val open: ProofProgress.Open<LogicScope>, val restoreUsage: () -> Unit)

    private class ChildBudgetExhausted(
        span: SourceSpan, val result: SourcePlanResult, error: RuntimeException,
    ) : LogicDiagnostic(span, error.message.orEmpty()) {
        init { initCause(error) }
    }

    private data class TacticRun(
        val evaluator: SourceProofPlan, val execution: ProofExecution, val span: SourceSpan, val deferred: DeferredProof?,
        val implementation: CheckedCoreImplementation?, val groups: Map<Int, SelectedRuleGroup>,
    ) {
        fun group(index: Int): SelectedRuleGroup = groups[index]
            ?: throw InvalidTacticReference(span, "rule group is outside its tactic invocation")

        fun <T> withBudget(limits: TacticLimits, execute: (TacticRun) -> T): T = evaluator.withBudget(limits) {
            val child = copy(execution = execution.withLimit(limits.execution))
            // Capture the counter before leaving its scope. A parent which also exhausted
            // its allowance will still reject recovery after this scope has been popped.
            fun propagate(error: RuntimeException): Nothing {
                val outcome = evaluator.exhaustion ?: if (child.execution.exhausted) SourcePlanResult.EXECUTION_EXHAUSTED
                    else throw error
                throw ChildBudgetExhausted((error as? LogicDiagnostic)?.span ?: span, outcome, error)
            }
            try {
                execute(child)
            } catch (error: CoreKernelException) {
                if (error.missingDeclaration != null) throw error
                propagate(error)
            } catch (error: LogicDiagnostic) {
                if (error is LogicPendingDeclaration || error is ChildBudgetExhausted) throw error
                propagate(error)
            }
        }
    }

    private fun executeSourcePlan(
        start: ProofProgress.Open<LogicScope>, plan: SourcePlan, run: TacticRun, depth: Int, reference: TacticReference,
    ): ProofProgress<LogicScope> {
        if (depth > 64) throw CoreKernelException("proof block nesting limit exceeded")
        run.evaluator.focus = start.diagnosticFocus()
        fun executeChild(open: ProofProgress.Open<LogicScope>, body: LymTerm): ProofProgress<LogicScope> {
            run.evaluator.focus = open.diagnosticFocus()
            return executeSourcePlan(open, run.evaluator.subplan(body, run.implementation), run, depth + 1, reference)
        }
        return when (plan) {
            is SourcePlan.Fixed -> executePlanAction(start, plan.action, run, reference)
            is SourcePlan.Stepping -> {
                // Only this frame can resume one of its trees. A subplan gets a separate table
                // even when its continuation carries a handle issued by the parent.
                val saved = hashMapOf<Int, SavedBranch>()
                val enclosing = run.evaluator.activeRestoration
                try {
                    executeStepping(start, plan, run, depth, reference, saved)
                } finally {
                    run.evaluator.activeRestoration = enclosing
                    run.evaluator.trace?.release(saved.size)
                }
            }
            is SourcePlan.Sequence -> {
                run.execution.spend()
                var current: ProofProgress<LogicScope> = start
                for (child in plan.plans) {
                    val open = current as? ProofProgress.Open
                        ?: throw LogicDiagnostic(run.span, "source tactic has no open goal for its next plan")
                    current = executeChild(open, child)
                }
                current
            }
            is SourcePlan.First -> firstProgress(plan.plans, start, run.execution, run.span, { run.span }, run.evaluator) { child ->
                executeChild(start, child)
            }
            is SourcePlan.OnGoal -> onGoal(start, goalAt(start, plan.position, run.span), run.execution, run.span) { selected ->
                executeChild(selected, plan.plan)
            }
            is SourcePlan.AllGoals -> {
                var current: ProofProgress<LogicScope> = start
                for (id in start.goalIds) {
                    val open = checkNotNull(current as? ProofProgress.Open)
                    current = onGoal(open, id, run.execution, run.span) { selected -> executeChild(selected, plan.plan) }
                }
                current
            }
            is SourcePlan.Complete -> {
                run.execution.spend()
                withinGoal(start, run.execution) { selected ->
                    executeChild(selected, plan.plan) as? ProofProgress.Closed
                        ?: throw LogicDiagnostic(run.span, "source tactic plan did not close the goal")
                }
            }
            is SourcePlan.Repeat -> repeatOnGoal(start, plan.count, run.execution, run.span, run.evaluator) { selected ->
                executeChild(selected, plan.plan)
            }
            is SourcePlan.WithBudget -> {
                run.execution.spend()
                run.withBudget(plan.limits) { child ->
                    executeSourcePlan(start, child.evaluator.subplan(plan.plan, run.implementation), child, depth + 1, reference)
                }
            }
            is SourcePlan.Deferred -> executeDeferredProof(start, plan.identity, run, depth)
        }
    }

    private fun repeatOnGoal(
        start: ProofProgress.Open<LogicScope>, count: Int, execution: ProofExecution, span: SourceSpan,
        evaluator: SourceProofPlan? = null, run: (ProofProgress.Open<LogicScope>) -> ProofProgress<LogicScope>,
    ): ProofProgress<LogicScope> = withinGoal(start, execution) { selected ->
        var open = selected
        repeat(count) {
            execution.spend()
            val reached = attemptProgress(execution, span, evaluator) { run(open).takeUnless { it === open } }
            when (reached) {
                is ProofProgress.Closed -> return@withinGoal reached
                is ProofProgress.Open -> open = reached
                null -> return@withinGoal open
            }
        }
        open
    }

    private fun executeDeferredProof(
        start: ProofProgress.Open<LogicScope>, identity: Int, run: TacticRun, depth: Int,
    ): ProofProgress<LogicScope> = withinGoal(start, run.execution) { selected ->
        val deferred = run.deferred?.takeIf { it.identity == identity }
            ?: throw InvalidTacticReference(run.span, "deferred proof block is outside its tactic invocation")
        val entered = selected.withScope(selected.scope.enterProofBlock(deferred.scope, deferred.body.span))
        val reached = advance(deferred.body, entered, run.execution, depth + 1, speculative = true, evaluator = run.evaluator)
        when {
            reached === entered -> selected
            reached is ProofProgress.Open -> reached.mapScopes { it.proofNamesFrom(selected.scope) }
            else -> reached
        }
    }

    private fun executeStepping(
        start: ProofProgress.Open<LogicScope>, initial: SourcePlan.Stepping, run: TacticRun, depth: Int, reference: TacticReference,
        saved: MutableMap<Int, SavedBranch>,
    ): ProofProgress<LogicScope> {
        var plan = initial
        var open = start
        val view = SourceProofGoal(queries, visibleProofName, run.evaluator, run.span) { type, field ->
            recordField(type, field, run.span)
        }
        while (true) {
            run.evaluator.focus = open.diagnosticFocus()
            run.execution.spend()
            val position = open.position
            val selectedId = open.selected
            fun retainFocus(reached: ProofProgress.Open<LogicScope>): ProofProgress.Open<LogicScope> =
                reached.focus(selectedId) ?: reached.goalIds.getOrNull(position - 1)?.let(reached::focus) ?: reached
            val firstReference = run.evaluator.nextReference
            val (enteredAt, target) = open.goal
            val locals = ArrayList<ScopedTerm>()
            val visible: TacticReference = { index, context ->
                reference(index, context) ?: locals.getOrNull(index - firstReference)?.at(context)
            }
            fun resolve(index: Int, context: CoreContext): LymTerm = tacticEvidence(visible, index, context, run.span)
            fun evidence(index: Int): LymTerm = resolve(index, enteredAt)
            fun charge() = run.evaluator.chargeGeneration(1)
            val step = run.evaluator.step(plan, run.implementation) {
                val projection = view.Step(open, ::resolve) { context, term ->
                    locals.add(ScopedTerm(context, term))
                    run.evaluator.allocateReference()
                }
                SourceStepInput(projection.view(), preview = { action, detailed ->
                    val matcher = RuleApplicationMatcher(queries, enteredAt, ::charge)
                    val preview = matchApplication(matcher, target, action, ::evidence)
                        ?.preview(queries, enteredAt, target, ::charge, detailed)
                    projection.preview(preview, detailed)
                }, matchLocals = { pattern ->
                    val matcher = LocalTypeMatcher(queries, enteredAt, projection.localTypes, ::charge)
                    val found = when (pattern) {
                        SourceTypePattern.Goal -> matcher.exact(target)
                        is SourceTypePattern.SameType -> matcher.exact(queries.infer(enteredAt, evidence(pattern.reference)))
                        is SourceTypePattern.Closed -> matcher.exact(pattern.type)
                        is SourceTypePattern.Family -> matcher.family(pattern.template, pattern.arguments.map(::evidence), pattern.templateType)
                    }
                    projection.matches(found)
                }, matchRules = { selected ->
                    val matcher = RuleApplicationMatcher(queries, enteredAt, ::charge)
                    val groups = selected.map(run::group)
                    val matches = matcher.matchRules(groups.map { it.members }, target)
                    run.evaluator.trace?.record(run.evaluator.focus, "matchRules", groups, matches.map {
                        groups[it.groupPosition - 1].members[it.memberPosition - 1].value
                    })
                    projection.ruleMatches(matches)
                }, queryTerm = projection::queryTerm, sameTerm = projection::sameTerm, sameHeadForm = projection::sameHeadForm,
                    openBinder = projection::openBinder, closeBinder = projection::closeBinder, requireGoal = projection::requireGoal)
            }
            when (step) {
                is SourceTacticStep.Save -> {
                    saved[step.identity] = SavedBranch(open, proofCheckpoint())
                    run.evaluator.trace?.save(run.evaluator.focus, step.identity)
                    plan = plan.copy(state = step.state)
                }
                is SourceTacticStep.Restore -> {
                    val branch = saved.remove(step.identity) ?: throw InvalidProofBranch(run.span)
                    branch.restoreUsage()
                    open = branch.open
                    run.evaluator.activeRestoration = step.identity
                    run.evaluator.focus = open.diagnosticFocus()
                    run.evaluator.trace?.let {
                        it.release(1)
                        it.record(run.evaluator.focus, "restore", savedBranch = step.identity)
                    }
                    plan = plan.copy(state = step.state)
                }
                is SourceTacticStep.Perform -> {
                    val current = withinGoal(open, run.execution) { selected ->
                        executePlanAction(selected, step.action, run, visible)
                    }
                    when (current) {
                        is ProofProgress.Open -> open = retainFocus(current)
                        is ProofProgress.Closed -> return current
                    }
                    plan = plan.copy(state = step.state)
                }
                is SourceTacticStep.Focus -> {
                    open = selectGoal(open, goalAt(open, step.position, run.span), run.span)
                    plan = plan.copy(state = step.state)
                }
                is SourceTacticStep.RunPlan -> {
                    var result = SourcePlanResult.SUCCEEDED
                    val current = attemptProgress(run.execution, run.span, run.evaluator,
                        continuation = step.continuation,
                        rejected = { result = (it as? ChildBudgetExhausted)?.result ?: SourcePlanResult.FAILED },
                    ) {
                        withinGoal(open, run.execution) { selected ->
                            executeSourcePlan(selected, run.evaluator.subplan(step.plan, run.implementation), run, depth + 1, visible)
                        }
                    }
                    when (current) {
                        is ProofProgress.Open -> open = retainFocus(current)
                        is ProofProgress.Closed -> return current
                        null -> Unit
                    }
                    run.evaluator.focus = open.diagnosticFocus()
                    plan = plan.copy(state = run.evaluator.resume(step.continuation, result))
                }
                SourceTacticStep.Finish -> return open.restoreSelection(start)
                is SourceTacticStep.Fail -> throw LogicDiagnostic(run.span, step.message)
            }
        }
    }

    private fun tacticEvidence(reference: TacticReference, index: Int, context: CoreContext, span: SourceSpan): LymTerm =
        reference(index, context) ?: throw InvalidTacticReference(span, "source tactic reference is outside the current tactic step or binder scope")

    private fun matchApplication(
        matcher: RuleApplicationMatcher, target: LymTerm, action: SourcePlanAction.Apply, evidence: (Int) -> LymTerm,
        execution: SourceProofPlan? = null,
    ): RuleApplication? {
        val arguments = action.arguments.map(evidence)
        val source = action.rule
        val rule = when (source) {
            is SourceRuleEvidence.Reference -> evidence(source.reference)
            is SourceRuleEvidence.Term -> source.evidence
        }
        execution?.trace?.record(execution.focus, "apply", rules = listOf((rule as? LymTerm.Const)?.name?.value ?: rule.renderDiagnostic()))
        return matcher.match(rule, target, arguments, (source as? SourceRuleEvidence.Term)?.proposition)
    }

    private fun selectedRules(argument: Expr, scope: LogicScope, execution: ProofExecution): List<RewriteRule> =
        ruleGroup(argument, scope)?.let { groupRules(it.members, execution) } ?: listOf(rule(argument, scope))

    private fun groupRules(members: List<LName>, execution: ProofExecution): List<RewriteRule> =
        members.map { name ->
            execution.spend()
            queries.theoremRule(name)
        }

    private fun search(
        open: ProofProgress.Open<LogicScope>, rules: List<RewriteRule>, execution: ProofExecution,
    ): RuleSearch {
        val context = open.goal.context
        return RuleSearch(queries, execution, context, rules) { wanted ->
            open.scope.localEvidence { queries.whnf(context, queries.infer(context, wanted)) != prop() }
        }
    }

    private fun solve(
        open: ProofProgress.Open<LogicScope>, rules: List<RewriteRule>, execution: ProofExecution, span: SourceSpan,
    ): ProofProgress<LogicScope> = try {
        val evidence = search(open, rules, execution).solve(open.goal.proposition)
        open.close(evidence, execution)
    } catch (error: RuleSearchFailure) {
        throw LogicDiagnostic(span, "@solve failed: ${error.message}")
    } catch (error: CoreKernelException) {
        if (execution.exhausted) throw error
        error.missingDeclaration?.let { throw LogicPendingDeclaration(it, span) }
        throw LogicDiagnostic(span, "@solve failed: ${error.message}")
    }

    private fun executePlanAction(
        open: ProofProgress.Open<LogicScope>, action: SourcePlanAction, run: TacticRun, reference: TacticReference,
    ): ProofProgress<LogicScope> {
        val (evaluator, execution, span) = run
        evaluator.focus = open.diagnosticFocus()
        execution.spend()
        val (context, target) = open.goal
        fun evidence(index: Int): LymTerm = tacticEvidence(reference, index, context, span)
        fun checkedRule(index: Int): RewriteRule {
            val selected = evidence(index)
            return RewriteRule(queries.infer(context, selected), emptyList()) { selected }
        }
        evaluator.trace?.let { trace ->
            when (action) {
                SourcePlanAction.Introduce -> trace.record(evaluator.focus, "intro")
                SourcePlanAction.Assumption -> trace.record(evaluator.focus, "assumption")
                SourcePlanAction.Reflexivity -> trace.record(evaluator.focus, "refl")
                is SourcePlanAction.Exact -> trace.record(evaluator.focus, "exact")
                is SourcePlanAction.Rewrite -> trace.record(evaluator.focus, "rewrite")
                is SourcePlanAction.Solve -> trace.record(evaluator.focus, "solve", listOf(run.group(action.group)))
                is SourcePlanAction.Eliminate -> trace.record(evaluator.focus, when {
                    action.companions != null -> "inductWith"
                    action.induction -> "induct"
                    else -> "cases"
                })
                else -> Unit // Apply needs the resolved rule. Combinators record their leaf actions.
            }
        }
        return when (action) {
            SourcePlanAction.Introduce -> {
                val binder = queries.whnf(context, target) as? LymTerm.Pi
                    ?: throw LogicDiagnostic(span, "@intro requires a function or quantified goal")
                introduce(open, binder, null)
            }
            SourcePlanAction.Assumption -> open.close(assume(open, execution, null, span), execution)
            SourcePlanAction.Reflexivity -> {
                val evidence = equalityReflexivity(queries.whnf(context, target), span)
                checkTacticEvidence(open, execution, evidence)
            }
            is SourcePlanAction.Exact -> {
                val applied = action.arguments.map(::evidence).fold(evidence(action.reference), LymTerm::App)
                checkTacticEvidence(open, execution, applied)
            }
            is SourcePlanAction.Apply -> applyRule(open, execution, span) { matcher ->
                matchApplication(matcher, target, action, ::evidence, evaluator)
            }
            is SourcePlanAction.Rewrite -> rewrite(open, checkedRule(action.reference), action.direction, execution, span)
            is SourcePlanAction.Solve -> solve(open, groupRules(run.group(action.group).members, execution), execution, span)
            is SourcePlanAction.Simplify -> {
                val groups = action.groups.map(run::group)
                evaluator.trace?.record(evaluator.focus, "simp", groups)
                val selected = groups.flatMap { groupRules(it.members, execution) } + action.references.map(::checkedRule)
                if (selected.isEmpty()) checkTacticEvidence(open, execution, reflexiveGoal(open.scope, target, span))
                else simplify(open, selected, execution, evaluator) { span }
            }
            is SourcePlanAction.Eliminate -> {
                val (goals, assemble) = elimination.tacticCases(evidence(action.subject), open.scope, target, span,
                    action.induction, action.companions?.map(::evidence), execution::spend)
                open.branch(goals, execution) { proofs ->
                    assemble(proofs).also { queries.checkTerm(context, it, target) }
                }
            }
            is SourcePlanAction.Sequence -> executePlanSequence(open, action.actions, run, reference)
            is SourcePlanAction.First -> firstProgress(action.alternatives, open, execution, span, { span }, evaluator) { steps ->
                executePlanSequence(open, steps, run, reference)
            }
            is SourcePlanAction.OnGoal -> onGoal(open, goalAt(open, action.position, span), execution, span) { selected ->
                executePlanSequence(selected, action.actions, run, reference)
            }
            is SourcePlanAction.Complete -> withinGoal(open, execution) { selected ->
                executePlanSequence(selected, action.actions, run, reference) as? ProofProgress.Closed
                    ?: throw LogicDiagnostic(span, "source tactic plan did not close the goal")
            }
            is SourcePlanAction.Repeat -> repeatOnGoal(open, action.count, execution, span, evaluator) { selected ->
                executePlanSequence(selected, action.actions, run, reference)
            }
        }
    }

    private fun executePlanSequence(
        start: ProofProgress.Open<LogicScope>, actions: List<SourcePlanAction>, run: TacticRun, reference: TacticReference,
    ): ProofProgress<LogicScope> {
        var current: ProofProgress<LogicScope> = start
        for (action in actions) {
            val open = current as? ProofProgress.Open
                ?: throw LogicDiagnostic(run.span, "source tactic has no open goal for its next action")
            current = executePlanAction(open, action, run, reference)
        }
        return current
    }

    private fun checkTacticEvidence(
        state: ProofProgress.Open<LogicScope>, execution: ProofExecution, evidence: LymTerm,
    ): ProofProgress<LogicScope> {
        val checked = checkNotNull(execution.solve(queries, state.goal, { exact(evidence) }))
        return state.close(checked, execution)
    }

    private fun sequenceStatements(script: ProofBlock, depth: Int): List<ProofStmt> {
        if (depth > 64) throw LogicDiagnostic(script.span, "proof block nesting limit exceeded")
        if (script.statements.none { it is ProofStmt.Action && it.name == "sequence" }) return script.statements
        return script.statements.flatMap { statement ->
            if (statement is ProofStmt.Action && statement.name == "sequence") {
                sequenceStatements(combinationBody(statement), depth + 1)
            } else listOf(statement)
        }
    }

    private fun first(
        action: ProofStmt.Action, start: ProofProgress.Open<LogicScope>, execution: ProofExecution, depth: Int,
        evaluator: SourceProofPlan?,
    ): ProofProgress<LogicScope> {
        val body = combinationBody(action)
        if (body.statements.isEmpty()) throw LogicDiagnostic(body.span, "@first requires at least one @try proof block")
        val alternatives = body.statements.map { statement ->
            if (statement !is ProofStmt.Action || statement.name != "try") {
                throw LogicDiagnostic(statement.span, "@first expects @try proof blocks")
            }
            combinationBody(statement)
        }
        return firstProgress(alternatives, start, execution, action.span, ProofBlock::span, evaluator) { alternative ->
            advance(alternative, start, execution, depth + 1, speculative = true, evaluator = evaluator)
        }
    }

    private fun <T> firstProgress(
        alternatives: List<T>, start: ProofProgress.Open<LogicScope>, execution: ProofExecution, span: SourceSpan,
        alternativeSpan: (T) -> SourceSpan, evaluator: SourceProofPlan? = null, advance: (T) -> ProofProgress<LogicScope>,
    ): ProofProgress<LogicScope> {
        var failure: LogicDiagnostic? = null
        return execution.first(alternatives) { alternative ->
            attemptProgress(execution, alternativeSpan(alternative), evaluator, rejected = {
                // A later mismatch does not make an earlier unfinished search conclusive.
                if (failure !is ChildBudgetExhausted) failure = it
            }) {
                advance(alternative).takeUnless { it === start }
            }
        } ?: throw (failure ?: LogicDiagnostic(span, "no proof alternative made progress"))
    }

    private fun attemptProgress(
        execution: ProofExecution, span: SourceSpan, evaluator: SourceProofPlan? = null,
        continuation: SourcePlanContinuation? = null, rejected: (LogicDiagnostic) -> Unit = {}, advance: () -> ProofProgress<LogicScope>?,
    ): ProofProgress<LogicScope>? {
        val rollback = proofCheckpoint()
        var accepted = false
        return try {
            advance()?.also { accepted = true }
        } catch (error: LogicDiagnostic) {
            // The original two-way runPlan exposes expired references to its failure branch.
            if (error is InvalidTacticReference && continuation !is SourcePlanContinuation.Branch) throw error
            if (error is InvocationExhausted || error is InvalidProofBranch) throw error
            if (error is LogicPendingDeclaration || execution.exhausted || evaluator?.exhaustion != null) throw error
            evaluator?.trace?.record(evaluator.focus, (error as? ChildBudgetExhausted)?.result?.constructor ?: "rollback")
            rejected(error)
            null
        } catch (error: CoreKernelException) {
            if (execution.exhausted || evaluator?.exhaustion != null) throw error
            error.missingDeclaration?.let { throw LogicPendingDeclaration(it, span) }
            evaluator?.trace?.record(evaluator.focus, "rollback")
            rejected(LogicDiagnostic(span, error.message ?: "proof candidate did not check"))
            null
        } finally {
            if (!accepted) rollback()
        }
    }

    private fun combinationBody(action: ProofStmt.Action): ProofBlock =
        action.body?.takeIf { action.args.isEmpty() && action.caseBlock == null }
            ?: throw LogicDiagnostic(action.span, "@${action.name} expects a proof block and no arguments")

    private fun singleArgument(action: ProofStmt.Action): Expr = action.args.singleOrNull()
        ?: throw LogicDiagnostic(action.span, "@${action.name} requires one proof argument")

    private fun patternError(message: String, span: SourceSpan): Nothing = throw LogicDiagnostic(span, message)

    fun assumption(scope: LogicScope, goal: LymTerm, includeGhostValues: Boolean = false): LymTerm? =
        localAssumption(scope, ProofGoal(scope.context, goal), ProofExecution(), scope.localEvidence { includeGhostValues })

    /** One branch equation may specialize a fact about the matched slot. The original
     * fact remains available, and no refinement survives reassignment of that slot. */
    private fun localAssumption(
        scope: LogicScope, goal: ProofGoal, execution: ProofExecution, candidates: Sequence<LymTerm>,
    ): LymTerm? {
        execution.solve(queries, goal, { assumption(candidates) })?.let { return it }
        for (path in scope.constructorEquations()) {
            val equality = Equality.read(queries.infer(goal.context, path)) ?: continue
            val slot = equality.left as? LymTerm.BVar ?: continue
            for (candidate in candidates) {
                execution.spend()
                val original = queries.infer(goal.context, candidate)
                val body = original.abstractOccurrences(slot) ?: continue
                val specialized = body.instantiateArguments(listOf(equality.right))
                // An occurrence under a dependent binder need not admit generalization.
                // Accept the substitution only if the resulting proof checks in this scope.
                try {
                    if (!queries.isTypeDefEq(goal.context, specialized, goal.proposition)) continue
                    val transport = equality.transport(path, LymTerm.Lam(equality.carrier, body))
                    val proof = LymTerm.App(transport, candidate)
                    queries.checkTerm(goal.context, proof, goal.proposition)
                    return proof
                } catch (failure: CoreKernelException) {
                    if (failure.missingDeclaration != null) throw failure
                    continue
                }
            }
        }
        return null
    }

    private fun ProofProgress.Open<LogicScope>.transport(rewritten: RewrittenGoal): ProofProgress.Open<LogicScope> =
        advance(scope, ProofGoal(goal.context, rewritten.goal)) { proof -> LymTerm.App(rewritten.transport, proof) }

    private fun rewrite(
        open: ProofProgress.Open<LogicScope>, selected: RewriteRule, direction: RewriteDirection, execution: ProofExecution,
        span: SourceSpan,
    ): ProofProgress.Open<LogicScope> {
        val name = if (direction == RewriteDirection.FORWARD) "rewrite" else "rewriteBack"
        return try {
            open.transport(rewriteByRule(queries, open.goal.context, open.goal.proposition, selected, direction, visibleNames, execution))
        } catch (error: RewriteRuleFailure) {
            throw LogicDiagnostic(span, "@$name ${error.message}")
        } catch (error: CoreKernelException) {
            if (execution.exhausted) throw error
            error.missingDeclaration?.let { throw LogicPendingDeclaration(it, span) }
            throw LogicDiagnostic(span, "@$name failed: ${error.message}")
        }
    }

    private fun simplify(
        open: ProofProgress.Open<LogicScope>, rules: List<RewriteRule>, execution: ProofExecution, evaluator: SourceProofPlan?,
        ruleSpan: (Int) -> SourceSpan,
    ): ProofProgress.Open<LogicScope> = try {
        val simplified = simplifyByRules(queries, open.goal.context, open.goal.proposition, rules, visibleNames, execution,
            prove = search(open, rules, execution)::find, onRewrite = evaluator?.trace?.let { trace ->
                { before, rule ->
                    val focus = SourceProofPlan.Focus(open.position, open.count, open.scope.proofBranch, before)
                    trace.record(focus, "rewrite", rules = listOf(rule.sourceName ?: rule.identity().renderDiagnostic()))
                }
            })
        if (simplified.goal == open.goal.proposition) open else open.transport(simplified)
    } catch (error: SimplificationFailure) {
        val name = rules[error.ruleIndex].sourceName?.let { "'$it'" } ?: "${error.ruleIndex + 1}"
        throw LogicDiagnostic(ruleSpan(error.ruleIndex), "@simpOnly rule $name ${error.message}")
    } catch (error: CoreKernelException) {
        error.missingDeclaration?.let {
            throw LogicPendingDeclaration(it, ruleSpan(0))
        }
        throw error
    }

    private fun calc(
        action: ProofStmt.Action, open: ProofProgress.Open<LogicScope>, execution: ProofExecution,
    ): ProofProgress<LogicScope> = try {
        queries.withRuleNormalizationBudget {
            val (context, target) = open.goal
            if (action.args.size < 3) throw LogicDiagnostic(action.span, "@calc expects a carrier and at least two endpoints")
            val equality = Equality.read(queries.whnf(context, target))
                ?: throw LogicDiagnostic(action.span, "@calc requires an equality goal")
            val annotation = action.args.first()
            val carrier = term(annotation, open.scope, LymTerm.Sort(equality.level))
            if (!queries.isTypeDefEq(context, carrier, equality.carrier)) {
                throw LogicDiagnostic(annotation.span, "@calc carrier does not match the equality goal")
            }
            val authored = action.args.drop(1)
            val points = authored.map { point ->
                execution.spend()
                term(point, open.scope, carrier).also { queries.checkTerm(context, it, carrier) }
            }
            if (!queries.isDefEq(context, carrier, points.first(), equality.left)) {
                throw LogicDiagnostic(authored.first().span, "@calc first endpoint does not match the equality goal")
            }
            if (!queries.isDefEq(context, carrier, points.last(), equality.right)) {
                throw LogicDiagnostic(authored.last().span, "@calc last endpoint does not match the equality goal")
            }

            val links = points.zipWithNext { left, right -> Equality(carrier, left, right, equality.level) }
            val parameters = links.mapIndexed { index, link -> CoreBinding(null, link.proposition().weaken(index)) }
            val count = parameters.size
            val scopedCarrier = carrier.weaken(count)
            val predicate = LymTerm.Lam(scopedCarrier,
                CorePrelude.eqType(carrier.weaken(count + 1), points.first().weaken(count + 1), bound(0), equality.level))
            var chain: LymTerm = bound(count - 1)
            for (index in 1 until count) {
                execution.spend()
                val link = Equality(scopedCarrier, points[index].weaken(count), points[index + 1].weaken(count), equality.level)
                chain = LymTerm.App(link.transport(bound(count - 1 - index), predicate), chain)
            }
            val result = target.weaken(count)
            val ruleType = parameters.foldRight(result) { parameter, body -> LymTerm.Pi(parameter.type, body) }
            val rule = parameters.foldRight(chain) { parameter, body -> LymTerm.Lam(parameter.type, body) }
            queries.checkTerm(context, rule, ruleType)
            val application = checkNotNull(InteractiveRuleApplication.start(
                queries, context, target, rule, result, parameters, List(count) { null }, emptyMap(), execution::spend,
            ))
            open.apply(application, execution)
        }
    } catch (error: CoreKernelException) {
        if (execution.exhausted) throw error
        error.missingDeclaration?.let { throw LogicPendingDeclaration(it, action.span) }
        throw LogicDiagnostic(action.span, "@calc failed: ${error.message}")
    }

    private fun reflexiveGoal(scope: LogicScope, target: LymTerm, span: SourceSpan): LymTerm {
        val reduced = queries.whnf(scope.context, target)
        val equality = Equality.read(reduced)
        if (equality != null && queries.isDefEq(scope.context, equality.carrier, equality.left, equality.right)) {
            return CorePrelude.eqRefl(equality.carrier, equality.left, equality.level)
        }
        val same = LogicalEquivalence.read(target) ?: LogicalEquivalence.read(reduced)
        if (same != null && queries.isTypeDefEq(scope.context, same.left, same.right)) {
            return try {
                LymTerm.App(checkedLogicalHelper(queries, visibleNames, "iffRefl"), same.left)
            } catch (error: RewriteRuleFailure) {
                throw LogicDiagnostic(span, "@simp ${error.message}")
            }
        }
        throw LogicDiagnostic(span, "@simp requires a definitionally reflexive Eq or Iff goal")
    }
}

internal fun equalityReflexivity(goal: LymTerm, span: SourceSpan): LymTerm {
    val equality = Equality.read(goal) ?: throw LogicDiagnostic(span, "reflexivity requires an equality goal")
    // The complete proof must still check against both endpoints.
    return CorePrelude.eqRefl(equality.carrier, equality.left, equality.level)
}
