package lymc.elab.proof

import lymc.core.CheckedCoreImplementation
import lymc.core.CoreConstructorView
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CoreNormalizationBudget
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.level
import lymc.core.payloadWords
import lymc.core.renderDiagnostic
import lymc.elab.LexicalVisibility
import lymc.frontend.TacticLimits
import lymc.frontend.TacticTrace
import lymc.signature.proofPlanName
import lymc.signature.proofReferenceName
import java.math.BigInteger

internal val proofGoalName = LName("lym.proof.plan.ProofGoal")
internal val proofLocalMatchName = LName("lym.proof.plan.ProofLocalMatch")
internal val proofRuleMatchName = LName("lym.proof.plan.ProofRuleMatch")
internal val proofApplicationName = LName("lym.proof.plan.ProofApplication")
internal val proofPreviewName = LName("lym.proof.plan.ProofPreview")
internal val proofBinderName = LName("lym.proof.plan.ProofBinder")
internal val proofHeadName = LName("lym.proof.plan.ProofHead")
internal val proofLevelName = LName("lym.proof.plan.ProofLevel")
internal val proofLevelViewName = LName("lym.proof.plan.ProofLevelView")
internal val proofLevelOrderName = LName("lym.proof.plan.ProofLevelOrder")
private val proofActionName = LName("lym.proof.plan.ProofAction")
private val proofRuleGroupName = LName("lym.proof.plan.ProofRuleGroup")
private val proofBranchName = LName("lym.proof.plan.ProofBranch")
private val proofPlanResultName = LName("lym.proof.plan.ProofPlanResult")
private val proofStepName = LName("lym.proof.plan.ProofStep")
private val proofTermQueryName = LName("lym.proof.plan.ProofTermQuery")
private val proofTypePatternName = LName("lym.proof.plan.ProofTypePattern")
private val deferredPlanName = proofPlanName.child("deferred")
private val listName = LName("lym.core.List")
private val optionName = LName("lym.core.Option")

internal sealed interface SourceTypePattern {
    data object Goal : SourceTypePattern
    data class SameType(val reference: Int) : SourceTypePattern
    data class Closed(val type: LymTerm) : SourceTypePattern
    data class Family(val templateType: LymTerm, val template: LymTerm, val arguments: List<Int>) : SourceTypePattern
}

internal sealed interface SourceTermQuery {
    data object Target : SourceTermQuery
    data class TypeOf(val term: Int) : SourceTermQuery
    data class FunctionOf(val application: Int) : SourceTermQuery
    data class ArgumentOf(val application: Int) : SourceTermQuery
    data class Zeta(val term: Int) : SourceTermQuery
    data class Project(val receiver: Int, val field: String) : SourceTermQuery
    data class Apply(val function: Int, val arguments: List<Int>) : SourceTermQuery
    data class Natural(val value: BigInteger?) : SourceTermQuery
}

/** Term and universe queries share the scope of one execution step. */
internal interface SourceTermOperations {
    fun requireGoal()
    fun queryTerm(query: SourceTermQuery): LymTerm
    fun sameTerm(left: Int, right: Int): LymTerm
    fun sameHeadForm(left: Int, right: Int): LymTerm
    fun openBinder(index: Int): LymTerm
    fun closeBinder(variable: Int, body: Int): LymTerm
    fun inspectHead(index: Int): LymTerm
    fun sameDeclaration(left: Int, right: Int): LymTerm
    fun inspectLevel(index: Int): LymTerm
    fun compareLevels(left: Int, right: Int): LymTerm
}

internal class SourceStepInput(
    val goal: LymTerm,
    val preview: (SourcePlanAction.Apply, Boolean) -> LymTerm,
    val matchLocals: (SourceTypePattern) -> LymTerm,
    val matchRules: (List<Int>) -> LymTerm,
    val terms: SourceTermOperations,
)

internal sealed interface SourceRuleEvidence {
    data class Reference(val reference: Int) : SourceRuleEvidence
    data class Term(val proposition: LymTerm, val evidence: LymTerm) : SourceRuleEvidence
}

internal sealed interface SourcePlanAction {
    data object Introduce : SourcePlanAction
    data object Reflexivity : SourcePlanAction
    data object Assumption : SourcePlanAction
    data class Exact(val reference: Int, val arguments: List<Int> = emptyList()) : SourcePlanAction
    data class Apply(val rule: SourceRuleEvidence, val arguments: List<Int>) : SourcePlanAction
    data class Rewrite(val reference: Int, val direction: RewriteDirection) : SourcePlanAction
    data class Simplify(val references: List<Int>, val groups: List<Int> = emptyList()) : SourcePlanAction
    data class Solve(val group: Int) : SourcePlanAction
    data class Eliminate(val subject: Int, val induction: Boolean, val companions: List<Int>? = null) : SourcePlanAction
    data class Sequence(val actions: List<SourcePlanAction>) : SourcePlanAction
    data class First(val alternatives: List<List<SourcePlanAction>>) : SourcePlanAction
    data class OnGoal(val position: Int, val actions: List<SourcePlanAction>) : SourcePlanAction
    data class Complete(val actions: List<SourcePlanAction>) : SourcePlanAction
    data class Repeat(val count: Int, val actions: List<SourcePlanAction>) : SourcePlanAction
}

internal sealed interface SourcePlan {
    data class Fixed(val action: SourcePlanAction) : SourcePlan
    data class Stepping(val state: LymTerm, val next: LymTerm) : SourcePlan
    data class Sequence(val plans: List<LymTerm>) : SourcePlan
    data class First(val plans: List<LymTerm>) : SourcePlan
    data class OnGoal(val position: Int, val plan: LymTerm) : SourcePlan
    data class AllGoals(val plan: LymTerm) : SourcePlan
    data class Complete(val plan: LymTerm) : SourcePlan
    data class Repeat(val count: Int, val plan: LymTerm) : SourcePlan
    data class WithBudget(val limits: TacticLimits, val plan: LymTerm) : SourcePlan
    data class Deferred(val identity: Int) : SourcePlan
}

internal enum class SourcePlanResult(val constructor: String) {
    SUCCEEDED("succeeded"), FAILED("failed"),
    GENERATION_EXHAUSTED("generationExhausted"), OUTPUT_EXHAUSTED("outputExhausted"), EXECUTION_EXHAUSTED("executionExhausted"),
}

internal sealed interface SourcePlanContinuation {
    data class Branch(val onSuccess: LymTerm, val onFailure: LymTerm) : SourcePlanContinuation
    data class Resume(val function: LymTerm) : SourcePlanContinuation
}

internal sealed interface SourceTacticStep {
    data class Save(val identity: Int, val state: LymTerm) : SourceTacticStep
    data class Restore(val identity: Int, val state: LymTerm) : SourceTacticStep
    data class Perform(val action: SourcePlanAction, val state: LymTerm) : SourceTacticStep
    data class Focus(val position: Int, val state: LymTerm) : SourceTacticStep
    data class RunPlan(val plan: LymTerm, val continuation: SourcePlanContinuation) : SourceTacticStep
    data object Finish : SourceTacticStep
    data class Fail(val message: String) : SourceTacticStep
}

internal class SelectedRuleGroup(val name: LName, val members: List<LName>)

/** Snapshot only printable data. A failed trial must not keep its proof state alive. */
internal class TacticRecording(private val visibleNames: LexicalVisibility) {
    val events = mutableListOf<TacticTrace.Event>()
    private var retained = 0
    var peakSavedBranches = 0
        private set

    fun save(focus: SourceProofPlan.Focus, identity: Int) {
        peakSavedBranches = maxOf(peakSavedBranches, ++retained)
        record(focus, "save", savedBranch = identity)
    }

    fun release(count: Int) {
        retained -= count
        check(retained >= 0)
    }

    fun record(
        focus: SourceProofPlan.Focus, operation: String, groups: List<SelectedRuleGroup> = emptyList(),
        rules: List<String> = emptyList(), savedBranch: Int? = null,
    ) {
        events += TacticTrace.Event(operation, focus.target.renderDiagnostic(), focus.position, focus.count,
            focus.branch?.takeIf { it in visibleNames }?.value,
            groups.map { TacticTrace.Group(it.name.value, it.members.map(LName::value)) }, rules, savedBranch)
    }
}

/** A source tactic computes ordinary Prelude data. Only the supported actions enter proof execution. */
internal class SourceProofPlan(
    private val queries: CoreTypeQueries, limits: TacticLimits, focus: Focus, val trace: TacticRecording? = null,
) {
    private class Quota(
        val generation: CoreNormalizationBudget, val generationLimit: Int, val output: ProofWorkBudget, val parent: Quota? = null,
    ) {
        fun exhaustedGeneration(): Quota? = parent?.exhaustedGeneration() ?: takeIf { generation.exhausted }
    }

    // Keep only the diagnostic view of the current goal. Holding a proof tree here
    // would retain speculative branches after they have been abandoned.
    class Focus(val position: Int, val count: Int, val branch: LName?, val target: LymTerm)

    // The executing frame unwinds before the outer invocation can report a failed charge.
    // Keep the branch which owned the last goal alongside that goal until the next focus.
    var activeRestoration: Int? = null
    var restoredAtFocus: Int? = null
        private set
    var focus = focus
        set(value) {
            field = value
            restoredAtFocus = activeRestoration
        }

    private var active = Quota(queries.normalizationBudget(limits.generation, limits.generation), limits.generation,
        ProofWorkBudget(limits.output, "source tactic output"))
    val generationUsed: Int get() = active.generationLimit - active.generation.remainingSteps
    val outputUsed: Int get() = active.output.used
    private var evaluation = queries
    // Alternatives and nested tactics share these counters, including after a rollback.
    var nextReference = 0
        private set
    var nextLevel = 0
        private set
    private var nextDeferred = 0
    private var nextGroup = 0
    private var nextBranch = 0
    val exhaustion: SourcePlanResult? get() = when {
        active.exhaustedGeneration() != null -> SourcePlanResult.GENERATION_EXHAUSTED
        active.output.exhausted -> SourcePlanResult.OUTPUT_EXHAUSTED
        else -> null
    }

    fun <T> withBudget(limits: TacticLimits, execute: () -> T): T {
        val outer = active
        active = Quota(outer.generation.child(limits.generation, limits.generation), limits.generation,
            outer.output.child(limits.output), outer)
        return try {
            execute()
        } finally {
            active = outer
        }
    }

    private inline fun <T> generationWork(work: () -> T): T = try {
        work()
    } catch (error: CoreKernelException) {
        val owner = active.exhaustedGeneration() ?: throw error
        throw CoreKernelException("source tactic generation budget exhausted (limit ${owner.generationLimit})")
    }

    private fun handleConstructor(type: LName, variant: String): LymTerm.Const {
        val name = type.child(variant)
        val family = queries.environment.lookupInductive(type)
        if (family?.constructors?.singleOrNull()?.name != name) {
            throw CoreKernelException("source tactics need the checked Prelude $type type")
        }
        return LymTerm.Const(name)
    }

    private val referenceConstructor by lazy(LazyThreadSafetyMode.NONE) { handleConstructor(proofReferenceName, "slot") }
    private val levelConstructor by lazy(LazyThreadSafetyMode.NONE) { handleConstructor(proofLevelName, "slot") }
    private val groupConstructor by lazy(LazyThreadSafetyMode.NONE) { handleConstructor(proofRuleGroupName, "checked") }
    private val branchConstructor by lazy(LazyThreadSafetyMode.NONE) { handleConstructor(proofBranchName, "saved") }

    fun allocateGroup(): Pair<Int, LymTerm> {
        if (nextGroup == Int.MAX_VALUE) throw CoreKernelException("source tactic rule group limit exhausted")
        val identity = nextGroup++
        return identity to token(groupConstructor, identity)
    }

    private val deferredConstructor by lazy(LazyThreadSafetyMode.NONE) {
        val family = queries.environment.lookupInductive(proofPlanName)
        if (family?.constructors?.any { it.name == deferredPlanName } != true) {
            throw CoreKernelException("source tactics need the checked Prelude ProofPlan deferred constructor")
        }
        LymTerm.Const(deferredPlanName)
    }

    fun allocateReference(): Pair<Int, LymTerm> {
        if (nextReference == Int.MAX_VALUE) throw CoreKernelException("source tactic reference limit exhausted")
        val index = nextReference++
        return index to token(referenceConstructor, index)
    }

    fun allocateLevel(): LymTerm {
        if (nextLevel == Int.MAX_VALUE) throw CoreKernelException("source tactic level limit exhausted")
        return token(levelConstructor, nextLevel++)
    }

    fun levelLeq(left: CoreLevel, right: CoreLevel) = active.generation.levelLeq(left, right)

    fun defer(): Pair<Int, LymTerm> {
        if (nextDeferred == Int.MAX_VALUE) throw CoreKernelException("source tactic deferred plan limit exhausted")
        val identity = nextDeferred++
        return identity to token(deferredConstructor, identity)
    }

    private fun token(constructor: LymTerm.Const, index: Int): LymTerm =
        LymTerm.App(constructor, CorePrelude.natLiteral(BigInteger.valueOf(index.toLong())))

    fun start(program: LymTerm, implementation: CheckedCoreImplementation?): SourcePlan = generate(implementation) {
        val context = CoreContext.empty
        chargeTree(program, active.generation::charge)
        queries.checkTerm(context, program, LymTerm.Const(proofPlanName))
        decodePlan(program)
    }

    /** These terms come from fields of an already checked plan or decision. */
    fun subplan(program: LymTerm, implementation: CheckedCoreImplementation?): SourcePlan = generate(implementation) {
        decodePlan(program)
    }

    private fun <T> generate(implementation: CheckedCoreImplementation?, work: () -> T): T = generationWork {
        active.generation.run {
            // The fork inherits the active quota. Source and proof-state queries still use the ordinary scope.
            val previous = evaluation
            evaluation = implementation?.let(queries::implementationQueries) ?: queries
            try {
                work()
            } finally {
                evaluation = previous
            }
        }
    }

    private fun decodePlan(program: LymTerm): SourcePlan {
        val plan = variant(proofPlanName, program)
        chargeOutput(1)
        return when (plan.name) {
            proofPlanName.child("sequence") -> SourcePlan.Fixed(sequence(plan.fields.single(), 0))
            proofPlanName.child("first") -> SourcePlan.Fixed(first(plan.fields.single(), 0))
            proofPlanName.child("sequencePlans") -> SourcePlan.Sequence(list(plan.fields.single()) { it })
            proofPlanName.child("firstPlan") -> SourcePlan.First(list(plan.fields.single()) { it })
            proofPlanName.child("onGoal") -> SourcePlan.Fixed(onGoal(plan.fields, 0))
            proofPlanName.child("onGoalPlan") -> SourcePlan.OnGoal(naturalIndex(plan.fields[0]), plan.fields[1])
            proofPlanName.child("allGoals") -> SourcePlan.AllGoals(plan.fields.single())
            proofPlanName.child("complete") -> SourcePlan.Complete(plan.fields.single())
            proofPlanName.child("repeat") -> SourcePlan.Repeat(naturalIndex(plan.fields.first()), plan.fields.last())
            proofPlanName.child("withBudget") -> {
                val (generation, output, execution, body) = plan.fields
                SourcePlan.WithBudget(TacticLimits(budgetLimit(generation), budgetLimit(output), budgetLimit(execution)), body)
            }
            deferredPlanName -> SourcePlan.Deferred(naturalIndex(plan.fields.single()))
            proofPlanName.child("stepping") -> {
                plan.fields.forEach { chargeTree(it, ::chargeOutput) }
                SourcePlan.Stepping(plan.fields[plan.fields.lastIndex - 1], plan.fields.last())
            }
            else -> throw CoreKernelException("source tactic plan '${plan.name}' needs its proof execution rule")
        }
    }

    fun chargeGeneration(work: Int) = generationWork { active.generation.charge(work) }

    fun chargeInspection(term: LymTerm) = chargeTree(term, ::chargeGeneration)

    fun step(
        plan: SourcePlan.Stepping, implementation: CheckedCoreImplementation?, enter: () -> SourceStepInput,
    ): SourceTacticStep = generate(implementation) {
        val input = enter()
        val terms = input.terms
        queries.checkTerm(CoreContext.empty, input.goal, LymTerm.Const(proofGoalName))
        var decision = variant(proofStepName, LymTerm.App(LymTerm.App(plan.next, plan.state), input.goal))
        while (true) {
            chargeOutput(1)
            val (answer, type) = when (decision.name) {
                proofStepName.child("preview"), proofStepName.child("previewWithDependencies") -> {
                    terms.requireGoal()
                    val detailed = decision.name == proofStepName.child("previewWithDependencies")
                    val rule = decision.fields[decision.fields.lastIndex - 1]
                    chargeTree(rule, ::chargeOutput)
                    val action = decode(rule, 0) as? SourcePlanAction.Apply
                        ?: throw CoreKernelException("tactic rule preview expects an apply or rule action")
                    input.preview(action, detailed) to queryType(optionName, if (detailed) proofPreviewName else proofApplicationName)
                }
                proofStepName.child("matchLocals") -> {
                    terms.requireGoal()
                    val pattern = typePattern(decision.fields[decision.fields.lastIndex - 1])
                    input.matchLocals(pattern) to queryType(listName, proofLocalMatchName)
                }
                proofStepName.child("matchRules") -> {
                    terms.requireGoal()
                    val groups = list(decision.fields[decision.fields.lastIndex - 1], ::groupIndex)
                    input.matchRules(groups) to queryType(listName, proofRuleMatchName)
                }
                proofStepName.child("queryTerm") -> {
                    val request = termQuery(decision.fields[decision.fields.lastIndex - 1])
                    terms.queryTerm(request) to queryType(optionName, proofReferenceName)
                }
                proofStepName.child("sameTerm"), proofStepName.child("sameHeadForm") -> {
                    val (left, right) = decision.fields.takeLast(3)
                    val a = referenceIndex(left)
                    val b = referenceIndex(right)
                    val same = if (decision.name == proofStepName.child("sameTerm")) terms.sameTerm(a, b) else terms.sameHeadForm(a, b)
                    same to CorePrelude.boolType()
                }
                proofStepName.child("inspectHead") -> {
                    val slot = referenceIndex(decision.fields[decision.fields.lastIndex - 1])
                    terms.inspectHead(slot) to LymTerm.Const(proofHeadName)
                }
                proofStepName.child("sameDeclaration") -> {
                    val (left, right) = decision.fields.takeLast(3)
                    terms.sameDeclaration(referenceIndex(left), referenceIndex(right)) to queryType(optionName, CorePrelude.BOOL)
                }
                proofStepName.child("inspectLevel") -> {
                    val slot = levelIndex(decision.fields[decision.fields.lastIndex - 1])
                    terms.inspectLevel(slot) to LymTerm.Const(proofLevelViewName)
                }
                proofStepName.child("compareLevels") -> {
                    val (left, right) = decision.fields.takeLast(3)
                    terms.compareLevels(levelIndex(left), levelIndex(right)) to LymTerm.Const(proofLevelOrderName)
                }
                proofStepName.child("openBinder") -> {
                    val slot = referenceIndex(decision.fields[decision.fields.lastIndex - 1])
                    terms.openBinder(slot) to queryType(optionName, proofBinderName)
                }
                proofStepName.child("closeBinder") -> {
                    val (variable, body) = decision.fields.takeLast(3)
                    terms.closeBinder(referenceIndex(variable), referenceIndex(body)) to queryType(optionName, proofReferenceName)
                }
                else -> break
            }
            // Only the request crosses the query boundary. Its continuation stays in the
            // generator and is metered by normalization when resumed, including captured terms.
            chargeOutput(decision.fields.size - 1)
            queries.checkTerm(CoreContext.empty, answer, type)
            decision = variant(proofStepName, LymTerm.App(decision.fields.last(), answer))
        }
        decision.fields.forEach { chargeTree(it, ::chargeOutput) }
        if (decision.name != proofStepName.child("fail")) terms.requireGoal()
        when (decision.name) {
            proofStepName.child("save") -> {
                if (nextBranch == Int.MAX_VALUE) throw CoreKernelException("source tactic branch limit exhausted")
                val identity = nextBranch++
                val handle = token(branchConstructor, identity)
                queries.checkTerm(CoreContext.empty, handle, LymTerm.Const(proofBranchName))
                SourceTacticStep.Save(identity, LymTerm.App(decision.fields.last(), handle))
            }
            proofStepName.child("restore") -> {
                val (handle, state) = decision.fields.takeLast(2)
                SourceTacticStep.Restore(naturalIndex(variant(proofBranchName, handle).fields.single()), state)
            }
            proofStepName.child("perform") -> {
                SourceTacticStep.Perform(decode(decision.fields[decision.fields.lastIndex - 1], 0), decision.fields.last())
            }
            proofStepName.child("focus") -> {
                SourceTacticStep.Focus(naturalIndex(decision.fields[decision.fields.lastIndex - 1]), decision.fields.last())
            }
            proofStepName.child("runPlan") -> {
                val (body, onSuccess, onFailure) = decision.fields.takeLast(3)
                SourceTacticStep.RunPlan(body, SourcePlanContinuation.Branch(onSuccess, onFailure))
            }
            proofStepName.child("runPlanWithResult") -> {
                val (body, resume) = decision.fields.takeLast(2)
                SourceTacticStep.RunPlan(body, SourcePlanContinuation.Resume(resume))
            }
            proofStepName.child("finish") -> SourceTacticStep.Finish
            proofStepName.child("fail") -> {
                val message = evaluation.whnf(CoreContext.empty, decision.fields.last()) as? LymTerm.Literal
                SourceTacticStep.Fail((message?.value as? CoreLiteral.TextValue)?.value ?: "source tactic reported failure")
            }
            else -> throw CoreKernelException("source tactic step '${decision.name}' needs its proof execution rule")
        }
    }

    fun resume(continuation: SourcePlanContinuation, result: SourcePlanResult): LymTerm = when (continuation) {
        is SourcePlanContinuation.Branch ->
            if (result == SourcePlanResult.SUCCEEDED) continuation.onSuccess else continuation.onFailure
        is SourcePlanContinuation.Resume -> generate(null) {
            val answer = LymTerm.Const(proofPlanResultName.child(result.constructor))
            queries.checkTerm(CoreContext.empty, answer, LymTerm.Const(proofPlanResultName))
            LymTerm.App(continuation.function, answer)
        }
    }

    private fun queryType(family: LName, element: LName): LymTerm =
        LymTerm.App(LymTerm.Const(family, listOf(level(0))), LymTerm.Const(element))

    private fun termQuery(term: LymTerm): SourceTermQuery {
        val request = variant(proofTermQueryName, term)
        chargeOutput(1 + request.fields.size)
        return when (request.name) {
            proofTermQueryName.child("target") -> SourceTermQuery.Target
            proofTermQueryName.child("typeOf") -> SourceTermQuery.TypeOf(referenceIndex(request.fields.single()))
            proofTermQueryName.child("functionOf") -> SourceTermQuery.FunctionOf(referenceIndex(request.fields.single()))
            proofTermQueryName.child("argumentOf") -> SourceTermQuery.ArgumentOf(referenceIndex(request.fields.single()))
            proofTermQueryName.child("zeta") -> SourceTermQuery.Zeta(referenceIndex(request.fields.single()))
            proofTermQueryName.child("project") -> {
                val (receiver, field) = request.fields
                val literal = evaluation.whnf(CoreContext.empty, field) as? LymTerm.Literal
                val text = literal?.value as? CoreLiteral.TextValue
                    ?: throw CoreKernelException("a tactic projection needs a computed field name")
                chargeGeneration(text.payloadWords())
                chargeOutput(text.payloadWords())
                SourceTermQuery.Project(referenceIndex(receiver), text.value)
            }
            proofTermQueryName.child("apply") ->
                SourceTermQuery.Apply(referenceIndex(request.fields[0]), references(request.fields[1]))
            proofTermQueryName.child("natural") -> {
                val value = computedNatural(request.fields.single())
                if (value != null) chargeOutput(CoreLiteral.NatValue(value).payloadWords())
                SourceTermQuery.Natural(value)
            }
            else -> throw CoreKernelException("unknown checked proof term query '${request.name}'")
        }
    }

    // Transport a value only. A suspended strategy expression may contain private equations.
    private fun computedNatural(source: LymTerm): BigInteger? {
        val recursor = queries.environment.lookupRecursorForInductive(CorePrelude.NAT) ?: return null
        var term = source
        var successors = 0L
        while (true) {
            chargeGeneration(1)
            val exposed = evaluation.whnf(CoreContext.empty, term)
            val literal = (exposed as? LymTerm.Literal)?.value as? CoreLiteral.NatValue
            if (literal != null) {
                chargeGeneration(literal.payloadWords())
                return literal.value.add(BigInteger.valueOf(successors))
            }
            val constructor = evaluation.constructorView(CoreContext.empty, recursor, exposed) ?: return null
            if (constructor.fields.isEmpty()) return BigInteger.valueOf(successors)
            term = constructor.fields.single()
            successors++
        }
    }

    private fun typePattern(term: LymTerm): SourceTypePattern {
        val pattern = variant(proofTypePatternName, term)
        pattern.fields.forEach { chargeTree(it, ::chargeOutput) }
        return when (pattern.name) {
            proofTypePatternName.child("goal") -> SourceTypePattern.Goal
            proofTypePatternName.child("sameType") -> SourceTypePattern.SameType(referenceIndex(pattern.fields.single()))
            proofTypePatternName.child("closed") -> SourceTypePattern.Closed(pattern.fields.single())
            proofTypePatternName.child("family") -> {
                val (templateType, template, arguments) = pattern.fields
                SourceTypePattern.Family(templateType, template, references(arguments))
            }
            else -> throw CoreKernelException("unknown checked proof type pattern '${pattern.name}'")
        }
    }

    private fun sequence(first: LymTerm, depth: Int) = SourcePlanAction.Sequence(actions(first, depth))

    private fun first(alternatives: LymTerm, depth: Int) =
        SourcePlanAction.First(list(alternatives) { actions(it, depth) })

    private fun onGoal(fields: List<LymTerm>, depth: Int): SourcePlanAction.OnGoal =
        SourcePlanAction.OnGoal(naturalIndex(fields[0]), actions(fields[1], depth))

    private fun actions(first: LymTerm, depth: Int): List<SourcePlanAction> = list(first) { decode(it, depth + 1) }

    private fun <T> list(first: LymTerm, element: (LymTerm) -> T): List<T> = buildList {
        var tail = first
        while (true) {
            val cell = variant(listName, tail)
            if (cell.name == listName.child("nil")) break
            if (cell.name != listName.child("cons")) throw CoreKernelException("invalid checked proof plan list")
            chargeOutput(1)
            add(element(cell.fields[0]))
            tail = cell.fields[1]
        }
    }

    private fun decode(term: LymTerm, depth: Int): SourcePlanAction {
        if (depth > 64) throw CoreKernelException("proof block nesting limit exceeded")
        val action = variant(proofActionName, term)
        return when (action.name) {
            proofActionName.child("intro") -> SourcePlanAction.Introduce
            proofActionName.child("refl") -> SourcePlanAction.Reflexivity
            proofActionName.child("assumption") -> SourcePlanAction.Assumption
            proofActionName.child("exact") -> SourcePlanAction.Exact(referenceIndex(action.fields.single()))
            proofActionName.child("exactWith") -> SourcePlanAction.Exact(referenceIndex(action.fields[0]), references(action.fields[1]))
            proofActionName.child("apply") -> SourcePlanAction.Apply(SourceRuleEvidence.Reference(referenceIndex(action.fields.single())), emptyList())
            proofActionName.child("applyWith") -> SourcePlanAction.Apply(SourceRuleEvidence.Reference(referenceIndex(action.fields[0])),
                references(action.fields[1]))
            proofActionName.child("rule") -> SourcePlanAction.Apply(ruleEvidence(action.fields), emptyList())
            proofActionName.child("ruleAt") -> SourcePlanAction.Apply(ruleEvidence(action.fields), listOf(referenceIndex(action.fields[2])))
            proofActionName.child("ruleWith") -> SourcePlanAction.Apply(ruleEvidence(action.fields), references(action.fields[2]))
            proofActionName.child("rewrite") -> SourcePlanAction.Rewrite(referenceIndex(action.fields.single()), RewriteDirection.FORWARD)
            proofActionName.child("rewriteBack") -> SourcePlanAction.Rewrite(referenceIndex(action.fields.single()), RewriteDirection.BACKWARD)
            proofActionName.child("simpOnly") -> SourcePlanAction.Simplify(references(action.fields.single()))
            proofActionName.child("simpGroups") -> SourcePlanAction.Simplify(
                references(action.fields[1]), list(action.fields[0], ::groupIndex))
            proofActionName.child("solve") -> SourcePlanAction.Solve(groupIndex(action.fields.single()))
            proofActionName.child("cases") -> SourcePlanAction.Eliminate(referenceIndex(action.fields.single()), induction = false)
            proofActionName.child("induction") -> SourcePlanAction.Eliminate(referenceIndex(action.fields.single()), induction = true)
            proofActionName.child("inductionWith") -> SourcePlanAction.Eliminate(
                referenceIndex(action.fields[0]), induction = true, companions = references(action.fields[1]))
            proofActionName.child("sequence") -> sequence(action.fields.single(), depth)
            proofActionName.child("first") -> first(action.fields.single(), depth)
            proofActionName.child("onGoal") -> onGoal(action.fields, depth)
            proofActionName.child("complete") -> SourcePlanAction.Complete(actions(action.fields.single(), depth))
            proofActionName.child("repeat") -> SourcePlanAction.Repeat(naturalIndex(action.fields[0]), actions(action.fields[1], depth))
            else -> throw CoreKernelException("source tactic action '${action.name}' needs its proof execution rule")
        }
    }

    private fun ruleEvidence(fields: List<LymTerm>): SourceRuleEvidence.Term {
        val (proposition, evidence) = fields
        fun check(term: LymTerm) = visitTree(term) { node ->
            active.generation.charge(work(node))
            if (node is LymTerm.Const && node.name == deferredPlanName) {
                throw CoreKernelException("deferred proof blocks cannot occur in generated evidence")
            }
        }
        check(proposition)
        check(evidence)
        return SourceRuleEvidence.Term(proposition, evidence)
    }

    private fun references(first: LymTerm): List<Int> = list(first, ::referenceIndex)

    private fun referenceIndex(term: LymTerm): Int = naturalIndex(variant(proofReferenceName, term).fields.single())

    private fun levelIndex(term: LymTerm): Int = naturalIndex(variant(proofLevelName, term).fields.single())

    private fun groupIndex(term: LymTerm): Int = naturalIndex(variant(proofRuleGroupName, term).fields.single())

    private fun naturalInt(term: LymTerm): Int? {
        val decoded = evaluation.whnf(CoreContext.empty, term) as? LymTerm.Literal
        val index = (decoded?.value as? CoreLiteral.NatValue)?.value
        return index?.takeIf { it.signum() >= 0 && it.bitLength() <= 31 }?.toInt()
    }

    private fun naturalIndex(term: LymTerm): Int = naturalInt(term) ?: throw CoreKernelException("invalid source tactic index")

    private fun budgetLimit(term: LymTerm): Int = naturalInt(term)?.takeIf { it > 0 }
        ?: throw CoreKernelException("tactic budgets must be between 1 and 2147483647")

    private fun chargeOutput(work: Int) = active.output.charge(work)

    private fun work(term: LymTerm): Int = 1 + ((term as? LymTerm.Literal)?.value?.payloadWords() ?: 0)

    private fun chargeTree(root: LymTerm, charge: (Int) -> Unit) = visitTree(root) { charge(work(it)) }

    private inline fun visitTree(root: LymTerm, visit: (LymTerm) -> Unit) {
        val pending = ArrayDeque<LymTerm>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            val term = pending.removeLast()
            visit(term)
            for (index in term.childCount - 1 downTo 0) pending.addLast(checkNotNull(term.childAt(index)))
        }
    }

    private fun variant(family: LName, value: LymTerm): CoreConstructorView {
        val recursor = queries.environment.lookupRecursorForInductive(family)
            ?: throw CoreKernelException("source tactics need the checked Prelude declaration '$family'")
        return evaluation.constructorView(CoreContext.empty, recursor, value)
            ?: throw CoreKernelException("source tactic did not compute a checked '$family' constructor")
    }
}
