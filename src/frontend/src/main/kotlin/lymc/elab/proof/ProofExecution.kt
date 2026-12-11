package lymc.elab.proof

import kotlinx.collections.immutable.PersistentList
import kotlinx.collections.immutable.persistentListOf
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreTypeQueries
import lymc.core.LymTerm

internal data class ProofGoal(val context: CoreContext, val proposition: LymTerm)

/** Identity survives focus changes and dependent goals becoming ready. */
internal class ProofGoalId

/** An immutable proof tree keeps each open goal and the checked evidence it will discharge. */
internal sealed interface ProofProgress<out S> {
    class Open<S> private constructor(
        private val root: ProofNode<S>, val selected: ProofGoalId, knownFrontier: List<GoalLocation<S>>? = null,
    ) : ProofProgress<S> {
        private constructor(root: ProofNode.Ready<S>) : this(root, root.id)
        constructor(scope: S, goal: ProofGoal) : this(ProofNode.Ready(ProofGoalId(), scope, goal))

        private val frontier by lazy(LazyThreadSafetyMode.NONE) { knownFrontier ?: openGoals(root) }
        private val selectedIndex by lazy(LazyThreadSafetyMode.NONE) { frontier.indexOfFirst { it.node.goalId() === selected } }
        private val current get() = frontier[selectedIndex]
        private val active: ProofNode.Ready<S> get() = current.node as ProofNode.Ready<S>
        val scope: S get() = active.scope
        val goal: ProofGoal get() = active.goal
        val goalIds: List<ProofGoalId> get() = frontier.map { it.node.goalId() }
        val count: Int get() = frontier.size
        val position: Int get() = selectedIndex + 1
        val requiresEvidence: Boolean get() = current.path.isNotEmpty()

        fun focus(id: ProofGoalId): Open<S>? = when {
            id === selected -> this
            frontier.any { it.node is ProofNode.Ready && it.node.id === id } -> Open(root, id, frontier)
            else -> null
        }

        fun restoreSelection(original: Open<S>): Open<S> {
            if (root === original.root) return original
            return focus(original.selected) ?: Open(root, firstReady(frontier), frontier)
        }

        fun isolate(): Open<S> = if (requiresEvidence) Open(active) else this

        fun advance(scope: S, goal: ProofGoal, build: (LymTerm) -> LymTerm): Open<S> =
            editActive(active.copy(scope = scope, goal = goal, continuation = EvidenceStep(build, active.continuation)))

        fun withScope(scope: S): Open<S> = editActive(active.copy(scope = scope))

        fun mapScopes(transform: (S) -> S): Open<S> = Open(root.mapScopes(transform), selected)

        fun apply(application: InteractiveRuleApplication, execution: ProofExecution): ProofProgress<S> {
            if (application.arguments.isEmpty()) return close(application.finish(execution::spend) ?: rejectApplication(), execution)
            val arguments = application.arguments.map { premise ->
                execution.spend()
                val id = ProofGoalId()
                ProofPremise(premise.slot, ready(id, active, application.domain(premise.slot)))
            }
            return replace(ProofNode.Applied(active, application, arguments), execution)
        }

        fun close(proof: LymTerm, execution: ProofExecution): ProofProgress<S> =
            replace(ProofNode.Complete(active.build(proof)), execution)

        /** Splice a selected goal's result at its former position, keeping other goals in order. */
        fun rejoin(isolated: Open<S>, reached: ProofProgress<S>, execution: ProofExecution): ProofProgress<S> {
            if (reached === isolated) return this
            if (isolated === this) return reached
            val replacement = when (reached) {
                is Closed -> ProofNode.Complete(reached.evidence)
                is Open -> reached.root
            }
            return replace(replacement, execution)
        }

        private fun editActive(leaf: ProofNode.Ready<S>): Open<S> =
            Open(replaceAt(root, current.path, leaf, null), selected)

        private fun replace(node: ProofNode<S>, execution: ProofExecution): ProofProgress<S> =
            when (val next = replaceAt(root, current.path, node, execution)) {
                is ProofNode.Complete -> Closed(next.evidence)
                else -> openGoals(next).let { Open(next, firstReady(it), it) }
            }
    }

    class Closed(val evidence: LymTerm) : ProofProgress<Nothing>
}

private class EvidenceStep(val build: (LymTerm) -> LymTerm, val previous: EvidenceStep?)

private sealed interface ProofNode<S> {
    data class Ready<S>(val id: ProofGoalId, val scope: S, val goal: ProofGoal, val continuation: EvidenceStep? = null) : ProofNode<S> {
        fun build(proof: LymTerm): LymTerm {
            var evidence = proof
            var step = continuation
            while (step != null) {
                evidence = step.build(evidence)
                step = step.previous
            }
            return evidence
        }
    }

    class Waiting<S>(val id: ProofGoalId) : ProofNode<S>
    data class Applied<S>(
        val owner: Ready<S>, val application: InteractiveRuleApplication, val arguments: List<ProofPremise<S>>,
    ) : ProofNode<S>

    class Complete<S>(val evidence: LymTerm) : ProofNode<S>

    fun goalId(): ProofGoalId = when (this) {
        is Ready -> id
        is Waiting -> id
        else -> error("proof node is not an open goal")
    }

    fun mapScopes(transform: (S) -> S): ProofNode<S> = when (this) {
        is Ready -> copy(scope = transform(scope))
        is Applied -> copy(owner = owner.copy(scope = transform(owner.scope)),
            arguments = arguments.map { it.copy(node = it.node.mapScopes(transform)) })
        is Waiting, is Complete -> this
    }
}

private data class ProofPremise<S>(val slot: Int, val node: ProofNode<S>)

private fun <S> ready(id: ProofGoalId, owner: ProofNode.Ready<S>, domain: LymTerm?): ProofNode<S> =
    if (domain == null) ProofNode.Waiting(id) else ProofNode.Ready(id, owner.scope, ProofGoal(owner.goal.context, domain))

private data class GoalLocation<S>(val node: ProofNode<S>, val path: PersistentList<Int>)

private fun <S> firstReady(goals: List<GoalLocation<S>>): ProofGoalId =
    goals.first { it.node is ProofNode.Ready }.node.goalId()

private fun rejectApplication(): Nothing = throw CoreKernelException("could not instantiate the rule at the goal")

private fun <S> openGoals(root: ProofNode<S>): List<GoalLocation<S>> = buildList {
    val pending = ArrayDeque<GoalLocation<S>>()
    pending.addLast(GoalLocation(root, persistentListOf()))
    while (pending.isNotEmpty()) {
        val goal = pending.removeLast()
        when (val node = goal.node) {
            is ProofNode.Ready, is ProofNode.Waiting -> add(goal)
            is ProofNode.Applied -> for (index in node.arguments.indices.reversed()) {
                pending.addLast(GoalLocation(node.arguments[index].node, goal.path.add(index)))
            }
            is ProofNode.Complete -> Unit
        }
    }
}

private fun <S> replaceAt(
    root: ProofNode<S>, path: List<Int>, replacement: ProofNode<S>, execution: ProofExecution?,
): ProofNode<S> {
    val ancestors = ArrayList<ProofNode.Applied<S>>(path.size)
    var current = root
    for (index in path) {
        val parent = current as ProofNode.Applied<S>
        ancestors.add(parent)
        current = parent.arguments[index].node
    }
    current = replacement
    for (depth in ancestors.indices.reversed()) {
        val parent = ancestors[depth]
        val index = path[depth]
        val argument = parent.arguments[index]
        current = if (current is ProofNode.Complete) {
            val active = checkNotNull(execution)
            val application = parent.application.supply(argument.slot, current.evidence, active::spend) ?: rejectApplication()
            val remaining = parent.arguments.toMutableList()
            remaining.removeAt(index)
            if (remaining.isEmpty()) ProofNode.Complete(parent.owner.build(application.finish(active::spend) ?: rejectApplication()))
            else {
                for ((position, pending) in remaining.withIndex()) {
                    if (pending.node !is ProofNode.Waiting) continue
                    active.spend()
                    val domain = application.domain(pending.slot) ?: continue
                    remaining[position] = pending.copy(node = ready(pending.node.id, parent.owner, domain))
                }
                parent.copy(application = application, arguments = remaining)
            }
        } else {
            val arguments = parent.arguments.toMutableList()
            arguments[index] = argument.copy(node = current)
            parent.copy(arguments = arguments)
        }
    }
    return current
}

/** Charge each active scope for work it admits, and leave the exhaustion at the owning scope. */
internal class ProofWorkBudget(private val limit: Int, private val phase: String, private val parent: ProofWorkBudget? = null) {
    private var remaining = limit
    private var locallyExhausted = false
    val exhausted: Boolean get() = locallyExhausted || parent?.exhausted == true

    fun child(limit: Int): ProofWorkBudget = ProofWorkBudget(limit, phase, this)

    fun charge(work: Int) {
        val owner = limitReached(work)
        if (owner != null) {
            owner.locallyExhausted = true
            throw CoreKernelException("${owner.phase} budget exhausted (limit ${owner.limit}, used ${owner.limit - owner.remaining})")
        }
        debit(work)
    }

    private fun limitReached(work: Int): ProofWorkBudget? = parent?.limitReached(work) ?: takeIf { work > remaining }

    private fun debit(work: Int) {
        parent?.debit(work)
        remaining -= work
    }
}

/** Attempts share an execution budget. Only a checked solution to the original goal is returned. */
internal class ProofExecution private constructor(private val budget: ProofWorkBudget) {
    constructor(limit: Int = 16_384) : this(ProofWorkBudget(limit, "proof execution"))

    val exhausted: Boolean get() = budget.exhausted

    fun withLimit(limit: Int): ProofExecution = ProofExecution(budget.child(limit))

    fun solve(queries: CoreTypeQueries, goal: ProofGoal, vararg strategies: ProofAttempt.() -> Unit): LymTerm? =
        first(strategies.asIterable()) { strategy ->
            ProofAttempt(queries, goal, ::spend).apply(strategy).solution
        }

    fun <T, R : Any> first(alternatives: Iterable<T>, attempt: (T) -> R?): R? {
        for (alternative in alternatives) {
            spend()
            attempt(alternative)?.let { return it }
        }
        return null
    }

    fun spend() = budget.charge(1)
}

internal class ProofAttempt(
    private val queries: CoreTypeQueries,
    val goal: ProofGoal,
    private val spend: () -> Unit,
) {
    var solution: LymTerm? = null
        private set

    fun exact(evidence: LymTerm) {
        spend()
        queries.checkTerm(goal.context, evidence, goal.proposition)
        solution = evidence
    }

    fun assumption(candidates: Sequence<LymTerm>) {
        matchingAssumptions(queries, goal, candidates, spend).firstOrNull()?.let(::exact)
    }
}

internal fun matchingAssumptions(
    queries: CoreTypeQueries, goal: ProofGoal, candidates: Sequence<LymTerm>, spend: () -> Unit,
): Sequence<LymTerm> = candidates.filter { evidence ->
    spend()
    val type = queries.infer(goal.context, evidence)
    type == goal.proposition || queries.isTypeDefEq(goal.context, type, goal.proposition)
}
