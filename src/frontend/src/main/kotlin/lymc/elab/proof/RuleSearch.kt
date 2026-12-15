package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreTypeQueries
import lymc.core.LymTerm

internal class RuleSearchFailure(message: String) : RuntimeException(message)

/** Search consumes checked rule telescopes and returns a candidate for the original goal. */
internal class RuleSearch(
    private val queries: CoreTypeQueries,
    private val execution: ProofExecution,
    private val context: CoreContext,
    sourceRules: List<RewriteRule>,
    private val localEvidence: (LymTerm) -> Sequence<LymTerm>,
) {
    private val applications = RuleApplicationMatcher(queries, context, execution::spend)
    private val rules by lazy {
        sourceRules.distinctBy(RewriteRule::identity).map(applications::open)
    }
    private var remainingGoal: LymTerm? = null
    private var remainingDepth = 0
    private var reachedDepthLimit = false
    private var activeSearches = 0

    fun solve(target: LymTerm): LymTerm = find(target) ?: throw failure(target)

    fun find(target: LymTerm): LymTerm? = queries.withRuleNormalizationBudget {
        remainingGoal = null
        remainingDepth = 0
        reachedDepthLimit = false
        val goal = ProofGoal(context, target)
        execution.solve(queries, goal, {
            search(target, emptyList()) { evidence ->
                exact(evidence)
                true
            }
        })
    }

    private fun failure(target: LymTerm): RuleSearchFailure {
        val unresolved = remainingGoal
        val message = when {
            reachedDepthLimit -> "proof search depth limit at ${unresolved ?: target}"
            unresolved != null -> "no local evidence or supplied rule proves the premise $unresolved"
            else -> "no local evidence or supplied rule proves the goal"
        }
        return RuleSearchFailure(message)
    }

    private fun search(target: LymTerm, ancestors: List<LymTerm>, accept: (LymTerm) -> Boolean): Boolean {
        execution.spend()
        if (activeSearches == 64) {
            reachedDepthLimit = true
            return false
        }
        activeSearches++
        return try {
            searchAt(target, ancestors, accept)
        } finally {
            activeSearches--
        }
    }

    private fun searchAt(target: LymTerm, ancestors: List<LymTerm>, accept: (LymTerm) -> Boolean): Boolean {
        val goal = ProofGoal(context, target)
        for (evidence in matchingAssumptions(queries, goal, localEvidence(target), execution::spend)) {
            if (accept(evidence)) return true
        }
        if (rules.isEmpty()) return false
        if (ancestors.size >= 24) {
            reachedDepthLimit = true
            return false
        }
        if (target in ancestors) return false

        val next = ancestors + target
        return applications.matches(rules, target).any { application ->
            val prepared = application.start(queries, context, target, execution::spend) ?: return@any false
            solvePremises(prepared, 0, next, accept)
        }
    }

    private fun solvePremises(
        application: InteractiveRuleApplication, index: Int, ancestors: List<LymTerm>, accept: (LymTerm) -> Boolean,
    ): Boolean {
        val premise = application.arguments.getOrNull(index)
            ?: return application.finish(execution::spend)?.let(accept) ?: false
        val domain = checkNotNull(application.domain(premise.slot))
        val found = search(domain, ancestors) { evidence ->
            val updated = application.supply(premise.slot, evidence, execution::spend) ?: return@search false
            solvePremises(updated, index + 1, ancestors, accept)
        }
        if (!found && ancestors.size > remainingDepth) {
            remainingGoal = domain
            remainingDepth = ancestors.size
        }
        return found
    }
}
