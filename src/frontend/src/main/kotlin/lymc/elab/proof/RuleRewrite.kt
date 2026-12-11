package lymc.elab.proof

import java.util.IdentityHashMap
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.withoutInnerBinders
import lymc.elab.TelescopeInference
import lymc.elab.bindersInChild

internal class RewriteRule(
    val type: LymTerm,
    val universeParameters: List<Int>,
    val sourceName: String? = null,
    val reference: (List<CoreLevel>) -> LymTerm,
)

internal open class RewriteRuleFailure(message: String) : RuntimeException(message)

internal class RewriteRuleMismatch(message: String) : RewriteRuleFailure(message)

internal sealed interface RewriteRelation {
    val carrier: LymTerm
    val left: LymTerm
    val right: LymTerm
}

private fun relationIn(term: LymTerm): RewriteRelation? = Equality.read(term) ?: LogicalEquivalence.read(term)

/** Select a rule instance in the actual goal and construct its transport. */
internal fun rewriteByRule(
    queries: CoreTypeQueries,
    context: CoreContext,
    goal: LymTerm,
    rule: RewriteRule,
    direction: RewriteDirection,
    visibleNames: Set<LName>,
    execution: ProofExecution,
): RewrittenGoal {
    execution.spend()
    val parameters = mutableListOf<CoreBinding>()
    var local = context
    var result = rule.type
    while (true) {
        val head = result as? LymTerm.Pi ?: queries.whnf(local, result) as? LymTerm.Pi ?: break
        parameters.add(CoreBinding(head.nameHint, head.domain))
        local = local.extend(head.nameHint, head.domain)
        result = head.codomain
    }
    val relation = relationIn(result) ?: relationIn(queries.whnf(local, result))
        ?: throw RewriteRuleFailure("requires an equality or Iff proof or a rule that concludes one")
    fun rewrite(view: RewriteRelation, evidence: LymTerm): RewrittenGoal? = when (view) {
        is Equality -> rewriteEqualityGoal(queries, context, goal, view, evidence, direction, visibleNames)
        is LogicalEquivalence -> rewriteLogicalGoal(queries, context, goal, view, evidence, direction, visibleNames)
    }
    fun noMatch(): Nothing = throw RewriteRuleMismatch(when (relation) {
        is Equality -> "pattern did not match the goal"
        is LogicalEquivalence -> "Iff pattern did not match a supported logical position; arbitrary Prop arguments require an equality"
    })
    if (parameters.isEmpty() && rule.universeParameters.isEmpty()) {
        return rewrite(relation, rule.reference(emptyList())) ?: noMatch()
    }

    val arity = parameters.size
    var unresolved: String? = null
    fun attempt(view: RewriteRelation, target: LymTerm): RewrittenGoal? {
        val pattern = if (direction == RewriteDirection.FORWARD) view.left else view.right
        for (occurrence in target.outerOccurrences()) {
            execution.spend()
            val inference = TelescopeInference(arity, rule.universeParameters)
            if (!inference.match(pattern, occurrence, arity)) continue
            val type = queries.infer(context, occurrence)
            inference.match(view.carrier, type, arity)
            inference.match(view.carrier, queries.whnf(context, type), arity)
            if (view is Equality) {
                val sort = queries.whnf(context, queries.infer(context, type)) as LymTerm.Sort
                inference.matchLevel(view.level, sort.level)
            }
            for (i in parameters.indices.reversed()) {
                val value = inference.arguments[i] ?: continue
                val actual = queries.infer(context, value)
                inference.match(parameters[i].type, actual, i)
                inference.match(parameters[i].type, queries.whnf(context, actual), i)
            }
            val missing = inference.arguments.indexOfFirst { it == null }
            if (missing >= 0) {
                val name = parameters[missing].nameHint ?: "#${missing + 1}"
                unresolved = unresolved ?: "left parameter '$name' unsolved; provide the argument explicitly"
                continue
            }
            val universes = rule.universeParameters.mapNotNull(inference.levels::get)
            if (universes.size != rule.universeParameters.size) {
                unresolved = unresolved ?: "left a universe argument unsolved"
                continue
            }
            val arguments = inference.arguments.filterNotNull()
            val carrier = view.carrier.instantiateLevels(inference.levels).instantiateArguments(arguments)
            if (!queries.isTypeDefEq(context, carrier, type)) continue
            val evidence = arguments.fold(rule.reference(universes), LymTerm::App)
            val checkedType = queries.infer(context, evidence)
            val checked = relationIn(checkedType) ?: checkNotNull(relationIn(queries.whnf(context, checkedType)))
            rewrite(checked, evidence)?.let { return it }
        }
        return null
    }

    attempt(relation, goal)?.let { return it }
    val normalGoal = queries.normalizeType(context, goal)
    if (normalGoal != goal) attempt(relation, normalGoal)?.let { return it }
    val normalRule = relationIn(queries.normalizeType(local, result))
    if (normalRule != null && normalRule != relation) {
        attempt(normalRule, goal)?.let { return it }
        if (normalGoal != goal) attempt(normalRule, normalGoal)?.let { return it }
    }
    unresolved?.let { throw RewriteRuleFailure(it) }
    noMatch()
}

private data class ScopedOccurrence(val term: LymTerm, val depth: Int)

/** A rule in the outer scope cannot consume a variable introduced inside the goal. */
private fun LymTerm.outerOccurrences(): Sequence<LymTerm> = sequence {
    val pending = ArrayDeque<ScopedOccurrence>()
    val visited = IdentityHashMap<LymTerm, MutableSet<Int>>()
    pending.addLast(ScopedOccurrence(this@outerOccurrences, 0))
    while (pending.isNotEmpty()) {
        val (term, depth) = pending.removeLast()
        val scope = if (term.maxLooseBVarIndex < 0) 0 else depth
        if (!visited.getOrPut(term) { mutableSetOf() }.add(scope)) continue
        term.withoutInnerBinders(depth)?.let { yield(it) }
        for (i in term.childCount - 1 downTo 0) {
            pending.addLast(ScopedOccurrence(checkNotNull(term.childAt(i)), depth + term.bindersInChild(i)))
        }
    }
}
