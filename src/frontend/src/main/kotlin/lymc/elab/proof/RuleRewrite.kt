package lymc.elab.proof

import java.util.IdentityHashMap
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.prop
import lymc.core.renderDiagnostic
import lymc.core.universeParam
import lymc.core.withoutInnerBinders
import lymc.elab.TelescopeInference
import lymc.elab.bindersInChild

internal class RewriteRule(
    val type: LymTerm,
    val universeParameters: List<Int>,
    val sourceName: String? = null,
    val reference: (List<CoreLevel>) -> LymTerm,
) {
    fun identity(): LymTerm = reference(universeParameters.map(::universeParam))
}

internal open class RewriteRuleFailure(message: String) : RuntimeException(message)

internal class RewriteRuleMismatch(message: String) : RewriteRuleFailure(message)

internal class MissingRewritePremise(message: String) : RewriteRuleFailure(message)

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
    prove: ((LymTerm) -> LymTerm?)? = null,
): RewrittenGoal {
    val matcher = RuleApplicationMatcher(queries, context, execution::spend)
    val opened = matcher.open(rule)
    val parameters = opened.parameters
    val local = opened.prefixes.last().context
    val result = opened.prefixes.last().conclusion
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
    var unresolved: RewriteRuleFailure? = null
    fun instantiate(inference: TelescopeInference): List<LymTerm>? {
        val arguments = ArrayList<LymTerm>(arity)
        for ((index, parameter) in parameters.withIndex()) {
            val known = inference.arguments[index]
            if (known != null) {
                arguments.add(known)
                continue
            }
            val name = parameter.nameHint ?: "#${index + 1}"
            val message = "left parameter '$name' unsolved"
            val domain = parameter.type.instantiateLevels(inference.levels).instantiateArguments(arguments)
            // The chosen side must determine all data. Only a genuine proof premise
            // can be obtained by search, in the scope of this particular occurrence.
            if (prove == null || queries.whnf(context, queries.infer(context, domain)) != prop()) {
                unresolved = RewriteRuleFailure("$message; provide the argument explicitly")
                return null
            }
            val evidence = prove(domain)
            if (evidence == null) {
                unresolved = unresolved ?: MissingRewritePremise("$message: no evidence for ${domain.renderDiagnostic()}")
                return null
            }
            arguments.add(evidence)
        }
        return arguments
    }

    fun attempt(view: RewriteRelation, target: LymTerm): RewrittenGoal? {
        val pattern = if (direction == RewriteDirection.FORWARD) view.left else view.right
        for (occurrence in target.outerOccurrences()) {
            execution.spend()
            val inference = TelescopeInference(arity, rule.universeParameters, execution::spend)
            if (!inference.match(pattern, occurrence, arity)) continue
            val type = queries.infer(context, occurrence)
            inference.match(view.carrier, type, arity)
            inference.match(view.carrier, queries.whnf(context, type), arity)
            if (view is Equality) {
                val sort = queries.whnf(context, queries.infer(context, type)) as LymTerm.Sort
                inference.matchLevel(view.level, sort.level)
            }
            matcher.constrainKnownArguments(parameters, arity, inference)
            val universes = rule.universeParameters.mapNotNull(inference.levels::get)
            if (universes.size != rule.universeParameters.size) {
                unresolved = unresolved ?: RewriteRuleFailure("left a universe argument unsolved")
                continue
            }
            val arguments = instantiate(inference) ?: continue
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
    unresolved?.let { throw it }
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
