package lymc.elab.proof

import kotlinx.collections.immutable.PersistentList
import kotlinx.collections.immutable.toPersistentList
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.PROP_SORT_LEVEL
import lymc.core.bound
import lymc.core.dataUniverse
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.normalize
import lymc.core.outerBinders
import lymc.core.weaken
import lymc.elab.BoundPatternScope
import lymc.elab.LevelRelation
import lymc.elab.TelescopeInference
import lymc.elab.specializeTelescope

internal data class RulePreview(
    val inferred: List<LymTerm>, val missing: List<Requirement>, val unresolvedUniverses: Int,
    val dependencies: List<Dependency>,
) {
    data class Requirement(val name: String, val domain: LymTerm, val extraBindings: Int, val kind: Kind)
    data class Dependency(val position: Int, val prerequisite: Int)
    enum class Kind { ARGUMENT, PREMISE, UNKNOWN }
}

internal data class RulePremise(val slot: Int)

internal class MatchedRule(val groupPosition: Int, val memberPosition: Int, val reference: LymTerm, val preview: RulePreview)

internal fun CoreTypeQueries.theoremRule(name: LName): RewriteRule {
    val theorem = environment.lookup(name)?.takeIf { it.kind.theorem }
        ?: throw CoreKernelException("rule group member '$name' is not a checked theorem")
    return RewriteRule(theorem.type, theorem.universeParameters, name.value) { levels -> LymTerm.Const(name, levels) }
}

internal fun <T> CoreTypeQueries.withRuleNormalizationBudget(action: () -> T): T =
    withNormalizationBudget(65_536, 262_144, action)

/** Only earlier slots of this telescope can block a goal. Enclosing locals are already bound. */
private class RuleDomain(val arity: Int, val type: LymTerm) {
    private val reads = type.outerBinders()
    val dependencies = reads.filter { it < arity }.map { arity - 1 - it }

    fun at(actual: List<LymTerm?>): LymTerm? =
        if (dependencies.any { actual[it] == null }) null
        else type.specializeTelescope(arity, actual::get, reads::contains)
}

/** One rule application can remain open while its independent premises are selected in any order. */
internal class InteractiveRuleApplication private constructor(
    private val rule: CheckedRule,
    private val actual: PersistentList<LymTerm?>,
    private val awaitingInferred: List<Int>,
) {
    private class CheckedRule(
        val queries: CoreTypeQueries, val context: CoreContext, val target: LymTerm, val head: LymTerm,
        val result: LymTerm, val domains: List<RuleDomain>, val premises: List<RulePremise>, val inferred: List<LymTerm?>,
    )

    val arguments: List<RulePremise> get() = rule.premises

    fun domain(slot: Int): LymTerm? = rule.domains[slot].at(actual)

    /** The goal runner has checked the evidence against this slot's instantiated domain. */
    fun supply(slot: Int, evidence: LymTerm, charge: () -> Unit): InteractiveRuleApplication? {
        check(rule.inferred[slot] == null && actual[slot] == null) { "proof rule argument $slot is not an open premise" }
        return InteractiveRuleApplication(rule, actual.set(slot, evidence), awaitingInferred).promoteInferred(slot, charge)
    }

    private fun promoteInferred(after: Int, charge: () -> Unit): InteractiveRuleApplication? {
        if (awaitingInferred.isEmpty()) return this
        return rule.queries.withRuleNormalizationBudget {
            var ready = actual
            val waiting = ArrayList<Int>()
            for (slot in awaitingInferred) {
                charge()
                val expected = if (slot > after) rule.domains[slot].at(ready) else null
                if (expected == null) {
                    waiting.add(slot)
                } else {
                    val value = checkNotNull(rule.inferred[slot])
                    if (!rule.queries.fits(rule.context, value, expected)) return@withRuleNormalizationBudget null
                    ready = ready.set(slot, value)
                }
            }
            InteractiveRuleApplication(rule, ready, waiting)
        }
    }

    fun finish(charge: () -> Unit): LymTerm? = rule.queries.withRuleNormalizationBudget {
        val values = ArrayList<LymTerm>(actual.size)
        var term = rule.head
        for ((slot, entry) in actual.withIndex()) {
            charge()
            val value = checkNotNull(entry) { "proof rule argument $slot is still open" }
            values.add(value)
            term = LymTerm.App(term, value)
        }
        term.takeIf { rule.queries.isTypeDefEq(rule.context, rule.result.instantiateArguments(values), rule.target) }
    }

    companion object {
        fun start(
            queries: CoreTypeQueries, context: CoreContext, target: LymTerm, head: LymTerm, result: LymTerm,
            parameters: List<CoreBinding>, inferred: List<LymTerm?>, levels: Map<Int, CoreLevel>, charge: () -> Unit,
        ): InteractiveRuleApplication? {
            val domains = ArrayList<RuleDomain>(parameters.size)
            val premises = ArrayList<RulePremise>()
            val awaitingInferred = ArrayList<Int>()
            for ((slot, parameter) in parameters.withIndex()) {
                charge()
                domains.add(RuleDomain(slot, parameter.type.instantiateLevels(levels)))
                if (inferred[slot] == null) premises.add(RulePremise(slot)) else awaitingInferred.add(slot)
            }
            val rule = CheckedRule(queries, context, target, head, result.instantiateLevels(levels), domains, premises, inferred)
            return InteractiveRuleApplication(rule, List<LymTerm?>(parameters.size) { null }.toPersistentList(), awaitingInferred)
                .promoteInferred(after = -1, charge = charge)
        }
    }
}

private fun CoreTypeQueries.fits(context: CoreContext, evidence: LymTerm, expected: LymTerm): Boolean = try {
    checkTerm(context, evidence, expected)
    true
} catch (error: CoreKernelException) {
    if (error.missingDeclaration != null) throw error
    false
}

/** A formula match leaves the unknown arguments in the rule's checked telescope. */
internal class RuleApplication(
    private val source: RewriteRule,
    private val parameters: List<CoreBinding>,
    private val result: LymTerm,
    private val arguments: List<LymTerm?>,
    private val levels: Map<Int, CoreLevel>,
) {
    val unresolvedUniverses: Int get() = source.universeParameters.count { it !in levels }

    fun reference(): LymTerm? {
        val universes = source.universeParameters.map { levels[it] ?: return null }
        return source.reference(universes)
    }

    /** Earlier values are the actual arguments, in the scope where this domain is needed. */
    private fun domain(index: Int, earlier: List<LymTerm>, extraBindings: Int = 0): LymTerm =
        parameters[index].type.weaken(extraBindings, under = index).instantiateLevels(levels).instantiateArguments(earlier)

    private fun conclusion(actual: List<LymTerm>): LymTerm =
        result.instantiateLevels(levels).instantiateArguments(actual)

    fun start(
        queries: CoreTypeQueries, context: CoreContext, target: LymTerm, charge: () -> Unit,
    ): InteractiveRuleApplication? {
        val head = reference() ?: return null
        return InteractiveRuleApplication.start(queries, context, target, head, result, parameters, arguments, levels, charge)
    }

    fun checkedArguments(
        queries: CoreTypeQueries, context: CoreContext, target: LymTerm, charge: () -> Unit,
    ): List<LymTerm>? {
        val actual = completeArguments(queries, context, charge) { _, _ -> null } ?: return null
        return actual.takeIf { queries.isTypeDefEq(context, conclusion(it), target) }
    }

    /** A structural match alone cannot authorize using an argument in a later dependent domain. */
    fun completeArguments(
        queries: CoreTypeQueries, context: CoreContext, charge: () -> Unit,
        supplyChecked: (Int, LymTerm) -> LymTerm?,
    ): List<LymTerm>? {
        if (unresolvedUniverses != 0) return null
        val actual = ArrayList<LymTerm>(parameters.size)
        for ((index, argument) in arguments.withIndex()) {
            charge()
            val expected = domain(index, actual)
            if (argument == null) {
                actual.add(supplyChecked(index, expected) ?: return null)
            } else {
                if (!queries.fits(context, argument, expected)) return null
                actual.add(argument)
            }
        }
        return actual
    }

    /** Inferred slots have no goal number but wait for their own domains to become ready. */
    private fun dependencies(charge: () -> Unit): List<RulePreview.Dependency> = buildList {
        val blockedBy = ArrayList<Set<Int>>(parameters.size)
        var position = 0
        for ((slot, binding) in parameters.withIndex()) {
            charge()
            val prerequisites = sortedSetOf<Int>()
            if (position != 0) for (earlier in RuleDomain(slot, binding.type).dependencies) {
                charge()
                for (parent in blockedBy[earlier]) {
                    charge()
                    prerequisites.add(parent)
                }
            }
            if (arguments[slot] == null) {
                position++
                for (parent in prerequisites) add(RulePreview.Dependency(position, parent))
                blockedBy.add(setOf(position))
            } else blockedBy.add(prerequisites)
        }
    }

    /** Temporary binders carry types for preview only. They never become tactic references. */
    fun preview(
        queries: CoreTypeQueries, context: CoreContext, target: LymTerm, charge: () -> Unit, withDependencies: Boolean,
    ): RulePreview? {
        val missing = ArrayList<RulePreview.Requirement>()
        val earlier = ArrayList<LymTerm>(parameters.size)
        var local = context
        for ((index, binding) in parameters.withIndex()) {
            charge()
            val extra = local.size - context.size
            val expected = domain(index, earlier, extra)
            val inferred = arguments[index]
            if (inferred != null) {
                val actual = inferred.weaken(extra)
                if (queries.fits(local, actual, expected)) {
                    earlier.add(actual)
                    continue
                }
                if (extra == 0) return null
            } else {
                val sort = (queries.whnf(local, queries.infer(local, expected)) as? LymTerm.Sort)?.level?.normalize()
                val kind = when {
                    sort == PROP_SORT_LEVEL -> RulePreview.Kind.PREMISE
                    sort?.dataUniverse() != null -> RulePreview.Kind.ARGUMENT
                    else -> RulePreview.Kind.UNKNOWN
                }
                missing.add(RulePreview.Requirement(binding.nameHint ?: "_", expected, extra, kind))
            }
            local = local.extend(binding.nameHint, expected)
            for (position in earlier.indices) earlier[position] = earlier[position].weaken(1)
            earlier.add(bound(0))
        }
        if (missing.isEmpty() && !queries.isTypeDefEq(context, conclusion(earlier), target)) return null
        val edges = if (withDependencies && missing.size > 1) dependencies(charge) else emptyList()
        return RulePreview(arguments.filterNotNull(), missing, unresolvedUniverses, edges)
    }
}

/** Shared rule matching for application and proof search. */
internal class RuleApplicationMatcher(
    private val queries: CoreTypeQueries,
    private val context: CoreContext,
    private val charge: () -> Unit,
) {
    private enum class Shape {
        WRITTEN, HEAD, NORMAL;

        fun expose(queries: CoreTypeQueries, context: CoreContext, type: LymTerm): LymTerm = when (this) {
            WRITTEN -> type
            HEAD -> queries.whnf(context, type)
            NORMAL -> queries.normalizeType(context, type)
        }
    }

    internal class Prefix(val conclusion: LymTerm, val context: CoreContext)
    internal class Opened(val source: RewriteRule, val parameters: List<CoreBinding>, val prefixes: List<Prefix>)
    private data class Candidate(
        val rule: Opened, val count: Int, val arguments: List<LymTerm?>, val levels: Map<Int, CoreLevel>,
    )

    private val exposed = mutableMapOf<Pair<Prefix, Shape>, LymTerm>()

    /** Retry at most once with functions learned from the very same occurrence.
     * In particular a failed attempt cannot seed another member or rewrite site. */
    fun matchOccurrence(count: Int, rule: RewriteRule, pattern: LymTerm, actual: LymTerm): TelescopeInference? {
        fun attempt(scope: BoundPatternScope): TelescopeInference? {
            val inference = TelescopeInference(count, rule.universeParameters, charge, boundPatterns = scope)
            return inference.takeIf { it.match(pattern, actual, count) }
        }
        val scope = BoundPatternScope(charge)
        return attempt(scope) ?: scope.retry()?.let(::attempt)
    }

    fun open(rule: RewriteRule): Opened {
        var local = context
        var type = rule.type
        val parameters = mutableListOf<CoreBinding>()
        val prefixes = mutableListOf<Prefix>()
        while (true) {
            charge()
            prefixes += Prefix(type, local)
            val binder = type as? LymTerm.Pi ?: queries.whnf(local, type) as? LymTerm.Pi ?: break
            val binding = CoreBinding(binder.nameHint, binder.domain)
            parameters += binding
            local = local.extend(binding.nameHint, binding.type)
            type = binder.codomain
        }
        return Opened(rule, parameters, prefixes)
    }

    fun openFamily(template: LymTerm, type: LymTerm): Opened? {
        val opened = open(RewriteRule(type, emptyList()) { template })
        val result = opened.prefixes.last()
        if (queries.whnf(result.context, result.conclusion) !is LymTerm.Sort) return null
        val arity = opened.parameters.size
        var applied = template.weaken(arity)
        for (index in arity - 1 downTo 0) {
            charge()
            applied = LymTerm.App(applied, bound(index))
        }
        return Opened(opened.source, opened.parameters, opened.prefixes.dropLast(1) + Prefix(applied, result.context))
    }

    fun match(rule: RewriteRule, target: LymTerm): RuleApplication? =
        matches(listOf(open(rule)), target, full = true).firstOrNull { it.unresolvedUniverses == 0 }

    /** Retain the source order even when matching a later member requires less unfolding. */
    fun matchRules(groups: List<List<LName>>, target: LymTerm): List<MatchedRule> = buildList {
        val seen = hashSetOf<LName>()
        for ((group, members) in groups.withIndex()) for ((member, name) in members.withIndex()) {
            charge()
            if (!seen.add(name)) continue
            val application = match(queries.theoremRule(name), target) ?: continue
            val preview = application.preview(queries, context, target, charge, withDependencies = true) ?: continue
            add(MatchedRule(group + 1, member + 1, checkNotNull(application.reference()), preview))
        }
    }

    /** Authored prefix arguments are checked before formula matching starts. */
    fun match(evidence: LymTerm, target: LymTerm, explicit: List<LymTerm>, checkedType: LymTerm? = null): RuleApplication? {
        val applied = explicit.fold(evidence, LymTerm::App)
        val type = try {
            if (explicit.isEmpty() && checkedType != null) checkedType else queries.infer(context, applied)
        } catch (failure: CoreKernelException) {
            if (failure.missingDeclaration != null) throw failure
            return null
        }
        return match(RewriteRule(type, emptyList()) { applied }, target)
    }

    /** Search can also use a rule prefix when the requested result is itself a function. */
    fun matches(rules: List<Opened>, target: LymTerm, full: Boolean = false): Sequence<RuleApplication> = sequence {
        val attempted = mutableSetOf<Candidate>()
        for (shape in Shape.entries) {
            val targetShape = shape.expose(queries, context, target)
            for (rule in rules) {
                val counts = if (full) rule.parameters.size..rule.parameters.size else rule.prefixes.indices
                for (count in counts) {
                    charge()
                    val prefix = rule.prefixes[count]
                    val pattern = exposed.getOrPut(prefix to shape) { shape.expose(queries, prefix.context, prefix.conclusion) }
                    val inference = matchOccurrence(count, rule.source, pattern, targetShape) ?: continue
                    constrainKnownArguments(rule.parameters, count, inference)
                    val candidate = Candidate(rule, count, inference.arguments.toList(), inference.levels.toMap())
                    if (attempted.add(candidate)) {
                        yield(RuleApplication(rule.source, rule.parameters.take(count), prefix.conclusion, candidate.arguments, candidate.levels))
                    }
                }
            }
        }
    }

    fun constrainKnownArguments(parameters: List<CoreBinding>, count: Int, inference: TelescopeInference) {
        for (index in count - 1 downTo 0) {
            val known = inference.arguments[index] ?: continue
            val actual = queries.infer(context, known)
            val expected = parameters[index].type
            if (!inference.match(expected, actual, index, sort = LevelRelation.AT_LEAST)) {
                val reduced = queries.whnf(context, actual)
                if (reduced != actual) inference.match(expected, reduced, index, sort = LevelRelation.AT_LEAST)
            }
        }
        inference.inferArgumentSorts()
    }
}
