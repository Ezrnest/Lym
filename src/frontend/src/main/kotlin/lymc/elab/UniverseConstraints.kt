package lymc.elab

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.PROP_SORT_LEVEL
import lymc.core.dataUniverse
import lymc.core.equivalentTo
import lymc.core.leq
import lymc.core.level
import lymc.core.max
import lymc.core.parameterIds
import lymc.core.parametersRequiredForZero
import lymc.core.renderDiagnostic
import lymc.core.substituteParams
import lymc.core.universeParam

/** dataUniverse is an upper bound. Only invert a successor when the bound is exact for every
 * instantiation, e.g. max(1, u + 1) but not max(1, u). Caller parameters are rigid here. */
internal fun CoreLevel.exactPredecessor(): CoreLevel? = when (this) {
    is CoreLevel.Succ -> level
    is CoreLevel.Fixed, is CoreLevel.Param -> dataUniverse()
    is CoreLevel.Max, is CoreLevel.IMax -> dataUniverse()?.takeIf { CoreLevel.Succ(it).equivalentTo(this) }
}

/** Relation of the declaration's pattern to a rigid level in the caller's scope. */
internal enum class LevelRelation(val symbol: String) {
    EQUAL("="), AT_LEAST(">="), AT_MOST("<=");

    fun holds(value: CoreLevel, actual: CoreLevel): Boolean = when (this) {
        EQUAL -> value.equivalentTo(actual)
        AT_LEAST -> actual.leq(value)
        AT_MOST -> value.leq(actual)
    }
}

internal data class UniverseConstraint(
    val pattern: CoreLevel, val relation: LevelRelation, val actual: CoreLevel, val family: LName?,
    val argument: Int, val component: Int,
)

/** Source positions are declaration slots, even for named or deferred arguments. The last
 * position belongs to the expected result. Render only constraints relevant to this failure. */
internal fun describeUniverseFailure(
    callee: String, parameters: List<Int>, levels: Map<Int, CoreLevel>,
    conflict: UniverseConstraint?, constraints: List<UniverseConstraint>, direct: Map<Int, UniverseConstraint>,
    argumentCount: Int, describeArgument: (Int) -> String, callerName: (Int) -> String,
): String {
    val missing = parameters.filter { it !in levels }
    val prefix = if (conflict != null) "incompatible universe arguments for '$callee'"
    else "unresolved universe for '$callee': specify explicit universe arguments (missing positions " +
        missing.joinToString { (parameters.indexOf(it) + 1).toString() } + ")"
    val primary = conflict ?: constraints.firstOrNull { it.pattern.parameterIds().any(missing::contains) }
        ?: return prefix
    val ids = primary.pattern.parameterIds()
    val related = sequenceOf(primary) + ids.asSequence().mapNotNull(direct::get) +
        constraints.asSequence().filter { it !== primary && it.pattern.parameterIds().any(ids::contains) }
    return prefix + related.take(4).joinToString(prefix = "\n  ", separator = "\n  ") { entry ->
        val source = if (entry.argument == argumentCount) "expected result" else describeArgument(entry.argument)
        val subject = entry.family?.let {
            val name = it.sourceDeclarationSpelling().removeSuffix(".\$accessor")
            "$name level ${entry.component + 1}"
        } ?: "Sort"
        val formal = entry.pattern.renderDiagnostic { id ->
            val index = parameters.indexOf(id)
            if (index >= 0) "?${index + 1}" else callerName(id)
        }
        "$source ($subject) requires $formal ${entry.relation.symbol} ${entry.actual.renderDiagnostic(callerName)}"
    }
}

/** Stop at the first unsolved parameter without collecting a set for each subexpression. */
internal fun CoreLevel.isResolved(parameters: List<Int>, levels: Map<Int, CoreLevel>): Boolean = when (this) {
    is CoreLevel.Fixed -> true
    is CoreLevel.Param -> id in levels || id !in parameters
    is CoreLevel.Succ -> level.isResolved(parameters, levels)
    is CoreLevel.Max -> left.isResolved(parameters, levels) && right.isResolved(parameters, levels)
    is CoreLevel.IMax -> left.isResolved(parameters, levels) && right.isResolved(parameters, levels)
}

/**
 * The caller's level parameters are rigid, even if their numeric ids coincide with the
 * declaration's. Only inspect the pattern for unknowns. Bounds are reconstructed from
 * the current candidate's constraints, so speculative matching only snapshots the
 * equations and the keys of the monotonically growing substitution.
 */
internal class UniversePropagation(
    private val parameters: List<Int>,
    private val levels: MutableMap<Int, CoreLevel>,
) {
    private val lower = mutableMapOf<Int, CoreLevel>()
    private val upper = mutableMapOf<Int, MutableList<CoreLevel>>()
    private var changed = false

    fun conflict(constraints: List<UniverseConstraint>): UniverseConstraint? {
        do {
            changed = false
            for (constraint in constraints) {
                if (!constrain(constraint.pattern, constraint.relation, constraint.actual)) return constraint
            }
        } while (changed)
        return null
    }

    private fun known(pattern: CoreLevel): CoreLevel? =
        if (pattern.isResolved(parameters, levels)) pattern.substituteParams(levels) else null

    private fun bound(id: Int, relation: LevelRelation, actual: CoreLevel): Boolean {
        var minimum = lower[id] ?: PROP_SORT_LEVEL
        val limits = upper.getOrPut(id) { mutableListOf() }
        if (relation != LevelRelation.AT_MOST && !actual.leq(minimum)) {
            minimum = if (minimum.leq(actual)) actual else minimum.max(actual)
            lower[id] = minimum
            changed = true
        }
        if (relation != LevelRelation.AT_LEAST && limits.none { it.leq(actual) }) {
            limits.removeAll { actual.leq(it) }
            limits += actual
            changed = true
        }
        if (limits.any { !minimum.leq(it) }) return false
        if (limits.any { it.leq(minimum) }) {
            levels[id] = minimum
            changed = true
        }
        return true
    }

    private fun minimum(pattern: CoreLevel): CoreLevel = known(pattern) ?:
        pattern.substituteParams(parameters.associateWith { levels[it] ?: lower[it] ?: PROP_SORT_LEVEL })

    // max(x, y) >= a forces y >= a if x < a everywhere a is positive.
    // imax(x + 1, a) <= a tests exactly that implication, including a = 0.
    private fun below(pattern: CoreLevel, actual: CoreLevel): Boolean {
        fun sufficient(limit: CoreLevel) = limit.isAlwaysZero || CoreLevel.IMax(CoreLevel.Succ(limit), actual).leq(actual)
        known(pattern)?.let { return sufficient(it) }
        return when (pattern) {
            is CoreLevel.Param -> upper[pattern.id]?.any(::sufficient) == true
            is CoreLevel.Max -> below(pattern.left, actual) && below(pattern.right, actual)
            is CoreLevel.IMax -> below(pattern.left, actual) && below(pattern.right, actual)
            else -> false
        }
    }

    // imax(x, y) >= a requires y > 0 whenever a > 0. An upper bound on y
    // already rules this out if it can vanish while a is positive.
    private fun canGuard(pattern: CoreLevel, actual: CoreLevel): Boolean {
        fun possible(limit: CoreLevel) = actual.leq(CoreLevel.IMax(actual, limit))
        known(pattern)?.let { return possible(it) }
        return when (pattern) {
            is CoreLevel.Param -> upper[pattern.id]?.all(::possible) != false
            is CoreLevel.IMax -> canGuard(pattern.right, actual)
            else -> true
        }
    }

    private fun constrain(pattern: CoreLevel, relation: LevelRelation, actual: CoreLevel): Boolean {
        known(pattern)?.let { return relation.holds(it, actual) }
        if (pattern is CoreLevel.Param) return bound(pattern.id, relation, actual)
        if (relation == LevelRelation.EQUAL) {
            if (!constrain(pattern, LevelRelation.AT_MOST, actual)) return false
            // imax(x,y) and y have exactly the same zero assignments. A level
            // which can vanish dominates each parameter required for zero:
            // max dominates both operands, imax always dominates its right.
            if (pattern is CoreLevel.IMax && known(pattern.right) == null) {
                val required = actual.parametersRequiredForZero()
                if (!required.isNullOrEmpty()) {
                    val floor = required.fold(PROP_SORT_LEVEL) { base, id -> base.max(universeParam(id)) }
                    if (!constrain(pattern.right, LevelRelation.AT_LEAST, floor)) return false
                }
            }
            return constrain(pattern, LevelRelation.AT_LEAST, actual)
        }
        val atMost = relation == LevelRelation.AT_MOST
        if (!atMost && actual.leq(PROP_SORT_LEVEL)) return true
        return when (pattern) {
            is CoreLevel.Succ -> actual.exactPredecessor()?.let { constrain(pattern.level, relation, it) }
                ?: (!atMost || level(1).leq(actual))
            is CoreLevel.Max -> maximum(pattern.left, pattern.right, relation, actual)
            is CoreLevel.IMax -> {
                // imax(x, y) is zero exactly when y is zero. Its left branch can
                // contribute an unconditional bound only when y is always positive.
                when {
                    known(pattern.right)?.leq(PROP_SORT_LEVEL) == true -> relation.holds(PROP_SORT_LEVEL, actual)
                    atMost && !level(1).leq(minimum(pattern.right)) ->
                        minimum(pattern).leq(actual) && constrain(pattern.right, relation, actual)
                    !atMost && !canGuard(pattern.right, actual) -> false
                    !atMost && level(1).leq(actual) -> constrain(pattern.right, relation, level(1)) &&
                        maximum(pattern.left, pattern.right, relation, actual)
                    else -> maximum(pattern.left, pattern.right, relation, actual)
                }
            }
            is CoreLevel.Fixed, is CoreLevel.Param -> error("atomic universe already handled")
        }
    }

    // At a caller assignment where left = 0, right must reach the entire
    // target. Every level expression is monotone in each caller parameter,
    // so the target with those parameters zeroed is a global lower bound
    // for right. Only read ids from a rigid bound after the scope change.
    private fun requireAtZero(left: CoreLevel, right: CoreLevel, actual: CoreLevel): Boolean {
        val required = left.parametersRequiredForZero() ?: return true
        val zero = mutableMapOf<Int, CoreLevel>()
        for (id in required) {
            val known = levels[id]
            when {
                id !in parameters -> zero[id] = PROP_SORT_LEVEL
                known != null -> {
                    val ids = known.parametersRequiredForZero() ?: return true
                    for (caller in ids) zero[caller] = PROP_SORT_LEVEL
                }
                else -> {
                    val bounds = upper[id] ?: return true
                    // A single cap suffices. For a compound operand use a
                    // joint assignment without enumerating products of bounds.
                    val choices = bounds.mapNotNull { it.parametersRequiredForZero() }
                    if (choices.isEmpty()) return true
                    if (required.size == 1) return choices.all { ids ->
                        constrain(right, LevelRelation.AT_LEAST, actual.substituteParams(ids.associateWith { PROP_SORT_LEVEL }))
                    }
                    for (ids in choices) for (caller in ids) zero[caller] = PROP_SORT_LEVEL
                }
            }
        }
        return constrain(right, LevelRelation.AT_LEAST, actual.substituteParams(zero))
    }

    private fun maximum(left: CoreLevel, right: CoreLevel, relation: LevelRelation, actual: CoreLevel): Boolean =
        when {
            relation == LevelRelation.AT_MOST -> constrain(left, relation, actual) && constrain(right, relation, actual)
            below(left, actual) -> constrain(right, relation, actual)
            below(right, actual) -> constrain(left, relation, actual)
            else -> requireAtZero(left, right, actual) && requireAtZero(right, left, actual)
        }
}
