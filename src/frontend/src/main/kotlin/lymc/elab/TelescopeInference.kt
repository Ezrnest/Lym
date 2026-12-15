package lymc.elab

import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.universeParameterIds
import lymc.core.max
import lymc.core.normalize
import lymc.core.parameterIds
import lymc.core.substituteParams
import lymc.core.usesOuterBinder
import lymc.core.withoutInnerBinders

/** Collect candidate substitutions without putting solver variables in a core term. */
internal class TelescopeInference(
    argumentCount: Int,
    private val universeParameters: List<Int>,
    private val charge: (() -> Unit)? = null,
    private val environment: LymEnvironment? = null,
    private val boundPatterns: BoundPatternScope? = null,
    private val inferable: (Int) -> Boolean = { true },
) {
    val arguments = arrayOfNulls<LymTerm>(argumentCount)
    val levels = mutableMapOf<Int, CoreLevel>()

    private var constraints = emptyList<UniverseConstraint>()
    // Only multi-level calls can retain a direct solution alongside a missing slot.
    // These sources explain the other side of a conflict without adding solver work.
    private var direct: MutableMap<Int, UniverseConstraint>? = null

    /** Specialize a domain when every argument it reads is known. */
    fun specialize(pattern: LymTerm, arity: Int): LymTerm? = pattern.specializeTelescope(arity, arguments::get)

    fun knownInput(pattern: LymTerm, arity: Int): LymTerm? {
        if (pattern.universeParameterIds().any { it in universeParameters && it !in levels }) return null
        return specialize(pattern.instantiateLevels(levels), arity)
    }

    fun knownLevel(pattern: CoreLevel): CoreLevel? =
        if (pattern.parameterIds().any { it in universeParameters && it !in levels }) null
        else pattern.substituteParams(levels)

    /**
     * The pattern has [arity] additional telescope binders. Matching arguments at a rigid
     * head can still constrain an ordinary application when one argument mismatches.
     * Learning the head itself requires a match for the entire application.
     * Rule matching uses the result to require a consistent structural occurrence.
     */
    fun match(
        pattern: LymTerm, actual: LymTerm, arity: Int, depth: Int = 0, sort: LevelRelation = LevelRelation.EQUAL,
        source: Int = arity, head: Boolean = false,
    ): Boolean {
        charge?.invoke()
        when (pattern) {
            is LymTerm.BVar -> {
                if (pattern.index < depth) return pattern == actual
                val slot = pattern.telescopeSlot(arity, depth)
                if (slot < 0) return actual is LymTerm.BVar && actual.index == pattern.index - arity
                val value = actual.withoutInnerBinders(depth) ?: return false
                if (!head && boundPatterns != null && inferable(slot)) boundPatterns.direct(slot, value)
                val recorded = arguments[slot]
                if (recorded != null) return recorded == value
                if (!inferable(slot)) return false
                arguments[slot] = value
                return true
            }
            is LymTerm.Sort -> return actual is LymTerm.Sort && matchSort(pattern.level, sort, actual.level, source)
            is LymTerm.Const -> {
                if (actual !is LymTerm.Const || pattern.name != actual.name || pattern.levels.size != actual.levels.size) {
                    return false
                }
                var compatible = true
                for (i in pattern.levels.indices) {
                    compatible = matchLevel(pattern.levels[i], actual.levels[i], pattern.name, source, i) && compatible
                }
                return compatible
            }
            is LymTerm.Literal -> return pattern == actual
            is LymTerm.Proj -> if (actual !is LymTerm.Proj ||
                pattern.structureName != actual.structureName || pattern.fieldName != actual.fieldName) return false
            is LymTerm.App -> {
                // Expose only the layer demanded by a rigid constructor pattern.
                // The predecessor stays compact, even for an enormous index.
                if (pattern.function is LymTerm.Const && actual is LymTerm.Literal) {
                    val literal = actual.value as? CoreLiteral.NatValue ?: return false
                    val layer = environment?.naturalConstructorForm(literal) as? LymTerm.App ?: return false
                    if (pattern.function != layer.function) return false
                    return match(pattern.argument, layer.argument, arity, depth, source = source)
                }
                if (actual !is LymTerm.App && boundPatterns == null) return false
                val (formalHead, formalArguments) = applicationSpine(pattern)
                if (boundPatterns != null && formalHead is LymTerm.BVar && formalHead.index >= depth) {
                    val slot = formalHead.telescopeSlot(arity, depth)
                    if (slot >= 0 && inferable(slot)) {
                        val function = boundPatterns.solution(slot)
                        if (function != null) {
                            if (arguments[slot] != null && arguments[slot] != function) return false
                            val inputs = boundPatterns.inputs(function, formalArguments.size, depth, actual) ?: return false
                            arguments[slot] = function
                            var compatible = true
                            for (i in inputs.indices) {
                                val input = inputs[i] ?: continue
                                compatible = match(formalArguments[i], input, arity, depth, source = source) && compatible
                            }
                            return compatible
                        }
                        val candidate = if (depth > 0) boundPatterns.candidate(depth, formalArguments, actual) else null
                        boundPatterns.application(slot, candidate)
                        if (candidate != null) {
                            val previous = arguments[slot]
                            if (previous != null) return previous == candidate
                            arguments[slot] = candidate
                            return true
                        }
                    }
                }
                if (actual !is LymTerm.App) return false
                val (actualHead, actualArguments) = applicationSpine(actual)
                if (formalArguments.size != actualArguments.size) return false
                val variable = (formalHead as? LymTerm.BVar)?.takeIf { it.index >= depth }
                    ?.telescopeSlot(arity, depth)?.takeIf { it >= 0 }
                val tentativeHead = variable?.takeIf { arguments[it] == null }
                // Only arguments to the same head describe corresponding telescope slots.
                if (!match(formalHead, actualHead, arity, depth, source = source, head = true)) return false
                val previousArguments = tentativeHead?.let { slot -> arguments.copyOf().also { it[slot] = null } }
                val previousLevels = tentativeHead?.let { levels.keys.toSet() }
                val previousConstraints = constraints
                fun matchInputs(): Boolean {
                    var compatible = true
                    for (i in formalArguments.indices) {
                        compatible = match(formalArguments[i], actualArguments[i], arity, depth, source = source) && compatible
                    }
                    return compatible
                }
                val compatible = if (boundPatterns != null && variable != null) boundPatterns.underTentativeHead(::matchInputs)
                    else matchInputs()
                if (!compatible && previousArguments != null) {
                    previousArguments.copyInto(arguments)
                    levels.keys.retainAll(checkNotNull(previousLevels))
                    direct?.keys?.retainAll(previousLevels)
                    constraints = previousConstraints
                }
                return compatible
            }
            is LymTerm.Pi -> if (actual !is LymTerm.Pi) return false
            is LymTerm.Lam -> if (actual !is LymTerm.Lam) return false
            is LymTerm.Let -> if (actual !is LymTerm.Let) return false
        }
        var compatible = true
        pattern.forEachChildIndexed { position, _, child ->
            val innerDepth = depth + pattern.bindersInChild(position)
            // The kernel admits cumulative sorts at the result of a Pi, never in the domain.
            val childSort = if (pattern is LymTerm.Pi && position == 1) sort else LevelRelation.EQUAL
            val counterpart = checkNotNull(actual.childAt(position))
            val matched = if (boundPatterns == null || innerDepth == depth) {
                match(child, counterpart, arity, innerDepth, childSort, source)
            } else boundPatterns.under(actual) {
                match(child, counterpart, arity, innerDepth, childSort, source)
            }
            compatible = matched && compatible
        }
        return compatible
    }

    private fun LymTerm.BVar.telescopeSlot(arity: Int, depth: Int): Int = arity - 1 - (index - depth)

    private fun matchSort(pattern: CoreLevel, relation: LevelRelation, actual: CoreLevel, source: Int): Boolean =
        if (relation == LevelRelation.EQUAL) matchLevel(pattern, actual, source = source)
        else constrain(pattern, relation, actual, null, source, 0)

    /** Use the inferred sorts of supplied types only after rigid family equalities have had
     * a chance to select a larger instance. A compound maximum has no principal inverse. */
    fun argumentSorts(): Map<Int, CoreLevel> {
        if (constraints.isEmpty() || universeParameters.all { it in levels }) return emptyMap()
        val candidates = mutableMapOf<Int, CoreLevel>()
        for (constraint in constraints) {
            if (constraint.relation != LevelRelation.AT_LEAST) continue
            var pattern = constraint.pattern
            var value = constraint.actual.normalize()
            while (pattern is CoreLevel.Succ) {
                value = value.exactPredecessor() ?: break
                pattern = pattern.level
            }
            if (pattern is CoreLevel.Param && pattern.id !in levels) {
                val id = pattern.id
                candidates[id] = candidates[id]?.max(value) ?: value
            }
        }
        if (candidates.isEmpty() || constraints.none { it.family != null }) return candidates
        // A direct sort can also occur in a family equation. Keep its principal
        // instance only if it satisfies that equation together with the other inputs.
        val proposed = levels + candidates
        for (constraint in constraints) {
            if (constraint.family == null) continue
            val ids = constraint.pattern.parameterIds()
            if (ids.any { it !in proposed } || !constraint.relation.holds(constraint.pattern.substituteParams(proposed), constraint.actual)) {
                candidates.keys.removeAll(ids)
            }
        }
        return candidates
    }

    fun inferArgumentSorts(): Boolean {
        val inferred = argumentSorts()
        if (inferred.isEmpty()) return false
        levels.putAll(inferred)
        return true
    }

    fun matchLevel(
        pattern: CoreLevel, actual: CoreLevel, head: LName? = null, source: Int = arguments.size, component: Int = 0,
    ): Boolean {
        return when (pattern) {
            is CoreLevel.Param -> {
                if (pattern.id !in universeParameters) return pattern.equivalentTo(actual)
                levels.putIfAbsent(pattern.id, actual)?.let { return it.equivalentTo(actual) }
                if (environment != null && universeParameters.size > 1) {
                    val origins = direct ?: mutableMapOf<Int, UniverseConstraint>().also { direct = it }
                    origins[pattern.id] = UniverseConstraint(pattern, LevelRelation.EQUAL, actual, head, source, component)
                }
                conflict() == null
            }
            is CoreLevel.Succ -> actual.normalize().exactPredecessor()?.let { matchLevel(pattern.level, it, head, source, component) }
                ?: pattern.equivalentTo(actual)
            is CoreLevel.Max, is CoreLevel.IMax -> {
                // In ordinary calls a projection or definition can discard its levels.
                // A proof occurrence requires the same declaration instance as written,
                // then retries after unfolding. Neither mode pairs operands by position.
                if (environment != null && head != null && environment.lookupInductive(head) == null) {
                    knownLevel(pattern)?.equivalentTo(actual) == true
                } else constrain(pattern, LevelRelation.EQUAL, actual, head, source, component)
            }
            is CoreLevel.Fixed -> pattern.equivalentTo(actual)
        }
    }

    private fun constrain(
        pattern: CoreLevel, relation: LevelRelation, actual: CoreLevel, family: LName?, source: Int, component: Int,
    ): Boolean {
        if (pattern.maxParameterId < 0) return relation.holds(pattern, actual)
        if (pattern.isResolved(universeParameters, levels)) {
            return relation.holds(pattern.substituteParams(levels), actual)
        }
        val constraint = UniverseConstraint(pattern, relation, actual, family, source, component)
        if (constraint !in constraints) constraints += constraint
        return conflict() == null
    }

    private fun conflict(): UniverseConstraint? =
        if (constraints.isEmpty()) null else UniversePropagation(universeParameters, levels).conflict(constraints)

    fun unresolvedUniverse(
        callee: String, callerName: (Int) -> String = { "u$it" },
        describeArgument: (Int) -> String = { "argument ${it + 1}" },
    ): String = describeUniverseFailure(callee, universeParameters, levels, conflict(), constraints, direct.orEmpty(),
        arguments.size, describeArgument, callerName)
}

/** A missing binder may only be removed when the term does not read it. */
internal fun LymTerm.specializeTelescope(
    arity: Int, argument: (Int) -> LymTerm?, reads: (Int) -> Boolean = { usesOuterBinder(it) },
): LymTerm? {
    if (maxLooseBVarIndex < 0) return this
    val supplied = List(arity) { slot ->
        val index = arity - 1 - slot
        argument(slot) ?: if (reads(index)) return null else bound(index)
    }
    return instantiateArguments(supplied)
}

internal fun LymTerm.bindersInChild(position: Int): Int = when (this) {
    is LymTerm.Pi, is LymTerm.Lam -> if (position == 1) 1 else 0
    is LymTerm.Let -> if (position == 2) 1 else 0
    else -> 0
}
