package lymc.elab

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.leq
import lymc.core.level
import lymc.core.normalize
import lymc.core.parameterIds
import lymc.core.render
import lymc.core.substituteParams
import lymc.core.usesOuterBinder
import lymc.core.withoutInnerBinders

/** Collect candidate substitutions without putting solver variables in a core term. */
internal class TelescopeInference(
    argumentCount: Int,
    private val universeParameters: List<Int>,
    private val charge: (() -> Unit)? = null,
    private val environment: LymEnvironment? = null,
    private val inferable: (Int) -> Boolean = { true },
) {
    val arguments = arrayOfNulls<LymTerm>(argumentCount)
    val levels = mutableMapOf<Int, CoreLevel>()

    private data class FamilyMaximum(val family: LName, val pattern: CoreLevel.Max, val actual: CoreLevel.Fixed)
    private var maxima = emptyList<FamilyMaximum>()

    /** Specialize a domain when every argument it reads is known. */
    fun specialize(pattern: LymTerm, arity: Int): LymTerm? = pattern.specializeTelescope(arity, arguments::get)

    /**
     * The pattern has [arity] additional telescope binders. Matching arguments at a rigid
     * head can still constrain an ordinary application when one argument mismatches.
     * Learning the head itself requires a match for the entire application.
     * Rule matching uses the result to require a consistent structural occurrence.
     */
    fun match(pattern: LymTerm, actual: LymTerm, arity: Int, depth: Int = 0): Boolean {
        charge?.invoke()
        when (pattern) {
            is LymTerm.BVar -> {
                if (pattern.index < depth) return pattern == actual
                val slot = pattern.telescopeSlot(arity, depth)
                if (slot < 0) return actual is LymTerm.BVar && actual.index == pattern.index - arity
                val value = actual.withoutInnerBinders(depth) ?: return false
                val recorded = arguments[slot]
                if (recorded != null) return recorded == value
                if (!inferable(slot)) return false
                arguments[slot] = value
                return true
            }
            is LymTerm.Sort -> return actual is LymTerm.Sort && matchLevel(pattern.level, actual.level)
            is LymTerm.Const -> {
                if (actual !is LymTerm.Const || pattern.name != actual.name || pattern.levels.size != actual.levels.size) {
                    return false
                }
                var compatible = true
                for (i in pattern.levels.indices) compatible = matchLevel(pattern.levels[i], actual.levels[i], pattern.name) && compatible
                return compatible
            }
            is LymTerm.Literal -> return pattern == actual
            is LymTerm.Proj -> if (actual !is LymTerm.Proj ||
                pattern.structureName != actual.structureName || pattern.fieldName != actual.fieldName) return false
            is LymTerm.App -> {
                if (actual !is LymTerm.App) return false
                val (formalHead, formalArguments) = application(pattern)
                val (actualHead, actualArguments) = application(actual)
                if (formalArguments.size != actualArguments.size) return false
                val tentativeHead = (formalHead as? LymTerm.BVar)?.takeIf { it.index >= depth }
                    ?.telescopeSlot(arity, depth)?.takeIf { it >= 0 && arguments[it] == null }
                // Only arguments to the same head describe corresponding telescope slots.
                if (!match(formalHead, actualHead, arity, depth)) return false
                val previousArguments = tentativeHead?.let { slot -> arguments.copyOf().also { it[slot] = null } }
                val previousLevels = tentativeHead?.let { levels.keys.toSet() }
                val previousMaxima = maxima
                var compatible = true
                for (i in formalArguments.indices) {
                    compatible = match(formalArguments[i], actualArguments[i], arity, depth) && compatible
                }
                if (!compatible && previousArguments != null) {
                    previousArguments.copyInto(arguments)
                    levels.keys.retainAll(checkNotNull(previousLevels))
                    maxima = previousMaxima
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
            compatible = match(child, checkNotNull(actual.childAt(position)), arity, innerDepth) && compatible
        }
        return compatible
    }

    private fun LymTerm.BVar.telescopeSlot(arity: Int, depth: Int): Int = arity - 1 - (index - depth)

    private fun application(term: LymTerm.App): Pair<LymTerm, List<LymTerm>> {
        val operands = ArrayList<LymTerm>()
        var head: LymTerm = term
        while (head is LymTerm.App) {
            operands.add(head.argument)
            head = head.function
        }
        return head to operands.asReversed()
    }

    fun matchLevel(pattern: CoreLevel, actual: CoreLevel, head: LName? = null): Boolean = when (pattern) {
        is CoreLevel.Param -> {
            if (pattern.id !in universeParameters) pattern.equivalentTo(actual)
            else levels.putIfAbsent(pattern.id, actual)?.equivalentTo(actual) ?: propagateMaxima()
        }
        is CoreLevel.Succ -> when (val rhs = actual.normalize()) {
            is CoreLevel.Fixed -> rhs.value > 0 && matchLevel(pattern.level, level(rhs.value - 1), head)
            is CoreLevel.Succ -> matchLevel(pattern.level, rhs.level, head)
            else -> pattern.equivalentTo(actual)
        }
        is CoreLevel.Max -> when {
            actual is CoreLevel.Max -> {
                val left = matchLevel(pattern.left, actual.left)
                matchLevel(pattern.right, actual.right) && left
            }
            // Only a rigid family instance requires equality. Sort checking allows cumulativity,
            // and unfolding a transparent alias may discard its level arguments entirely.
            actual is CoreLevel.Fixed && head != null && environment?.lookupInductive(head) != null -> {
                val equation = FamilyMaximum(head, pattern, actual)
                if (equation !in maxima) maxima += equation
                propagateMaxima()
            }
            else -> pattern.equivalentTo(actual)
        }
        is CoreLevel.IMax -> if (actual is CoreLevel.IMax) {
            val left = matchLevel(pattern.left, actual.left)
            matchLevel(pattern.right, actual.right) && left
        } else pattern.equivalentTo(actual)
        is CoreLevel.Fixed -> pattern.equivalentTo(actual)
    }

    /** Revisit delayed equalities only as new parameters become known. Assignments are monotone. */
    private fun propagateMaxima(): Boolean {
        do {
            val before = levels.size
            for (equation in maxima) {
                if (!constrainFixed(equation.pattern, equation.actual)) return false
            }
        } while (levels.size > before)
        return true
    }

    // Substitutions live in the caller's scope. Even if their parameter ids coincide with ours,
    // a substituted level must never be treated as another inference variable.
    private fun known(pattern: CoreLevel): CoreLevel? =
        if (pattern.parameterIds().any { it in universeParameters && it !in levels }) null
        else pattern.substituteParams(levels)

    private fun constrainFixed(pattern: CoreLevel, actual: CoreLevel.Fixed): Boolean {
        known(pattern)?.let { return it.equivalentTo(actual) }
        return when (pattern) {
            is CoreLevel.Param -> {
                levels[pattern.id] = actual
                true
            }
            is CoreLevel.Succ -> actual.value > 0 && constrainFixed(pattern.level, CoreLevel.Fixed(actual.value - 1))
            is CoreLevel.Max -> {
                val left = known(pattern.left)
                val right = known(pattern.right)
                when {
                    actual.value == 0 -> constrainFixed(pattern.left, actual) && constrainFixed(pattern.right, actual)
                    left != null && left.leq(level(actual.value - 1)) -> constrainFixed(pattern.right, actual)
                    right != null && right.leq(level(actual.value - 1)) -> constrainFixed(pattern.left, actual)
                    // An operand already attaining the maximum leaves the other one underdetermined.
                    else -> (left == null || left.leq(actual)) && (right == null || right.leq(actual))
                }
            }
            is CoreLevel.IMax -> actual.value != 0 || constrainFixed(pattern.right, actual)
            is CoreLevel.Fixed -> error("a fixed level is always known")
        }
    }

    fun unresolvedUniverse(callee: String): String {
        if (maxima.isNotEmpty()) {
            val lower = universeParameters.associateWith { levels[it] ?: level(0) }
            for ((family, pattern, actual) in maxima) {
                val minimum = pattern.substituteParams(lower)
                if (!minimum.leq(actual)) {
                    return "incompatible universe arguments for '$callee': '$family' requires at least ${minimum.render()}, got ${actual.value}"
                }
            }
        }
        val slots = universeParameters.indices.filter { universeParameters[it] !in levels }.map { it + 1 }
        return "unresolved universe for '$callee': specify explicit universe arguments (missing positions ${slots.joinToString()})"
    }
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
