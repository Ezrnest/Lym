package lymc.elab

import lymc.core.CoreLevel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.normalize
import lymc.core.usesOuterBinder
import lymc.core.withoutInnerBinders

/** Collect candidate substitutions without putting solver variables in a core term. */
internal class TelescopeInference(
    argumentCount: Int,
    private val universeParameters: List<Int>,
    private val charge: (() -> Unit)? = null,
    private val inferable: (Int) -> Boolean = { true },
) {
    val arguments = arrayOfNulls<LymTerm>(argumentCount)
    val levels = mutableMapOf<Int, CoreLevel>()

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
                for (i in pattern.levels.indices) compatible = matchLevel(pattern.levels[i], actual.levels[i]) && compatible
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
                var compatible = true
                for (i in formalArguments.indices) {
                    compatible = match(formalArguments[i], actualArguments[i], arity, depth) && compatible
                }
                if (!compatible && previousArguments != null) {
                    previousArguments.copyInto(arguments)
                    levels.keys.retainAll(checkNotNull(previousLevels))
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

    fun matchLevel(pattern: CoreLevel, actual: CoreLevel): Boolean = when (pattern) {
        is CoreLevel.Param -> {
            val chosen = if (pattern.id in universeParameters) levels.putIfAbsent(pattern.id, actual) ?: actual else pattern
            chosen.equivalentTo(actual)
        }
        is CoreLevel.Succ -> when (val rhs = actual.normalize()) {
            is CoreLevel.Fixed -> rhs.value > 0 && matchLevel(pattern.level, level(rhs.value - 1))
            is CoreLevel.Succ -> matchLevel(pattern.level, rhs.level)
            else -> pattern.equivalentTo(actual)
        }
        is CoreLevel.Max -> if (actual is CoreLevel.Max) {
            val left = matchLevel(pattern.left, actual.left)
            matchLevel(pattern.right, actual.right) && left
        } else pattern.equivalentTo(actual)
        is CoreLevel.IMax -> if (actual is CoreLevel.IMax) {
            val left = matchLevel(pattern.left, actual.left)
            matchLevel(pattern.right, actual.right) && left
        } else pattern.equivalentTo(actual)
        is CoreLevel.Fixed -> pattern.equivalentTo(actual)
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
