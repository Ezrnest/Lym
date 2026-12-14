package lymc.core

import java.util.IdentityHashMap

/**
 * Universe level expression used by sorts and universe-polymorphic constants.
 *
 * `Sort 0` is `Prop`; `Sort (u + 1)` is `Type u`. This is the kernel-facing,
 * meta-free level syntax. Elaboration universe wildcards live in
 * `lymc.expr.ELevel` and must be solved before an expression lowers to
 * `LymTerm`.
 */
sealed interface CoreLevel {
    val maxParameterId: Int

    /** True exactly when every instantiation of this level denotes Prop. */
    val isAlwaysZero: Boolean

    /** Concrete non-negative universe level. */
    data class Fixed(val value: Int) : CoreLevel {
        override val maxParameterId: Int get() = -1
        override val isAlwaysZero: Boolean get() = value == 0
        init {
            require(value >= 0) { "universe level must be non-negative" }
        }
    }

    /** Universe parameter bound by a declaration's `universeParameters`. */
    data class Param(val id: Int) : CoreLevel {
        override val maxParameterId: Int get() = id
        override val isAlwaysZero: Boolean get() = false
        init {
            require(id >= 0) { "universe parameter id must be non-negative" }
        }
    }

    /** Successor universe level. */
    data class Succ(val level: CoreLevel) : CoreLevel {
        override val maxParameterId: Int = level.maxParameterId
        override val isAlwaysZero: Boolean get() = false
    }

    /** Predicative maximum of two universe levels. */
    data class Max(val left: CoreLevel, val right: CoreLevel) : CoreLevel {
        override val maxParameterId: Int = maxOf(left.maxParameterId, right.maxParameterId)
        override val isAlwaysZero: Boolean = left.isAlwaysZero && right.isAlwaysZero
    }

    /** Impredicative maximum used by dependent function sorts. */
    data class IMax(val left: CoreLevel, val right: CoreLevel) : CoreLevel {
        override val maxParameterId: Int = maxOf(left.maxParameterId, right.maxParameterId)
        override val isAlwaysZero: Boolean = right.isAlwaysZero
    }
}

val PROP_SORT_LEVEL: CoreLevel = CoreLevel.Fixed(0)

fun level(value: Int): CoreLevel = CoreLevel.Fixed(value)

fun universeParam(id: Int): CoreLevel = CoreLevel.Param(id)

fun CoreLevel.succ(): CoreLevel = when (val normalized = normalize()) {
    is CoreLevel.Fixed -> CoreLevel.Fixed(normalized.value + 1)
    else -> CoreLevel.Succ(normalized)
}

fun CoreLevel.max(other: CoreLevel): CoreLevel =
    maxNormalized(normalize(), other.normalize())

fun CoreLevel.imax(other: CoreLevel): CoreLevel =
    imaxNormalized(normalize(), other.normalize())

/** A level is zero exactly when all these parameters are zero. Null means it is always positive. */
fun CoreLevel.parametersRequiredForZero(): Set<Int>? = parametersRequiredForZero(null)

internal fun CoreLevel.parametersRequiredForZero(visit: (() -> Unit)?): Set<Int>? {
    val required = mutableSetOf<Int>()
    val pending = ArrayDeque<CoreLevel>()
    val seen = IdentityHashMap<CoreLevel, Unit>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        visit?.invoke()
        val level = pending.removeLast()
        if (seen.put(level, Unit) != null) continue
        when (level) {
            is CoreLevel.Fixed -> if (level.value != 0) return null
            is CoreLevel.Param -> required.add(level.id)
            is CoreLevel.Succ -> return null
            is CoreLevel.Max -> {
                pending.addLast(level.right)
                pending.addLast(level.left)
            }
            // An impredicative maximum is zero precisely when its right operand is zero.
            is CoreLevel.IMax -> pending.addLast(level.right)
        }
    }
    return required
}

/** An upper universe for a sort known to be predicative at every instantiation. */
fun CoreLevel.dataUniverse(): CoreLevel? = when (this) {
    is CoreLevel.Fixed -> if (value == 0) null else level(value - 1)
    is CoreLevel.Param -> null
    is CoreLevel.Succ -> level
    is CoreLevel.Max -> {
        val first = left.dataUniverse()
        val second = right.dataUniverse()
        if (first == null && second == null) null else (first ?: left).max(second ?: right)
    }
    is CoreLevel.IMax -> right.dataUniverse()?.let { (left.dataUniverse() ?: left).max(it) }
}

fun CoreLevel.normalize(): CoreLevel = when (this) {
    is CoreLevel.Fixed -> this
    is CoreLevel.Param -> this
    is CoreLevel.Succ -> level.normalize().let { base ->
        if (base is CoreLevel.Fixed) CoreLevel.Fixed(base.value + 1) else CoreLevel.Succ(base)
    }
    is CoreLevel.Max -> maxNormalized(left.normalize(), right.normalize())
    is CoreLevel.IMax -> imaxNormalized(left.normalize(), right.normalize())
}

private fun maxNormalized(left: CoreLevel, right: CoreLevel): CoreLevel = when {
    left == right -> left
    left is CoreLevel.Fixed && left.value == 0 -> right
    right is CoreLevel.Fixed && right.value == 0 -> left
    left is CoreLevel.Fixed && right is CoreLevel.Fixed -> CoreLevel.Fixed(maxOf(left.value, right.value))
    // Absorb the predecessor even inside an imax with a symbolic right side.
    left is CoreLevel.Succ && left.level == right -> left
    right is CoreLevel.Succ && right.level == left -> right
    left is CoreLevel.Max && left.containsMaxOperand(right) -> left
    right is CoreLevel.Max && right.containsMaxOperand(left) -> right
    else -> CoreLevel.Max(left, right)
}

private fun CoreLevel.containsMaxOperand(operand: CoreLevel): Boolean =
    this == operand || this is CoreLevel.Max && (left.containsMaxOperand(operand) || right.containsMaxOperand(operand))

private fun imaxNormalized(left: CoreLevel, right: CoreLevel): CoreLevel = when {
    right is CoreLevel.Fixed && right.value == 0 -> CoreLevel.Fixed(0)
    left is CoreLevel.Fixed && left.value == 0 -> right
    left == right -> left
    left is CoreLevel.Fixed && right is CoreLevel.Fixed -> CoreLevel.Fixed(maxOf(left.value, right.value))
    else -> CoreLevel.IMax(left, right)
}

fun CoreLevel.equivalentTo(other: CoreLevel): Boolean = compareLevels(this, other, equality = true)

fun CoreLevel.leq(other: CoreLevel): Boolean = compareLevels(this, other, equality = false)

fun CoreLevel.substituteParams(replacements: Map<Int, CoreLevel>): CoreLevel {
    if (replacements.isEmpty()) return this
    return when (this) {
        is CoreLevel.Fixed -> this
        is CoreLevel.Param -> replacements[id] ?: this
        is CoreLevel.Succ -> level.substituteParams(replacements).succ()
        is CoreLevel.Max -> left.substituteParams(replacements).max(right.substituteParams(replacements))
        is CoreLevel.IMax -> left.substituteParams(replacements).imax(right.substituteParams(replacements))
    }
}

fun CoreLevel.parameterIds(): Set<Int> {
    val result = LinkedHashSet<Int>()
    collectParameterIdsTo(result)
    return result
}

fun CoreLevel.collectParameterIdsTo(result: MutableSet<Int>) {
    when (this) {
        is CoreLevel.Fixed -> Unit
        is CoreLevel.Param -> result += id
        is CoreLevel.Succ -> level.collectParameterIdsTo(result)
        is CoreLevel.Max -> {
            left.collectParameterIdsTo(result)
            right.collectParameterIdsTo(result)
        }
        is CoreLevel.IMax -> {
            left.collectParameterIdsTo(result)
            right.collectParameterIdsTo(result)
        }
    }
}

fun CoreLevel.firstParameterOutside(declaredParameters: List<Int>): Int? = when (this) {
    is CoreLevel.Fixed -> null
    is CoreLevel.Param -> id.takeIf { it !in declaredParameters }
    is CoreLevel.Succ -> level.firstParameterOutside(declaredParameters)
    is CoreLevel.Max -> left.firstParameterOutside(declaredParameters)
        ?: right.firstParameterOutside(declaredParameters)
    is CoreLevel.IMax -> left.firstParameterOutside(declaredParameters)
        ?: right.firstParameterOutside(declaredParameters)
}
