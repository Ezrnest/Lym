package lymc.core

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

    /** Concrete non-negative universe level. */
    data class Fixed(val value: Int) : CoreLevel {
        override val maxParameterId: Int get() = -1
        init {
            require(value >= 0) { "universe level must be non-negative" }
        }
    }

    /** Universe parameter bound by a declaration's `universeParameters`. */
    data class Param(val id: Int) : CoreLevel {
        override val maxParameterId: Int get() = id
        init {
            require(id >= 0) { "universe parameter id must be non-negative" }
        }
    }

    /** Successor universe level. */
    data class Succ(val level: CoreLevel) : CoreLevel {
        override val maxParameterId: Int = level.maxParameterId
    }

    /** Predicative maximum of two universe levels. */
    data class Max(val left: CoreLevel, val right: CoreLevel) : CoreLevel {
        override val maxParameterId: Int = maxOf(left.maxParameterId, right.maxParameterId)
    }

    /** Impredicative maximum used by dependent function sorts. */
    data class IMax(val left: CoreLevel, val right: CoreLevel) : CoreLevel {
        override val maxParameterId: Int = maxOf(left.maxParameterId, right.maxParameterId)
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
internal fun CoreLevel.parametersRequiredForZero(): Set<Int>? {
    val required = mutableSetOf<Int>()
    fun collect(level: CoreLevel): Boolean = when (level) {
        is CoreLevel.Fixed -> level.value == 0
        is CoreLevel.Param -> {
            required += level.id
            true
        }
        is CoreLevel.Succ -> false
        is CoreLevel.Max -> collect(level.left) && collect(level.right)
        // An impredicative maximum is zero precisely when its right operand is zero.
        is CoreLevel.IMax -> collect(level.right)
    }
    return if (collect(this)) required else null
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

fun CoreLevel.equivalentTo(other: CoreLevel): Boolean {
    val left = normalize()
    val right = other.normalize()
    // Mutual bounds establish exact equality for symbolic joins.
    return left == right || left.leqNormalized(right) && right.leqNormalized(left)
}

fun CoreLevel.leq(other: CoreLevel): Boolean = normalize().leqNormalized(other.normalize())

private fun CoreLevel.leqNormalized(right: CoreLevel): Boolean {
    val left = this
    return when {
        left == right -> true
        left is CoreLevel.Fixed && right is CoreLevel.Fixed -> left.value <= right.value
        left is CoreLevel.Fixed && left.value == 0 -> true
        left is CoreLevel.Fixed && right is CoreLevel.Succ ->
            CoreLevel.Fixed(left.value - 1).leqNormalized(right.level)
        left is CoreLevel.Max -> left.left.leqNormalized(right) && left.right.leqNormalized(right)
        right is CoreLevel.Max && (left.leqNormalized(right.left) || left.leqNormalized(right.right)) -> true
        // A successor of a maximum can be bounded by different operands of the right-hand
        // maximum. On natural levels, succ(max(u, v)) = max(succ(u), succ(v)).
        left is CoreLevel.Succ && right is CoreLevel.Max -> left.splitMaximum()?.let { (a, b) ->
            a.leqNormalized(right) && b.leqNormalized(right)
        } == true
        // imax never exceeds the predicative maximum of its operands.
        left is CoreLevel.IMax -> left.left.leqNormalized(right) && left.right.leqNormalized(right)
        left is CoreLevel.Succ && right is CoreLevel.Succ -> left.level.leqNormalized(right.level)
        right is CoreLevel.Succ -> left.leqNormalized(right.level)
        else -> false
    }
}

private fun CoreLevel.splitMaximum(): Pair<CoreLevel, CoreLevel>? = when (this) {
    is CoreLevel.Max -> left to right
    is CoreLevel.Succ -> level.splitMaximum()?.let { (a, b) -> a.succ() to b.succ() }
    else -> null
}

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
