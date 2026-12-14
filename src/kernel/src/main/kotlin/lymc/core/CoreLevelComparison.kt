package lymc.core

import java.util.IdentityHashMap

internal fun equivalentLevels(left: List<CoreLevel>, right: List<CoreLevel>): Boolean {
    if (left === right) return true
    if (left.size != right.size) return false
    for (index in left.indices) if (!left[index].equivalentTo(right[index])) return false
    return true
}

internal fun compareLevels(left: CoreLevel, right: CoreLevel, equality: Boolean, visit: (() -> Unit)? = null): Boolean {
    visit?.invoke()
    var lhs = left
    var rhs = right
    while (lhs is CoreLevel.Succ && rhs is CoreLevel.Succ && lhs !== rhs) {
        visit?.invoke()
        lhs = lhs.level
        rhs = rhs.level
    }
    return when {
        lhs === rhs -> true
        lhs is CoreLevel.Fixed && rhs is CoreLevel.Fixed ->
            if (equality) lhs.value == rhs.value else lhs.value <= rhs.value
        lhs.isAlwaysZero -> !equality || rhs.isAlwaysZero
        rhs.isAlwaysZero -> false
        lhs is CoreLevel.Param && rhs is CoreLevel.Param -> lhs.id == rhs.id
        lhs is CoreLevel.Fixed && rhs is CoreLevel.Param || lhs is CoreLevel.Param && rhs is CoreLevel.Fixed -> false
        else -> LevelComparison(lhs, rhs, equality, visit).compare()
    }
}

/**
 * Split only on signs that matter to an imax. With those signs fixed, each expression is
 * a maximum of a constant and independent terms parameter + offset.
 */
private class LevelComparison(
    private val left: CoreLevel, private val right: CoreLevel, private val equality: Boolean, private val visit: (() -> Unit)?,
) {
    private val positive = mutableMapOf<Int, Boolean>()
    private val zeroRequirements = IdentityHashMap<CoreLevel, Set<Int>?>()
    private var remainingWork = 250_000

    fun compare(): Boolean {
        if (sameStructure()) return true
        val splits = ArrayDeque<Int>()
        while (true) {
            val lhs = bounds(left)
            val rhs = bounds(right)
            val forward = lhs.upperLeqLower(rhs, ::spend)
            val backward = !equality || rhs.upperLeqLower(lhs, ::spend)
            if (!forward || !backward) {
                val next = lhs.split ?: rhs.split ?: return false
                if (!lhs.lowerLeqUpper(rhs, ::spend) || equality && !rhs.lowerLeqUpper(lhs, ::spend)) return false
                // Try the positive case first. The zero case is visited on the way back.
                positive[next] = true
                splits.addLast(next)
                continue
            }
            while (splits.isNotEmpty() && positive[splits.last()] == false) {
                spend()
                positive.remove(splits.removeLast())
            }
            positive[splits.lastOrNull() ?: return true] = false
        }
    }

    private fun spend() {
        visit?.invoke()
        if (remainingWork-- <= 0) throw CoreResourceException("universe comparison exceeded its work limit")
    }

    private fun sameStructure(): Boolean {
        val pending = ArrayDeque<Pair<CoreLevel, CoreLevel>>()
        val compared = IdentityHashMap<CoreLevel, IdentityHashMap<CoreLevel, Boolean>>()
        pending.addLast(left to right)
        while (pending.isNotEmpty()) {
            spend()
            val (lhs, rhs) = pending.removeLast()
            if (lhs === rhs) continue
            if (lhs::class != rhs::class) return false
            if (compared.getOrPut(lhs) { IdentityHashMap() }.put(rhs, true) != null) continue
            when (lhs) {
                is CoreLevel.Fixed -> if (lhs.value != (rhs as CoreLevel.Fixed).value) return false
                is CoreLevel.Param -> if (lhs.id != (rhs as CoreLevel.Param).id) return false
                is CoreLevel.Succ -> pending.addLast(lhs.level to (rhs as CoreLevel.Succ).level)
                is CoreLevel.Max -> {
                    rhs as CoreLevel.Max
                    pending.addLast(lhs.left to rhs.left)
                    pending.addLast(lhs.right to rhs.right)
                }
                is CoreLevel.IMax -> {
                    rhs as CoreLevel.IMax
                    pending.addLast(lhs.left to rhs.left)
                    pending.addLast(lhs.right to rhs.right)
                }
            }
        }
        return true
    }

    private fun requirements(level: CoreLevel): Set<Int>? {
        if (level in zeroRequirements) return zeroRequirements[level]
        return level.parametersRequiredForZero(::spend).also { zeroRequirements[level] = it }
    }

    private data class Contribution(val level: CoreLevel, val offset: Long, val certain: Boolean)

    private fun bounds(level: CoreLevel): LevelBounds {
        val result = LevelBounds()
        val pending = ArrayDeque<Contribution>()
        val seenCertain = IdentityHashMap<CoreLevel, Long>()
        val seenConditional = IdentityHashMap<CoreLevel, Long>()
        pending.addLast(Contribution(level, 0, true))
        while (pending.isNotEmpty()) {
            spend()
            val contribution = pending.removeLast()
            val (term, offset, certain) = contribution
            val seen = if (certain) seenCertain else seenConditional
            if ((seen[term] ?: -1L) >= offset) continue
            seen[term] = offset
            when (term) {
                is CoreLevel.Fixed -> result.contribute(certain).constant(term.value + offset)
                is CoreLevel.Param -> {
                    val target = result.contribute(certain)
                    when (positive[term.id]) {
                        null -> target.parameter(term.id, offset, minimumValue = 0)
                        false -> target.constant(offset)
                        true -> target.parameter(term.id, offset, minimumValue = 1)
                    }
                }
                is CoreLevel.Succ -> pending.addLast(contribution.copy(level = term.level, offset = offset + 1))
                is CoreLevel.Max -> {
                    pending.addLast(contribution.copy(level = term.right))
                    pending.addLast(contribution.copy(level = term.left))
                }
                is CoreLevel.IMax -> {
                    val zeros = requirements(term.right)
                    var active = zeros == null
                    var undecided: Int? = null
                    if (zeros != null) for (parameter in zeros) {
                        spend()
                        val sign = positive[parameter]
                        if (sign == true) {
                            active = true
                            break
                        }
                        if (sign == null && undecided == null) undecided = parameter
                    }
                    // The right operand always contributes. The left contributes when the right is positive.
                    pending.addLast(contribution.copy(level = term.right))
                    if (active || undecided != null) {
                        pending.addLast(Contribution(term.left, offset, certain && active))
                    }
                    if (!active && result.split == null) result.split = undecided
                }
            }
        }
        return result
    }
}

private class LevelBounds {
    private val certain = AffineMaximum()
    private var conditional: AffineMaximum? = null
    var split: Int? = null

    fun contribute(guaranteed: Boolean): AffineMaximum =
        if (guaranteed) certain else conditional ?: AffineMaximum().also { conditional = it }

    fun upperLeqLower(other: LevelBounds, spend: () -> Unit): Boolean =
        certain.leq(other.certain, null, spend) && conditional?.leq(other.certain, null, spend) != false

    fun lowerLeqUpper(other: LevelBounds, spend: () -> Unit): Boolean =
        certain.leq(other.certain, other.conditional, spend)
}

private class AffineMaximum {
    private var minimum = 0L
    private val offsets = mutableMapOf<Int, Long>()

    fun constant(value: Long) {
        minimum = maxOf(minimum, value)
    }

    fun parameter(id: Int, offset: Long, minimumValue: Int) {
        offsets[id] = maxOf(offsets[id] ?: -1L, offset)
        constant(offset + minimumValue)
    }

    // At all parameter minima, only the minimum of the other maximum matters. If an
    // individual parameter grows without bound, only its own offset can dominate it.
    fun leq(other: AffineMaximum, extra: AffineMaximum?, spend: () -> Unit): Boolean {
        if (minimum > maxOf(other.minimum, extra?.minimum ?: 0L)) return false
        for ((parameter, offset) in offsets) {
            spend()
            if (offset > maxOf(other.offsets[parameter] ?: -1L, extra?.offsets?.get(parameter) ?: -1L)) return false
        }
        return true
    }
}
