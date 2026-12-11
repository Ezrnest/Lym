package lymc.core

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CoreLevelComparisonTest {
    @Test
    fun symbolicJoinEqualityRequiresBothBounds() {
        val u = CoreLevel.Param(0)
        val v = CoreLevel.Param(1)
        val joined = CoreLevel.Max(u, v)
        val above = CoreLevel.Succ(joined)
        assertTrue(CoreLevel.Max(u, joined).equivalentTo(joined))
        assertTrue(CoreLevel.Max(v, u).equivalentTo(joined))
        assertTrue(CoreLevel.Max(CoreLevel.Succ(u), above).equivalentTo(above))
        val distributed = CoreLevel.Max(CoreLevel.Succ(v), CoreLevel.Succ(u))
        assertTrue(above.equivalentTo(distributed))
        assertTrue(CoreLevel.Succ(above).equivalentTo(CoreLevel.Succ(distributed)))
        assertFalse(above.leq(CoreLevel.Max(CoreLevel.Succ(u), v)))
        assertFalse(CoreLevel.Succ(CoreLevel.IMax(u, v)).equivalentTo(distributed))
        assertFalse(joined.equivalentTo(u))
        assertFalse(u.equivalentTo(CoreLevel.Succ(u)))
        assertFalse(CoreLevel.IMax(u, v).equivalentTo(joined))
    }

    @Test
    fun concreteLowerBoundsRespectSymbolicSuccessors() {
        val u = CoreLevel.Param(0)
        assertTrue(CoreLevel.Fixed(1).leq(CoreLevel.Succ(u)))
        assertTrue(CoreLevel.Fixed(2).leq(CoreLevel.Succ(CoreLevel.Succ(u))))
        assertTrue(u.leq(CoreLevel.Succ(u)))
        assertFalse(CoreLevel.Fixed(2).leq(CoreLevel.Succ(u)))
        assertFalse(CoreLevel.Fixed(1).leq(u))
        assertFalse(CoreLevel.Succ(u).leq(u))
        assertFalse(u.leq(CoreLevel.Succ(CoreLevel.Param(1))))
    }

    @Test
    fun successorAbsorbsItsPredecessorInsideSymbolicSorts() {
        val kernel = LymKernel.create()
        val context = CoreContext.empty
        val u = CoreLevel.Param(0)
        val v = CoreLevel.Param(1)
        val higher = CoreLevel.Succ(u)
        val expected = LymTerm.Sort(CoreLevel.IMax(higher, v))
        for (joined in listOf(CoreLevel.Max(higher, u), CoreLevel.Max(u, higher))) {
            val nested = CoreLevel.IMax(CoreLevel.Succ(joined), v)
            assertTrue(kernel.isDefEq(context, LymTerm.Sort(nested), LymTerm.Sort(CoreLevel.IMax(CoreLevel.Succ(higher), v))))
            assertTrue(kernel.isDefEq(context, LymTerm.Sort(CoreLevel.IMax(joined, v)), expected))
        }
        assertFalse(kernel.isDefEq(context, expected, LymTerm.Sort(CoreLevel.Max(higher, v))))
    }

    @Test
    fun acceptedComparisonsHoldUnderConcreteParameterAssignments() {
        val bases = listOf(CoreLevel.Fixed(0), CoreLevel.Fixed(1), CoreLevel.Fixed(2), CoreLevel.Param(0), CoreLevel.Param(1))
        val levels = bases + bases.map { CoreLevel.Succ(it) } + bases.flatMap { left ->
            bases.flatMap { right -> listOf(CoreLevel.Max(left, right), CoreLevel.IMax(left, right)) }
        }
        fun evaluate(level: CoreLevel, u: Int, v: Int): Int = when (level) {
            is CoreLevel.Fixed -> level.value
            is CoreLevel.Param -> if (level.id == 0) u else v
            is CoreLevel.Succ -> evaluate(level.level, u, v) + 1
            is CoreLevel.Max -> maxOf(evaluate(level.left, u, v), evaluate(level.right, u, v))
            is CoreLevel.IMax -> evaluate(level.right, u, v).let { if (it == 0) 0 else maxOf(evaluate(level.left, u, v), it) }
        }
        for (left in levels) for (right in levels) if (left.leq(right)) {
            for (u in 0..3) for (v in 0..3) {
                assertTrue(evaluate(left, u, v) <= evaluate(right, u, v), "$left <= $right at u=$u, v=$v")
            }
        }
    }
}
