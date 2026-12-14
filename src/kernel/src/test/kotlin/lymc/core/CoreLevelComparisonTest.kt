package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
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
    fun impredicativeMaximumFollowsTheSignOfItsRightOperand() {
        val u = universeParam(0)
        val v = universeParam(1)
        val w = universeParam(2)
        val successor = CoreLevel.Succ(v)
        assertTrue(CoreLevel.IMax(u, successor).equivalentTo(CoreLevel.Max(u, successor)))
        assertTrue(v.leq(CoreLevel.IMax(u, v)))
        assertFalse(CoreLevel.Max(u, v).leq(CoreLevel.IMax(u, v)))
        assertTrue(CoreLevel.IMax(u, CoreLevel.Max(v, w)).equivalentTo(
            CoreLevel.Max(CoreLevel.IMax(u, v), CoreLevel.IMax(u, w)),
        ))
        assertTrue(CoreLevel.IMax(u, CoreLevel.IMax(v, w)).equivalentTo(CoreLevel.IMax(CoreLevel.Max(u, v), w)))
        assertFalse(CoreLevel.IMax(u, CoreLevel.IMax(v, w)).equivalentTo(CoreLevel.Max(u, CoreLevel.IMax(v, w))))
    }

    @Test
    fun aParametricLevelIsPropOnlyIfItIsZeroForEveryAssignment() {
        val u = universeParam(0)
        val v = universeParam(1)
        val zero = CoreLevel.IMax(CoreLevel.Succ(u), PROP_SORT_LEVEL)
        val joined = CoreLevel.Max(zero, CoreLevel.IMax(v, zero))
        val conditional = CoreLevel.IMax(zero, v)
        assertTrue(joined.equivalentTo(PROP_SORT_LEVEL))
        assertTrue(joined.leq(conditional))
        assertFalse(conditional.leq(joined))
        assertFalse(joined.equivalentTo(conditional))
    }

    @Test
    fun independentGuardsCanBeBoundedWithoutConsideringEverySignAssignment() {
        val u = universeParam(0)
        val guards = (1..24).map(::universeParam)
        val upper = (listOf(u) + guards).reduce(CoreLevel::Max)
        val guarded: List<CoreLevel> = guards.map { CoreLevel.IMax(u, it) }
        val lower = guarded.reduce(CoreLevel::Max)
        assertTrue(lower.leq(upper))
        assertFalse(upper.leq(lower))
    }

    @Test
    fun structurallyEqualGuardedMaximaAvoidSignEnumeration() {
        fun guarded(): CoreLevel = (0 until 24).fold(PROP_SORT_LEVEL) { maximum, index ->
            CoreLevel.Max(maximum, CoreLevel.IMax(universeParam(index), universeParam(index + 24)))
        }
        val left = guarded()
        val right = guarded()
        assertTrue(left.equivalentTo(right))
        assertTrue(left.leq(right))
    }

    @Test
    fun comparisonAgreesWithConcreteParameterAssignments() {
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
        // After fixing the signs, a minimum is at most 4. Each parameter can also
        // grow beyond all other terms by taking value 5 while the others are at their minima.
        val values = listOf(0, 1, 5)
        for (left in levels) for (right in levels) {
            val ordered = values.all { u -> values.all { v -> evaluate(left, u, v) <= evaluate(right, u, v) } }
            val equal = values.all { u -> values.all { v -> evaluate(left, u, v) == evaluate(right, u, v) } }
            assertEquals(ordered, left.leq(right), "$left <= $right")
            assertEquals(equal, left.equivalentTo(right), "$left = $right")
        }
    }
}
