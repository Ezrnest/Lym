package lymc.elab

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.level
import lymc.core.max
import lymc.core.type
import lymc.core.universeParam

class TelescopeInferenceTest {
    @Test fun resultConstraintsDoNotMixArgumentsFromDifferentCalls() {
        val relation = LymTerm.Const(LName("Same"))
        val read = LymTerm.Const(LName("read"))
        val lookup = LymTerm.Const(LName("lookup"))
        val element = LymTerm.Const(LName("Element"))
        val size = LymTerm.Const(LName("size"))
        val pattern = LymTerm.App(LymTerm.App(relation, LymTerm.App(read, bound(0))), bound(1))
        val expected = LymTerm.App(LymTerm.App(relation, LymTerm.App(lookup, element)), element)
        val inference = TelescopeInference(2, emptyList())

        assertFalse(inference.match(pattern, expected, 2))
        assertEquals(element, inference.arguments[0])
        assertNull(inference.arguments[1])
        inference.match(LymTerm.App(read, bound(0)), LymTerm.App(read, size), 2)
        assertEquals(size, inference.arguments[1])
    }

    @Test fun delayedFamilyEquationsDoNotEscapeAFailedHeadMatch() {
        val kernel = LymKernel.create()
        val u = universeParam(0)
        val v = universeParam(1)
        kernel.checkInductive(lccInductive("Box", type(u), universeParameters = listOf(0)) {})
        fun box(level: CoreLevel) = LymTerm.Const(LName("Box"), listOf(level))
        val inference = TelescopeInference(1, listOf(0, 1), environment = kernel.environment)
        val candidate = LymTerm.App(LymTerm.App(bound(0), box(u.max(v))), box(level(1)))
        val actual = LymTerm.App(LymTerm.App(LymTerm.Const(LName("f")), box(level(2))), box(level(3)))
        assertFalse(inference.match(candidate, actual, 1))
        assertNull(inference.arguments[0])
        assertTrue(inference.match(box(u), box(level(1)), 0))
        assertNull(inference.levels[1])
        assertTrue(inference.match(box(u.max(v)), box(level(3)), 0))
        assertEquals(level(3), inference.levels[1])
    }
}
