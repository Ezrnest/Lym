package lymc.elab

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound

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
}
