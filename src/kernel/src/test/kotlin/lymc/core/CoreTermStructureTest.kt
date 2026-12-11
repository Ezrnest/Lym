package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CoreTermStructureTest {
    @Test
    fun removingUnusedLetsPreservesSharedArgumentsAndOpenBinders() {
        val outer = bound(0)
        val removed = LymTerm.Let(type(0), type(0), bound(1))
        var shared: LymTerm = removed
        repeat(5_000) { shared = LymTerm.App(shared, shared) }
        var reduced = shared.withoutUnusedLets()
        assertSame(reduced, reduced.withoutUnusedLets())
        repeat(5_000) {
            val app = reduced as LymTerm.App
            assertSame(app.function, app.argument)
            reduced = app.function
        }
        assertEquals(outer, reduced)
        val used = LymTerm.Let(type(0), type(0), outer)
        assertSame(used, used.withoutUnusedLets())
    }

    @Test
    fun applicationSpinesRetainOperandOrderAcrossRepresentations() {
        val head = LymTerm.Const(LName("function"))
        val operands = List(12) { bound(it) }
        for (arity in listOf(0, 1, 2, 3, 12)) {
            val expected = operands.take(arity)
            val application = head.apps(expected)
            val spine = application.applicationSpine()
            assertSame(head, spine.head)
            assertEquals(arity, spine.arity)
            for (index in expected.indices) assertSame(expected[index], spine[index])
            assertEquals(expected, spine.arguments)
            assertEquals(spine, application.applicationSpine(head, arity))
            assertEquals(application, spine.rebuild())
        }
    }

    @Test
    fun reusedWorkspaceChecksEveryPartnerOfASharedSubterm() {
        val head = LymTerm.Const(LName("function"))
        fun child(index: Int): LymTerm = head.app(LymTerm.BVar(index))
        val shared = child(0)
        val left = head.app(shared).app(shared)
        val copied = head.app(child(0)).app(child(0))
        val changed = head.app(child(0)).app(child(1))
        val delayed = LymTerm.Let("value", type(0), child(0), bound(0))

        assertTrue(left.sameStructure(copied))
        assertFalse(left.sameStructure(changed))
        assertTrue(left.sameStructure(copied))
        assertFalse(shared.sameStructure(delayed))
        assertTrue(shared.sameStructure(delayed, reduceLets = true))
        assertFalse(child(1).sameStructure(delayed, reduceLets = true))
    }

    @Test
    fun weakeningComparisonRespectsTheBinderDepthOfEachSharedOccurrence() {
        val head = LymTerm.Const(LName("function"))
        val shared = head.app(bound(2)).app(bound(0))
        val lifted = head.app(bound(3)).app(bound(1))
        val liftedBody = head.app(bound(3)).app(bound(0))
        val left = head.app(shared).app(LymTerm.Let(type(0), shared, shared))
        val correct = head.app(lifted).app(LymTerm.Let(type(0), lifted, liftedBody))
        val reusedAtWrongDepth = head.app(lifted).app(LymTerm.Let(type(0), lifted, lifted))

        assertTrue(left.sameStructureAfterWeakening(correct, 1))
        assertFalse(left.sameStructureAfterWeakening(reusedAtWrongDepth, 1))
        assertTrue(left.sameStructureAfterWeakening(correct, 1))
        assertTrue(left.sameStructureAfterWeakening(left, 0))
    }
}
