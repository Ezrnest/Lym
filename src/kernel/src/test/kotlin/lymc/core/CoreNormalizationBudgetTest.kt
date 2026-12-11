package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class CoreNormalizationBudgetTest {
    @Test fun separateQueriesShareStepsWithoutLimitingTheNextOrdinaryQuery() {
        val queries = LymKernel.create().typeQueries()
        val budget = queries.normalizationBudget(100, 4)
        budget.run { budget.charge(2) }
        budget.run { budget.charge(2) }
        assertFalse(budget.exhausted)

        val term = LymTerm.Let("P", type(level(0)), prop(), bound(0))
        assertFailsWith<CoreKernelException> { budget.run { queries.whnf(CoreContext.empty, term) } }
        assertTrue(budget.exhausted)
        assertEquals(prop(), queries.whnf(CoreContext.empty, term))
    }

    @Test fun childChargesShareTheParentAllowanceWithoutSpendingOnRejection() {
        val queries = LymKernel.create().typeQueries()
        val parent = queries.normalizationBudget(100, 4)
        val first = parent.child(100, 1)
        first.charge(1)
        assertFailsWith<CoreKernelException> { first.charge(1) }
        assertTrue(first.exhausted)
        assertFalse(parent.exhausted)

        val second = parent.child(100, 3)
        parent.run { second.run { parent.charge(3) } }
        assertFalse(parent.exhausted)
        assertFalse(second.exhausted)
        assertFailsWith<CoreKernelException> { second.charge(1) }
        assertTrue(parent.exhausted)
        assertFalse(second.exhausted)
    }

    @Test fun reductionDuringAChildRunUsesTheParentStepAllowance() {
        val queries = LymKernel.create().typeQueries()
        val parent = queries.normalizationBudget(100, 1)
        val child = parent.child(100, 100)
        val term = LymTerm.Let("P", type(level(0)), prop(), bound(0))

        assertFailsWith<CoreKernelException> { child.run { queries.whnf(CoreContext.empty, term) } }
        assertTrue(parent.exhausted)
        assertFalse(child.exhausted)
        assertEquals(prop(), queries.whnf(CoreContext.empty, term))
    }

    @Test fun substitutionExhaustionBelongsToTheFrameWhoseLimitRejectsIt() {
        val queries = LymKernel.create().typeQueries()
        val wide = queries.normalizationBudget(100, 100)
        val narrowChild = wide.child(1, 100)
        val narrowParent = queries.normalizationBudget(1, 100)
        val equallyNarrowChild = narrowParent.child(1, 100)
        val domain = type(level(0))
        val identity = LymTerm.Lam("x", domain, bound(0))
        val term = LymTerm.Let("P", domain, prop(), LymTerm.App(identity, bound(0)))

        assertFailsWith<CoreKernelException> { narrowChild.run { queries.whnf(CoreContext.empty, term) } }
        assertTrue(narrowChild.exhausted)
        assertFalse(wide.exhausted)
        assertFailsWith<CoreKernelException> { equallyNarrowChild.run { queries.whnf(CoreContext.empty, term) } }
        assertTrue(narrowParent.exhausted)
        assertFalse(equallyNarrowChild.exhausted)
        assertEquals(prop(), queries.whnf(CoreContext.empty, term))
    }
}
