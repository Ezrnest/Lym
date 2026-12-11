package lymc.elab.proof

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.prop

class ProofExecutionTest {
    @Test fun inferredArgumentEntersLaterDomainsOnlyAfterItsOwnTypeChecks() {
        val queries = LymKernel.create().typeQueries()
        val universe = LymTerm.Sort(level(1))
        val context = CoreContext.empty.extend("A", universe).extend("value", bound(0))
        val inferredDomain = LymTerm.Let("ignored", universe, bound(0), universe)
        val parameters = listOf(CoreBinding("tag", universe), CoreBinding("T", inferredDomain), CoreBinding("value", bound(0)))
        val rule = LymTerm.Lam(universe, LymTerm.Lam(inferredDomain, LymTerm.Lam(bound(0), bound(0))))
        val initial = checkNotNull(InteractiveRuleApplication.start(
            queries, context, bound(1), rule, bound(1), parameters, listOf(null, bound(1), null), emptyMap(), {},
        ))
        assertNull(initial.domain(2))
        val ready = checkNotNull(initial.supply(0, bound(1), {}))
        assertEquals(bound(1), ready.domain(2))
        val complete = checkNotNull(ready.supply(2, bound(0), {}))
        queries.checkTerm(context, checkNotNull(complete.finish {}), bound(1))
    }

    @Test fun failedAlternativesKeepTheGoalAndSpendFromTheSameBudget() {
        val queries = LymKernel.create().typeQueries()
        val context = CoreContext.empty.extend("P", prop()).extend("Q", prop())
            .extend("left", bound(1)).extend("right", bound(1))
        val goal = ProofGoal(context, bound(3))
        val left = bound(1)
        val right = bound(0)
        val enough = ProofExecution(5)
        assertEquals(left, enough.solve(queries, goal,
            { assumption(sequenceOf(right)) }, { assumption(sequenceOf(left)) }))

        val exhausted = ProofExecution(4)
        assertFailsWith<CoreKernelException> {
            exhausted.solve(queries, goal, { assumption(sequenceOf(right)) }, { assumption(sequenceOf(left)) })
        }
        assertFailsWith<CoreKernelException> { exhausted.solve(queries, goal, { exact(left) }) }
    }
}
