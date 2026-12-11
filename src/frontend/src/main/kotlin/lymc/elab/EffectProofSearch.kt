package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.elab.proof.ProofExecution
import lymc.elab.proof.ProofGoal

/** The source adapter supplies strategies for the installer's actual local obligations. */
fun sourceNormalExitProofSearch(): (CoreTypeQueries, CoreContext, LymTerm) -> LymTerm? {
    val execution = ProofExecution()
    val truth = LName("lym.core.True")
    return { queries, context, proposition ->
        execution.solve(queries, ProofGoal(context, proposition), {
            if (proposition == LymTerm.Const(truth)) exact(LymTerm.Const(truth.child("intro")))
        }, {
            assumption((0 until context.size).asSequence().map(::bound))
        })
    }
}
