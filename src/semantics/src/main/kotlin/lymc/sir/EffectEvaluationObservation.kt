package lymc.sir

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

/** A Type 0 evaluation result with a proof relating its value to its actual initializer. */
class EffectEvaluationObservation(val result: LymTerm, val initializer: LymTerm) {
    val equality: LymTerm = CorePrelude.eqType(result.weaken(1), initializer.weaken(1), bound(0))
    val predicate = LymTerm.Lam(result, equality)
    private val refinement = EffectValueRefinement(result, predicate)
    val reply: LymTerm = refinement.type
    val witness: LymTerm = CorePrelude.eqRefl(result, initializer)

    fun pack(): LymTerm = refinement.pack(initializer, witness)

    fun projections(accessor: (LName) -> LName): List<LymTerm> {
        val boundRefinement = refinement.weaken(1)
        return listOf(boundRefinement.value(bound(0), accessor), boundRefinement.property(bound(0), accessor))
    }
}
