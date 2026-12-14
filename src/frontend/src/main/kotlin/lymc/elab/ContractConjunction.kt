package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectValueRefinement

/** A list of conditions has one proof at the interface. Introduce and open it
 * in declaration order, sharing the same representation with loop invariants. */
internal class ContractConjunction(private val goals: List<LymTerm>) {
    companion object {
        private val and = LName("lym.logic.And")

        fun parts(type: LymTerm): List<LymTerm> {
            val (head, args) = familyApplication(type)
            return if (head?.name == and && args.size == 2) args else emptyList()
        }
    }

    private val suffixes = goals.dropLast(1).asReversed().runningFold(goals.last()) { rest, goal ->
        apply(LymTerm.Const(and), goal, rest)
    }.asReversed()

    val type: LymTerm get() = suffixes.first()

    fun introduce(proofs: List<LymTerm>): LymTerm = (goals.lastIndex - 1 downTo 0).fold(proofs.last()) { rest, index ->
        apply(LymTerm.Const(and.child("intro")), goals[index], suffixes[index + 1], proofs[index], rest)
    }

    fun open(proof: LymTerm): List<LymTerm> = buildList {
        var rest = proof
        for (index in 0 until goals.lastIndex) {
            add(apply(LymTerm.Const(and.child("left")), goals[index], suffixes[index + 1], rest))
            rest = apply(LymTerm.Const(and.child("right")), goals[index], suffixes[index + 1], rest)
        }
        add(rest)
    }
}

private fun apply(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)

/** Only unfold the outer proposition. Further splitting follows the explicit
 * conjunction, so a recursive definition cannot drive unbounded proof search. */
internal fun CoreTypeQueries.resultFacts(scope: LogicScope, proof: LymTerm): List<LymTerm> {
    val type = whnf(scope.context, infer(scope.context, proof))
    return buildList {
        fun collect(claim: LymTerm, evidence: LymTerm) {
            add(evidence)
            val parts = ContractConjunction.parts(claim)
            if (parts.isEmpty()) return
            val subproofs = ContractConjunction(parts).open(evidence)
            for (index in parts.indices) collect(parts[index], subproofs[index])
        }
        collect(type, proof)
    }
}

/** The reply family can depend on the values of the request, never on a hidden
 * premise or a mutable observation. The proof is stored in the erased field. */
internal fun stableReply(result: LymTerm, premises: Int, claims: List<LymTerm>): EffectValueRefinement? {
    if (claims.isEmpty() || premises == 0) return null
    val predicate = LymTerm.Lam(result.weaken(premises), ContractConjunction(claims).type)
        .withoutInnerBinders(premises) ?: return null
    return EffectValueRefinement(result, predicate)
}
