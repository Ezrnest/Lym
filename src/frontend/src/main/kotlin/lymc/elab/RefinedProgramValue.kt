package lymc.elab

import lymc.core.LName
import lymc.core.LymTerm
import lymc.sir.EffectValueRefinement
import lymc.sir.RecordFieldBinding
import lymc.sir.SirValue

/** A loop invariant or a normal-return fact travels with the evaluated data it describes. */
internal fun packRefinement(refinement: EffectValueRefinement, value: PureValue, proof: LymTerm): PureValue {
    val constructor = refinement.constructor
    val operand = SirValue.Constructor(EffectValueRefinement.family, constructor.name, constructor.levels,
        listOf(refinement.data, refinement.predicate), listOf(value.sir, SirValue.Proof(proof)))
    return PureValue(operand, refinement.pack(value.term, proof))
}

internal fun EffectValueRefinement.projectValue(packet: PureValue, accessor: (LName) -> LName): PureValue {
    val family = EffectValueRefinement.family
    val field = family.child("value")
    return PureValue(SirValue.Projection(RecordFieldBinding(family, field, accessor(field)),
        constructor.levels, listOf(data, predicate), packet.sir), value(packet.term, accessor))
}

internal class ProofConjunction(private val goals: List<LymTerm>) {
    private val and = LName("lym.logic.And")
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
