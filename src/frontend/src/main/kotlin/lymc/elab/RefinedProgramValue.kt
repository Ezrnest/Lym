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
