package lymc.elab

import lymc.core.CoreBinding
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.dataUniverse
import lymc.core.instantiateArguments
import lymc.core.normalize
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.frontend.SourceSpan
import lymc.sir.EffectValuePacket
import lymc.sir.SirValue

/** A measure may mention several arguments. Carry exactly those values as
 * one recursor index, keeping the other arguments in the result family. */
internal class WellFoundedInputs(
    kernel: CoreTypeQueries,
    private val source: LogicScope,
    private val staticCount: Int,
    val positions: List<Int>,
    private val accessor: (LName) -> LName,
    span: SourceSpan,
) {
    private val types = positions.map { i ->
        source.bindings[i].type.withoutInnerBinders(i - staticCount)
            ?: throw LogicDiagnostic(span, "the decreasing parameter type must be fixed across recursive calls")
    }
    private val sorts = types.map { type ->
        val carrier = type.weaken(source.bindings.size - staticCount)
        val sort = kernel.whnf(source.context, kernel.infer(source.context, carrier)) as? LymTerm.Sort
        if (sort?.level?.normalize()?.dataUniverse() == null || kernel.isTypeBinding(source.context, carrier)) {
            throw LogicDiagnostic(span, "the decreasing parameter must have a data type")
        }
        sort.level
    }
    private val packet = EffectValuePacket(types, sorts)
    private val fields = positions.zip(packet.unpack(bound(0), accessor, addedBinders = 1)).toMap()
    private val name = positions.singleOrNull()?.let { source.bindings[it].nameHint }
    val universe = checkNotNull(packet.sort.normalize().dataUniverse())

    fun parameters(result: LymTerm): RecursiveParameters =
        recursiveParameters(source, result, staticCount, CoreBinding(name, packet.type), fields)

    fun rank(measure: LymTerm): LymTerm {
        val added = source.bindings.size - staticCount
        val arguments = source.bindings.indices.map { position ->
            fields[position]?.weaken(added, under = 1) ?: source.valueAt(position).weaken(1)
        }
        return LymTerm.Lam(packet.type.weaken(added), measure.instantiateArguments(arguments))
    }

    private fun layout(scope: LogicScope) =
        EffectValuePacket(types.map { it.weaken(scope.bindings.size - staticCount) }, sorts)

    fun term(scope: LogicScope, slots: List<Int>): LymTerm =
        packet.pack(slots.map(scope::valueAt), addedBinders = scope.bindings.size - staticCount)

    fun construct(scope: LogicScope, slots: List<Int>): SirValue =
        layout(scope).construct(slots.map { SirValue.Local(it) })

    fun initial() = PureValue(construct(source, positions), term(source, positions))

    fun projections(scope: LogicScope, slot: Int): List<PureValue> {
        val layout = layout(scope)
        return layout.project(SirValue.Local(slot), accessor).zip(layout.unpack(scope.valueAt(slot), accessor), ::PureValue)
    }

    fun fieldType(scope: LogicScope, field: Int): LymTerm =
        types[field].weaken(scope.bindings.size - staticCount)
}
