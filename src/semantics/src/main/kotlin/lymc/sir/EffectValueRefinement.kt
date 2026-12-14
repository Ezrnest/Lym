package lymc.sir

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.max
import lymc.core.weaken

/** A value carried with evidence about that exact value. */
class EffectValueRefinement(
    val data: LymTerm, val predicate: LymTerm, private val dataSort: CoreLevel = level(1),
) {
    private val rank = listOf(dataSort)
    val type: LymTerm get() = apply(family)
    val constructor: LymTerm.Const get() = LymTerm.Const(family.child("intro"), rank)

    fun goal(value: LymTerm): LymTerm = LymTerm.App(predicate, value)

    fun pack(value: LymTerm, proof: LymTerm): LymTerm = apply(constructor.name, value, proof)

    fun value(packet: LymTerm, accessor: (LName) -> LName): LymTerm = apply(accessor(family.child("value")), packet)

    fun property(packet: LymTerm, accessor: (LName) -> LName): LymTerm = apply(accessor(family.child("property")), packet)

    fun projections(types: List<LymTerm>, accessor: (LName) -> LName): List<LymTerm> {
        val boundRefinement = weaken(1)
        val value = boundRefinement.value(bound(0), accessor)
        return EffectCallOperands.unpack(types.map { it.weaken(1) }, value, accessor) + boundRefinement.property(bound(0), accessor)
    }

    fun weaken(count: Int): EffectValueRefinement = EffectValueRefinement(data.weaken(count), predicate.weaken(count), dataSort)

    private fun apply(name: LName, vararg arguments: LymTerm): LymTerm =
        arguments.fold(LymTerm.App(LymTerm.App(LymTerm.Const(name, rank), data), predicate), LymTerm::App)

    companion object {
        val family = LName("lym.core.Subtype")
        fun read(type: LymTerm): EffectValueRefinement? {
            val applied = type as? LymTerm.App ?: return null
            val domain = applied.function as? LymTerm.App ?: return null
            val head = domain.function as? LymTerm.Const ?: return null
            if (head.name != family || head.levels.size != 1) return null
            return EffectValueRefinement(domain.argument, applied.argument, head.levels.single())
        }

        val intro = LymTerm.Const(family.child("intro"), listOf(level(1)))
        internal fun resultSort(dataSort: CoreLevel): CoreLevel = level(1).max(dataSort)
    }
}
