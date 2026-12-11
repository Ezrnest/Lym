package lymc.sir

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.max
import lymc.core.weaken

/** The ordered, independent value fields of a Core call or control transfer. */
class EffectValuePacket(types: List<LymTerm>, sorts: List<CoreLevel> = List(types.size) { level(1) }) {
    private val fields = java.util.List.copyOf(types)
    private val fieldSorts = java.util.List.copyOf(sorts)
    init {
        require(types.size == sorts.size)
    }

    private class Layer(val first: LymTerm, val rest: LymTerm, val levels: List<CoreLevel>) {
        val type = apply(pair)
        val constructor = LymTerm.Const(pair.child("intro"), levels)

        fun apply(name: LName, vararg arguments: LymTerm, addedBinders: Int = 0): LymTerm =
            arguments.fold(
                LymTerm.App(LymTerm.App(LymTerm.Const(name, levels), first.weaken(addedBinders)), rest.weaken(addedBinders)),
                LymTerm::App,
            )
    }

    private val width = types.size
    private val layers = buildList {
        var tail = types.lastOrNull() ?: return@buildList
        var tailSort = sorts.last()
        for (index in types.lastIndex - 1 downTo 0) {
            val sort = sorts[index]
            val layer = Layer(types[index], tail, listOf(sort, tailSort))
            add(layer)
            tail = layer.type
            tailSort = pairSort(sort, tailSort)
        }
    }.asReversed()

    val type = layers.firstOrNull()?.type ?: types.singleOrNull() ?: CorePrelude.unitType()
    val sort = productSort(sorts)

    fun prepend(type: LymTerm, sort: CoreLevel): EffectValuePacket =
        EffectValuePacket(listOf(type) + fields, listOf(sort) + fieldSorts)

    fun pack(arguments: List<LymTerm>, addedBinders: Int = 0): LymTerm {
        return packFields(arguments, unit) { layer, first, rest ->
            layer.apply(layer.constructor.name, first, rest, addedBinders = addedBinders)
        }
    }

    fun construct(arguments: List<SirValue>): SirValue =
        packFields(arguments, SirValue.Constructor(CorePrelude.UNIT, unit.name)) { layer, first, rest ->
            SirValue.Constructor(pair, layer.constructor.name, layer.levels, listOf(layer.first, layer.rest), listOf(first, rest))
        }

    private fun <T : Any> packFields(arguments: List<T>, empty: T, join: (Layer, T, T) -> T): T {
        require(width == arguments.size)
        var tail = arguments.lastOrNull() ?: return empty
        for (index in layers.indices.reversed()) tail = join(layers[index], arguments[index], tail)
        return tail
    }

    internal fun unpack(value: LymTerm, first: LName, second: LName, addedBinders: Int = 0): List<LymTerm> =
        unpackFields(value) { layer, receiver, head ->
            layer.apply(if (head) first else second, receiver, addedBinders = addedBinders)
        }

    fun project(value: SirValue, accessor: (LName) -> LName): List<SirValue> =
        unpackFields(value) { layer, receiver, head ->
            val name = pair.child(if (head) "first" else "second")
            SirValue.Projection(RecordFieldBinding(pair, name, accessor(name)), layer.levels,
                listOf(layer.first, layer.rest), receiver)
        }

    private fun <T> unpackFields(value: T, split: (Layer, T, Boolean) -> T): List<T> = buildList {
        if (width == 0) return@buildList
        var tail = value
        for (layer in layers) {
            add(split(layer, tail, true))
            tail = split(layer, tail, false)
        }
        add(tail)
    }

    internal fun constructorArguments(
        value: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>,
        reject: (String) -> Nothing, arguments: MutableList<LymTerm>,
    ) {
        if (width == 0) {
            if (value != unit) reject("empty packet needs its canonical value")
            return
        }
        var tail = value
        for (layer in layers) {
            val (first, rest, actual, suffix) = operands(tail, layer.constructor, 4)
            if (first != layer.first || rest != layer.rest) reject("packet changes a carried type")
            arguments.add(actual)
            tail = suffix
        }
        arguments.add(tail)
    }

    fun unpack(value: LymTerm, accessor: (LName) -> LName, addedBinders: Int = 0): List<LymTerm> = when (width) {
        0 -> emptyList()
        1 -> listOf(value)
        else -> unpack(value, accessor(pair.child("first")), accessor(pair.child("second")), addedBinders)
    }

    fun bind(telescope: LymTerm, accessor: (LName) -> LName): LymTerm.Lam =
        LymTerm.Lam(type, unpack(bound(0), accessor, addedBinders = 1).fold(telescope.weaken(1), LymTerm::App))

    internal companion object {
        val pair = LName("lym.core.Pair")
        private val unit = LymTerm.Const(CorePrelude.UNIT.child("unit"))

        private fun pairSort(first: CoreLevel, second: CoreLevel): CoreLevel = level(1).max(first.max(second))

        fun productSort(sorts: List<CoreLevel>): CoreLevel = sorts.reduceRightOrNull(::pairSort) ?: level(1)
    }
}
