package lymc.sir

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.max
import lymc.core.succ
import lymc.core.weaken
import lymc.core.withoutInnerBinders

/** An outlined iteration's ordered arguments in its enclosing Core scope. */
class EffectLoopArguments(private val domains: List<LymTerm>, outerScopeSize: Int = 0) {
    init {
        require(domains.withIndex().all { (slot, domain) -> domain.maxLooseBVarIndex < outerScopeSize + slot }) {
            "a loop argument domain can read only its scope and preceding slots"
        }
    }

    private val packet = EffectTelescopePacket(domains, List(domains.size) { level(1) })
    val type: LymTerm get() = packet.type

    fun pack(values: List<LymTerm>): LymTerm = packet.pack(values)
    fun unpack(value: LymTerm, accessor: (LName) -> LName, addedBinders: Int = 0): List<LymTerm> =
        packet.unpack(value, accessor, addedBinders)

    fun bind(body: LymTerm, accessor: (LName) -> LName): LymTerm.Lam {
        val telescope = domains.foldRight(body) { domain, tail -> LymTerm.Lam(domain, tail) }
        return LymTerm.Lam(type, packet.unpack(bound(0), accessor, addedBinders = 1).fold(telescope.weaken(1), LymTerm::App))
    }

    internal fun constructorArguments(
        value: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>, reject: (String) -> Nothing,
    ): List<LymTerm> = packet.constructorArguments(value, operands, reject)

    companion object {
        val sigma = EffectTelescopePacket.sigma
    }
}

/** Data fields in dependency order, each domain scoped under its preceding fields and the ambient telescope. */
internal class EffectTelescopePacket(private val domains: List<LymTerm>, sorts: List<CoreLevel>) {
    private val independent = domains.mapIndexed { index, domain -> domain.withoutInnerBinders(index) }
    private val product = if (independent.any { it == null }) null else EffectValuePacket(independent.filterNotNull(), sorts)
    val dependent: Boolean get() = product == null
    private val slotRanks = if (dependent) sorts.map(::effectPayloadUniverse) else emptyList()
    private val levels = slotRanks.asReversed().runningReduce(CoreLevel::max).asReversed()
    private fun ranks(index: Int) = listOf(slotRanks[index], levels[index + 1])

    private val families: List<LymTerm.Lam> = if (!dependent) emptyList() else buildList {
        var tail = domains.last()
        for (index in domains.lastIndex - 1 downTo 0) {
            val family = LymTerm.Lam(domains[index], tail)
            add(family)
            tail = apply(sigma, ranks(index), listOf(domains[index], family))
        }
    }.asReversed()

    val type = product?.type ?: apply(sigma, ranks(0), listOf(domains.first(), families.first()))
    val sort = product?.sort ?: levels.first().succ()

    fun pack(values: List<LymTerm>): LymTerm {
        if (product != null) return product.pack(values)
        require(values.size == domains.size)
        var tail = values.last()
        for (index in domains.lastIndex - 1 downTo 0) {
            val types = layer(index, values.subList(0, index))
            tail = apply(sigma.child("intro"), ranks(index), types + values[index] + tail)
        }
        return tail
    }

    fun unpack(packet: LymTerm, accessor: (LName) -> LName, addedBinders: Int = 0): List<LymTerm> {
        if (product != null) return product.unpack(packet, accessor, addedBinders)
        return buildList {
            var tail = packet
            val first = accessor(sigma.child("first"))
            val second = accessor(sigma.child("second"))
            for (index in families.indices) {
                val types = layer(index, this, addedBinders)
                add(apply(first, ranks(index), types + tail))
                tail = apply(second, ranks(index), types + tail)
            }
            add(tail)
        }
    }

    fun constructorArguments(
        packet: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>, reject: (String) -> Nothing,
    ): List<LymTerm> = buildList {
        if (product != null) {
            product.constructorArguments(packet, operands, reject, this)
            return@buildList
        }
        var tail = packet
        for (index in families.indices) {
            val constructor = LymTerm.Const(sigma.child("intro"), ranks(index))
            val arguments = operands(tail, constructor, 4)
            if (arguments.take(2) != layer(index, this)) reject("packet changes its dependent slot type")
            add(arguments[2])
            tail = arguments[3]
        }
        add(tail)
    }

    private fun layer(index: Int, prefix: List<LymTerm>, addedBinders: Int = 0): List<LymTerm> =
        listOf(domains[index], families[index]).map { it.weaken(addedBinders, index).instantiateArguments(prefix) }

    private fun apply(name: LName, rank: List<CoreLevel>, args: List<LymTerm>): LymTerm =
        args.fold(LymTerm.Const(name, rank) as LymTerm, LymTerm::App)

    companion object {
        val sigma = LName("lym.core.Sigma")
    }
}
