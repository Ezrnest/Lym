package lymc.sir

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

/** A registered view that repacks arguments and calls the captured, already registered handle. */
class AdaptedEffectCallback private constructor(
    val owner: LName,
    val ordinal: Int,
    val source: EffectCallbackType.Shape,
    val target: EffectCallbackType.Shape,
    private val repack: LymTerm.Lam,
) {
    internal val codeOwner = CorePrelude.textLiteral(owner.child("\$callbackPackets").value)
    internal val codeOrdinal = CorePrelude.natLiteral(BigInteger.valueOf(ordinal.toLong()))

    fun weaken(count: Int, under: Int = 0): AdaptedEffectCallback = if (count == 0) this else
        AdaptedEffectCallback(owner, ordinal, source.weaken(count, under), target.weaken(count, under),
            repack.weaken(count, under) as LymTerm.Lam)

    internal fun map(transform: (LymTerm) -> LymTerm): AdaptedEffectCallback = AdaptedEffectCallback(
        owner, ordinal, checkNotNull(EffectCallbackType.shape(transform(source.handleType()))),
        checkNotNull(EffectCallbackType.shape(transform(target.handleType()))), transform(repack) as LymTerm.Lam)

    internal fun repack(packet: LymTerm): LymTerm = LymTerm.App(repack, packet)

    internal fun factoryOperands(universe: CoreLevel, system: LymTerm, error: LymTerm): List<LymTerm> {
        val capture = source.handleType()
        val signature = apply(EffectBoundMethod.signatureType.child("intro"), listOf(universe),
            listOf(target.argumentType.weaken(1), target.resultFamily.weaken(1)))
        return listOf(system, error, capture, LymTerm.Lam(capture, signature), codeOwner, codeOrdinal)
    }

    fun factoryType(universe: CoreLevel, system: LymTerm, error: LymTerm): LymTerm =
        apply(EffectBoundMethod.factory, listOf(universe), factoryOperands(universe, system, error))

    internal fun worker(universe: CoreLevel, system: LymTerm, error: LymTerm): LymTerm {
        val body = source.weaken(2).invoke(universe, system.weaken(2), error.weaken(2), bound(1), repack.body.weaken(1, 1))
        return LymTerm.Lam("source", source.handleType(), LymTerm.Lam("arguments", target.argumentType.weaken(1), body))
    }

    internal fun bindOperands(system: LymTerm, error: LymTerm): List<LymTerm> =
        listOf(system, error, target.errorType, source.handleType(), target.argumentType, target.resultFamily, codeOwner, codeOrdinal)

    internal fun bindHead(universe: CoreLevel): LymTerm.Const =
        LymTerm.Const(bindNativeClosureFactory, listOf(universe, target.argumentUniverse, target.resultUniverse))

    fun bind(universe: CoreLevel, system: LymTerm, error: LymTerm, ticket: LymTerm, sourceHandle: LymTerm): LymTerm =
        (bindOperands(system, error) + listOf(ticket, sourceHandle)).fold(bindHead(universe) as LymTerm, LymTerm::App)

    companion object {
        internal val bindNativeClosureFactory = LName("lym.program.computation.bindNativeClosureFactory")

        fun resolve(
            owner: LName, ordinal: Int, source: EffectCallbackType.Shape, target: EffectCallbackType.Shape,
            types: CoreTypeQueries, scope: CoreContext, accessor: (LName) -> LName,
        ): AdaptedEffectCallback? {
            require(ordinal >= 0)
            val repack = target.repackFrom(source, types, scope, accessor) ?: return null
            return AdaptedEffectCallback(owner, ordinal, source, target, repack)
        }

        private fun apply(name: LName, levels: List<CoreLevel>, arguments: List<LymTerm>): LymTerm =
            arguments.fold(LymTerm.Const(name, levels) as LymTerm, LymTerm::App)
    }
}
