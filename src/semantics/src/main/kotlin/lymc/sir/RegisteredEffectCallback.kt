package lymc.sir

import java.math.BigInteger
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.max
import lymc.core.weaken
import lymc.core.withoutInnerBinders

/** An authored callback view of an installed named function. Its adapter captures a registered name. */
class RegisteredEffectCallback private constructor(
    val signature: EffectCallSignature, val captureCount: Int, private val universe: CoreLevel, private val resultUniverse: CoreLevel,
) {
    private val remaining = signature.parameterTypes.drop(captureCount)
    private fun strengthen(term: LymTerm, under: Int): LymTerm? {
        if (captureCount == 0) return term
        val prefix = signature.arguments.workerDomains.subList(captureCount, captureCount + under)
        var shifted = prefix.foldRight(term, LymTerm::Lam)
            .withoutInnerBinders(captureCount) ?: return null
        repeat(under) { shifted = (shifted as LymTerm.Lam).body }
        return shifted
    }

    private val observations = signature.arguments.entryObservations.mapIndexed { index, path ->
        require(path.parameter >= captureCount)
        path.copy(parameter = path.parameter - captureCount, type = requireNotNull(strengthen(path.type, remaining.size + index)))
    }
    private val authored = EffectCallbackType.Signature(remaining.indices.map { index ->
        CoreBinding(null, requireNotNull(strengthen(remaining[index], index))) to
            effectPayloadUniverse(signature.arguments.parameterSorts[captureCount + index])
    }, requireNotNull(strengthen(signature.returnType, remaining.size)), resultUniverse,
        signature.arguments.requirements.mapIndexed { index, premise ->
            premise.copy(proposition = requireNotNull(strengthen(premise.proposition, remaining.size + observations.size + index)))
        }, observations)
    private val captureArguments = EffectArgumentTelescope(signature.parameterTypes.take(captureCount), emptyList(),
        parameterSorts = signature.arguments.parameterSorts.take(captureCount))
    private val packet = authored.layout
    val payloadUniverse: CoreLevel get() = packet.rank.max(resultUniverse)
    internal val owner get() = signature.ownerText
    internal val ordinal = CorePrelude.natLiteral(BigInteger.ONE)

    fun weakenAmbient(count: Int): RegisteredEffectCallback {
        val shifted = signature.weakenAmbient(count)
        return if (shifted === signature) this else RegisteredEffectCallback(shifted, captureCount, universe, resultUniverse)
    }

    fun atUniverse(universe: CoreLevel): RegisteredEffectCallback =
        if (this.universe == universe) this else RegisteredEffectCallback(signature, captureCount, universe, resultUniverse)

    fun handleType(accessor: (LName) -> LName, errorType: LymTerm = EffectCallbackType.publicError): LymTerm =
        authored.handleType(accessor, errorType)

    fun factoryType(system: LymTerm, error: LymTerm, code: LymTerm, accessor: (LName) -> LName): LymTerm =
        apply(EffectBoundMethod.factory, factoryOperands(system, error, code, accessor))

    internal fun factoryOperands(system: LymTerm, error: LymTerm, code: LymTerm, accessor: (LName) -> LName): List<LymTerm> {
        val capture = captureType(factoryParameters(system, error, code, accessor), accessor)
        val shape = LymTerm.Lam(capture, apply(EffectBoundMethod.signatureType.child("intro"),
            listOf(packet.type.weaken(1), authored.family(accessor).weaken(1))))
        return listOf(system, error, capture, shape, owner, ordinal)
    }

    internal fun worker(system: LymTerm, error: LymTerm, code: LymTerm, accessor: (LName) -> LName): LymTerm {
        val operands = factoryParameters(system, error, code, accessor)
        val enclosed = operands.map { it.weaken(2) }
        val body = if (captureCount == 0) {
            apply(registeredCallbackWorker, enclosed + listOf(unpack(accessor).weaken(2), bound(1), bound(0)))
        } else {
            val callback = weakenAmbient(2)
            val (ready, captured) = callback.environment(enclosed, accessor).unpack(bound(1), accessor)
            val input = callback.packCall(captured, bound(0), accessor)
            apply(EffectCore.callRegistered, enclosed.take(4) + enclosed.last() + ready + input)
        }
        return LymTerm.Lam(captureType(operands, accessor), LymTerm.Lam(packet.type.weaken(1), body))
    }

    internal fun invocationShape(accessor: (LName) -> LName, errorType: LymTerm): EffectCallbackType.Shape =
        authored.shape(accessor, errorType)

    private fun nameType(operands: List<LymTerm>): LymTerm =
        apply(EffectCore.registeredName, operands.take(4) + operands.last())

    private fun environment(operands: List<LymTerm>, accessor: (LName) -> LName): EffectArgumentTelescope =
        EffectArgumentTelescope(listOf(nameType(operands), captureArguments.argumentType(accessor).weaken(1)), emptyList(),
            parameterSorts = listOf(level(1), captureArguments.argumentSort))

    private fun captureType(operands: List<LymTerm>, accessor: (LName) -> LName): LymTerm =
        if (captureCount == 0) nameType(operands) else environment(operands, accessor).argumentType(accessor)

    internal fun capture(system: LymTerm, error: LymTerm, code: LymTerm, ready: LymTerm, values: List<LymTerm>,
                        accessor: (LName) -> LName): LymTerm {
        require(values.size == captureCount)
        if (values.isEmpty()) return ready
        return environment(factoryParameters(system, error, code, accessor), accessor)
            .pack(listOf(ready, captureArguments.pack(values, accessor)), accessor)
    }

    internal fun factoryParameters(system: LymTerm, error: LymTerm, targetCode: LymTerm, accessor: (LName) -> LName): List<LymTerm> {
        val named = signature.resultFamily(accessor)
        return listOf(system, error, named.domain, named, packet.type, targetCode)
    }

    internal fun code(system: LymTerm, error: LymTerm, targetCode: LymTerm, accessor: (LName) -> LName): LymTerm =
        if (captureCount == 0) apply(registeredCallbackCode,
            factoryParameters(system, error, targetCode, accessor) + listOf(owner, ordinal, unpack(accessor)))
        else apply(boundWorkerCode, factoryOperands(system, error, targetCode, accessor) + worker(system, error, targetCode, accessor))

    private fun packCall(captured: LymTerm, input: LymTerm, accessor: (LName) -> LName): LymTerm =
        signature.arguments.pack(captureArguments.unpack(captured, accessor) + packet.unpack(input, accessor), accessor)

    internal fun unpack(accessor: (LName) -> LName): LymTerm = LymTerm.Lam(packet.type,
        signature.arguments.weakenAmbient(1).pack(packet.weakenAmbient(1).unpack(bound(0), accessor), accessor))

    internal fun unpackCapture(system: LymTerm, error: LymTerm, code: LymTerm, actualCapture: LymTerm,
                               accessor: (LName) -> LName): LymTerm {
        if (captureCount == 0) return unpack(accessor)
        val captured = environment(factoryParameters(system, error, code, accessor), accessor).unpack(actualCapture, accessor)[1]
        return LymTerm.Lam(packet.type, weakenAmbient(1).packCall(captured.weaken(1), bound(0), accessor))
    }

    fun bind(system: LymTerm, error: LymTerm, code: LymTerm, ready: LymTerm, factory: LymTerm,
             accessor: (LName) -> LName, values: List<LymTerm> = emptyList(),
             errorType: LymTerm = EffectCallbackType.publicError): LymTerm {
        val levels = listOf(universe, packet.rank, resultUniverse)
        val actual = capture(system, error, code, ready, values, accessor)
        if (captureCount == 0) {
            val named = factoryParameters(system, error, code, accessor)
            return apply(bindRegisteredCallback, named.take(2) + errorType + named.drop(2) +
                listOf(owner, ordinal, unpack(accessor), factory, actual), levels)
        }
        val captureType = factoryOperands(system, error, code, accessor)[2]
        return apply(AdaptedEffectCallback.bindNativeClosureFactory, listOf(system, error, errorType,
            captureType, packet.type, authored.family(accessor), owner, ordinal, factory, actual), levels)
    }

    private fun apply(name: LName, args: List<LymTerm>, levels: List<CoreLevel> = listOf(universe)): LymTerm =
        args.fold(LymTerm.Const(name, levels) as LymTerm, LymTerm::App)

    companion object {
        internal val registeredCallbackWorker = LName("lym.program.linking.registeredCallbackWorker")
        internal val registeredCallbackCode = LName("lym.program.linking.registeredCallbackCode")
        internal val bindRegisteredCallback = LName("lym.program.linking.bindRegisteredCallback")
        internal val boundWorkerCode = LName("lym.program.semantics.callable.boundWorkerCode")
        internal val boundWorkerFactory = LName("lym.program.semantics.callable.boundWorkerFactory")

        private fun resultUniverse(signature: EffectCallSignature, types: CoreTypeQueries, scope: CoreContext): CoreLevel {
            val parameters = signature.parameterTypes.fold(scope) { inner, domain -> inner.extend(null, domain) }
            val sort = types.whnf(parameters, types.infer(parameters, signature.returnType)) as LymTerm.Sort
            return effectPayloadUniverse(sort.level)
        }

        fun signatureTemplate(signature: EffectCallSignature, types: CoreTypeQueries, accessor: (LName) -> LName): LymTerm {
            val scope = signature.arguments.typeParameters.fold(CoreContext.empty) { inner, binder -> inner.extend(binder.nameHint, binder.type) }
            return RegisteredEffectCallback(signature, 0, level(0), resultUniverse(signature, types, scope)).handleType(accessor)
        }

        fun resolve(signature: EffectCallSignature, types: CoreTypeQueries, ambient: CoreContext, captureCount: Int = 0): RegisteredEffectCallback? {
            if (!signature.noThrow || signature.nominalOwner != null || signature.arguments.typeParameters.isNotEmpty() ||
                signature.arguments.requirements.any { it.runtime != null } ||
                signature.arguments.callSignature.contextParameters.isNotEmpty() ||
                // Proof-only captures belong to the registration environment.
                // The public invocation packet still has no extra ghost slots.
                signature.arguments.callSignature.ghostParameters.any { it !in 0 until captureCount }) return null
            if (captureCount !in 0..signature.parameterTypes.size) return null
            return try {
                RegisteredEffectCallback(signature, captureCount, level(0), resultUniverse(signature, types, ambient))
            } catch (_: IllegalArgumentException) {
                null
            }
        }
    }
}
