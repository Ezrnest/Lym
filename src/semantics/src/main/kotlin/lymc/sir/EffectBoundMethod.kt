package lymc.sir

import java.math.BigInteger
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.weaken
import lymc.signature.preludeName

/** Registration of an installed instance method with its capture and actual argument packet. */
class EffectBoundMethod private constructor(
    val signature: EffectCallSignature,
    private val allocatedReceiver: AllocatedReceiver? = null,
) {
    private class AllocatedReceiver(
        val slot: LName, val signature: VirtualSlotSignature, val captureType: LymTerm,
        val constructor: LymTerm, val hasMetadata: Boolean,
    ) {
        fun at(address: LymTerm, metadata: LymTerm): LymTerm {
            val receiver = LymTerm.App(constructor, address)
            return if (hasMetadata) LymTerm.App(receiver, metadata) else receiver
        }
    }

    val receiverType: LymTerm = signature.parameterTypes.first()
    val returnType: LymTerm get() = allocatedReceiver?.signature?.returnType ?: signature.returnType
    val outcomeCarrier: LymTerm.Const? = if (allocatedReceiver == null) signature.outcomeCarrier(null) else null
    internal val replyType: LymTerm = outcomeCarrier?.let { EffectCleanupOperands.exitType(it, returnType, level(0)) } ?: returnType
    val owner: LymTerm get() = signature.ownerText
    internal val captureType: LymTerm get() = allocatedReceiver?.captureType ?: receiverType
    internal val allocationSlot: LName? get() = allocatedReceiver?.slot
    fun arguments(receiver: LymTerm): EffectArgumentTelescope = signature.arguments.captureFirst(receiver)

    fun argumentType(receiver: LymTerm, accessor: (LName) -> LName): LymTerm = arguments(receiver).argumentType(accessor)

    fun resultFamily(receiver: LymTerm, accessor: (LName) -> LName): LymTerm.Lam =
        LymTerm.Lam(argumentType(receiver, accessor), replyType.weaken(1))

    fun handleType(system: LymTerm, capture: LymTerm, accessor: (LName) -> LName): LymTerm =
        EffectCore.functionHandle(system, factoryResultFamily(capture, accessor))

    internal fun factoryArgumentType(capture: LymTerm, accessor: (LName) -> LName): LymTerm =
        if (allocatedReceiver == null) argumentType(capture, accessor)
        else EffectCallOperands.argumentType(allocatedReceiver.signature.boundPacketTypes(accessor))

    internal fun factoryResultFamily(capture: LymTerm, accessor: (LName) -> LName): LymTerm.Lam =
        allocatedReceiver?.signature?.boundResultFamily(accessor) ?: resultFamily(capture, accessor)

    internal fun signatureFamily(accessor: (LName) -> LName): LymTerm {
        val result = factoryResultFamily(bound(0), accessor)
        return LymTerm.Lam(captureType, apply(signatureConstructor, listOf(result.domain, result)))
    }

    internal fun packetTypes(accessor: (LName) -> LName): Set<LymTerm> {
        if (allocatedReceiver == null) return arguments(bound(0)).closedPacketReferences(accessor)
        return allocatedReceiver.signature.arguments.closedPacketReferences(accessor) +
            allocatedReceiver.signature.boundResultFamily(accessor).let { setOf(it.domain, it) }
    }

    fun factoryType(system: LymTerm, error: LymTerm, accessor: (LName) -> LName): LymTerm =
        apply(factory, factoryParameters(system, error, accessor))

    fun create(system: LymTerm, error: LymTerm, ticket: LymTerm, capture: LymTerm, accessor: (LName) -> LName): LymTerm =
        apply(create, factoryParameters(system, error, accessor) + listOf(ticket, capture))

    fun invoke(
        system: LymTerm, error: LymTerm, function: LymTerm, receiver: LymTerm, argument: LymTerm, accessor: (LName) -> LName,
    ): LymTerm = apply(EffectCore.invoke, listOf(system, error, argumentType(receiver, accessor),
        resultFamily(receiver, accessor), function, argument))

    internal fun sourceArguments(receiver: LymTerm, argument: LymTerm, accessor: (LName) -> LName): List<LymTerm> =
        listOf(receiver) + arguments(receiver).unpack(argument, accessor)

    internal fun workerArguments(system: LymTerm, error: LymTerm, source: List<LymTerm>): List<LymTerm> =
        (if (signature.workerCarrier == null) listOf(system, error) else listOf(system)) + source

    internal fun sourceArgumentsFromCapture(
        capture: LymTerm, argument: LymTerm, accessor: (LName) -> LName,
    ): List<LymTerm> {
        val receiver = allocatedReceiver ?: return sourceArguments(capture, argument, accessor)
        val (address, packet) = EffectCallOperands.unpack(receiver.signature.boundPacketTypes(accessor), argument,
            accessor(EffectCallOperands.pair.child("first")), accessor(EffectCallOperands.pair.child("second")))
        return listOf(receiver.at(address, capture)) + receiver.signature.arguments.unpack(packet, accessor)
    }

    internal fun capturedWorker(
        system: LymTerm, error: LymTerm, accessor: (LName) -> LName, installedWorker: LName = signature.name,
    ): LymTerm {
        val source = sourceArgumentsFromCapture(bound(1), bound(0), accessor)
        val operands = workerArguments(system.weaken(2), error.weaken(2), signature.instance.typeArguments.map { it.weaken(2) } + source)
        val worker = operands.fold(LymTerm.Const(installedWorker, signature.instance.universeArguments) as LymTerm, LymTerm::App)
        val body = if (outcomeCarrier == null) worker else {
            check(error == outcomeCarrier) { "a concrete bound adapter needs its worker's own error carrier" }
            apply(EffectCleanupOperands.captureCall, listOf(system.weaken(2), error.weaken(2), returnType.weaken(2), worker))
        }
        return LymTerm.Lam(captureType, LymTerm.Lam(factoryArgumentType(bound(0), accessor), body))
    }

    internal fun abstractWorkerType(system: LymTerm, error: LymTerm, accessor: (LName) -> LName): LymTerm {
        val result = factoryResultFamily(bound(0), accessor)
        return LymTerm.Pi(null, captureType, LymTerm.Pi(null, result.domain,
            apply(EffectCore.computation, listOf(system.weaken(2), error.weaken(2), result.body))))
    }

    internal fun factoryParameters(system: LymTerm, error: LymTerm, accessor: (LName) -> LName): List<LymTerm> =
        listOf(system, error, captureType, signatureFamily(accessor), owner, ordinal)

    companion object {
        internal val factory = LName("lym.program.computation.BoundFactory")
        internal val create = preludeName("lym.program.computation.bindLinkedFactory")
        internal val signatureType = LName("lym.program.computation.Signature")
        private val signatureConstructor = signatureType.child("intro")
        // Ordinal zero is the ordinary call adapter, whose receiver is still an argument.
        internal val ordinal: LymTerm = CorePrelude.natLiteral(BigInteger.ONE)

        fun resolve(signature: EffectCallSignature): EffectBoundMethod? {
            val receiver = signature.parameterTypes.firstOrNull() ?: return null
            if (signature.arguments.typeParameters.isNotEmpty() || signature.returnType.maxLooseBVarIndex >= 0 || signature.nominalOwner == null ||
                nominalTypeHead(receiver)?.name != signature.nominalOwner) return null
            return EffectBoundMethod(signature)
        }

        internal fun forAllocation(
            signature: EffectCallSignature, slot: LName, slotSignature: VirtualSlotSignature,
            reference: LymTerm, metadataType: LymTerm?,
        ): EffectBoundMethod = EffectBoundMethod(signature,
            AllocatedReceiver(slot, slotSignature, metadataType ?: CorePrelude.unitType(), reference, metadataType != null))

        private fun apply(name: LName, arguments: List<LymTerm>): LymTerm =
            arguments.fold(LymTerm.Const(name, listOf(level(0))) as LymTerm, LymTerm::App)
    }
}
