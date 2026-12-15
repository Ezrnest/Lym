package lymc.sir

import lymc.core.CoreBinding
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.normalize
import lymc.core.outerBinders
import lymc.core.substituteParams
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.ParameterField
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.frozen

/** A logical call instance retains universe arguments and the erased prefix in the caller's authored scope. */
data class EffectCallInstance(
    val target: LName,
    val typeArguments: List<LymTerm> = emptyList(),
    val universeArguments: List<CoreLevel> = emptyList(),
    val packsValueIndices: Boolean = false,
)

private val unusedBinderValue = LymTerm.Const(CorePrelude.UNIT.child("unit"))

/** Remove the unused receiver while preserving binders from the applied class and preceding operands. */
internal fun LymTerm.withoutVirtualReceiver(preceding: Int): LymTerm? =
    when {
        maxLooseBVarIndex < preceding -> this
        usesOuterBinder(preceding) -> null
        else -> instantiateArgumentsUnder(listOf(unusedBinderValue), preceding)
    }

/** Worker operand order and the actual arguments of the declaration, including repacked value indices. */
internal data class EffectCallPacketArguments(
    val generics: List<LymTerm>, val workerOperands: List<LymTerm>,
    private val valueStart: Int, private val valueEnd: Int, private val observationEnd: Int,
) {
    val valueIndices: List<LymTerm> get() = workerOperands.subList(0, valueStart)
    val workerValues: List<LymTerm> get() = workerOperands.subList(0, valueEnd)
    val values: List<LymTerm> get() = workerOperands.subList(valueStart, valueEnd)
    val observations: List<LymTerm> get() = workerOperands.subList(valueEnd, observationEnd)
    /** The declaration already receives the indices in its generic arguments. */
    val declarationOperands: List<LymTerm> get() = workerOperands.subList(valueStart, workerOperands.size)
    val all: List<LymTerm> get() = generics + declarationOperands
    fun map(transform: (LymTerm) -> LymTerm): EffectCallPacketArguments =
        EffectCallPacketArguments(generics.map(transform), workerOperands.map(transform), valueStart, valueEnd, observationEnd)
}

enum class IndexedOperation(val intrinsic: String, val arity: Int) {
    READ("indexed.read", 2),
    WRITE("indexed.write", 3),
    SNAPSHOT("indexed.snapshot", 1),
}

/** An installed source call's authored telescope and the operands required by its Core encoding. */
class EffectCallSignature internal constructor(
    val name: LName,
    val arguments: EffectArgumentTelescope,
    val returnType: LymTerm,
    val ownerText: LymTerm,
    val ownerAccessor: LymTerm.Const,
    val errorBound: LymTerm.Const? = null,
    internal val mayEscape: Boolean = false,
    val nominalOwner: LName? = null,
    noThrow: Boolean = false,
    internal val workerCarrier: LymTerm? = null,
    val instance: EffectCallInstance = EffectCallInstance(name),
    val universeParameters: List<Int> = emptyList(),
    /** The signed contract stays in the authored scope. The argument packet below is specialized for this call. */
    val contract: CallableContract? = null,
    val indexedCall: IndexedCall? = null,
    val staticLeaf: Boolean = false,
) {
    constructor(
        name: LName, parameterTypes: List<LymTerm>, returnType: LymTerm, ownerText: LymTerm, ownerAccessor: LymTerm.Const,
        errorBound: LymTerm.Const? = null, mayEscape: Boolean = false, nominalOwner: LName? = null,
        requirements: List<EffectRequirement> = emptyList(), noThrow: Boolean = false, workerCarrier: LymTerm? = null,
        contextParameters: List<Int> = emptyList(),
    ) : this(name, EffectArgumentTelescope(parameterTypes, requirements, contextParameters), returnType, ownerText,
        ownerAccessor, errorBound, mayEscape, nominalOwner, noThrow, workerCarrier)

    /** Observation syntax consumes the slot itself, never a raw index with a pending precondition. */
    val indexedOperation: IndexedOperation? get() = indexedCall?.takeUnless { it.packsIndex }?.operation

    /** Rebuild both representations of the slot from the same checked call packet. */
    fun packIndex(operands: List<SirValue>, terms: List<LymTerm>): Pair<SirValue.Constructor, LymTerm> {
        val call = checkNotNull(indexedCall)
        val pack = checkNotNull(call.constructor)
        require(operands.size == arguments.workerDomains.size && terms.size == operands.size)
        val levels = call.universeParameters.zip(instance.universeArguments).toMap()
        val actuals = arguments.appliedTypeArguments + terms
        fun <T> fields(values: List<T>) = listOf(values[1]) + values.drop(parameterTypes.size)
        val slot = SirValue.Constructor(pack.family, pack.name, pack.universes.map { it.substituteParams(levels) },
            pack.genericArguments.map { it.instantiateLevels(levels).instantiateArguments(actuals) }, fields(operands))
        val head: LymTerm = LymTerm.Const(slot.name, slot.universes)
        return slot to (slot.genericArguments + fields(terms)).fold(head, LymTerm::App)
    }

    val parameterTypes: List<LymTerm> get() = arguments.parameterTypes
    val noThrow: Boolean = contract?.guarantees?.noThrow ?: noThrow
    val valueIndexPositions: List<Int> get() = arguments.valueIndexPositions

    fun resultFor(values: List<LymTerm>): LymTerm {
        require(values.size == parameterTypes.size)
        return returnType.instantiateArguments(values)
    }

    /** Keep the registered specialization in the checked owner equation, including
     * fixed models that need not occur in the input or result. The lets reduce to
     * the original owner text and introduce no runtime fields. */
    fun registeredOwner(added: Int): LymTerm = arguments.registeredOwner(ownerText, added)

    /** The result is indexed by the value fields of the actual call packet. */
    fun resultFamily(accessor: (LName) -> LName): LymTerm.Lam = arguments.resultFamily(returnType, accessor)

    /** A differently typed throw is delivered as part of the call's reply in the caller's computation. */
    fun outcomeCarrier(caller: LymTerm?): LymTerm.Const? = errorBound?.takeIf { !noThrow && it != caller }

    fun registeredResultFamily(
        accessor: (LName) -> LName, outcomeCarrier: LymTerm.Const?, universe: CoreLevel,
    ): LymTerm.Lam {
        val family = resultFamily(accessor)
        return if (outcomeCarrier == null) family else LymTerm.Lam(family.nameHint, family.domain,
            EffectCleanupOperands.exitType(outcomeCarrier, family.body, universe))
    }

    /** Instantiate the signed universe binders before applying any erased term arguments. */
    fun specializeUniverses(universeArguments: List<CoreLevel>): EffectCallSignature {
        require(universeArguments.size == universeParameters.size)
        if (universeArguments.isEmpty()) return this
        val levels = universeArguments.map(CoreLevel::normalize)
        val substitution = universeParameters.zip(levels).toMap()
        return EffectCallSignature(name, arguments.atUniverses(substitution), returnType.instantiateLevels(substitution),
            ownerText, ownerAccessor, errorBound, mayEscape, nominalOwner, noThrow, workerCarrier,
            instance.copy(universeArguments = java.util.List.copyOf(levels)), contract = contract, indexedCall = indexedCall)
    }

    /** Substitute checked arguments while keeping ordinary value and proof binders in scope. */
    fun instantiate(
        typeArguments: List<LymTerm>, universeArguments: List<CoreLevel> = emptyList(),
    ): EffectCallSignature = specializeUniverses(universeArguments).instantiateTypes(typeArguments)

    /** Fix registration-static arguments, leaving value indices to the actual logical packet. */
    fun packetize(universes: List<CoreLevel>, staticArgs: List<LymTerm>): EffectCallSignature {
        val signature = specializeUniverses(universes)
        val (telescope, result) = signature.arguments.moveValueIndices(staticArgs, signature.returnType, valueIndexPositions)
        return EffectCallSignature(name, telescope, result, ownerText, ownerAccessor, errorBound, mayEscape, nominalOwner,
            noThrow, workerCarrier, signature.instance.copy(typeArguments = java.util.List.copyOf(staticArgs), packsValueIndices = true),
            contract = contract, indexedCall = indexedCall)
    }

    /** Recover the source call at the current indices. A registration moves indices to
     * the logical packet and omits the decision rules that belong to source callers. */
    fun atValueIndices(indices: List<LymTerm>): EffectCallSignature {
        if (indices.isEmpty()) return this
        val source = arguments.atValueIndices(indices)
        val result = returnType.instantiateArgumentsUnder(indices, source.parameterTypes.size)
        return EffectCallSignature(name, source, result, ownerText, ownerAccessor, errorBound, mayEscape, nominalOwner,
            noThrow, workerCarrier, instance.copy(typeArguments = source.appliedTypeArguments, packsValueIndices = false),
            contract = contract, indexedCall = indexedCall)
    }

    private fun instantiateTypes(typeArguments: List<LymTerm>): EffectCallSignature {
        require(typeArguments.size == arguments.typeParameters.size)
        if (typeArguments.isEmpty()) return this
        val types = java.util.List.copyOf(typeArguments)
        val telescope = arguments.atTypes(types)
        return EffectCallSignature(name, telescope, returnType.instantiateArgumentsUnder(types, parameterTypes.size), ownerText, ownerAccessor, errorBound,
            mayEscape, nominalOwner, noThrow, workerCarrier, instance.copy(typeArguments = types), contract = contract,
            indexedCall = indexedCall)
    }

    /** Receiver-dependent virtual premises are proved at the caller, outside the implementation packet. */
    fun virtualWorkerSignature(): EffectCallSignature =
        EffectCallSignature(name, arguments.withRequirements(emptyList()), returnType, ownerText, ownerAccessor,
            errorBound, mayEscape, nominalOwner, noThrow, workerCarrier, instance, universeParameters, contract)

    /** Rebase an instantiated call under additional ambient bindings. */
    fun weakenAmbient(count: Int): EffectCallSignature = if (count == 0 || instance.typeArguments.none { it.maxLooseBVarIndex >= 0 }) this
        else EffectCallSignature(name, arguments.weakenAmbient(count), returnType.weaken(count, parameterTypes.size),
            ownerText, ownerAccessor, errorBound, mayEscape, nominalOwner, noThrow, workerCarrier, instance, universeParameters, contract,
            indexedCall)
}

/** One canonical packet for invoking and registering a virtual slot. */
internal class VirtualSlotSignature(
    val contract: CallableContract,
    val sourceArguments: EffectArgumentTelescope,
    val arguments: EffectArgumentTelescope,
    val returnType: LymTerm,
    val checksEntryRequirements: Boolean = false,
) {
    fun boundPacketTypes(accessor: (LName) -> LName): List<LymTerm> =
        listOf(LymTerm.Const(CorePrelude.NAT), arguments.argumentType(accessor))

    fun resultFamily(accessor: (LName) -> LName): LymTerm.Lam = arguments.resultFamily(returnType, accessor)

    fun boundResultFamily(accessor: (LName) -> LName): LymTerm.Lam {
        val types = boundPacketTypes(accessor)
        val domain = EffectCallOperands.argumentType(types)
        val result = resultFamily(accessor)
        if (!result.body.usesOuterBinder(0)) return LymTerm.Lam(domain, result.body)
        val (_, packet) = EffectCallOperands.unpack(types.map { it.weaken(1) }, bound(0), accessor(EffectCallOperands.pair.child("first")),
            accessor(EffectCallOperands.pair.child("second")))
        return LymTerm.Lam(domain, result.body.weaken(1, under = 1).instantiateArguments(listOf(packet)))
    }
}

/** The public method selected on the receiver's static view and its canonical dispatch slot. */
class VirtualEffectCall internal constructor(
    val target: LName,
    val slot: LName,
    val receiverType: LymTerm,
    internal val signature: VirtualSlotSignature,
    internal val receiverAddress: LymTerm,
    private val entryView: VirtualEntryView? = null,
) {
    val contract: CallableContract get() = entryView?.contract ?: signature.contract
    val sourceArguments: EffectArgumentTelescope get() = entryView?.arguments ?: signature.sourceArguments
    val arguments: EffectArgumentTelescope get() = signature.arguments
    val returnType: LymTerm get() = signature.returnType
    val checksEntryRequirements: Boolean get() = signature.checksEntryRequirements

    fun entryReceiver(receiver: LymTerm): LymTerm = entryView?.receiver?.apply(receiver) ?: receiver

    fun resultFor(values: List<LymTerm>): LymTerm = returnType.instantiateArguments(values)

    internal fun resultFamily(accessor: (LName) -> LName): LymTerm.Lam = signature.resultFamily(accessor)

    fun handleType(system: LymTerm, accessor: (LName) -> LName): LymTerm =
        EffectCore.functionHandle(system, signature.boundResultFamily(accessor))

    internal fun boundPacket(address: LymTerm, packet: LymTerm, accessor: (LName) -> LName): LymTerm =
        EffectCallOperands.pack(signature.boundPacketTypes(accessor), listOf(address, packet))

    fun select(system: LymTerm, receiver: LymTerm, accessor: (LName) -> LName): LymTerm =
        listOf(system, handleType(system, accessor), LymTerm.App(receiverAddress, receiver), CorePrelude.textLiteral(slot.value))
            .fold(LymTerm.Const(selection, listOf(level(0))) as LymTerm, LymTerm::App)

    fun invokeBound(
        system: LymTerm, error: LymTerm, handle: LymTerm, receiver: LymTerm, packet: LymTerm, accessor: (LName) -> LName,
    ): LymTerm {
        val result = signature.boundResultFamily(accessor)
        val actual = boundPacket(LymTerm.App(receiverAddress, receiver), packet, accessor)
        return listOf(system, error, result.domain, result, handle, actual)
            .fold(LymTerm.Const(EffectCore.invoke, listOf(level(0))) as LymTerm, LymTerm::App)
    }

    fun invoke(
        system: LymTerm, error: LymTerm, receiver: LymTerm, packet: LymTerm, accessor: (LName) -> LName,
    ): LymTerm {
        val result = resultFamily(accessor)
        val address = LymTerm.App(receiverAddress, receiver)
        val head = LymTerm.Const(operation, listOf(level(0)))
        return listOf(system, error, result.domain, result, address, CorePrelude.textLiteral(slot.value), packet)
            .fold(head as LymTerm, LymTerm::App)
    }

    internal companion object {
        val operation = LName("lym.program.computation.invokeVirtualSlot")
        val selection = LName("lym.program.computation.HeapOp.selectVirtual")
    }
}

internal class VirtualEntryView(
    val contract: CallableContract, val arguments: EffectArgumentTelescope, val receiver: NominalUpcast?,
)

/** An authored signature available to a peer before the group has been installed. */
data class EffectPeerSignature(
    val name: LName, val arguments: EffectArgumentTelescope, val returnType: LymTerm, val measure: EffectMeasure? = null,
) {
    fun resultFamily(accessor: (LName) -> LName): LymTerm.Lam = arguments.resultFamily(returnType, accessor)

    fun resultFor(values: List<LymTerm>): LymTerm = returnType.instantiateArguments(values)
}

/** Open over the authored parameters, entry observations, and preceding proofs in declaration order. */
data class EffectRequirement(val name: String?, val proposition: LymTerm, val runtime: RuntimeRequirement? = null) {
    constructor(requirement: CallRequirement, proposition: LymTerm) : this(requirement.name, proposition, requirement.runtime) {
        require(requirement.isStatic == (runtime == null)) { "an effect precondition needs its declared runtime binding" }
    }

    val callRequirement: CallRequirement get() = CallRequirement(name, isStatic = runtime == null, runtime = runtime)
}

/** A logical entry value. Its receiver slot belongs to the original authored value telescope. */
data class EffectEntryObservation(val parameter: Int, val projection: SirHeapProjection, val type: LymTerm, val sort: CoreLevel) {
    val field: ParameterField? get() = (projection as? SirHeapProjection.Field)?.let { ParameterField(parameter, it.field) }
}

/** Hidden field operands belong to the checked entry, never to the list of authored arguments. */
class LinkedEntrySignature internal constructor(val name: LName, observedFields: List<ParameterField>) {
    val observedFields: List<ParameterField> = java.util.List.copyOf(observedFields)
}

/** Core packs proof-carrying calls using checked Prelude records. Runtime calls retain only data parameters. */
class EffectArgumentTelescope private constructor(
    private val sourceParameters: List<LymTerm>, private val sourceRequirements: List<EffectRequirement>,
    private val capture: Capture?,
    /** Authored source slots, including the receiver for a bound method. */
    val callSignature: CallableSignature,
    /** The erased generic prefix, including both type parameters and static value indices. */
    val typeParameters: List<CoreBinding>,
    /** The checked sort of each ordinary parameter in the authored telescope. */
    val parameterSorts: List<CoreLevel>,
    private val typeApplication: TypeApplication? = null,
    /** Normalized at the authored signature, before any erased arguments are supplied. */
    internal val callbackParameters: Map<Int, EffectCallbackType.Shape> = emptyMap(),
    private val packedTypes: PackedTypes? = null,
    /** Sorts of the erased value-index domains established by the checked signature. */
    private val valueIndexSorts: List<CoreLevel> = emptyList(),
    private val sourceObservations: List<EffectEntryObservation> = emptyList(),
) {
    constructor(
        parameterTypes: List<LymTerm>, requirements: List<EffectRequirement>, contextParameters: List<Int> = emptyList(),
        typeParameters: List<CoreBinding> = emptyList(),
        parameterSorts: List<CoreLevel> = List(parameterTypes.size) { level(1) },
        entryObservations: List<EffectEntryObservation> = emptyList(),
        ghostParameters: List<Int> = emptyList(),
    ) : this(
        java.util.List.copyOf(parameterTypes), java.util.List.copyOf(requirements.map { requirement ->
            val runtime = requirement.runtime ?: return@map requirement
            requirement.copy(runtime = runtime.frozen())
        }), null,
        CallableSignature(CallPhase.EFFECTFUL, typeParameters.size, typeParameters.size + parameterTypes.size,
            requirements.map(EffectRequirement::callRequirement), contextParameters, ghostParameters),
        java.util.List.copyOf(typeParameters),
        java.util.List.copyOf(parameterSorts),
        sourceObservations = java.util.List.copyOf(entryObservations),
    )

    init {
        require(parameterSorts.size == sourceParameters.size)
        require(sourceObservations.none { typeParameters.size + it.parameter in callSignature.ghostParameters }) {
            "an entry observation needs an executable receiver"
        }
    }

    /** Value-slot index in this telescope, after specialization and optional receiver capture. */
    fun isGhostArgument(position: Int): Boolean =
        typeParameters.size + position + (if (capture == null) 0 else 1) in callSignature.ghostParameters

    private class Capture(val type: LymTerm, val value: LymTerm) {
        fun specialize(term: LymTerm, preceding: Int): LymTerm =
            term.instantiateArgumentsUnder(listOf(value), preceding)
    }

    private class TypeApplication(val declaration: EffectArgumentTelescope, val actual: List<LymTerm>)

    private class PackedTypes(val declaration: EffectArgumentTelescope, val actual: List<LymTerm>, val moving: List<Int>) {
        val width = moving.size

        fun arguments(values: List<LymTerm>): List<LymTerm> {
            val fixed = actual.iterator()
            val moved = values.iterator()
            return declaration.typeParameters.indices.map { if (it in moving) moved.next() else fixed.next() }
        }
    }

    /** Fix types, propositions, higher-universe specifications and their dependencies
     * at registration. Only independent Type 0 indices vary with each invocation.
     * Decide before specializing universes, so the public calling convention is stable. */
    internal val valueIndexPositions: List<Int> get() {
        val data = typeParameters.indices.filter { !isEffectTypeParameter(typeParameters[it].type) }
        if (valueIndexSorts.all { it.equivalentTo(level(1)) }) return data
        val fixed = data.filterIndexedTo(mutableSetOf()) { index, _ -> !valueIndexSorts[index].equivalentTo(level(1)) }
        for (index in data.asReversed()) {
            if (index in fixed) typeParameters[index].type.outerBinders().mapTo(fixed) { index - 1 - it }
        }
        return data.filterNot(fixed::contains)
    }

    /** Project the authored prefix onto its registration slots. Each retained domain
     * is independent of every removed binder and still sees all preceding fixed ones. */
    internal fun registrationParameters(moving: List<Int>): List<CoreBinding> = buildList {
        val prior = mutableListOf<LymTerm>()
        for ((slot, binding) in typeParameters.withIndex()) {
            if (slot in moving) {
                prior.add(unusedBinderValue)
                continue
            }
            check(moving.none { it < slot && binding.type.usesOuterBinder(slot - 1 - it) })
            add(binding.copy(type = binding.type.instantiateArguments(prior)))
            prior.replaceAll { it.weaken(1) }
            prior.add(bound(0))
        }
    }

    internal fun registeredOwner(owner: LymTerm, added: Int): LymTerm {
        val fixed = when {
            typeApplication != null -> typeApplication.declaration.typeParameters
            packedTypes != null -> packedTypes.declaration.registrationParameters(packedTypes.moving)
            else -> return owner
        }
        if (fixed.all { isEffectTypeParameter(it.type) }) return owner
        val actual = typeApplication?.actual ?: checkNotNull(packedTypes).actual
        return fixed.foldRightIndexed(owner) { slot, binder, tail ->
            val domain = binder.type.instantiateArguments(actual.take(slot))
            LymTerm.Let(domain.weaken(added + slot), actual[slot].weaken(added + slot), tail)
        }
    }

    /** Checked erased arguments rebased together with this instantiated telescope. */
    internal val appliedTypeArguments: List<LymTerm> get() = typeApplication?.actual.orEmpty()

    internal fun atValueIndices(indices: List<LymTerm>): EffectArgumentTelescope {
        val packed = checkNotNull(packedTypes)
        require(indices.size == packed.width)
        return packed.declaration.atTypes(packed.arguments(indices))
    }

    internal fun withCallbackParameters(parameters: Map<Int, EffectCallbackType.Shape>): EffectArgumentTelescope =
        if (parameters.isEmpty() && callbackParameters.isEmpty()) this else EffectArgumentTelescope(
            sourceParameters, sourceRequirements, capture, callSignature, typeParameters, parameterSorts, typeApplication,
            java.util.Collections.unmodifiableMap(LinkedHashMap(parameters)), packedTypes, valueIndexSorts, sourceObservations)

    internal fun withValueIndexSorts(sorts: List<CoreLevel>): EffectArgumentTelescope {
        require(sorts.size == typeParameters.count { !isEffectTypeParameter(it.type) })
        if (sorts == valueIndexSorts) return this
        return EffectArgumentTelescope(sourceParameters, sourceRequirements, capture, callSignature, typeParameters, parameterSorts,
            typeApplication, callbackParameters, packedTypes, java.util.List.copyOf(sorts), sourceObservations)
    }

    internal fun withRequirements(requirements: List<EffectRequirement>): EffectArgumentTelescope =
        EffectArgumentTelescope(parameterTypes, requirements, callSignature.contextParameters, typeParameters,
            parameterSorts, entryObservations, callSignature.ghostParameters).withValueIndexSorts(valueIndexSorts).withCallbackParameters(callbackParameters)

    /** Whether a static premise is indexed by the authored receiver as well as by data operands. */
    fun requiresVirtualReceiver(): Boolean = requirements.withIndex().any { (index, premise) ->
        premise.proposition.usesOuterBinder(parameterTypes.lastIndex + entryObservations.size + index)
    }

    /** The checked callable shape in the same telescope as this parameter's declared type. */
    fun callbackParameter(position: Int): EffectCallbackType.Shape? = callbackParameters[position]

    internal fun callbackShapeAt(position: Int, precedingArguments: List<LymTerm>, typeArguments: List<LymTerm> = emptyList()):
        EffectCallbackType.Shape? = callbackParameters[position]?.let { shape ->
            require(precedingArguments.size == position && typeArguments.size == typeParameters.size)
            shape.instantiate(typeArguments + precedingArguments)
        }

    internal fun callbackShapeForPacket(position: Int, decoded: EffectCallPacketArguments): EffectCallbackType.Shape? =
        if (packedTypes == null) callbackShapeAt(position, decoded.values.take(position))
        else packedTypes.declaration.callbackShapeAt(position, decoded.values.take(position), decoded.generics)

    internal fun atUniverses(substitution: Map<Int, CoreLevel>): EffectArgumentTelescope {
        check(capture == null && typeApplication == null)
        val parameters = sourceParameters.map { it.instantiateLevels(substitution) }
        val requirements = sourceRequirements.map {
            it.copy(proposition = it.proposition.instantiateLevels(substitution), runtime = it.runtime?.atUniverses(substitution))
        }
        val prefix = typeParameters.map { CoreBinding(it.nameHint, it.type.instantiateLevels(substitution)) }
        val observations = sourceObservations.map {
            it.copy(type = it.type.instantiateLevels(substitution), sort = it.sort.substituteParams(substitution).normalize())
        }
        return EffectArgumentTelescope(parameters, requirements, callSignature.contextParameters, prefix,
            parameterSorts = parameterSorts.map { it.substituteParams(substitution).normalize() },
            entryObservations = observations, ghostParameters = callSignature.ghostParameters).withValueIndexSorts(
            valueIndexSorts.map { it.substituteParams(substitution).normalize() }).withCallbackParameters(
            callbackParameters.mapValues { (_, shape) -> shape.atUniverses(substitution) })
    }

    /** Apply the erased telescope with ordinary arguments, heap observations and evidence still in scope. */
    internal fun atTypes(types: List<LymTerm>): EffectArgumentTelescope {
        require(types.size == typeParameters.size)
        if (types.isEmpty()) return this
        val observations = entryObservations.mapIndexed { index, observation ->
            observation.copy(type = observation.type.instantiateArgumentsUnder(types, parameterTypes.size + index))
        }
        val evidence = requirements.mapIndexed { index, requirement ->
            val preceding = parameterTypes.size + observations.size + index
            val runtime = requirement.runtime?.let { binding ->
                binding.copy(decisionArguments = binding.decisionArguments.map { operand ->
                    when (operand) {
                        is RuntimeDecisionArgument.Parameter -> operand.copy(position = operand.position - types.size)
                        is RuntimeDecisionArgument.Observation, is RuntimeDecisionArgument.Literal -> operand
                    }
                },
                    decisionStaticArguments = binding.decisionStaticArguments.map { it.instantiateArgumentsUnder(types, preceding) },
                    failure = binding.failure.copy(arguments = binding.failure.arguments.map { operand ->
                        when (operand) {
                            is RuntimeRequirementArgument.Parameter -> operand.copy(position = operand.position - types.size)
                            is RuntimeRequirementArgument.Literal, is RuntimeRequirementArgument.SourceText -> operand
                        }
                    }))
            }
            requirement.copy(proposition = requirement.proposition.instantiateArgumentsUnder(types, preceding), runtime = runtime)
        }
        val values = parameterTypes.mapIndexed { index, type -> type.instantiateArgumentsUnder(types, index) }
        return appliedTypes(types, values, evidence, observations)
    }

    internal fun appliedTypes(
        types: List<LymTerm>, parameters: List<LymTerm>, requirements: List<EffectRequirement>,
        observations: List<EffectEntryObservation>,
    ): EffectArgumentTelescope {
        val ordinary = EffectArgumentTelescope(parameters, requirements, callSignature.contextParameters.map { it - types.size },
            parameterSorts = parameterSorts, entryObservations = observations,
            ghostParameters = callSignature.ghostParameters.map { it - types.size })
        return EffectArgumentTelescope(ordinary.sourceParameters, ordinary.sourceRequirements, null, ordinary.callSignature,
            emptyList(), ordinary.parameterSorts, TypeApplication(this, types), sourceObservations = ordinary.sourceObservations).withCallbackParameters(
            callbackParameters.mapValues { (position, shape) -> shape.instantiate(types, under = position) })
    }

    internal fun moveValueIndices(
        fixed: List<LymTerm>, result: LymTerm, moving: List<Int>,
    ): Pair<EffectArgumentTelescope, LymTerm> {
        check(capture == null && typeApplication == null && packedTypes == null)
        val layout = PackedTypes(this, fixed, java.util.List.copyOf(moving))
        require(layout.width != 0 && fixed.size + layout.width == typeParameters.size)
        val data = typeParameters.indices.filter { !isEffectTypeParameter(typeParameters[it].type) }
        check(valueIndexSorts.size == data.size && moving == data.filter { it in moving }) {
            "an index packet needs its ordered checked domains"
        }
        val sorts = valueIndexSorts.filterIndexed { index, _ -> data[index] in moving }
        val positions = ArrayList<LymTerm>(typeParameters.size)
        val domains = buildList {
            val static = fixed.iterator()
            for ((ordinal, binding) in typeParameters.withIndex()) {
                if (ordinal in moving) {
                    add(binding.type.instantiateArguments(positions))
                    positions.replaceAll { it.weaken(1) }
                    positions.add(bound(0))
                } else positions.add(static.next().weaken(size))
            }
        }
        fun substitute(term: LymTerm, preceding: Int) =
            term.instantiateArgumentsUnder(positions, preceding)
        val values = parameterTypes.mapIndexed { position, type -> substitute(type, position) }
        val observations = entryObservations.mapIndexed { index, observation ->
            observation.copy(type = substitute(observation.type, values.size + index))
        }
        val proofDomains = requirements.mapIndexed { index, requirement ->
            requirement.copy(proposition = substitute(requirement.proposition, values.size + observations.size + index), runtime = null)
        }
        val packet = EffectArgumentTelescope(domains + values, proofDomains, parameterSorts = sorts + parameterSorts,
            entryObservations = observations, ghostParameters = callSignature.ghostParameters.map { it - fixed.size })
        return EffectArgumentTelescope(packet.sourceParameters, packet.sourceRequirements, null, packet.callSignature,
            emptyList(), packet.parameterSorts, packedTypes = layout, sourceObservations = packet.sourceObservations) to substitute(result, values.size)
    }

    internal fun weakenAmbient(count: Int): EffectArgumentTelescope {
        if (count == 0 || capture == null && typeApplication?.actual.orEmpty().none { it.maxLooseBVarIndex >= 0 } &&
            packedTypes?.actual.orEmpty().none { it.maxLooseBVarIndex >= 0 }) return this
        val outer = typeParameters.size + if (capture == null) 0 else 1
        val domains = sourceParameters.mapIndexed { index, type -> type.weaken(count, outer + index) }
        val observations = sourceObservations.mapIndexed { index, observation ->
            observation.copy(type = observation.type.weaken(count, outer + domains.size + index))
        }
        val requirements = sourceRequirements.mapIndexed { index, requirement ->
            val preceding = outer + domains.size + observations.size + index
            val runtime = requirement.runtime?.let { binding ->
                binding.copy(decisionStaticArguments = binding.decisionStaticArguments.map { it.weaken(count, preceding) })
            }
            requirement.copy(proposition = requirement.proposition.weaken(count, preceding), runtime = runtime)
        }
        val receiver = capture?.let { Capture(it.type.weaken(count), it.value.weaken(count)) }
        val types = typeApplication?.let { TypeApplication(it.declaration, it.actual.map { type -> type.weaken(count) }) }
        return EffectArgumentTelescope(domains, requirements, receiver, callSignature, typeParameters, parameterSorts, types,
            callbackParameters.mapValues { (position, shape) -> shape.weaken(count, under = typeParameters.size + position) },
            packedTypes?.let { PackedTypes(it.declaration, it.actual.map { term -> term.weaken(count) }, it.moving) }, valueIndexSorts, observations)
    }

    val parameterTypes: List<LymTerm> = if (capture == null) sourceParameters else java.util.List.copyOf(
        sourceParameters.mapIndexed { index, type -> capture.specialize(type, index) })
    /** Each type is open over the generic prefix, value parameters, and preceding observations. */
    val entryObservations: List<EffectEntryObservation> = if (capture == null) sourceObservations else java.util.List.copyOf(
        sourceObservations.mapIndexed { index, observation ->
            observation.copy(type = capture.specialize(observation.type, sourceParameters.size + index))
        })
    val requirements: List<EffectRequirement> = if (capture == null) sourceRequirements else java.util.List.copyOf(
        sourceRequirements.mapIndexed { index, requirement ->
            requirement.copy(proposition = capture.specialize(requirement.proposition, sourceParameters.size + sourceObservations.size + index))
        })

    /** Entry observation slots needed to establish one precondition. */
    fun observationPositionsForRequirement(ordinal: Int): Set<Int> {
        val requirement = requirements[ordinal]
        val runtime = requirement.runtime
        if (entryObservations.isEmpty() && runtime?.decisionArguments.orEmpty().none { it is RuntimeDecisionArgument.Observation }) {
            return emptySet()
        }
        val observationStart = typeParameters.size + parameterTypes.size
        val prefixSize = observationStart + entryObservations.size + ordinal
        return buildSet {
            fun collect(term: LymTerm) {
                for (binder in term.outerBinders()) {
                    val position = prefixSize - 1 - binder - observationStart
                    if (position in entryObservations.indices) add(position)
                }
            }
            collect(requirement.proposition)
            if (runtime != null) {
                runtime.decisionStaticArguments.forEach(::collect)
                for (argument in runtime.decisionArguments) {
                    if (argument is RuntimeDecisionArgument.Observation) add(argument.position)
                }
            }
        }
    }

    private val dataDomains = if (entryObservations.isEmpty()) parameterTypes else parameterTypes + entryObservations.map { it.type }
    private val dataSorts = if (entryObservations.isEmpty()) parameterSorts else parameterSorts + entryObservations.map { it.sort }
    val workerDomains: List<LymTerm> = java.util.List.copyOf(dataDomains + requirements.map { it.proposition })
    /** The source declaration omits deployment evidence between the erased prefix and its operands. */
    internal val declarationDomains: List<LymTerm>
        get() = if (typeParameters.isEmpty()) workerDomains else typeParameters.map { it.type } + workerDomains

    internal fun declarationOperands(inputs: List<LymTerm>): EffectCallPacketArguments {
        require(inputs.size == typeParameters.size + workerDomains.size)
        return decodeOperands(inputs.drop(typeParameters.size), inputs.take(typeParameters.size))
    }

    internal val proofSlots: List<Int> get() = dataSorts.indices.filter { dataSorts[it].equivalentTo(level(0)) } +
        (dataDomains.size until workerDomains.size)

    /** The result is authored before observations and proofs and follows both in the worker. */
    fun resultInWorkerScope(authoredResult: LymTerm): LymTerm = authoredResult.weaken(entryObservations.size + requirements.size)

    /** Identify a directly forwarded type parameter in the erased prefix. */
    internal fun typeParameterOf(argument: LymTerm): Int? =
        (argument as? LymTerm.BVar)?.let { typeParameters.lastIndex - it.index }
            ?.takeIf { it in typeParameters.indices && isEffectTypeParameter(typeParameters[it].type) }

    internal fun captureFirst(value: LymTerm): EffectArgumentTelescope {
        require(capture == null && typeParameters.isEmpty())
        return EffectArgumentTelescope(parameterTypes.drop(1), requirements, Capture(parameterTypes.first(), value),
            callSignature, typeParameters, parameterSorts.drop(1), sourceObservations = entryObservations).withCallbackParameters(buildMap {
                for ((position, shape) in callbackParameters) if (position > 0) {
                    put(position - 1, shape.instantiate(listOf(value), under = position - 1))
                }
            })
    }

    /** A slot packet has its address outside the authored argument data and cannot depend on the receiver. */
    internal fun virtualArguments(): EffectArgumentTelescope? {
        if (typeParameters.isNotEmpty() || parameterTypes.isEmpty() || callSignature.contextParameters.isNotEmpty() ||
            callSignature.ghostParameters.isNotEmpty()) return null
        val operands = parameterTypes.drop(1).mapIndexed { index, type -> type.withoutVirtualReceiver(index) ?: return null }
        // Observation paths keep their authored receiver position. Only their domains enter the slot packet.
        val observations = entryObservations.mapIndexed { index, observation ->
            if (observation.parameter !in parameterTypes.indices || observation.projection !is SirHeapProjection.Field) return null
            observation.copy(type = observation.type.withoutVirtualReceiver(operands.size + index) ?: return null)
        }
        val premises = requirements.mapIndexed { index, requirement ->
            val lastOperand = operands.size + observations.size + index
            val proposition = requirement.proposition.withoutVirtualReceiver(lastOperand) ?: return null
            val runtime = requirement.runtime
            if (runtime != null && (runtime.decisionArguments.any { it is RuntimeDecisionArgument.Parameter && it.position == 0 } ||
                runtime.decisionStaticArguments.any { it.usesOuterBinder(lastOperand) } ||
                runtime.failure.arguments.any { it is RuntimeRequirementArgument.Parameter && it.position == 0 })) return null
            // The caller establishes the authored premise. The packet carries its evidence.
            requirement.copy(proposition = proposition, runtime = null)
        }
        return EffectArgumentTelescope(operands, premises, parameterSorts = parameterSorts.drop(1),
            entryObservations = observations).withCallbackParameters(callbackParameters.filterKeys { it > 0 }.map { (index, shape) ->
                (index - 1) to shape.instantiate(listOf(unusedBinderValue), under = index - 1)
            }.toMap())
    }

    internal fun closedPacketReferences(accessor: (LName) -> LName): Set<LymTerm> = buildSet {
        if (requirements.isEmpty()) return@buildSet
        packet(accessor) { term ->
            if (term.maxLooseBVarIndex < 0 && term.maxUniverseParameterId < 0) add(term)
        }
    }

    fun argumentType(accessor: (LName) -> LName): LymTerm = packet(accessor).type

    private val telescopePacket by lazy { EffectTelescopePacket(dataDomains, dataSorts) }

    internal val hasDependentPacket: Boolean get() = telescopePacket.dependent

    val argumentSort: CoreLevel get() = telescopePacket.sort.let { data ->
        if (requirements.isEmpty()) data else EffectValueRefinement.resultSort(data)
    }

    internal fun resultFamily(authoredResult: LymTerm, accessor: (LName) -> LName): LymTerm.Lam {
        val packet = packet(accessor)
        val result = if (authoredResult.maxLooseBVarIndex < 0) authoredResult else {
            val values = packet.unpack(bound(0), addedBinders = 1).take(parameterTypes.size)
            authoredResult.weaken(1, parameterTypes.size).instantiateArguments(values)
        }
        return LymTerm.Lam(packet.type, result)
    }

    fun unpack(packed: LymTerm, accessor: (LName) -> LName): List<LymTerm> = packet(accessor).unpack(packed)

    internal fun decode(packed: LymTerm, accessor: (LName) -> LName): EffectCallPacketArguments =
        decodeOperands(unpack(packed, accessor))

    internal fun decodeOperands(
        operands: List<LymTerm>, authoredGenerics: List<LymTerm> = appliedTypeArguments,
    ): EffectCallPacketArguments {
        val indices = packedTypes?.width ?: 0
        val generics = packedTypes?.arguments(operands.take(indices)) ?: authoredGenerics
        return EffectCallPacketArguments(generics, operands, indices, parameterTypes.size, dataDomains.size)
    }

    fun pack(arguments: List<LymTerm>, accessor: (LName) -> LName): LymTerm {
        require(arguments.size == workerDomains.size)
        return packet(accessor).pack(arguments)
    }

    /** Check the candidate packet's structure. The caller verifies the returned actual operands. */
    internal fun checkedConstructorArguments(
        packed: LymTerm, accessor: (LName) -> LName, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>,
        reject: (String) -> Nothing,
    ): List<LymTerm> = buildList {
        packet(accessor).constructorArguments(packed, operands, reject, this)
    }

    private interface Packet {
        val type: LymTerm
        val sort: CoreLevel
        fun unpack(value: LymTerm, addedBinders: Int = 0): List<LymTerm>
        fun pack(arguments: List<LymTerm>): LymTerm
        fun constructorArguments(
            packed: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>,
            reject: (String) -> Nothing, arguments: MutableList<LymTerm>,
        )
    }

    private fun dataPacket(data: EffectTelescopePacket, accessor: (LName) -> LName): Packet = object : Packet {
        override val type get() = data.type
        override val sort get() = data.sort
        override fun unpack(value: LymTerm, addedBinders: Int): List<LymTerm> = data.unpack(value, accessor, addedBinders)
        override fun pack(arguments: List<LymTerm>): LymTerm = data.pack(arguments.take(dataDomains.size))
        override fun constructorArguments(
            packed: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>, reject: (String) -> Nothing,
            arguments: MutableList<LymTerm>,
        ) { arguments.addAll(data.constructorArguments(packed, operands, reject)) }
    }

    private fun proofPacket(previous: Packet, predicate: LymTerm, position: Int, accessor: (LName) -> LName): Packet =
        object : Packet {
            private val refinement = EffectValueRefinement(previous.type, predicate, previous.sort)
            override val type = refinement.type
            override val sort = EffectValueRefinement.resultSort(previous.sort)
            override fun unpack(value: LymTerm, addedBinders: Int): List<LymTerm> {
                val current = refinement.weaken(addedBinders)
                val data = current.value(value, accessor)
                val proof = current.property(value, accessor)
                return previous.unpack(data, addedBinders) + proof
            }
            override fun pack(arguments: List<LymTerm>): LymTerm =
                refinement.pack(previous.pack(arguments), arguments[position])

            override fun constructorArguments(
                packed: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>,
                reject: (String) -> Nothing, arguments: MutableList<LymTerm>,
            ) {
                val (type, predicate, value, proof) = operands(packed, refinement.constructor, 4)
                if (type != previous.type || predicate != refinement.predicate) {
                    reject("packet changes its precondition telescope")
                }
                previous.constructorArguments(value, operands, reject, arguments)
                arguments.add(proof)
            }
        }

    private fun packet(accessor: (LName) -> LName, recordReference: ((LymTerm) -> Unit)? = null): Packet {
        require(typeParameters.isEmpty()) { "an effect call packet requires instantiated type arguments" }
        val instantiation = typeApplication
        val openTypes = instantiation?.takeIf { sourceRequirements.isNotEmpty() && it.actual.any { type -> type.maxLooseBVarIndex >= 0 } }
        var packet = dataPacket(telescopePacket, accessor)
        var formalPacket = capture?.let {
            dataPacket(EffectTelescopePacket(sourceParameters + sourceObservations.map { it.type }, dataSorts), accessor)
        } ?: openTypes?.let { dataPacket(it.declaration.telescopePacket, accessor) }
        for ((index, requirement) in sourceRequirements.withIndex()) {
            val position = dataDomains.size + index
            fun predicate(previous: Packet, proposition: LymTerm, arity: Int): LymTerm.Lam {
                val inputs = previous.unpack(bound(0), addedBinders = 1)
                val source = if (capture == null) inputs else listOf(bound(1)) + inputs
                return LymTerm.Lam(previous.type, proposition.weaken(1, arity).instantiateArguments(source))
            }
            val applied = if (formalPacket == null) predicate(packet, requirement.proposition, position) else {
                val formal = checkNotNull(formalPacket)
                val proposition = openTypes?.declaration?.requirements?.get(index)?.proposition ?: requirement.proposition
                val formalPredicate = predicate(formal, proposition, position + if (capture == null) 0 else 1)
                formalPacket = proofPacket(formal, formalPredicate, position, accessor)
                // Authorize the closed signed predicate. Actual types and receivers remain ordinary operands.
                val abstraction = if (openTypes == null) LymTerm.Lam(checkNotNull(capture).type, formalPredicate) else
                    openTypes.declaration.typeParameters.foldRight(formalPredicate as LymTerm) { binder, body ->
                        LymTerm.Lam(binder.nameHint, binder.type, body)
                    }
                recordReference?.invoke(abstraction)
                if (openTypes == null) LymTerm.App(abstraction, checkNotNull(capture).value)
                else openTypes.actual.fold(abstraction, LymTerm::App)
            }
            packet = proofPacket(packet, applied, position, accessor)
            recordReference?.invoke(applied)
            recordReference?.invoke(packet.type)
        }
        return packet
    }
}

/** Core operand conventions for authored calls and control edges. */
object EffectCallOperands {
    internal val pair = EffectValuePacket.pair
    internal val pairLevels = listOf(level(1), level(1))

    fun argumentType(parameterTypes: List<LymTerm>, sorts: List<CoreLevel> = List(parameterTypes.size) { level(1) }): LymTerm =
        EffectValuePacket(parameterTypes, sorts).type

    fun pack(
        parameterTypes: List<LymTerm>, arguments: List<LymTerm>, sorts: List<CoreLevel> = List(parameterTypes.size) { level(1) },
    ): LymTerm = EffectValuePacket(parameterTypes, sorts).pack(arguments)

    fun packetLambda(
        types: List<LymTerm>, inner: LymTerm, accessor: (LName) -> LName, sorts: List<CoreLevel> = List(types.size) { level(1) },
    ): LymTerm.Lam = EffectValuePacket(types, sorts).bind(inner, accessor)

    fun unpack(
        types: List<LymTerm>, value: LymTerm, accessor: (LName) -> LName, sorts: List<CoreLevel> = List(types.size) { level(1) },
    ): List<LymTerm> = EffectValuePacket(types, sorts).unpack(value, accessor)

    internal fun unpack(
        parameterTypes: List<LymTerm>, value: LymTerm, first: LName, second: LName,
    ): List<LymTerm> = EffectValuePacket(parameterTypes).unpack(value, first, second)
}
