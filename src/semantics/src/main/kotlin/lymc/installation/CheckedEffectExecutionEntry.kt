package lymc.installation

import java.util.IdentityHashMap
import java.util.concurrent.ConcurrentHashMap
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.normalize
import lymc.core.render
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallInstance
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.VirtualEffectCall
import lymc.sir.effectTerminators

/** An actual field used by the installed worker, in the order of its nominal storage. */
class CheckedEffectField internal constructor(val owner: RuntimeNominalType, val slot: Int)

/** The retained position of the Size carried by a checked Index for an installed slot request. */
class CheckedEffectArrayIndex internal constructor(val type: RuntimeDataType, val valueSlot: Int)

/** All runtime projections of a request come from the same installed layout. */
private sealed interface RuntimeHeapRequest {
    class Allocation(val instance: RuntimeNominalType) : RuntimeHeapRequest
    open class Field(val field: CheckedEffectField) : RuntimeHeapRequest
    class ArraySlot(field: CheckedEffectField, val index: CheckedEffectArrayIndex) : Field(field)
    sealed class Indexed(val array: RuntimeDataType) : RuntimeHeapRequest
    class IndexedStorage(array: RuntimeDataType, val contents: RuntimeDataType) : Indexed(array)
    class IndexedSlot(array: RuntimeDataType, val index: CheckedEffectArrayIndex) : Indexed(array)
}

/** An installed final member and the exact operation that binds one of its receivers. */
class CheckedBoundMethod internal constructor(val site: SirEffectTerminator.BindMethod, val target: CheckedEffectTarget)

class CheckedCallbackBinding internal constructor(
    val target: CheckedEffectTarget, val type: RuntimeCallable, typeArguments: Map<Int, RuntimeValueType>,
    retainedParameters: List<Int>, retainedCaptures: List<Int>,
) {
    val retainedCaptures: List<Int> = java.util.List.copyOf(retainedCaptures)
    val typeArguments: Map<Int, RuntimeValueType> = java.util.Map.copyOf(typeArguments)
    internal val retainedParameters: List<Int> = java.util.List.copyOf(retainedParameters)
}

class CheckedEffectMatch internal constructor(val type: RuntimeDataType, cases: List<RuntimeConstructorShape>, excluded: List<LName>) {
    val cases: List<RuntimeConstructorShape> = java.util.List.copyOf(cases)
    val excluded: List<LName> = java.util.List.copyOf(excluded)
}

/** The selected executable and, for an indirect call, its checked capture site. */
class CheckedEffectInvocation internal constructor(
    val target: CheckedEffectTarget, val binding: SirEffectTerminator.BindMethod?,
    val exception: RuntimeNominalType?,
    typeArguments: Map<Int, RuntimeValueType> = emptyMap(),
    nominalInstantiations: Map<RuntimeNominalType, RuntimeNominalType> = emptyMap(),
) {
    val receiverOffset: Int get() = if (binding == null) 0 else 1
    val typeArguments: Map<Int, RuntimeValueType> = java.util.Map.copyOf(typeArguments)
    val nominalInstantiations: Map<RuntimeNominalType, RuntimeNominalType> = java.util.Map.copyOf(nominalInstantiations)
}

/** A checked virtual call and the source view used to select the slot on its actual receiver. */
class CheckedRuntimeVirtualInvocation internal constructor(
    val slot: LName, val target: LName, val receiver: SirValue.Local, val receiverType: RuntimeNominalType,
    val signature: RuntimeVirtualSignature, val binding: SirEffectTerminator.BindMethod?,
) {
    val argumentTypes: List<LymTerm> get() = signature.argumentTypes
    val returnType: LymTerm get() = signature.returnType
    fun runtimeArgumentTypeOf(index: Int): RuntimeValueType? = signature.runtimeArgumentTypeOf(index)
    fun runtimeReturnType(): RuntimeValueType? = signature.runtimeReturnType()
}

/** A frozen table of installed members. Edges address members without recursively constructing them. */
internal class CheckedEffectExecutionGraph(
    workers: List<Worker>,
    nominalType: (LymTerm) -> RuntimeNominalType?,
) {
    class Worker(
        val program: EffectCallBinding,
        val implementation: LymKernel,
        val visibleNames: Set<LName>,
        val runtimeTypes: RuntimeTypeBindings,
    ) {
        val targets: List<LName> get() = (program as? CheckedEffectProgram)?.executionTargets.orEmpty()
    }

    private val members: List<CheckedEffectTarget>

    init {
        val slotOf = workers.withIndex().associate { it.value.program.name to it.index }
        check(slotOf.size == workers.size) { "duplicate checked effect execution member" }
        members = java.util.List.copyOf(workers.map { worker ->
            val edges = worker.targets.associateWith(slotOf::getValue)
            when (val program = worker.program) {
                is CheckedEffectProgram -> CheckedEffectExecutionEntry.fromInstalled(program, worker, this, edges, nominalType)
                is ImportedEffectCall -> CheckedExternalEffectTarget.fromInstalled(program, worker, nominalType)
            }
        })
    }

    fun memberAt(slot: Int): CheckedEffectTarget = members[slot]
}

/** The signature and runtime layout used by a verified effect call. */
sealed interface CheckedEffectTarget {
    val name: LName
    val sourceInterface: CheckedEffectInterface
    val mayEscape: Boolean
    val nominalReturnType: RuntimeNominalType?
    val publicExceptionBound: LName? get() = sourceInterface.errorBound

    fun nominalParameterOf(index: Int): RuntimeNominalType?
    fun runtimeParameterTypeOf(index: Int): RuntimeValueType?
    fun runtimeReturnType(): RuntimeValueType?
    /** Authored type binders which can contribute a run-time layout. */
    val executableTypeBinders: Set<Int>
    fun publicExceptionClass(): RuntimeNominalType?
    /** Callable layout of a declaration that needs no type instantiation. */
    val callbackLayout: RuntimeCallable?
    fun sameInstalledTarget(other: CheckedEffectTarget): Boolean
}

/** A trusted library contract and its linkable signature. */
class CheckedExternalEffectTarget private constructor(
    private val installed: ImportedEffectCall,
    private val nominalParameters: List<RuntimeNominalType?>,
    override val nominalReturnType: RuntimeNominalType?,
    private val publicException: RuntimeNominalType?,
    private val implementation: LymKernel,
    private val runtimeTypes: RuntimeTypeBindings,
) : CheckedEffectTarget {
    override val name get() = installed.name
    override val sourceInterface get() = installed.sourceInterface
    override val mayEscape get() = installed.mayEscape
    val publicationIdentity: String? get() = installed.publication

    private val runtimeSignature by lazy { sourceInterface.runtimeSignature(implementation, runtimeTypes, ::runtimeTypeOf) }
    override val executableTypeBinders get() = runtimeSignature.typeBinders
    override val callbackLayout by lazy { closedCallbackLayout() }

    override fun nominalParameterOf(index: Int): RuntimeNominalType? = nominalParameters.getOrNull(index)
    override fun runtimeParameterTypeOf(index: Int): RuntimeValueType? = runtimeSignature.parameters.getOrNull(index)
    override fun runtimeReturnType(): RuntimeValueType? = runtimeSignature.result
    override fun publicExceptionClass(): RuntimeNominalType? = publicException
    override fun sameInstalledTarget(other: CheckedEffectTarget): Boolean =
        other is CheckedExternalEffectTarget && installed === other.installed

    private fun runtimeTypeOf(type: LymTerm): RuntimeValueType? =
        checkedEffectRuntimeType(implementation, runtimeTypes, type)

    internal companion object {
        @JvmSynthetic
        fun fromInstalled(
            program: ImportedEffectCall, worker: CheckedEffectExecutionGraph.Worker,
            nominalType: (LymTerm) -> RuntimeNominalType?,
        ): CheckedExternalEffectTarget {
            val signature = program.sourceInterface
            val publicException = signature.errorBound?.let { nominalType(LymTerm.Const(it)) }
                ?.takeIf(RuntimeNominalType::isException)
            return CheckedExternalEffectTarget(program, signature.arguments.parameterTypes.mapIndexed { slot, type ->
                if (signature.arguments.isGhostArgument(slot)) null else nominalType(type)
            },
                nominalType(signature.returnType), publicException, worker.implementation, worker.runtimeTypes)
        }
    }
}

private class RuntimeEffectSignature(
    val parameters: List<RuntimeValueType?>, val result: RuntimeValueType?, val typeBinders: Set<Int>,
)

private fun EffectArgumentTelescope.executableTypeBinders(kernel: LymKernel): Set<Int> = buildSet {
    var context = CoreContext.empty
    for ((index, binder) in typeParameters.withIndex()) {
        if (kernel.isGenericRuntimeTypeBinder(context, binder.type)) add(index)
        context = context.extend(binder.nameHint, binder.type)
    }
}

/** The result type is in the authored scope, before the precondition proofs. */
private fun CheckedEffectInterface.runtimeSignature(
    implementation: LymKernel, runtimeTypes: RuntimeTypeBindings, closedType: (LymTerm) -> RuntimeValueType?,
): RuntimeEffectSignature {
    val parameters = arguments.parameterTypes
    val typeBinders = arguments.executableTypeBinders(implementation)
    fun closed(type: LymTerm) = type.maxLooseBVarIndex < 0 && type.maxUniverseParameterId < 0
    if (arguments.callbackParameters.isEmpty() && closed(returnType) && parameters.all(::closed)) {
        return RuntimeEffectSignature(parameters.mapIndexed { index, type ->
            if (arguments.isGhostArgument(index)) RuntimeErasedType else closedType(type)
        }, closedType(returnType), typeBinders)
    }
    val checker by lazy(LazyThreadSafetyMode.NONE, implementation::copy)
    val staticSlots = arguments.typeParameters.indices.associateWith { it }
    val typeSlots = staticSlots.filterValues { it in typeBinders }
    var context = arguments.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
    fun layout(type: LymTerm): RuntimeValueType? = if (closed(type)) closedType(type)
        else runtimeTypes.nominalLayouts.resolveScoped(context, type, staticSlots)
            ?: checker.runtimeTypeArgument(context, type, runtimeTypes, typeSlots, staticSlots)
    val runtimeParameters = parameters.mapIndexed { position, type ->
        val signature = arguments.callbackParameters[position]
        val runtime = if (arguments.isGhostArgument(position)) RuntimeErasedType else if (signature == null) layout(type) else {
            checker.runtimeCallbackLayout(context, signature) { scope, payload ->
                checker.runtimeType(scope, payload, runtimeTypes, typeSlots, staticSlots)
            }
        }
        context = context.extend(null, type)
        runtime
    }
    return RuntimeEffectSignature(runtimeParameters, layout(returnType), typeBinders)
}

private fun CheckedEffectTarget.closedCallbackLayout(): RuntimeCallable? {
    if (sourceInterface.arguments.typeParameters.isNotEmpty() || sourceInterface.returnType.maxLooseBVarIndex >= 0) return null
    return computeCallbackSignature(emptyMap())?.type
}

private fun CheckedEffectTarget.computeCallbackSignature(arguments: Map<Int, RuntimeValueType>, captureCount: Int = 0): CheckedCallbackBinding? {
    val result = runtimeReturnType()?.instantiateRuntimeTypeParameters(arguments) ?: return null
    val parameters = (captureCount until sourceInterface.arguments.parameterTypes.size).mapNotNull { index ->
        val type = runtimeParameterTypeOf(index)?.instantiateRuntimeTypeParameters(arguments) ?: return null
        if (type == RuntimeErasedType) null else (index - captureCount) to type
    }
    // Applying an effect handle always runs its worker, including when its normal reply is a proof.
    val callable = runtimeEffectCallable(parameters.map { it.second }, result)
    val captures = (0 until captureCount).filter { position ->
        (runtimeParameterTypeOf(position) ?: return null) != RuntimeErasedType
    }
    return CheckedCallbackBinding(this, callable, arguments, parameters.map { it.first }, captures)
}

private fun checkedEffectRuntimeType(
    implementation: LymKernel, runtimeTypes: RuntimeTypeBindings, type: LymTerm,
    checkScope: () -> Unit = {},
): RuntimeValueType? {
    if (type.maxLooseBVarIndex >= 0 || type.maxUniverseParameterId >= 0) return null
    return try {
        checkScope()
        val checker = implementation.copy()
        val context = CoreContext.empty
        if (checker.whnf(context, checker.infer(context, type)) !is LymTerm.Sort) return null
        checker.runtimeTypeArgument(context, type, runtimeTypes)
    } catch (_: CoreKernelException) {
        null
    }
}

/** A sealed effect worker reached from an exported entry, with its checked implementation layouts. */
class CheckedEffectExecutionEntry private constructor(
    private val installed: CheckedEffectProgram,
    private val requests: Map<SirEffectTerminator.Request, RuntimeHeapRequest>,
    private val stableFields: Map<SirEffectTerminator.Evaluate, CheckedNominalStableField>,
    private val nominalUpcasts: Map<SirEffectTerminator.Evaluate, CheckedNominalConversion>,
    private val nominalParameters: List<RuntimeNominalType?>,
    override val nominalReturnType: RuntimeNominalType?,
    private val localStates: Map<SirEffectTerminator, LocalState>,
    private val graph: CheckedEffectExecutionGraph,
    private val callEdges: Map<LName, Int>,
    private val virtualBindings: Map<SirEffectTerminator.BindMethod, CheckedRuntimeVirtualInvocation>,
    private val virtualInvocations: Map<SirEffectTerminator.Invocation, CheckedRuntimeVirtualInvocation>,
    val referencedNominalTypes: List<RuntimeNominalType>,
    private val errorLayout: RuntimeNominalType?,
    private val exceptionLayouts: Map<LName, RuntimeNominalType>,
    private val implementation: LymKernel,
    private val visibleNames: Set<LName>,
    private val runtimeTypes: RuntimeTypeBindings,
    private val implementationTypes: Set<LymTerm>,
    private val replyTypes: Map<SirEffectTerminator, LymTerm>,
    private val cleanupSites: Set<SirEffectTerminator.Cleanup>,
) : CheckedEffectTarget {
    val directTargets get() = installed.directTargets
    val executionTargets get() = installed.executionTargets
    override val mayEscape get() = installed.mayEscape
    val sir: SirEffectFunction get() = installed.sir
    override val name get() = installed.name
    override val sourceInterface get() = installed.sourceInterface

    override fun sameInstalledTarget(other: CheckedEffectTarget): Boolean =
        other is CheckedEffectExecutionEntry && sameInstalledWorker(other)

    fun sameInstalledWorker(other: CheckedEffectExecutionEntry): Boolean = installed === other.installed

    private class LocalState(
        val types: List<LymTerm>, val nominalTypes: List<RuntimeNominalType?>, val scoped: List<RuntimeValueType?>?,
    )

    private data class RuntimeCallInstantiation(val target: LName, val types: Map<Int, LymTerm>)

    private val indexSources by lazy { IndexValueSources(implementation, runtimeTypes) }
    private val runtimeCalls = ConcurrentHashMap<SirEffectTerminator, RuntimeCall>()
    private val runtimeLambdas = java.util.Collections.synchronizedMap(
        IdentityHashMap<SirEffectTerminator.Evaluate, RuntimeCall>(),
    )
    private val lambdaOrdinals by lazy {
        IdentityHashMap<SirEffectTerminator.Evaluate, Int>().apply {
            effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Evaluate>()
                .filter { it.value is SirValue.Lambda }.forEachIndexed { index, site -> putIfAbsent(site, index) }
        }
    }
    private val genericInvocations by lazy { ConcurrentHashMap<SirEffectTerminator.Invocation, CheckedEffectInvocation>() }
    private val runtimeInstantiations by lazy { ConcurrentHashMap<RuntimeCallInstantiation, Map<Int, RuntimeValueType>>() }
    private val runtimeCallbacks by lazy { ConcurrentHashMap<EffectCallInstance, CheckedCallbackBinding>() }
    private val runtimeCallbackInvocations by lazy { ConcurrentHashMap<SirEffectTerminator.InvokeCallback, RuntimeApplication>() }
    private val runtimeApplications = ConcurrentHashMap<SirEffectTerminator.Evaluate, RuntimeApplication>()
    private val runtimeConstructions = ConcurrentHashMap<EffectConstructionSite, RuntimeConstruction>()
    private val runtimeProjections = java.util.Collections.synchronizedMap(
        java.util.IdentityHashMap<SirEffectTerminator.Evaluate, RuntimeProjection>(),
    )
    private val runtimeMatches = ConcurrentHashMap<SirEffectTerminator.Match, CheckedEffectMatch>()
    private val runtimeReplies = ConcurrentHashMap<LymTerm, RuntimeValueType>()
    private val runtimeOpenReplies = ConcurrentHashMap<SirEffectTerminator, RuntimeValueType>()
    private val staticSlots by lazy { installed.typeSlots.withIndex().associate { (index, slot) -> slot to index } }
    private val runtimeTypeSlots by lazy { staticSlots.filterValues { it in executableTypeBinders } }
    private val runtimeSignature by lazy { sourceInterface.runtimeSignature(implementation, runtimeTypes, ::runtimeTypeOf) }
    override val executableTypeBinders get() = runtimeSignature.typeBinders
    override val callbackLayout by lazy { closedCallbackLayout() }

    fun allocationOf(site: SirEffectTerminator.AllocateObject): RuntimeNominalType? =
        (requests[site] as? RuntimeHeapRequest.Allocation)?.instance

    fun fieldOf(site: SirEffectTerminator.FieldRequest): CheckedEffectField? =
        (requests[site] as? RuntimeHeapRequest.Field)?.field

    fun stableFieldOf(site: SirEffectTerminator.Evaluate): CheckedNominalStableField? = stableFields[site]

    fun projectionOf(site: SirEffectTerminator.Evaluate): RuntimeProjection? {
        val occurrences = installed.values.projections[site] ?: return null
        runtimeProjections[site]?.let { return it }
        val field = (site.value as SirValue.Projection).field
        val family = implementation.environment.lookupInductive(field.family) as LRecordClass
        val checker = implementation.copy()
        fun layout(occurrence: CheckedEffectValueType): RuntimeDataType? =
            checker.runtimeType(occurrence.context, occurrence.type, runtimeTypes, runtimeTypeSlots) as? RuntimeDataType
        val receiver = layout(occurrences.first()) ?: return null
        if (occurrences.drop(1).any { layout(it) != receiver }) return null
        val resolved = receiver.retainedProjection(family, field) ?: return null
        return runtimeProjections.putIfAbsent(site, resolved) ?: resolved
    }

    fun nominalUpcastOf(site: SirEffectTerminator.Evaluate): CheckedNominalConversion? = nominalUpcasts[site]

    fun arrayIndexOf(site: SirEffectTerminator.ArraySlotRequest): CheckedEffectArrayIndex? =
        (requests[site] as? RuntimeHeapRequest.ArraySlot)?.index

    /** Runtime representation of the checked root object used by an indexed request or allocation. */
    fun indexedArrayOf(site: SirEffectTerminator.Request): RuntimeDataType? =
        (requests[site] as? RuntimeHeapRequest.Indexed)?.array

    fun indexedContentsOf(site: SirEffectTerminator.Request): RuntimeDataType? =
        (requests[site] as? RuntimeHeapRequest.IndexedStorage)?.contents

    fun indexedIndexOf(site: SirEffectTerminator.IndexedSlotRequest): CheckedEffectArrayIndex? =
        (requests[site] as? RuntimeHeapRequest.IndexedSlot)?.index

    override fun nominalParameterOf(index: Int): RuntimeNominalType? = nominalParameters.getOrNull(index)

    /** Runtime representation of an ordinary parameter from the installed worker signature. */
    override fun runtimeParameterTypeOf(index: Int): RuntimeValueType? = runtimeSignature.parameters.getOrNull(index)

    /** Runtime representation of the normal response from the installed worker signature. */
    override fun runtimeReturnType(): RuntimeValueType? = runtimeSignature.result

    /** Whether the verified evaluation contributes a value to the executable region. */
    fun retainsEvaluation(site: SirEffectTerminator.Evaluate): Boolean = site !in installed.values.erasedObservations

    /** Runtime representation of a checked ordinary binding or region join in this worker. */
    fun runtimeReplyTypeOf(site: SirEffectTerminator): RuntimeValueType? {
        if (site is SirEffectTerminator.Evaluate && site.value is SirValue.Projection) {
            val projection = projectionOf(site) ?: return null
            return checkNotNull(projection.receiverType.record).fields[projection.slot].type
        }
        if (site is SirEffectTerminator.Cleanup) return site.next?.let { protectedResultTypeOf(site) }
        installed.values.openReplies[site]?.let { return runtimeOpenReply(site, it) }
        return replyTypes[site]?.let(::runtimeReply)
    }

    private fun runtimeOpenReply(site: SirEffectTerminator, occurrences: List<CheckedEffectValueType>): RuntimeValueType? {
        runtimeOpenReplies[site]?.let { return it }
        val reply = openReplyLayout(occurrences) ?: return null
        return runtimeOpenReplies.putIfAbsent(site, reply) ?: reply
    }

    private fun openReplyLayout(occurrences: List<CheckedEffectValueType>): RuntimeValueType? {
        val checker = implementation.copy()
        fun layout(occurrence: CheckedEffectValueType): RuntimeValueType? =
            runtimeTypes.nominalLayouts.resolveScoped(occurrence.context, occurrence.type, staticSlots)
                ?: checker.runtimeTypeArgument(occurrence.context, occurrence.type, runtimeTypes, runtimeTypeSlots)
        val reply = layout(occurrences.first()) ?: return null
        if (occurrences.drop(1).any { layout(it) != reply }) return null
        return reply
    }

    fun protectedResultTypeOf(site: SirEffectTerminator.Cleanup): RuntimeValueType? {
        if (site !in cleanupSites) return null
        installed.values.openReplies[site]?.let { return runtimeOpenReply(site, it) }
        return site.protectedResult?.let(::runtimeReply)
    }

    fun cleanupReplyTypeOf(site: SirEffectTerminator.Cleanup): RuntimeValueType? {
        if (site !in cleanupSites) return null
        installed.values.openFinalizerReplies[site]?.let { return openReplyLayout(it) }
        return site.cleanupResult?.let(::runtimeReply)
    }

    private fun runtimeReply(type: LymTerm): RuntimeValueType? {
        runtimeReplies[type]?.let { return it }
        val reply = runtimeTypeOf(type) ?: return null
        return runtimeReplies.putIfAbsent(type, reply) ?: reply
    }

    /** A carried nominal slot at an installed control site. */
    fun localStateNominalTypeOf(site: SirEffectTerminator, slot: Int): RuntimeNominalType? =
        localStates[site]?.nominalTypes?.getOrNull(slot)

    /** A carried ordinary slot at an installed control site, including erased Unit. */
    fun runtimeLocalStateTypeOf(site: SirEffectTerminator, slot: Int): RuntimeValueType? =
        localStates[site]?.let { state ->
            if (state.scoped != null) state.scoped.getOrNull(slot) else state.types.getOrNull(slot)?.let(::runtimeReply)
        }

    fun exceptionClass(): RuntimeNominalType? = errorLayout

    override fun publicExceptionClass(): RuntimeNominalType? =
        publicExceptionBound?.let(exceptionLayouts::get)

    fun exceptionClass(type: LymTerm): RuntimeNominalType? =
        (type as? LymTerm.Const)?.name?.let(exceptionLayouts::get)

    /** Retrieve only a target used by a checked direct invocation or a method binding. */
    fun targetOf(target: LName): CheckedEffectTarget? = callEdges[target]?.let(graph::memberAt)

    fun calleeOf(target: LName): CheckedEffectExecutionEntry? = targetOf(target) as? CheckedEffectExecutionEntry

    fun boundMethodOf(site: SirEffectTerminator.BindMethod): CheckedBoundMethod? =
        if (installed.calls.bindings[site] === CheckedMethodBinding.Direct)
            CheckedBoundMethod(site, graph.memberAt(callEdges.getValue(site.target))) else null

    fun callbackBindingOf(site: SirEffectTerminator.BindFunction): CheckedCallbackBinding? {
        if (site !in installed.calls.callbackSites) return null
        runtimeCallbacks[site.instance]?.let { return it }
        val target = graph.memberAt(callEdges.getValue(site.target))
        val supplied = site.instance.typeArguments
        val types = if (supplied.isEmpty()) emptyMap() else target.executableTypeBinders.associateWith(supplied::get)
        val arguments = runtimeTypeArguments(target, types)
        val checked = target.computeCallbackSignature(arguments, site.captures.size) ?: return null
        return runtimeCallbacks.putIfAbsent(site.instance, checked) ?: checked
    }

    fun callbackInvocationOf(site: SirEffectTerminator.InvokeCallback): RuntimeApplication? {
        runtimeCallbackInvocations[site]?.let { return it }
        val application = runtimeCallbackInvocation(site) ?: return null
        return runtimeCallbackInvocations.putIfAbsent(site, application) ?: application
    }

    private fun runtimeCallbackInvocation(site: SirEffectTerminator.InvokeCallback): RuntimeApplication? {
        val invocation = installed.calls.callbackInvocations[site] ?: return null
        fun apply(type: RuntimeCallable, retained: List<Int>): RuntimeApplication? {
            val operands = retained.map(site.arguments::get)
            if (type.effectApplications != maxOf(1, operands.size)) return null
            return if (operands.isEmpty()) RuntimeApplication(type, type.result, 1, emptyList())
            else runtimeApplication(type, operands)
        }
        val source = invocation.origin
        val origin = (source as? CheckedCallbackSource.Binding)?.site
        if (origin is SirEffectTerminator.BindFunction) {
            val binding = callbackBindingOf(origin) ?: return null
            return apply(binding.type, binding.retainedParameters)
        }
        val type = when {
            source is CheckedCallbackSource.Returned -> runtimeReplyTypeOf(source.site)
            origin is SirEffectTerminator.AdaptCallback -> runtimeReplyTypeOf(origin)
            else -> invocation.parameter?.let(::runtimeParameterTypeOf)
                ?: invocation.fieldRead?.let(::fieldOf)?.let { field -> field.owner.fieldType(field.slot) }
        } as? RuntimeCallable ?: return null
        val checker = implementation.copy()
        val retained = invocation.parameterTypes.indices.filter { index ->
            val argument = invocation.parameterTypes[index]
            !checker.isErasedRuntimeBinding(argument.context, argument.type)
        }
        val result = invocation.result
        val layout = checker.runtimeTypeArgument(result.context, result.type, runtimeTypes, runtimeTypeSlots, staticSlots)
            ?: return null
        return apply(type, retained)?.takeIf { it.result == layout }
    }

    fun invocationOf(site: SirEffectTerminator.Invocation): CheckedEffectInvocation? {
        val checked = installed.calls.direct(site) ?: return null
        val target = graph.memberAt(callEdges.getValue(site.target))
        val exception = checked.escapingType?.let { exceptionLayouts.getValue(it.name) }
        if (checked.instantiatedResult == null) return CheckedEffectInvocation(target, checked.binding, exception)
        return genericInvocations.computeIfAbsent(site) {
            val arguments = runtimeTypeArguments(target, checked.typeArguments)
            val checker by lazy(LazyThreadSafetyMode.NONE) { implementation.copy() }
            val instances = buildMap {
                fun record(authored: RuntimeValueType?, operand: CheckedEffectValueType) {
                    if (authored == null || authored.nominalReferences().none { it.hasOpenArguments }) return
                    val actual = checker.runtimeTypeArgument(operand.context, operand.type, runtimeTypes, runtimeTypeSlots, staticSlots)
                        ?: throw CoreKernelException("call to '${target.name}' cannot represent '${operand.type.render()}'")
                    authored.visitNominalInstantiations(actual, arguments) { template, instance ->
                        val previous = putIfAbsent(template, instance)
                        if (previous != null && previous != instance) {
                            throw CoreKernelException("call to '${target.name}' has inconsistent nominal instantiations")
                        }
                    }
                }
                checked.instantiatedArguments.forEachIndexed { index, operand ->
                    val slot = if (checked.binding == null) index else index + 1
                    record(target.nominalParameterOf(slot) ?: target.runtimeParameterTypeOf(slot), operand)
                }
                record(target.nominalReturnType ?: target.runtimeReturnType(), checked.instantiatedResult)
            }
            CheckedEffectInvocation(target, checked.binding, exception, arguments, instances)
        }
    }

    private fun runtimeTypeArguments(target: CheckedEffectTarget, arguments: Map<Int, LymTerm>): Map<Int, RuntimeValueType> {
        if (arguments.isEmpty()) return emptyMap()
        val types = arguments.filterKeys { it in target.executableTypeBinders }
        if (types.isEmpty()) return emptyMap()
        // The layout key consists of classifier terms in the caller's erased telescope.
        return runtimeInstantiations.computeIfAbsent(RuntimeCallInstantiation(target.name, types)) {
            val parameters = target.sourceInterface.arguments.parameterTypes.indices.map(target::runtimeParameterTypeOf)
            val required = runtimeTypeParametersOf(parameters + target.runtimeReturnType())
            val checker by lazy { implementation.copy() }
            val caller = sourceInterface.arguments
            val context = caller.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
            val staticArguments = caller.typeParameters.indices.associateWith { it }
            val typeBinders = staticArguments.filterValues { it in executableTypeBinders }
            java.util.Map.copyOf(required.associateWith { parameter ->
                val type = types.getValue(parameter)
                runtimeTypes.nominalLayouts.resolveScoped(context, type, staticArguments)
                    ?: checker.runtimeTypeArgument(context, type, runtimeTypes, typeBinders)
                    ?: throw CoreKernelException("call to '${target.name}': type argument ${parameter + 1} has no supported runtime layout")
            })
        }
    }

    fun virtualBindingOf(site: SirEffectTerminator.BindMethod): CheckedRuntimeVirtualInvocation? = virtualBindings[site]

    fun virtualInvocationOf(site: SirEffectTerminator.Invocation): CheckedRuntimeVirtualInvocation? = virtualInvocations[site]

    /** Retrieve the exact pure specialization and retained operands checked at a source call site. */
    fun pureCallOf(call: SirEffectTerminator.Evaluate): RuntimeCall? = runtimeCallOf(call)

    /** A local decision already has a value. A direct decision call uses the checked pure specialization. */
    fun pureCallOf(call: SirEffectTerminator.Selection): RuntimeCall? = runtimeCallOf(call)

    /** A private ordinary worker constructs the checked closure from its evaluated source captures. */
    fun lambdaOf(site: SirEffectTerminator.Evaluate): RuntimeCall? {
        val occurrences = installed.values.lambdas[site] ?: return null
        return runtimeLambdas.computeIfAbsent(site) {
            val name = sir.name.child("\$lambda${lambdaOrdinals.getValue(site)}")
            fun lift(expression: CheckedPureExpression): PureRuntimeFunction =
                PureRuntimeFunction.lift(name, expression, implementation, runtimeTypes, indexSources, runtimeTypeSlots, staticSlots)
            val function = lift(occurrences.first())
            for (occurrence in occurrences.drop(1)) {
                val alternate = lift(occurrence)
                if (alternate.runtimeParameters != function.runtimeParameters || alternate.resultType != function.resultType) {
                    throw CoreKernelException("program '${sir.name}' changes the layout of its checked lambda")
                }
            }
            function.checkExecutableClosure()
            // The factory shares the enclosing worker's type telescope. Only
            // retained parameters and the callable result need layout arguments.
            val arguments = function.openTypeSlots().associateWith(::RuntimeTypeParameter)
            RuntimeCall(function, function.runtimeParameters.map { SirValue.Local(it.sourceIndex) }, arguments)
        }
    }

    /** Runtime arguments and reply of a checked application of an ordinary local function. */
    fun applicationOf(site: SirEffectTerminator.Evaluate): RuntimeApplication? {
        runtimeApplications[site]?.let { return it }
        val occurrences = installed.values.applications[site] ?: return null
        val value = site.value as SirValue.Apply
        val checker = implementation.copy()
        fun layout(context: CoreContext, type: LymTerm): RuntimeValueType? =
            checker.runtimeTypeArgument(context, type, runtimeTypes, runtimeTypeSlots)
        val first = occurrences.first()
        val callable = layout(first.context, first.functionType) as? RuntimeCallable ?: return null
        val application = runtimeApplication(callable, value.arguments) ?: return null
        if (layout(first.context, first.replyType) != application.result) return null
        for (occurrence in occurrences.drop(1)) {
            if (layout(occurrence.context, occurrence.functionType) != callable ||
                layout(occurrence.context, occurrence.replyType) != application.result) return null
        }
        return runtimeApplications.putIfAbsent(site, application) ?: application
    }

    /** A proposition may mention local values while the installed decision layout only retains its tag. */
    fun decisionDataTypeOf(site: SirEffectTerminator.Selection): RuntimeDataType? {
        val decision = installed.values.decisions[site] ?: return null
        return implementation.copy().runtimeType(decision.context, decision.type, runtimeTypes) as? RuntimeDataType
    }

    /** Constructor tags and their retained source fields in the installed case order. */
    fun matchOf(site: SirEffectTerminator.Match): CheckedEffectMatch? {
        runtimeMatches[site]?.let { return it }
        val occurrences = installed.values.matches[site] ?: return null
        val checker = implementation.copy()
        fun layout(occurrence: CheckedEffectValueType) =
            checker.runtimeType(occurrence.context, occurrence.type, runtimeTypes, runtimeTypeSlots) as? RuntimeDataType
        val excluded = occurrences.first().excluded
        val type = layout(occurrences.first().subject) ?: return null
        if (occurrences.drop(1).any { layout(it.subject) != type || it.excluded != excluded }) return null
        val cases = site.cases.map { case ->
            val fields = checker.runtimeConstructorFields(type, case.constructor, runtimeTypes) ?: return null
            RuntimeConstructorShape(case.constructor, fields)
        }
        val checked = CheckedEffectMatch(type, cases, excluded)
        return runtimeMatches.putIfAbsent(site, checked) ?: checked
    }

    /** Retained fields of the actual constructor verified at this program point. */
    fun constructionOf(site: SirEffectTerminator, value: SirValue.Constructor): RuntimeConstruction? {
        val key = EffectConstructionSite(site, value)
        runtimeConstructions[key]?.let { return it }
        val occurrences = installed.values.constructions[key] ?: return null
        val checker = implementation.copy()
        fun runtimeType(occurrence: CheckedEffectValueType): RuntimeDataType? =
            checker.runtimeType(occurrence.context, occurrence.type, runtimeTypes, runtimeTypeSlots) as? RuntimeDataType
        val type = runtimeType(occurrences.first()) ?: return null
        if (occurrences.drop(1).any { runtimeType(it) != type }) return null
        val fields = checker.runtimeConstructorFields(type, value.name, runtimeTypes) ?: return null
        val construction = runtimeConstruction(value, type, RuntimeConstructorShape(value.name, fields)) ?: return null
        return runtimeConstructions.putIfAbsent(key, construction) ?: construction
    }

    private fun runtimeCallOf(call: SirEffectTerminator): RuntimeCall? {
        val site = installed.values.pureCalls[call] ?: return null
        return runtimeCalls.computeIfAbsent(call) {
            site.quotient?.let {
                return@computeIfAbsent it.resolve(site.call, implementation.copy(), runtimeTypes, it.context, runtimeTypeSlots)
            }
            val levels = site.call.universes.map { it.normalize() }
            val generics = site.scopedArguments?.closed ?: site.call.genericArguments
            val local = site.target as? ProgramBinding
            if (local != null) indexSources.check(local, levels, generics, site.ordinaryAliases.keys)
            resolveRuntimeCall(site, levels, generics, implementation, runtimeTypes, indexSources,
                scopedArguments = site.scopedArguments).also {
                (it.target as? PureRuntimeFunction)?.checkExecutableClosure()
            }
        }
    }

    /** Query a closed data type from the public scope or the checked worker. */
    fun runtimeDataTypeOf(type: LymTerm): RuntimeDataType? = runtimeTypeOf(type) as? RuntimeDataType

    private fun runtimeTypeOf(type: LymTerm): RuntimeValueType? =
        checkedEffectRuntimeType(implementation, runtimeTypes, type) {
            if (type !in implementationTypes) checkInput(sir.name, type, visibleNames)
        }

    internal companion object {
        @JvmSynthetic
        fun fromInstalled(
            program: CheckedEffectProgram,
            worker: CheckedEffectExecutionGraph.Worker,
            graph: CheckedEffectExecutionGraph,
            callEdges: Map<LName, Int>,
            nominalType: (LymTerm) -> RuntimeNominalType?,
        ): CheckedEffectExecutionEntry {
            val implementation = worker.implementation
            val runtimeTypes = worker.runtimeTypes
            val terminators = effectTerminators(program.sir.blocks).toList()
            val staticSlots = program.typeSlots.withIndex().associate { (index, slot) -> slot to index }
            val checker = implementation.copy()
            val runtimeSlots by lazy {
                val typeBinders = program.sourceInterface.arguments.executableTypeBinders(checker)
                staticSlots.filterValues { it in typeBinders }
            }
            fun dataOf(checked: CheckedEffectValueType): RuntimeDataType? =
                checker.runtimeType(checked.context, checked.type, runtimeTypes, runtimeSlots, staticSlots) as? RuntimeDataType
            fun nominalOf(checked: CheckedEffectValueType): RuntimeNominalType? =
                if (checked.type.maxLooseBVarIndex < 0) nominalType(checked.type)
                else runtimeTypes.nominalLayouts.resolveScoped(checked.context, checked.type, staticSlots)
            val requests = IdentityHashMap<SirEffectTerminator.Request, RuntimeHeapRequest>(program.requests.size)
            val allocations = mutableListOf<RuntimeNominalType>()
            val fieldOwners = mutableListOf<RuntimeNominalType>()
            val arrayIndexCache = mutableMapOf<Pair<RuntimeNominalType, Int>, CheckedEffectArrayIndex>()
            fun fieldOf(site: SirEffectTerminator.FieldRequest, receiver: CheckedEffectValueType): CheckedEffectField {
                val nominal = checkNotNull(nominalOf(receiver))
                fieldOwners.add(nominal)
                val selector = site.field
                if (site is SirEffectTerminator.ReadField && site.observation != null &&
                    selector in nominal.declaration.guardSlots) {
                    val parameter = nominal.declaration.guardSlots.getValue(selector)
                    val slot = if (nominal.referenceOnly) nominal.fieldNames.indexOf(selector.spelling)
                        else nominal.declaration.mutableArguments.indexOf(parameter)
                    check(nominal.name == selector.owner && slot >= 0)
                    return CheckedEffectField(nominal, slot)
                }
                val declared = nominal.declaration.sourceField(selector.spelling, nominal.declaration)
                check(nominal.name == selector.owner && declared != null) {
                    "installed field '${selector.spelling}' is absent from '${nominal.name}'"
                }
                val owner = generateSequence(nominal) { it.parent }.first { it.name == declared.storageOwner }
                val slot = owner.declaration.fields.indexOfFirst { it.spelling == selector.spelling }
                check(slot >= 0) { "installed field '${selector.spelling}' has no storage in '${owner.name}'" }
                return CheckedEffectField(owner, slot)
            }
            fun indexedType(checked: CheckedEffectValueType): RuntimeDataType =
                checkNotNull(dataOf(checked)?.takeIf { it.indexedArray != null }) {
                    "installed indexed request has no indexed object layout"
                }
            fun indexOf(checked: CheckedEffectValueType) = checkedArrayIndex(checker, runtimeTypes, checked.context, checked.type)
            for (site in terminators) {
                if (site !is SirEffectTerminator.Request || site in requests) continue
                val request = program.requests.getValue(site)
                val receiver = request.receiver
                requests[site] = when (request) {
                    is CheckedHeapRequest.Allocation -> {
                        val layout = checkNotNull(nominalOf(receiver))
                        allocations.add(layout)
                        RuntimeHeapRequest.Allocation(layout)
                    }
                    is CheckedHeapRequest.Field ->
                        RuntimeHeapRequest.Field(fieldOf(site as SirEffectTerminator.FieldRequest, receiver))
                    is CheckedHeapRequest.ArraySlot -> {
                        val field = fieldOf(site as SirEffectTerminator.ArraySlotRequest, receiver)
                        val index = arrayIndexCache.getOrPut(field.owner to field.slot) { indexOf(request.index) }
                        RuntimeHeapRequest.ArraySlot(field, index)
                    }
                    is CheckedHeapRequest.IndexedSlot -> RuntimeHeapRequest.IndexedSlot(indexedType(receiver), indexOf(request.index))
                    is CheckedHeapRequest.IndexedStorage -> {
                        val array = indexedType(receiver)
                        val contents = checkNotNull(dataOf(request.contents)) { "installed indexed request has no backing array layout" }
                        check(contents.array?.element == checkNotNull(array.indexedArray).element) {
                            "installed indexed object and backing array have different element layouts"
                        }
                        RuntimeHeapRequest.IndexedStorage(array, contents)
                    }
                }
            }
            val stableFields = IdentityHashMap<SirEffectTerminator.Evaluate, CheckedNominalStableField>()
            for ((site, read) in program.values.stableFields) {
                if (site in program.values.erasedObservations) continue
                stableFields[site] = CheckedNominalStableField(checkNotNull(nominalOf(read.receiver)), read.slot)
            }
            val nominalUpcasts = IdentityHashMap<SirEffectTerminator.Evaluate, CheckedNominalConversion>()
            for ((site, view) in program.values.nominalUpcasts) {
                if (site in program.values.erasedObservations) continue
                val value = site.value as SirValue.NominalUpcast
                nominalUpcasts[site] = CheckedNominalConversion(value.receiver,
                    checkNotNull(nominalType(view.sourceType)), checkNotNull(nominalType(view.targetType)))
            }
            val nominalParameters = program.sir.parameterTypes.mapIndexed { slot, type ->
                if (program.sir.arguments.isGhostArgument(slot)) null else nominalType(type)
            }
            val nominalReturnType = nominalType(program.sir.returnType)
            fun runtimeVirtualCall(
                call: VirtualEffectCall, operand: SirValue.Local, binding: SirEffectTerminator.BindMethod?,
            ): CheckedRuntimeVirtualInvocation {
                val receiver = checkNotNull(nominalType(call.receiverType))
                val member = receiver.virtualMembers.single { it.slot == call.slot }
                return CheckedRuntimeVirtualInvocation(call.slot, call.target, operand, receiver,
                    member.signature, binding)
            }
            val virtualBindings = IdentityHashMap<SirEffectTerminator.BindMethod, CheckedRuntimeVirtualInvocation>()
            for ((site, binding) in program.calls.bindings) {
                if (binding is CheckedMethodBinding.Virtual) {
                    virtualBindings[site] = runtimeVirtualCall(binding.call, site.receiver, site)
                }
            }
            val virtualInvocations = linkedMapOf<SirEffectTerminator.Invocation, CheckedRuntimeVirtualInvocation>()
            for ((site, checked) in program.calls.invocations) {
                if (checked !is CheckedVirtualInvocationSite) continue
                val origin = checked.binding
                virtualInvocations[site] = if (origin != null) virtualBindings.getValue(origin)
                else runtimeVirtualCall(checked.call, (site as SirEffectTerminator.InvokeVirtual).receiver, null)
            }
            val localStates = java.util.IdentityHashMap<SirEffectTerminator, LocalState>()
            for (site in terminators) {
                val types = when (site) {
                    is SirEffectTerminator.Loop -> site.carriedTypes
                    is SirEffectTerminator.Conditional -> site.state?.types
                    is SirEffectTerminator.Match -> site.join?.state?.types
                    is SirEffectTerminator.Handling -> site.state?.types
                    is SirEffectTerminator.Cleanup -> site.state?.types
                    else -> null
                } ?: continue
                // Resolve open families in the exact scopes checked at this control site. A shared
                // site must admit one physical layout in every occurrence of its Core body.
                val scoped = program.values.openStates[site]?.let { occurrences ->
                    types.indices.map { slot ->
                        occurrences.map { occurrence ->
                            val value = occurrence[slot]
                            nominalOf(value) ?: checker.runtimeTypeArgument(value.context, value.type, runtimeTypes,
                                runtimeSlots, staticSlots)
                        }.distinct().singleOrNull()
                    }
                }
                val nominals = scoped?.map { it as? RuntimeNominalType } ?: types.map(nominalType)
                localStates[site] = LocalState(types, nominals, scoped)
            }
            val orderedStates = terminators.mapNotNull(localStates::get)
            val errorLayout = program.sir.errorType?.let(nominalType)
            val publicBound = program.sourceInterface.errorBound
            // A minimal Core installation can carry the interface bound symbolically until an exception can escape.
            val publicCarrier = publicBound?.takeIf { program.mayEscape || implementation.environment.lookup(it) != null }
                ?.let { LymTerm.Const(it) }
            val exceptionLayouts = linkedMapOf<LName, RuntimeNominalType>()
            val catches = terminators.filterIsInstance<SirEffectTerminator.Handling>().mapNotNull { it.caughtType }
            val viewTypes = terminators.flatMap { site ->
                when (site) {
                    is SirEffectTerminator.MatchException -> listOf(site.sourceType, site.targetType)
                    is SirEffectTerminator.UpcastException -> listOf(site.sourceType, site.targetType)
                    else -> emptyList()
                }
            }
            val checkedExceptions = listOfNotNull(program.sir.errorType, publicCarrier) +
                program.calls.invocations.values.mapNotNull { (it as? CheckedEffectInvocationSite)?.escapingType } + catches + viewTypes
            val virtualSites = virtualBindings.values + virtualInvocations.values
            val virtualOperandTypes = virtualSites.flatMap { it.argumentTypes + it.returnType }
            val reachedLayouts = linkedSetOf<RuntimeNominalType>()
            val pending = ArrayDeque(allocations + fieldOwners + stableFields.values.map { it.owner } +
                nominalUpcasts.values.flatMap { listOf(it.source, it.target) } +
                nominalParameters.filterNotNull() + listOfNotNull(nominalReturnType) + orderedStates.flatMap { it.nominalTypes.filterNotNull() } +
                virtualSites.map { it.receiverType } + virtualOperandTypes.mapNotNull(nominalType) +
                checkedExceptions.distinct().mapNotNull(nominalType))
            while (pending.isNotEmpty()) {
                val layout = pending.removeFirst()
                if (!reachedLayouts.add(layout)) continue
                layout.parent?.let(pending::addLast)
                layout.fieldTypes.mapNotNullTo(pending, nominalType)
                layout.stableFieldTypes.mapNotNullTo(pending, nominalType)
                if (layout.name in exceptionLayouts) continue
                val lineage = generateSequence(layout.declaration) { it.parent }.toList()
                if (lineage.last().name == exceptionRoot) {
                    exceptionLayouts[layout.name] = layout
                    for (parent in lineage.drop(1).takeWhile { it.name !in exceptionLayouts }) {
                        nominalType(LymTerm.Const(parent.name))?.let {
                            exceptionLayouts[parent.name] = it
                            pending.addLast(it)
                        }
                    }
                }
            }
            val cleanupSites = terminators.filterIsInstance<SirEffectTerminator.Cleanup>().toSet()
            val replyTypes = buildMap {
                for (site in terminators) when (site) {
                    is SirEffectTerminator.Conditional -> put(site, site.joinedType)
                    is SirEffectTerminator.Match -> site.join?.let { put(site, it.joinedType) }
                    is SirEffectTerminator.Handle -> put(site, site.joinedType)
                    is SirEffectTerminator.Evaluate -> if (site !in program.values.erasedObservations && site.value !is SirValue.Call) {
                        put(site, site.result)
                    }
                    else -> Unit
                }
            }
            val implementationTypes = buildSet {
                addAll(program.sir.parameterTypes)
                add(program.sir.returnType)
                // The checked interface can expose a callable through a transparent
                // result alias. Its private payload types still belong to this worker.
                add(program.sourceInterface.returnType)
                for (layout in reachedLayouts) {
                    addAll(layout.argumentTypes)
                    addAll(layout.fieldTypes)
                    addAll(layout.stableFieldTypes)
                }
                addAll(replyTypes.values)
                program.values.matches.keys.forEach { add(it.subjectType) }
                cleanupSites.forEach { addAll(listOfNotNull(it.protectedResult, it.cleanupResult)) }
                orderedStates.forEach { addAll(it.types) }
            }
            return CheckedEffectExecutionEntry(program, requests, stableFields, nominalUpcasts,
                nominalParameters, nominalReturnType, localStates, graph, java.util.Map.copyOf(callEdges),
                virtualBindings, virtualInvocations, java.util.List.copyOf(reachedLayouts),
                errorLayout, exceptionLayouts, implementation, worker.visibleNames, runtimeTypes,
                implementationTypes, replyTypes, cleanupSites)
        }

        private fun checkedArrayIndex(
            kernel: LymKernel, runtimeTypes: RuntimeTypeBindings, context: CoreContext, indexType: LymTerm,
        ): CheckedEffectArrayIndex {
            val type = kernel.runtimeType(context, indexType, runtimeTypes) as RuntimeDataType
            val declaration = kernel.environment.lookupInductive(type.name) as LRecordClass
            val sourceSlot = declaration.fieldNames.indexOf("value")
            check(sourceSlot >= 0) { "checked array index lacks its Size field" }
            val fields = checkNotNull(type.record).fields
            val valueSlot = fields.indexOfFirst { it.sourceIndex == sourceSlot }
            check((fields.getOrNull(valueSlot)?.type as? RuntimeDataType)?.name == CorePrelude.SIZE) {
                "checked array index lacks a retained Size value"
            }
            return CheckedEffectArrayIndex(type, valueSlot)
        }
    }
}
