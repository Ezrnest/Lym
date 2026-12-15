package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.weaken
import lymc.signature.NominalFieldName
import lymc.sir.EffectLoopOperands
import lymc.sir.NominalFieldOperand
import lymc.sir.RecordFieldBinding
import lymc.sir.SirAccessBound
import lymc.sir.SirAccessPath
import lymc.sir.SirAccessSelector
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirEffectTerminator
import lymc.sir.SirHeapReceiver

private val workerDataAccess = LName("lym.program.semantics.WorkerDataAccess")
private val checkedWorkerDataAccess = LName("lym.program.semantics.checkedWorkerDataAccess")
private val nominalFieldPlace = LName("lym.program.semantics.nominalFieldPlace")
private val includeFrozenPlace = LName("lym.program.semantics.includeFrozenPlace")
private val placeAddress = LName("lym.program.computation.PlaceAddress")
private val workerDataAccessFrom = LName("lym.program.semantics.WorkerDataAccessFrom")
private val observedReadDataAccess = LName("lym.program.semantics.observedReadDataAccess")
private val workerDataAccessWithEntry = LName("lym.program.semantics.workerDataAccessWithEntry")
private val workerBindAccess = LName("lym.program.semantics.workerBindAccess")
private val workerHandleAccess = LName("lym.program.semantics.workerHandleAccess")
private val workerContinueAfterCleanupIndexedAccess = LName("lym.program.semantics.workerContinueAfterCleanupIndexedAccess")
private val linkedWorkerContinueAfterCleanupIndexedAccess = LName("lym.program.semantics.callable.linkedWorkerContinueAfterCleanupIndexedAccess")
private val linkedWorkerHandleAccess = LName("lym.program.semantics.callable.linkedWorkerHandleAccess")
private val linkedWorkerHandleAccessWithPost = LName("lym.program.semantics.callable.linkedWorkerHandleAccessWithPost")
private val selectedAccessWorker = LName("lym.program.semantics.callable.SelectedWorkerFrom")
private val linkedSmallerWorkerAccess = LName("lym.program.semantics.callable.LinkedPriorWorkerAccess")
private val linkedMeasuredWorkerAccess = LName("lym.program.semantics.callable.linkedWellFoundedWorkerAccess")
private val workerDataAccessWithoutEntry = LName("lym.program.semantics.workerDataAccessWithoutEntry")
private val measuredAccess = LName("lym.program.loop.measuredComputationAccess")
private val measuredLinkedAccess = LName("lym.program.loop.measuredComputationLinkedAccess")
private val measuredLinkedAccessFramed = LName("lym.program.loop.measuredComputationLinkedAccessFramed")
private val workerDoneBindAccess = LName("lym.program.semantics.workerDoneBindAccess")
private val workerObservedDoneBindAccess = LName("lym.program.semantics.workerObservedDoneBindAccess")
private val linkedWorkerObservedDoneBindAccess = LName("lym.program.semantics.callable.linkedWorkerObservedDoneBindAccess")
private val dataAccessAllowed = LName("lym.program.semantics.dataAccessAllowed")
private val atomicReplyForget = LName("lym.program.semantics.atomicReplyForget")
private val workerRequestReplyAccess = LName("lym.program.semantics.workerRequestReplyAccess")
private val readKeepsHeapFact = LName("lym.program.semantics.readKeepsHeapFact")
private val readKeepsAndObservesReply = LName("lym.program.semantics.readKeepsAndObservesReply")
private val readOnlyRequest = LName("lym.program.semantics.readOnlyRequest")
private val readOnlyKeepsHeapFact = LName("lym.program.semantics.readOnlyKeepsHeapFact")
private val writtenField = LName("lym.program.semantics.writtenField")
private val writtenFieldFact = LName("lym.program.semantics.writtenFieldFact")
private val allocationStepPost = LName("lym.program.semantics.allocationStepPost")
private val allocateCellWithOrigin = LName("lym.program.semantics.allocateCellWithOrigin")
private val keepNominalFieldAcrossAllocation = LName("lym.program.semantics.keepNominalFieldAcrossAllocation")
private val nominalFieldHolds = LName("lym.program.semantics.nominalFieldHolds")
private val nominalFieldView = LName("lym.program.heap.nominalFieldView")
private val fieldKey = LName("lym.program.heap.ObjectFieldKey")
private val heap = LName("lym.program.semantics.Heap")
private val and = LName("lym.logic.And")
private val truth = LymTerm.Const(LName("lym.core.True"))
private val trueIntro = LymTerm.Const(truth.name.child("intro"))

internal val readOnlyHeapReferences = setOf(readOnlyRequest, readOnlyKeepsHeapFact)

internal val fieldAccessReferences = setOf(
    workerDataAccess, checkedWorkerDataAccess, nominalFieldPlace, includeFrozenPlace,
    LName("lym.program.semantics.dataAccessCondition"), dataAccessAllowed, atomicReplyForget,
    LName("lym.program.semantics.requestCondition"),
    CorePrelude.EQ, CorePrelude.EQ_REFL, LName("lym.logic.Or"), LName("lym.logic.Or.inl"), LName("lym.logic.Or.inr"),
    placeAddress, placeAddress.child("field"), placeAddress.child("whole"), placeAddress.child("slot"),
    workerDataAccessFrom, observedReadDataAccess, workerDataAccessWithEntry, workerDoneBindAccess, workerRequestReplyAccess,
    workerObservedDoneBindAccess, linkedWorkerObservedDoneBindAccess,
    readKeepsHeapFact, readKeepsAndObservesReply,
    writtenField, writtenFieldFact, allocationStepPost, allocateCellWithOrigin, keepNominalFieldAcrossAllocation,
    workerBindAccess, workerDataAccessWithoutEntry, measuredAccess, measuredLinkedAccess, measuredLinkedAccessFramed,
    nominalFieldHolds, nominalFieldView, fieldKey, heap, and.child("left"), and.child("right"),
    linkedWorkerHandleAccess, linkedWorkerHandleAccessWithPost,
    selectedAccessWorker, linkedSmallerWorkerAccess, linkedMeasuredWorkerAccess, naturalAccessibility, EffectLoopOperands.less,
    workerHandleAccess, workerContinueAfterCleanupIndexedAccess, linkedWorkerContinueAfterCleanupIndexedAccess,
) + linkedCallAccessReferences + callSiteAccessReferences +
    linkedHeapFrameReferences + readOnlyHeapReferences

/** Use the checked read-only classification to preserve any fact about the reached heap. */
internal fun proveReadOnlyHeapFact(
    kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, request: EffectProofStep.Request, pre: LymTerm,
    workUniverse: CoreLevel,
): LymTerm? {
    val rank = listOf(workUniverse)
    val claim = applyConstant(readOnlyRequest, rank, listOf(system, request.reply, request.operation))
    if (kernel.whnf(scope, claim) != truth) return null
    return applyConstant(readOnlyKeepsHeapFact, rank, listOf(system, error, request.reply, request.operation, pre, trueIntro))
}

/** Replay rebuilds the goal in the checked telescope and supplies the archived proof. */
internal data class FieldAccessGoal(
    val context: CoreContext,
    val proposition: LymTerm,
    val linked: LinkedFieldAccess?,
    val rangeValidity: RangeValidity?,
    val virtualAdmissions: List<PublishedVirtualAccessAdmission> = emptyList(),
    val prove: () -> LymTerm,
)

internal data class RangeValidity(val proposition: LymTerm, val prove: () -> LymTerm)

/** These terms are scoped over the world, erased prefix, source arguments and values frozen at entry. */
internal class LinkedAccessBoundary(
    selectors: List<LymTerm>,
    private val reads: LymTerm,
    private val writes: LymTerm,
    val allocatedResult: LymTerm?,
    private val entryPre: (CoreLevel, Map<Int, CoreLevel>) -> LymTerm,
) {
    val selectors: List<LymTerm> = java.util.List.copyOf(selectors)

    fun selectorTypesAt(
        typeArguments: List<LymTerm>, arguments: List<LymTerm>, levels: Map<Int, CoreLevel> = emptyMap(),
    ): List<LymTerm> {
        val source = typeArguments + arguments
        return selectors.map { it.instantiateLevels(levels).instantiateArguments(source) }
    }

    fun at(
        universe: CoreLevel, system: LymTerm, arguments: List<LymTerm>, frozen: List<LymTerm>,
        typeArguments: List<LymTerm> = emptyList(), levels: Map<Int, CoreLevel> = emptyMap(),
    ): AccessBoundaryTerms {
        val values = listOf(system) + typeArguments + arguments + frozen
        val actualReads = reads.instantiateLevels(levels).instantiateArguments(values)
        val actualWrites = if (writes === reads) actualReads else writes.instantiateLevels(levels).instantiateArguments(values)
        return AccessBoundaryTerms(actualReads, actualWrites,
            entryPre(universe, levels).instantiateArguments(values),
            allocatedResult?.instantiateLevels(levels)?.instantiateArguments(typeArguments + arguments))
    }
}

internal data class AccessBoundaryTerms(
    val reads: LymTerm, val writes: LymTerm, val pre: LymTerm, val allocatedResult: LymTerm? = null,
)

/** Move the actual operands to a successor scope without duplicating a shared access range. */
internal inline fun List<LymTerm>.mapAccessOperands(transform: (LymTerm) -> LymTerm): List<LymTerm> {
    val (system, error, result, reads, writes) = this
    val readRange = transform(reads)
    val writeRange = if (writes === reads) readRange else transform(writes)
    return listOf(transform(system), transform(error), transform(result), readRange, writeRange)
}

/** The address is scoped under the actual allocation reply. */
internal fun List<LymTerm>.withAllocatedReply(address: LymTerm): List<LymTerm> {
    val (system, error, result, reads, writes) = this
    fun includeReply(grant: LymTerm) = applyConstant(includeFrozenReceiver, emptyList(),
        listOf(system.weaken(1), address, grant.weaken(1)))
    val allowed = includeReply(reads)
    return listOf(system.weaken(1), error.weaken(1), result.weaken(1), allowed, if (writes === reads) allowed else includeReply(writes))
}

/** Checked field identities and predicates over the world, source arguments and entry observations. */
internal class CheckedAccessPolicy(
    val contract: SirDeclaredAccess,
    val boundary: LinkedAccessBoundary,
    fields: Map<Pair<NominalFieldName, LymTerm>, NominalFieldOperand>,
    prefixes: List<CheckedFieldPrefix>,
    private val observations: () -> List<ObservedFieldValue>,
    private val rangeBounds: List<Pair<LymTerm, LymTerm>>,
    val addressTerms: List<LymTerm>,
) {
    val fields: Map<Pair<NominalFieldName, LymTerm>, NominalFieldOperand> = java.util.Map.copyOf(fields)
    val prefixes: List<CheckedFieldPrefix> = java.util.List.copyOf(prefixes)

    fun withSelectors(scope: CoreContext, typeArguments: List<LymTerm>, arguments: List<LymTerm>): CoreContext {
        val types = boundary.selectorTypesAt(typeArguments, arguments)
        return prefixes.foldIndexed(scope) { index, context, prefix ->
            context.extend(prefix.path.field.field.spelling, types[index].weaken(index))
        }
    }

    fun observedAt(values: List<LymTerm>): List<ObservedFieldValue> =
        observations().map { field -> field.map { it.instantiateArguments(values) } }

    fun rangeValidityAt(kernel: LymKernel, scope: CoreContext, values: List<LymTerm>): RangeValidity? =
        rangeValidity(kernel, scope, rangeBounds.map { (lower, upper) ->
            lower.instantiateArguments(values) to upper.instantiateArguments(values)
        })
}

private sealed interface FrozenArraySelection {
    /** Raw numeric offsets must separately prove that the selected slot exists. */
    data class Index(val offset: FrozenBound.Parameter, val length: FrozenBound.Length? = null) : FrozenArraySelection

    data class Range(val lower: FrozenBound, val upper: FrozenBound, val length: FrozenBound.Length) : FrozenArraySelection
}

private sealed interface FrozenBound {
    fun term(at: (Int) -> LymTerm, added: Int): LymTerm

    /** Length may be a function of the selected record, scoped over the
     * source arguments and a single binder for that entry value. */
    data class Length(val magnitude: LymTerm, val captured: Int?) : FrozenBound {
        override fun term(at: (Int) -> LymTerm, added: Int) = if (captured == null) magnitude.weaken(added)
            else magnitude.weaken(added, 1).instantiateArguments(listOf(at(captured)))
    }

    data class Constant(val value: LymTerm) : FrozenBound {
        override fun term(at: (Int) -> LymTerm, added: Int) = value
    }

    data class Parameter(val binding: Int, val type: LymTerm) : FrozenBound {
        override fun term(at: (Int) -> LymTerm, added: Int) = slotBoundMagnitude(type.weaken(added), at(binding))
    }
}

private sealed interface AccessProjection {
    val selection: FrozenArraySelection? get() = null

    data class Field(val key: LymTerm, override val selection: FrozenArraySelection?) : AccessProjection
    data class Indexed(override val selection: FrozenArraySelection) : AccessProjection
    data object Receiver : AccessProjection
}

private data class AccessPlace(
    val receiverSlot: Int, val address: LymTerm, val projection: AccessProjection, val projectedReceiver: LymTerm?,
)

internal fun checkedAccessPolicy(
    kernel: LymKernel, parameterTypes: List<LymTerm>, access: SirDeclaredAccess,
    workUniverse: CoreLevel = level(0),
    typeParameters: List<CoreBinding> = emptyList(),
    indexedAt: (CoreContext, LymTerm) -> lymc.sir.IndexedObjectOperand? = { _, _ -> null },
    receiverAddressAt: (CoreContext, LymTerm) -> LymTerm? = { _, _ -> null },
    constructorResult: LymTerm? = null,
    recordAccessor: (LName) -> RecordFieldBinding? = { null },
    resolve: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand,
): CheckedAccessPolicy {
    val rank = listOf(workUniverse)
    val paths = CheckedFieldPaths(kernel, parameterTypes, typeParameters, resolve)
    val scope = paths.scope
    fun rangeBound(bound: SirAccessBound): FrozenBound = when (bound) {
        is SirAccessBound.Constant -> FrozenBound.Constant(CorePrelude.natLiteral(bound.value))
        is SirAccessBound.Parameter -> {
            val type = paths.parameterType(bound.position)
            if (type == null || !isSlotBoundType(type)) {
                throw CoreKernelException("field contract range bounds need a Nat, Size or Index entry parameter")
            }
            FrozenBound.Parameter(bound.position, type)
        }
    }

    fun arraySelection(
        selector: SirAccessSelector, arrayType: LymTerm, context: CoreContext = scope, captured: Int? = null,
    ): FrozenArraySelection {
        val indexType = nominalArrayIndexType(kernel, context, arrayType)
            ?: throw CoreKernelException("contract slot selection needs a checked array layout")
        fun length() = FrozenBound.Length(sizeMagnitude(checkNotNull(slotIndexLength(indexType))), captured)
        return when (selector) {
            is SirAccessSelector.Index -> {
                val actual = paths.parameterType(selector.parameter)
                when {
                    actual == LymTerm.Const(CorePrelude.NAT) || actual == LymTerm.Const(CorePrelude.SIZE) ->
                        FrozenArraySelection.Index(FrozenBound.Parameter(selector.parameter, actual), length())
                    actual != null && kernel.isTypeDefEq(context, actual.weaken(context.size - scope.size), indexType) ->
                        FrozenArraySelection.Index(FrozenBound.Parameter(selector.parameter, actual))
                    else -> throw CoreKernelException("field contract needs a Nat or Size offset or an entry index of the actual array length")
                }
            }
            is SirAccessSelector.Range -> FrozenArraySelection.Range(
                rangeBound(selector.lower), rangeBound(selector.upper), length(),
            )
        }
    }

    fun place(path: SirAccessPath): AccessPlace {
        val parameter = paths.parameterType(path.parameter)
            ?: throw CoreKernelException("access contract needs an authored receiver position")
        val projected = if (path.root.projections.isEmpty()) null else
            path.root.select(kernel, scope, bound(parameterTypes.lastIndex - path.parameter), recordAccessor)
        if (path.fields.isEmpty()) {
            val type = projected?.let { kernel.whnf(scope, kernel.infer(scope, it)) } ?: parameter
            val indexed = indexedAt(scope, type)
            if (indexed != null) {
                // A root denotes the receiver, including its whole body and every slot.
                val projection = path.selector?.let { AccessProjection.Indexed(arraySelection(it, indexed.arrayType)) }
                return AccessPlace(path.parameter, indexed.addressAccessor, projection ?: AccessProjection.Receiver, projected)
            }
            val address = receiverAddressAt(scope, type)?.takeIf { path.selector == null }
                ?: throw CoreKernelException("root contract place needs a checked receiver or indexed object")
            return AccessPlace(path.parameter, address, AccessProjection.Receiver, projected)
        }
        val checked = paths.resolve(path.root, path.fields, projected)
        if (path.selection != null) {
            val slot = paths.freeze(path.root, path.fields, checked).valueSlot
            val captured = scope.extend("entryField", checked.field.type)
            val selected = SirHeapReceiver.Parameter(0, path.selection).select(kernel, captured, bound(0), recordAccessor)
            val type = kernel.whnf(captured, kernel.infer(captured, selected))
            val indexed = indexedAt(captured, type)
            val address = indexed?.addressAccessor ?: receiverAddressAt(captured, type)
                ?: throw CoreKernelException("record selection needs a checked receiver or indexed object")
            val projection = path.selector?.let {
                if (indexed == null) throw CoreKernelException("slot selection needs a checked indexed object")
                AccessProjection.Indexed(arraySelection(it, indexed.arrayType, captured, slot))
            }
            return AccessPlace(slot, LymTerm.Lam(checked.field.type, LymTerm.App(address, selected)),
                projection ?: AccessProjection.Receiver, null)
        }
        return AccessPlace(checked.receiverSlot, checked.field.addressAccessor,
            AccessProjection.Field(checked.field.key, path.selector?.let { arraySelection(it, checked.field.type) }), checked.projectedReceiver)
    }

    val readPlaces = access.reads?.map(::place)
    val writePlaces = access.modifies?.map(::place)
    val prefixes = paths.prefixes
    val added = prefixes.size
    val inputCount = typeParameters.size + parameterTypes.size + added
    val world = bound(inputCount)
    fun inputAt(slot: Int): LymTerm = bound(inputCount - 1 - typeParameters.size - slot)
    fun allowed(places: List<AccessPlace>?): LymTerm {
        val addressType = applyConstant(placeAddress, emptyList(), listOf(world))
        if (places == null) return LymTerm.Lam(addressType, truth)
        return places.foldRight(LymTerm.Lam(addressType, LymTerm.Const(CorePrelude.FALSE_PROP)) as LymTerm) { place, rest ->
            val value = place.projectedReceiver?.weaken(added) ?: inputAt(place.receiverSlot)
            val receiver = LymTerm.App(place.address.weaken(added), value)
            val projection = place.projection
            val base = when (projection) {
                is AccessProjection.Field -> applyConstant(nominalFieldPlace, emptyList(), listOf(world, receiver, projection.key.weaken(added)))
                is AccessProjection.Indexed -> applyConstant(placeAddress.child("whole"), emptyList(), listOf(world, receiver))
                AccessProjection.Receiver -> return@foldRight applyConstant(includeFrozenReceiver, emptyList(), listOf(world, receiver, rest))
            }
            when (val selection = projection.selection) {
                null -> applyConstant(includeFrozenPlace, emptyList(), listOf(world, base, rest))
                is FrozenArraySelection.Index -> {
                    val offset = selection.offset.term(::inputAt, added)
                    val address = applyConstant(placeAddress.child("slot"), emptyList(), listOf(world, base, offset))
                    applyConstant(includeFrozenPlace, emptyList(), listOf(world, address, rest))
                }
                is FrozenArraySelection.Range -> applyConstant(includeFrozenSlots, emptyList(),
                    listOf(world, base, selection.lower.term(::inputAt, added), selection.upper.term(::inputAt, added), rest))
            }
        }
    }
    fun observations(universe: CoreLevel, levels: Map<Int, CoreLevel>): List<Observation> {
        val targetRank = listOf(universe)
        return prefixes.map { (slot, path) ->
            val field = path.field.mapTerms { it.instantiateLevels(levels).weaken(added) }
            val view = applyConstant(nominalFieldView, targetRank, listOf(field.type, field.key))
            val value = path.projectedReceiver?.instantiateLevels(levels)?.weaken(added) ?: inputAt(path.receiverSlot)
            val receiver = LymTerm.App(field.addressAccessor, value)
            val saved = inputAt(slot)
            val fact = applyConstant(nominalFieldHolds, targetRank,
                listOf(world.weaken(1), bound(0), receiver.weaken(1), view.weaken(1), field.key.weaken(1), saved.weaken(1)))
            Observation(field, receiver, saved, fact)
        }
    }
    val observations = observations(workUniverse, emptyMap())
    val heapType = applyConstant(heap, rank, listOf(world))
    val premises = observationPremises(observations.map(Observation::fact))
    val reads = allowed(readPlaces)
    val writes = if (readPlaces == writePlaces) reads else allowed(writePlaces)
    val allocatedResult = constructorResult?.let {
        receiverAddressAt(scope, it) ?: throw CoreKernelException("a constructor needs its nominal result address")
    }
    val boundary = LinkedAccessBoundary(prefixes.map { it.path.field.type }, reads, writes, allocatedResult) { universe, levels ->
        val facts = if (universe == workUniverse && levels.isEmpty()) premises else
            observationPremises(observations(universe, levels).map(Observation::fact))
        LymTerm.Lam("entryHeap", applyConstant(heap, listOf(universe), listOf(world)), facts.first())
    }
    fun witnesses() = observations.mapIndexed { index, observation ->
        val witness = LymTerm.Lam(heapType,
            LymTerm.Lam("entryFacts", premises.first(), selectObservation(premises, observations, index)))
        ObservedFieldValue(observation.field.type, observation.receiver, observation.field.key, observation.saved, witness)
    }
    val rangeBounds = (readPlaces.orEmpty() + writePlaces.orEmpty())
        .mapNotNull { it.projection.selection }.distinct().flatMap { selection ->
            when (selection) {
                is FrozenArraySelection.Index -> listOfNotNull(selection.length?.let { length ->
                    nextSlot(selection.offset.term(::inputAt, added)) to length.term(::inputAt, added)
                })
                is FrozenArraySelection.Range -> {
                    val lower = selection.lower.term(::inputAt, added)
                    val upper = selection.upper.term(::inputAt, added)
                    listOf(lower to upper, upper to selection.length.term(::inputAt, added))
                }
            }
        }.distinct()
    val addressTerms = buildSet {
        allocatedResult?.let(::add)
        for (place in readPlaces.orEmpty() + writePlaces.orEmpty()) {
            if (place.projection !is AccessProjection.Field) add(place.address)
            place.projectedReceiver?.let(::add)
        }
        for (prefix in prefixes) prefix.path.projectedReceiver?.let(::add)
    }
    return CheckedAccessPolicy(access, boundary, paths.fields, prefixes, ::witnesses, rangeBounds, addressTerms.toList())
}

internal fun fieldAccessGoal(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, policy: CheckedAccessPolicy, accessor: (LName) -> LName,
    callbackPolicies: Map<Int, CheckedAccessPolicy>,
): FieldAccessGoal {
    val body = linkedWorkers.body
    val sir = linkedWorkers.sir
    val rank = listOf(body.workUniverse)
    val bodyContext = body.context
    val computation = body.computation
    val start = bodyContext.size - sir.arguments.workerDomains.size
    fun typeArgumentsAt(scope: CoreContext): List<LymTerm> = body.typeSlots.map { bound(scope.size - 1 - it) }
    fun argumentsAt(scope: CoreContext): List<LymTerm> = sir.parameterTypes.indices.map { bound(scope.size - 1 - start - it) }
    val pathContext = policy.withSelectors(bodyContext, typeArgumentsAt(bodyContext), argumentsAt(bodyContext))
    if (sir.measure != null && body.recursiveSlots.isNotEmpty()) {
        return measuredFieldAccessGoal(kernel, pathContext, linkedWorkers, policy, accessor)
    }
    // A constructor alone, or a worker accessing only its original
    // parameters, can use the stricter portable bound. A local receiver
    // may use the grant from an allocation in this worker.
    val requests = body.requests.keys
    val needsEntryHeap = requests.any { it is SirEffectTerminator.AllocateObject } && requests.any {
        when (it) {
            is SirEffectTerminator.AllocateObject -> false
            is SirEffectTerminator.FieldRequest -> it.receiver.index >= bodyContext.size
            is SirEffectTerminator.IndexedRequest -> it.receiver.index >= bodyContext.size
        }
    }
    val linked = if (!needsEntryHeap && body.registeredCalls.isEmpty() && body.factorySlots.isEmpty() &&
        body.callbackAdapterSlots.isEmpty() && callbackPolicies.isEmpty()) null else
        LinkedFieldAccess.prepare(pathContext, linkedWorkers, accessor, callbackPolicies = callbackPolicies)
    val context = linked?.context ?: pathContext
    val added = context.size - bodyContext.size
    val system = linkedWorkers.systemAt(context)
    val error = linkedWorkers.errorAt(context)
    val typeArguments = typeArgumentsAt(context)
    val arguments = argumentsAt(context)
    val frozen = policy.boundary.selectors.indices.map { bound(context.size - 1 - bodyContext.size - it) }
    val values = listOf(system) + typeArguments + arguments + frozen
    val (reads, writes, pre) = policy.boundary.at(body.workUniverse, system, arguments, frozen, typeArguments)
    val validRanges = policy.rangeValidityAt(kernel, context, values)
    val program = applyConstant(sir.name, sir.workerUniverses, (context.size - 1 downTo added).map { bound(it) })
    val operands = listOf(system, error, body.resultAt(context), reads, writes)
    val portable = frozen.isEmpty() && linked == null
    val proposition = when {
        portable -> applyConstant(workerDataAccess, rank, operands + program)
        linked == null -> applyConstant(workerDataAccessFrom, rank, operands + listOf(program, pre))
        else -> linked.goal(context, operands, program, pre)
    }
    return FieldAccessGoal(context, proposition, linked, validRanges) {
        val observed = policy.observedAt(values)
        val code = linkedWorkers.entry(added)
        val law = proveFrozenAccess(kernel, context, operands, code, HeapFacts(pre, observed), linked, body.workUniverse)
        if (portable) applyConstant(workerDataAccessWithoutEntry, rank, operands + listOf(computation, law)) else law
    }
}

/** Prove the worker's footprint using the selected worker on the actual smaller packets. */
private fun measuredFieldAccessGoal(
    kernel: LymKernel, pathContext: CoreContext, linkedWorkers: CheckedLinkedWorkers,
    policy: CheckedAccessPolicy, accessor: (LName) -> LName,
): FieldAccessGoal {
    val sir = linkedWorkers.sir
    val body = linkedWorkers.body
    val self = body.recursiveSlots[sir.name]
    if (self == null || body.recursiveSlots.size != 1) {
        throw CoreKernelException("a measured group needs checked access induction premises for all its recursive members")
    }
    if (policy.prefixes.isNotEmpty()) {
        throw CoreKernelException("measured recursive access needs induction over the frozen entry selectors")
    }
    val linked = LinkedFieldAccess.prepare(pathContext, linkedWorkers, accessor, requiresWorkerSelection = true)
    val initial = linked.context
    val telescope = body.arguments
    val first = body.context.size - telescope.workerDomains.size
    val family = telescope.resultFamily(sir.returnType, accessor)
    val domain = family.domain
    val rank = listOf(body.workUniverse)
    val system = linkedWorkers.systemAt(initial)
    val error = linkedWorkers.errorAt(initial)
    val base = linked.calls.baseAt(initial)
    val indices = body.typeSlots.map(initial::termAt)
    val parameters = listOf(system, error, linked.calls.tableAt(initial), domain, family, initial.termAt(self))
    val unpacked = telescope.decode(bound(0), accessor)
    val packetIndices = indices.map { it.weaken(1) }
    val actualArguments = List(telescope.workerDomains.size) { initial.termAt(first + it) }
    val induction = WorkerInduction.forWorker(sir)
    val measures = induction.parameters + induction.projection(sir, domain, packetIndices + unpacked.workerOperands)
    val theoremLevels = rank + induction.level
    val worker = LymTerm.Lam(domain, applyConstant(sir.name, sir.workerUniverses,
        List(first) { initial.termAt(it).weaken(1) } + unpacked.workerOperands))
    val packet = telescope.pack(actualArguments, accessor)
    val packetTerms = policy.boundary.at(body.workUniverse, system.weaken(1), unpacked.values, emptyList(), packetIndices)
    val boundary = listOf(packetTerms.reads, packetTerms.writes, packetTerms.pre).map { LymTerm.Lam(domain, it) }
    val selection = applyConstant(selectedAccessWorker, rank, parameters + listOf(worker, base))
    val context = initial.extend("selectedWorker", selection)
    val operands = List(telescope.workerDomains.size) { context.termAt(first + it) }
    val typeArguments = body.typeSlots.map(context::termAt)
    val data = telescope.decodeOperands(operands).values
    val current = policy.boundary.at(body.workUniverse, system.weaken(1), data, emptyList(), typeArguments)
    val program = applyConstant(sir.name, sir.workerUniverses, List(first, context::termAt) + operands)
    val proposition = linked.goal(context, listOf(system.weaken(1), error.weaken(1), body.resultAt(context), current.reads, current.writes),
        program, current.pre)
    val validRanges = policy.rangeValidityAt(kernel, context, listOf(system.weaken(1)) + typeArguments + data)

    return FieldAccessGoal(context, proposition, linked, validRanges) {
        val atPacket = context.extend("argument", domain.weaken(1))
        val smaller = applyConstant(linkedSmallerWorkerAccess, theoremLevels,
            (parameters + base + measures + boundary).map { it.weaken(2) } + bound(0))
        val inside = atPacket.extend("smaller", smaller)
        fun atSmaller(term: LymTerm): LymTerm = term.weaken(1, 1).weaken(1)
        val actual = unpacked.map(::atSmaller)
        val substitutions = List(first, inside::termAt) + actual.workerOperands
        val reads = atSmaller(packetTerms.reads)
        val writes = if (packetTerms.writes === packetTerms.reads) reads else atSmaller(packetTerms.writes)
        val pre = atSmaller(packetTerms.pre)
        val actualResult = family.weaken(3).applyKnownLambdas(listOf(bound(1)))
        val hypothesis = RecursiveAccessHypothesis(policy, body.typeSlots, inside.size, bound(0))
        val step = proveMeasuredAccessStep(kernel, inside, linkedWorkers, linked.underInduction(mapOf(sir.name to hypothesis)),
            substitutions, listOf(system.weaken(3), error.weaken(3), actualResult, reads, writes), pre)
        val each = LymTerm.Lam(domain.weaken(1), LymTerm.Lam(smaller, step))
        applyConstant(linkedMeasuredWorkerAccess, theoremLevels,
            (parameters + listOf(worker, base) + measures + boundary).map { it.weaken(1) } +
                listOf(bound(0), each, packet.weaken(1), induction.witness(sir, indices + actualArguments).weaken(1)))
    }
}

/** Substitute the actual packet in both the program and the static premises.
 * The recursive hypotheses must refer to the same registry as the step. */
internal fun proveMeasuredAccessStep(
    kernel: LymKernel, scope: CoreContext, workers: CheckedLinkedWorkers, linked: LinkedFieldAccess,
    substitutions: List<LymTerm>, operands: List<LymTerm>, pre: LymTerm,
): LymTerm {
    val body = workers.body
    val telescope = body.arguments
    val first = body.context.size - telescope.workerDomains.size
    check(substitutions.size == body.context.size)
    val code = workers.entry(0).specialize { it.instantiateArguments(substitutions) }
    val requirements = telescope.proofSlots.map { slot ->
        val binder = checkNotNull(body.context.lookup(telescope.workerDomains.lastIndex - slot))
        val claim = binder.type.instantiateArguments(substitutions.take(first + slot))
        CheckedEffectStaticFact(claim, substitutions[first + slot])
    }
    return proveFrozenAccess(kernel, scope, operands, code, HeapFacts(pre, emptyList()), linked, body.workUniverse, requirements)
}

private fun rangeValidity(
    kernel: LymKernel, scope: CoreContext, bounds: List<Pair<LymTerm, LymTerm>>,
): RangeValidity? {
    if (bounds.isEmpty()) return null
    val propositions = bounds.map { (lower, upper) -> orderBound(lower, upper) }
    val conjunctions = propositions.dropLast(1).asReversed().runningFold(propositions.last()) { rest, first ->
        applyConstant(and, emptyList(), listOf(first, rest))
    }.asReversed()
    return RangeValidity(conjunctions.first()) {
        val evidence = bounds.map { (lower, upper) ->
            proveSlotOrder(kernel, scope, lower, upper)
                ?: throw CoreKernelException("cannot prove that the declared slot range satisfies lower <= upper <= array length")
        }
        (evidence.lastIndex - 1 downTo 0).fold(evidence.last()) { rest, index ->
            applyConstant(and.child("intro"), emptyList(), listOf(propositions[index], conjunctions[index + 1], evidence[index], rest))
        }
    }
}

private data class Observation(
    val field: NominalFieldOperand, val receiver: LymTerm, val saved: LymTerm, val fact: LymTerm,
)

internal data class ObservedFieldValue(
    val type: LymTerm, val receiver: LymTerm, val key: LymTerm, val value: LymTerm, val witness: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm): ObservedFieldValue =
        ObservedFieldValue(transform(type), transform(receiver), transform(key), transform(value), transform(witness))
}

internal data class HeapFacts(val required: LymTerm, val fields: List<ObservedFieldValue>) {
    fun map(transform: (LymTerm) -> LymTerm): HeapFacts = HeapFacts(transform(required), fields.map { it.map(transform) })

    fun underReply(): HeapFacts = map { it.weaken(1) }

    companion object {
        fun none(system: LymTerm, workUniverse: CoreLevel = level(0)): HeapFacts =
            HeapFacts(LymTerm.Lam(applyConstant(heap, listOf(workUniverse), listOf(system)), truth), emptyList())
    }
}

/** Retain the prior witnesses and establish this field's value from the actual read reply. */
private fun HeapFacts.afterRead(system: LymTerm, universe: CoreLevel, field: EffectProofField): HeapFacts {
    val rank = listOf(universe)
    val reached = underReply()
    val type = field.type.weaken(1)
    val receiver = field.receiver.weaken(1)
    val key = field.key.weaken(1)
    val heapType = applyConstant(heap, rank, listOf(system.weaken(1)))
    val prior = LymTerm.App(reached.required.weaken(1), bound(0))
    val view = applyConstant(nominalFieldView, rank, listOf(type.weaken(1), key.weaken(1)))
    val actual = applyConstant(nominalFieldHolds, rank,
        listOf(system.weaken(2), bound(0), receiver.weaken(1), view, key.weaken(1), bound(1)))
    val combined = applyConstant(and, emptyList(), listOf(prior, actual))
    fun witness(body: LymTerm): LymTerm = LymTerm.Lam("heap", heapType, LymTerm.Lam("facts", combined, body))
    val arguments = listOf(prior.weaken(1), actual.weaken(1), bound(0))
    val preserved = applyConstant(and.child("left"), emptyList(), arguments)
    val fields = reached.fields.map { known ->
        val proof = LymTerm.App(LymTerm.App(known.witness.weaken(2), bound(1)), preserved)
        known.copy(witness = witness(proof))
    }
    val observed = ObservedFieldValue(type, receiver, key, bound(0),
        witness(applyConstant(and.child("right"), emptyList(), arguments)))
    return HeapFacts(LymTerm.Lam("heap", heapType, combined), fields + observed)
}

/** Transport only the field observations established at the heap before this actual allocation. */
private fun HeapFacts.afterAllocation(
    system: LymTerm, error: LymTerm, universe: CoreLevel, allocation: EffectProofAllocation,
): Pair<LymTerm, HeapFacts> {
    val rank = listOf(universe)
    val heapType = applyConstant(heap, rank, listOf(system))
    fun observationsAt(state: LymTerm, addedBinders: Int): OrderedProofBundle =
        OrderedProofBundle(fields.map { it.propositionAt(system, universe, state, addedBinders) })
    val observed = observationsAt(bound(0), addedBinders = 1)
    val post = LymTerm.Lam("heap", heapType, observed.type)
    val retained = fields.mapIndexed { index, field ->
        val witness = LymTerm.Lam("heap", heapType,
            LymTerm.Lam("facts", observed.type, observed.member(bound(0), index, addedBinders = 1)))
        field.copy(witness = witness)
    }

    val oldHeap = bound(1)
    val origin = allocation.origin.weaken(2)
    val value = allocation.value.weaken(2)
    val allocated = applyConstant(allocateCellWithOrigin, rank,
        listOf(system.weaken(2), allocation.cellType.weaken(2), oldHeap, origin, value))
    val proofs = fields.map { field ->
        val known = LymTerm.App(LymTerm.App(field.witness.weaken(2), oldHeap), bound(0))
        applyConstant(keepNominalFieldAcrossAllocation, rank,
            listOf(system.weaken(2), field.type.weaken(2), allocation.cellType.weaken(2), oldHeap,
                field.receiver.weaken(2), field.key.weaken(2), field.value.weaken(2), origin, value, known))
    }
    val prior = LymTerm.App(required.weaken(1), bound(0))
    val extend = LymTerm.Lam("heap", heapType,
        LymTerm.Lam("prior", prior, observationsAt(allocated, addedBinders = 2).introduce(proofs)))
    val edge = applyConstant(allocationStepPost, rank,
        listOf(system, error, allocation.cellType, allocation.origin, allocation.value, required, post, extend))
    return edge to HeapFacts(post, retained).underReply()
}

private fun observationPremises(facts: List<LymTerm>): List<LymTerm> {
    val suffixes = mutableListOf<LymTerm>(truth)
    for (fact in facts.asReversed()) suffixes.add(applyConstant(and, emptyList(), listOf(fact, suffixes.last())))
    return suffixes.asReversed()
}

private fun selectObservation(premises: List<LymTerm>, observations: List<Observation>, index: Int): LymTerm {
    var remaining: LymTerm = bound(0)
    for (step in 0 until index) {
        remaining = applyConstant(and.child("right"), emptyList(),
            listOf(observations[step].fact.weaken(1), premises[step + 1].weaken(1), remaining))
    }
    return applyConstant(and.child("left"), emptyList(),
        listOf(observations[index].fact.weaken(1), premises[index + 1].weaken(1), remaining))
}

internal fun proveFrozenAccess(
    kernel: LymKernel, context: CoreContext, operands: List<LymTerm>, code: EffectProofCode,
    heapFacts: HeapFacts, linked: LinkedFieldAccess?, workUniverse: CoreLevel,
    inherited: List<CheckedEffectStaticFact> = emptyList(),
): LymTerm {
    val localFacts = code.staticFacts()
    val facts = if (localFacts.isEmpty()) inherited else inherited + localFacts
    fun prove(
        inner: CoreContext, actual: List<LymTerm>, next: EffectProofCode, heap: HeapFacts,
        calls: LinkedFieldAccess? = linked,
        available: List<CheckedEffectStaticFact> = facts.underBinders(inner.size - context.size),
    ): LymTerm = proveFrozenAccess(kernel, inner, actual, next, heap, calls, workUniverse, available)
    val rank = listOf(workUniverse)
    val (system, error, result, reads, writes) = operands
    val pre = heapFacts.required
    val parameters = linked?.parametersAt(context, operands) ?: listOf(system, error, result)
    val noHeapFacts = HeapFacts.none(system, workUniverse)
    fun goal(program: LymTerm): LymTerm = linked?.goal(context, operands, program, pre)
        ?: applyConstant(workerDataAccessFrom, rank, operands + listOf(program, pre))
    fun readiness(proof: LymTerm): LymTerm = LymTerm.Lam(applyConstant(heap, rank, listOf(system)),
        LymTerm.Lam(LymTerm.App(pre.weaken(1), bound(0)), proof))
    fun proveBind(
        bind: EffectProofStep.Bind, firstPre: LymTerm, first: LymTerm, readyProof: LymTerm,
        loopFrame: LymTerm? = null,
    ): LymTerm {
        val (reply, prefix, next) = bind
        val ready = readiness(readyProof)
        val returned = when {
            loopFrame != null -> listOf(reply, prefix, first).fold(loopFrame, LymTerm::App)
            linked != null && bind.loop == null && heapFacts.fields.isNotEmpty() -> tryPreserveLinkedHeapFacts(
                kernel, context, listOf(system, error, reply) + parameters.drop(3), first,
                reads, writes, firstPre, prefix, ready, heapFacts, workUniverse,
            )
            else -> null
        }
        val post = returned?.let { LinkedAccessPost(heapFacts, it) }
        val after = post?.reached ?: noHeapFacts.underReply()
        val tail = LymTerm.Lam(reply, prove(context.extend("reply", reply), operands.mapAccessOperands { it.weaken(1) },
            code.resume(next, bound(0), addedBinders = 1), after))
        return linked?.bindAccess(context, operands, bind, pre, firstPre, first, ready, tail, post)
            ?: applyConstant(workerBindAccess, rank, parameters + listOf(reply, prefix, next, reads, writes, pre, firstPre, first, ready, tail))
    }
    val computation = code.computation
    val step = code.step(kernel, context)
    if (step is EffectProofStep.Cleanup) {
        val protected = prove(context, listOf(system, error, step.protectedType, reads, writes),
            code.first(step.first), heapFacts)
        val pending = step.resume as LymTerm.Lam
        val cleanupTypes = listOf(system.weaken(1), error.weaken(1), step.cleanupFamily.body, reads.weaken(1), writes.weaken(1))
        val cleanup = LymTerm.Lam(pending.domain,
            prove(context.extend("pending", pending.domain), cleanupTypes,
                code.cleanup(step.cleanup, bound(0), addedBinders = 1), noHeapFacts.underReply()))
        val reply = pending.body as LymTerm.Lam
        val afterCleanup = context.extend("pending", pending.domain).extend("cleaned", reply.domain)
        val resume = code.resumeCleanup(step.resume, bound(1), bound(0), addedBinders = 2)
        val resumed = proveDataAccessCondition(kernel, afterCleanup, system.weaken(2), error.weaken(2), result.weaken(2),
            reads.weaken(2), writes.weaken(2), resume.computation, workUniverse, code = resume, facts = facts.underBinders(2))
        val rule = if (linked == null) workerContinueAfterCleanupIndexedAccess else linkedWorkerContinueAfterCleanupIndexedAccess
        val types = if (linked == null) listOf(system, error, step.protectedType, step.cleanupFamily, result)
            else parameters + listOf(step.protectedType, step.cleanupFamily)
        return applyConstant(rule, rank, types + listOf(step.first, step.cleanup, step.resume, reads, writes, pre,
            protected, cleanup, LymTerm.Lam(pending.domain, LymTerm.Lam(reply.domain, resumed))))
    }
    if (step is EffectProofStep.Handle) {
        val protected = prove(context, operands, code.first(step.first), heapFacts)
        val frame = linked?.let {
            tryPreserveLinkedHeapFacts(kernel, context, parameters, protected, reads, writes, pre,
                step.first, readiness(bound(0)), heapFacts, workUniverse, exit = HeapFrameExit.RAISED)
        }
        val handler = code.resume(step.handler, bound(0), addedBinders = 1, exceptional = true)
        val after = if (frame == null) noHeapFacts else heapFacts
        val recovered = prove(context.extend("caught", error), operands.mapAccessOperands { it.weaken(1) },
            handler, after.underReply())
        val handlerLaw = LymTerm.Lam(error, recovered)
        val access = parameters + listOf(step.first, step.handler, reads, writes, pre)
        if (linked == null) return applyConstant(workerHandleAccess, rank, access + listOf(protected, handlerLaw))
        return if (frame == null) applyConstant(linkedWorkerHandleAccess, rank, access + listOf(protected, handlerLaw)) else
            applyConstant(linkedWorkerHandleAccessWithPost, rank, access + listOf(LymTerm.Lam(error, pre.weaken(1)), protected, frame, handlerLaw))
    }
    if (step is EffectProofStep.Bind) {
        val returned = step.returned
        if (returned != null) {
            val observed = step.observedDone?.takeIf { it.matches(returned) }
            val reached = if (observed == null) code.resume(step.next, returned)
                else code.resumeObserved(step.next, returned, observed)
            val tail = prove(context, operands, reached, heapFacts)
            if (observed != null) {
                val rule = if (linked == null) workerObservedDoneBindAccess else linkedWorkerObservedDoneBindAccess
                return applyConstant(rule, rank, parameters + listOf(observed.data, observed.predicate, observed.value,
                    observed.witness, observed.continuation, reads, writes, pre, tail))
            }
            return applyConstant(if (linked == null) workerDoneBindAccess else linkedWorkerDoneBindAccess, rank,
                parameters + listOf(step.reply, returned, step.next, reads, writes, pre, tail))
        }
        linked?.proveCallOrCreation(kernel, context, operands, step, code, heapFacts, facts) { scope, adjusted, rest, heap, opened ->
            prove(scope, adjusted, rest, heap, opened)
        }?.let { return it }
        val loop = step.loop as? EffectProofLoop.Measured
        if (loop != null) {
            val frame = if (linked != null && heapFacts.fields.isNotEmpty()) {
                tryLinkedHeapFrame(kernel, context, parameters.take(2) + parameters.drop(3), reads, writes, heapFacts, workUniverse)
            } else null
            val invariant = if (frame == null) noHeapFacts else heapFacts
            val law = code.proveIteration(context, loop, step.reply) { inner, action, iteration ->
                val iterationOperands = listOf(system.weaken(1), error.weaken(1), action, reads.weaken(1), writes.weaken(1))
                prove(inner, iterationOperands, iteration, invariant.underReply())
            }
            val arguments = listOf(system, error, loop.state, step.reply) + parameters.drop(3) + listOf(reads, writes)
            val iterationArguments = listOf(loop.measure, loop.step, law)
            val first = if (frame != null) {
                applyConstant(measuredLinkedAccessFramed, rank,
                    arguments + invariant.required + iterationArguments + listOf(frame, loop.initial))
            } else {
                applyConstant(if (linked == null) measuredAccess else measuredLinkedAccess, rank,
                    arguments + iterationArguments + loop.initial)
            }
            return proveBind(step, invariant.required, first, if (frame == null) trueIntro else bound(0), frame)
        }
        val prefix = code.first(step.first)
        proveEffectBindSelection(kernel, context, code, prefix, { goal(computation) }) { inner, specialize, selected ->
            prove(inner, operands.mapAccessOperands(specialize), selected, heapFacts.map(specialize),
                available = facts.map { it.map(specialize) })
        }?.let { return it }
        val first = prove(context, listOf(system, error, step.reply, reads, writes), prefix, heapFacts)
        return proveBind(step, pre, first, bound(0))
    }
    if (step is EffectProofStep.Selection) {
        proveCheckedEffectSelection(kernel, context, code, step, ::goal) { inner, specialize, arm ->
            prove(inner, operands.mapAccessOperands(specialize), arm, heapFacts.map(specialize),
                available = facts.map { it.map(specialize) })
        }?.let { return it }
    }
    if (step is EffectProofStep.Request) {
        val (replyType, operation, next, field) = step
        val allowed = provePlaceMembership(kernel, context,
            applyConstant(dataAccessAllowed, rank, listOf(system, replyType, reads, writes, operation)), facts)
        val edge: LymTerm
        val after: HeapFacts
        val allocation = step.allocation
        if (allocation != null && heapFacts.fields.isNotEmpty()) {
            val retained = heapFacts.afterAllocation(system, error, workUniverse, allocation)
            edge = retained.first
            after = retained.second
        } else if (field == null) {
            val retained = proveReadOnlyHeapFact(kernel, context, system, error, step, pre, workUniverse)
            edge = retained ?: applyConstant(atomicReplyForget, rank, listOf(system, error, replyType, operation, pre))
            after = (if (retained == null) noHeapFacts else heapFacts).underReply()
        } else {
            val (type, receiver, key, written) = field
            if (written == null) {
                val known = heapFacts.observeField(kernel, context, type, receiver, key)
                if (known != null) {
                    val tail = prove(context, operands, code.afterRequest(step, known.value), heapFacts)
                    return applyConstant(if (linked == null) observedReadDataAccess else linkedWorkerObservedReadAccess, rank,
                        parameters + listOf(type, reads, writes, receiver, key, known.value, next, pre, known.witness, allowed, tail))
                }
                val observe = linked?.observesQualifier(key) == true
                val rule = if (observe) readKeepsAndObservesReply else readKeepsHeapFact
                edge = applyConstant(rule, rank, listOf(system, error, type, receiver, key, pre))
                after = if (observe) heapFacts.afterRead(system, workUniverse, field) else heapFacts.underReply()
            } else {
                val post = applyConstant(writtenField, rank, listOf(system, replyType, operation))
                val heapType = applyConstant(heap, rank, listOf(system))
                val witness = LymTerm.Lam("after", heapType,
                    LymTerm.Lam("written", LymTerm.App(post.weaken(1), bound(0)), bound(0)))
                edge = applyConstant(writtenFieldFact, rank, listOf(system, error, replyType, operation, pre))
                // Only the fact established by this write is available in the successor heap.
                after = HeapFacts(post, listOf(ObservedFieldValue(type, receiver, key, written, witness))).underReply()
            }
        }
        val inner = context.extend("reply", replyType)
        val rest = code.afterRequest(step, bound(0), addedBinders = 1)
        if (linked != null && allocation != null) {
            // Only a checked allocation reply, never an arbitrary call with empty writes,
            // can extend the continuation's grants. The rule discharges them on exit.
            val extended = operands.withAllocatedReply(allocation.replyAddress.body)
            val tail = prove(inner, extended, rest, after)
            return applyConstant(linkedWorkerAllocationAccess, rank, parameters + listOf(allocation.cellType,
                allocation.origin, allocation.value, next, reads, writes, pre, LymTerm.Lam(replyType, after.required),
                edge, LymTerm.Lam(replyType, tail)))
        }
        val tail = prove(inner, operands.mapAccessOperands { it.weaken(1) }, rest, after)
        return applyConstant(if (linked == null) workerRequestReplyAccess else linkedWorkerRequestReplyAccess, rank,
            parameters + listOf(replyType, operation, next, reads, writes, pre,
                LymTerm.Lam(replyType, after.required), allowed, edge, LymTerm.Lam(replyType, tail)))
    }
    val condition = if (step is EffectProofStep.Exit) trueIntro else
        proveDataAccessCondition(kernel, context, system, error, result, reads, writes, computation, workUniverse, facts = facts)
    val safe = applyConstant(checkedWorkerDataAccess, rank, operands + listOf(computation, condition))
    val law = applyConstant(workerDataAccessWithEntry, rank, operands + listOf(computation, pre, safe))
    return linked?.existingAccess(context, operands, computation, pre, law) ?: law
}
