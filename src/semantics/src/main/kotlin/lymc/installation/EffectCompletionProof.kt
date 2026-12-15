package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.succ
import lymc.core.type
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.CallableContract
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectEntryPath
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectRegionResult
import lymc.sir.EffectValuePacket
import lymc.sir.EffectValueRefinement
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirHeapAssertionProof
import lymc.sir.SirHeapObservation
import lymc.sir.SirHeapPhase
import lymc.sir.SirEffectPost
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit
import lymc.sir.SirValuePost
import lymc.sir.VirtualEffectCall
import lymc.sir.effectTerminators
import lymc.sir.nominalTypeHead

private val semantics = LName("lym.program.semantics")
private val codeSpec = LName("lym.program.computation.CodeSpec")
private val machineType = semantics.child("Machine")
private val hasCompletion = semantics.child("HasCompletion")
private val completionPost = semantics.child("CompletionPost")
private val completedWithNormalExit = semantics.child("completedWithNormalExit")
private val reachedWithNormalExit = semantics.child("reachedWithNormalExit")
private val normalExit = semantics.child("normalExit")
private val falseElimProp = preludeName("lym.logic.falseElimProp")
private val mapCompletionPost = semantics.child("mapCompletionPost")
private val exitCondition = semantics.child("exitCondition")
private val mapExitCondition = semantics.child("mapExitCondition")
private val exitPost = semantics.child("ExitPost")
private val unconstrainedExitPost = semantics.child("unconstrainedExitPost")
private val doneCompletion = semantics.child("doneCompletion")
private val raisedCompletion = semantics.child("raisedCompletion")
private val returnedExitPost = semantics.child("returnedExitPost")
private val raisedExitPost = semantics.child("raisedExitPost")
private val bindCompletionWithPost = semantics.child("bindCompletionWithPost")
private val bindDoneCompletion = semantics.child("bindDoneCompletion")
private val bindObservedDoneCompletion = semantics.child("bindObservedDoneCompletion")
private val bindKnownDoneExitPost = semantics.child("bindKnownDoneExitPost")
private val bindObservedDoneExitPost = semantics.child("bindObservedDoneExitPost")
private val cleanupCompletionPost = semantics.child("cleanupCompletionPost")
private val continueAfterCleanupCompletion = semantics.child("continueAfterCleanupIndexedCompletion")
private val cleanupObservedExitCondition = semantics.child("cleanupObservedExitCondition")
private val continueAfterCleanupExitPost = semantics.child("continueAfterCleanupIndexedObservedExitPost")
private val measuredCompletion = LName("lym.program.loop.measuredComputationCompletion")
private val measuredStateCompletion = LName("lym.program.loop.measuredComputationWithInvariant")
private val measuredStateExitPost = LName("lym.program.loop.measuredComputationWithInvariantExitPost")
private val measuredIterationPost = LName("lym.program.loop.measuredIterationPost")
private val truth = LName("lym.core.True")
private val callable = semantics.child("callable")
private val linkedCompletes = callable.child("LinkedWorkerCompletes")
internal val factoryCreationCompletes = callable.child("LinkedFactoryCreationCompletes")
private val bindFactoryCompletion = callable.child("linkedFactoryBindCompletionAt")
private val bindFactoryExit = callable.child("linkedFactoryBindExitPost")
private val bindCallbackCompletion = callable.child("linkedNativeClosureFactoryBindCompletion")
private val bindCallbackExit = callable.child("linkedNativeClosureFactoryBindExitPost")
private val invokeCompletion = callable.child("linkedWorkerInvokeCompletion")
private val selectedClosureCompletionPostAt = callable.child("selectedClosureCompletionPostAt")
private val invokeExit = callable.child("linkedWorkerInvokeExitPost")
private val virtualSlotReplyStep = callable.child("virtualSlotReplyStep")
private val linkedKnownVirtualInvokeCompletion = callable.child("linkedKnownVirtualInvokeCompletion")
private val linkedAllocatedPostWithGrowth = callable.child("linkedAllocatedCompletionPostWithGrowth")
private val linkedAllocatedCapturePostWithGrowth = callable.child("linkedAllocatedCaptureCompletionPostWithGrowth")
private val entryHeapKeepsDescriptions = semantics.child("entryHeapStepKeepsDescriptions")
private val linkedSmallerCompletion = callable.child("LinkedPriorWorkerCompletion")
private val linkedMeasuredCompletion = callable.child("linkedWellFoundedWorkerCompletion")
private val selectedWorkerFrom = callable.child("SelectedWorkerFrom")
private val linkedGrowth = callable.child("LinkedCompletionGrowth")
private val linkedPost = callable.child("linkedCompletionPost")
private val linkedCapturePost = callable.child("linkedCaptureCompletionPost")
private val linkedAllocatedPost = callable.child("linkedAllocatedCompletionPost")
private val linkedAllocatedCapturePost = callable.child("linkedAllocatedCaptureCompletionPost")
private val linkedAllocatedExitPostWithGrowth = callable.child("linkedAllocatedExitPostWithGrowth")
private val linkedAllocatedCaptureExitPostWithGrowth = callable.child("linkedAllocatedCaptureExitPostWithGrowth")
private val linkedAllocatedExitPost = callable.child("linkedAllocatedExitPost")
private val linkedAllocatedCaptureExitPost = callable.child("linkedAllocatedCaptureExitPost")
private val allocationTransport = semantics.child("AllocationTransport")
private val useAllocationTransport = semantics.child("useAllocationTransport")
private val normalCompletionPost = callable.child("normalCompletionPost")
private val mapNormalCompletionPost = callable.child("mapNormalCompletionPost")
internal val linkedCompletedNormalValuePost = callable.child("linkedCompletedNormalValuePost")
private val linkedKnownNominalReadCompletion = callable.child("linkedKnownNominalReadCompletion")
private val entryHeapAtomicStep = semantics.child("entryHeapAtomicStep")
private val entryAtomicNominalFieldWritten = semantics.child("entryAtomicNominalFieldWritten")
private val linkedSelectedMeasuredClosureCompletion = callable.child("linkedSelectedMeasuredClosureCompletion")
internal val measuredCallbackCompletionReferences = measuredFieldCallbackReferences + setOf(
    linkedKnownNominalReadCompletion, entryHeapAtomicStep, entryAtomicNominalFieldWritten, linkedSelectedMeasuredClosureCompletion,
)
private val accessibleIterationReady = callable.child("accessibleIterationReady")
private val accessibleIterationPost = callable.child("accessibleIterationPost")
private val accessibleIterationInvariantPost = callable.child("accessibleIterationPostWithInvariant")
private val recursiveLoopCompletion = callable.child("linkedWorkerLoopCompletionFromEntryWith")
private val recursiveLoopInvariantCompletion = callable.child("linkedWorkerLoopCompletionWithInvariantFromEntry")
private val accessibilityTree = LName("lym.logic.wellfounded.AccessibilityTree")
private val accessibilityStep = accessibilityTree.child("step")
private val falseElim = preludeName("lym.logic.falseElim")
private val conjunction = LName("lym.logic.And")
private val exists = LName("lym.logic.Exists")
private val proofTransport = preludeName("lym.core.transport")
private val proofEqSym = preludeName("lym.core.eqSym")
private val entryState = semantics.child("EntryState")
private val liveState = semantics.child("LiveState")
private val liveRegistryProjection = liveState.child("table")
private val entryMachine = semantics.child("entryMachine")
private val entryHeapRequestCompletion = semantics.child("entryHeapRequestCompletion")
private val withProjectedRequestExit = semantics.child("withProjectedRequestExit")
private val entryHeapRequestExitPost = semantics.child("entryHeapRequestExitPost")
private val withEntryHeap = semantics.child("withEntryHeap")
private val codeKey = LName("lym.program.linking.CodeKey")
private val tableShape = semantics.child("tableShape")

internal val effectCompletionReferences = setOf(codeSpec, machineType, hasCompletion, completionPost, doneCompletion,
    raisedCompletion, EffectCore.exit, truth, truth.child("intro"), linkedCompletes, linkedGrowth, linkedPost,
    linkedSmallerCompletion, linkedMeasuredCompletion, selectedWorkerFrom, naturalAccessibility, EffectLoopOperands.less,
    linkedCapturePost, entryState, entryMachine, codeKey, tableShape, measuredCompletion, measuredStateCompletion,
    measuredIterationPost, bindCompletionWithPost,
    bindDoneCompletion, bindObservedDoneCompletion, cleanupCompletionPost, continueAfterCleanupCompletion,
    EffectCore.exit.child("ok"), EffectCore.exit.child("failed"),
    linkedAllocatedPost, linkedAllocatedCapturePost, linkedAllocatedPostWithGrowth, linkedAllocatedCapturePostWithGrowth, allocationTransport, useAllocationTransport,
    normalCompletionPost, mapNormalCompletionPost, mapCompletionPost, exitCondition, mapExitCondition,
    accessibleIterationReady, accessibleIterationPost,
    accessibleIterationInvariantPost, recursiveLoopCompletion, recursiveLoopInvariantCompletion,
    accessibilityTree, accessibilityStep, falseElim, CorePrelude.FALSE_PROP,
    conjunction, conjunction.child("intro"), conjunction.child("left"), conjunction.child("right"),
    exists, proofTransport, proofEqSym, CorePrelude.EQ.child("refl"), CorePrelude.UNIT, CorePrelude.UNIT.child("unit"),
    EffectValuePacket.pair, EffectValuePacket.pair.child("intro"),
    entryHeapRequestCompletion, withEntryHeap, factoryCreationCompletes, bindFactoryCompletion, bindCallbackCompletion, bindCallbackExit,
    EffectCore.invoke, EffectCore.function, invokeCompletion, selectedClosureCompletionPostAt,
    liveState.child("intro"), sameNormalRegistry, concatenateNormalRegistryGrowth) +
    setOf(completedWithNormalExit, reachedWithNormalExit, linkedWorkerNormalExits, normalExit, falseElimProp) + callbackNormalExitReferences +
    linkedCallReferences + linkedRecursiveLoopReferences + linkedFactoryReferences + completionHeapReferences +
    CompletionEdge.entries.flatMap { listOf(it.post, it.rule) }

internal val effectExitReferences = setOf(selectedClosureExitPostAt, exitPost, unconstrainedExitPost, returnedExitPost, raisedExitPost, invokeExit, bindFactoryExit,
    linkedAllocatedExitPostWithGrowth, linkedAllocatedCaptureExitPostWithGrowth,
    withProjectedRequestExit, semantics.child("requestLocation"), semantics.child("RefAt"),
    linkedAllocatedExitPost, linkedAllocatedCaptureExitPost, entryHeapRequestExitPost, bindKnownDoneExitPost, bindObservedDoneExitPost,
    cleanupObservedExitCondition, continueAfterCleanupExitPost, measuredStateExitPost) +
    CompletionEdge.entries.flatMap { listOf(it.exitPost, it.exitRule) }

internal val virtualCompletionReferences = declaredVirtualSlotReferences +
    setOf(virtualSlotReplyStep, linkedKnownVirtualInvokeCompletion, linkedAllocatedPostWithGrowth,
        linkedAllocatedCapturePostWithGrowth, entryHeapKeepsDescriptions)

internal enum class RunProof(val proposition: LName) {
    Completion(completionPost), Exit(exitPost);

    fun rule(completed: LName, onExit: LName): LName = if (this == Completion) completed else onExit
}

// Both kinds of guarantee concern the same normal payload. A value
// guarantee has no heap operands and does not imply a position for a
// returned object. Admission of the latter is independent (see admit).
private fun SirEffectPost.observedExit(): SirHeapPost? = when (this) {
    is SirHeapPost -> this
    is SirValuePost -> SirHeapPost(emptyList(), proposition)
    else -> null
}

private fun CallableContract.hasRunLaw(proof: RunProof): Boolean =
    guarantees.terminating || proof == RunProof.Exit && postconditions.any { it.observedExit() != null }

private fun EffectCallBinding.returnedCompletion(proof: RunProof): CheckedReturnedClosureCompletion? =
    ((this as? CheckedEffectProgram)?.returnedClosureCompletion as? CheckedReturnedClosureCompletion)
        ?.takeIf { proof == RunProof.Completion }

internal data class EffectCompletionGoal(
    val context: CoreContext, val proposition: LymTerm,
    val heapProjections: Map<Int, CompletionProjection> = emptyMap(),
    val valueProjections: Map<Int, CompletedValueProjection> = emptyMap(), val prove: () -> LymTerm,
)

/** Recover an original heap guarantee from evidence in the shared completion context. */
internal data class CompletionProjection(val proposition: LymTerm, val prove: (LymTerm) -> LymTerm)

internal data class CompletedValueProjection(
    val context: CoreContext, val predicate: LymTerm.Lam, val observation: CompletionProjection,
)

/** Independently check a reached completion proof and return a reference in the same scope. */
internal interface SaveCompletionPoint {
    fun save(context: CoreContext, proposition: LymTerm, reconstructed: Boolean, prove: () -> LymTerm): LymTerm
    fun candidate(offset: Int): LymTerm?
}

/** Delay publication until an abstract continuation has succeeded. Nested trials share
 * the caller's replay cursor without consuming any evidence on the rejected path. */
private class JoinAssertions(private val parent: SaveCompletionPoint?, private val kernel: LymKernel) : SaveCompletionPoint {
    private class Assertion(val scope: CoreContext, val proposition: LymTerm, val reconstructed: Boolean, val proof: LymTerm)
    private val assertions = mutableListOf<Assertion>()

    override fun candidate(offset: Int): LymTerm? = parent?.candidate(assertions.size + offset)

    override fun save(context: CoreContext, proposition: LymTerm, reconstructed: Boolean, prove: () -> LymTerm): LymTerm {
        val proof = if (reconstructed) prove() else candidate(0) ?: prove()
        kernel.checkTerm(context, proof, proposition)
        assertions += Assertion(context, proposition, reconstructed, proof)
        return proof
    }

    fun publish() {
        if (parent is JoinAssertions) parent.assertions += assertions else for (item in assertions) {
            checkNotNull(parent).save(item.scope, item.proposition, item.reconstructed) { item.proof }
        }
    }
}

private inline fun <T> heapProofPhase(phase: String, build: () -> T): T = try {
    build()
} catch (failure: CoreKernelException) {
    throw CoreKernelException("$phase: ${failure.message}").also { it.initCause(failure) }
}

/** Expose a local continuation application without unfolding a program operation. */
private fun LymTerm.openCompletionHead(): LymTerm {
    var head = this
    val arguments = ArrayDeque<LymTerm>()
    var reduced = false
    while (true) {
        when (val term = head) {
            is LymTerm.App -> {
                arguments.addFirst(term.argument)
                head = term.function
            }
            is LymTerm.Lam -> {
                if (arguments.isEmpty()) return head
                head = term.applyKnownLambdas(arguments.toList())
                arguments.clear()
                reduced = true
            }
            is LymTerm.Let -> {
                head = term.body.instantiateArguments(listOf(term.value))
                reduced = true
            }
            else -> return if (reduced) arguments.fold(head, LymTerm::App) else this
        }
    }
}

private inline fun <T> checkHeapClaim(owner: LName, index: Int, build: () -> T): T = try {
    build()
} catch (failure: CoreKernelException) {
    throw EffectPostconditionException(owner, index, "program '$owner' could not establish #ensures: ${failure.message}", failure)
}

private data class CompletionObjectSignature(
    val entries: Map<SirHeapReceiver.Parameter, CheckedNominalClass>, val result: CheckedNominalClass?, val openEntries: Map<Int, OpenCompletionReceiver>,
    val selectedInputs: List<ObservedReceiver> = emptyList(),
) {
    val hasPositions get() = entries.isNotEmpty() || result != null || openEntries.isNotEmpty() || selectedInputs.isNotEmpty()
}

private class CompletionCallPosts(
    val claims: List<SirHeapPost>, val layouts: HeapObservationLayouts, paths: List<EffectEntryPath> = emptyList(),
    receivers: List<ObservedReceiver> = claims.entryReceivers(),
) {
    val entry = HeapEntryReads(paths, layouts, receivers)

    fun predicateAt(
        kernel: LymKernel, scope: CoreContext, machine: CompletionMachine, beforeHeap: LymTerm, arguments: EffectCallPacketArguments,
        objects: HeapPostObjects, result: LymTerm, heapProjection: LName, outcomeCarrier: LymTerm?,
        returned: CompletionDemand.ReturnedPosition?,
    ): LymTerm {
        val world = machine.parameters.first()
        val rank = machine.levels.first()
        val resultObservation = returned?.let { HeapPostResult(result, it.shape) }
        val observed = claims.map {
            reachedHeapPost(kernel, scope, world, rank, beforeHeap, arguments, objects.objects, it, layouts, resultObservation, objects.selected)
        }
        val normal = completionClauses(machine, heapProjection, observed.filter { it.exit == SirPostExit.RETURNED }, returned)
        val failed = observed.filter { it.exit == SirPostExit.RAISED }.takeIf { it.isNotEmpty() }?.let {
            completionClauses(machine, heapProjection, it, null)
        }
        return machine.observedPost(result, normal, failed, outcomeCarrier)
    }

    fun observedReceivers(): Map<SirPostExit, List<List<SirHeapReceiver>>> =
        claims.groupBy(SirHeapPost::exit) { claim ->
            claim.observations.filter { it.phase == SirHeapPhase.EXIT }.map(SirHeapObservation::receiver)
        }
}

private fun completionClauses(
    machine: CompletionMachine, heapProjection: LName, contracts: List<ReachedHeapPostcondition>,
    returned: CompletionDemand.ReturnedPosition?,
): List<LymTerm> {
    val current = machine.map { it.weaken(2) }
    val at = current.heapAt(bound(0), heapProjection)
    val observed = contracts.map { contract ->
        contract.map { it.weaken(2) }.atExitValue(bound(1)).atHeap(current.parameters.first(), current.levels.first(), at)
    }
    val position = returned?.let { it.copy(shape = it.shape.map { term -> term.weaken(2) }) }
    return observed + listOfNotNull(position?.readiness(current, bound(0), bound(1)))
}

/** Prove an actual finished run from a state satisfying the worker's entry conditions. */
internal fun effectCompletionGoal(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, accessor: (LName) -> LName, supplied: LymTerm?,
    admissions: NominalCompletionAdmissions, recordCalledPost: (SirHeapPost) -> Unit,
    recordFrame: (CheckedAccessPolicy) -> Unit,
    heapPosts: Pair<List<IndexedValue<SirHeapPost>>, HeapObservationLayouts>? = null,
    heapLayouts: HeapObservationLayouts? = heapPosts?.second, savePoint: SaveCompletionPoint? = null,
    includeReturnedPosition: Boolean = false, runProof: RunProof = RunProof.Completion,
    virtualAdmissions: List<CheckedNominalAdmission> = emptyList(),
    ownContract: CallableContract,
    valuePosts: List<IndexedValue<SirValuePost>> = emptyList(),
    callbackPolicies: Map<Int, CheckedAccessPolicy> = emptyMap(),
): EffectCompletionGoal {
    val body = linkedWorkers.body
    val sir = linkedWorkers.sir
    val rank = body.workUniverse
    val inputs = admissions.parameters(body.arguments, ownContract)
    val ownObjects = CompletionObjectSignature(inputs, admissions.layoutOf(sir.returnType),
        admissions.openParameters(body.arguments, ownContract.access), ownContract.entryReceivers())
    val callObjects = buildMap {
        fun admit(target: LName, arguments: EffectArgumentTelescope, result: LymTerm, contract: CallableContract) {
            if (contract.hasRunLaw(runProof)) {
                val claims = contract.postconditions.filterIsInstance<SirHeapPost>()
                val observesResult = claims.any(SirHeapPost::observesResult)
                val resultLayout = if (contract.guarantees.terminating || observesResult) admissions.layoutOf(result) else null
                val objects = CompletionObjectSignature(admissions.parameters(arguments, contract), resultLayout,
                    admissions.openParameters(arguments, contract.access), contract.entryReceivers())
                if (objects.hasPositions) put(target, objects)
            }
        }
        for (target in body.registeredCalls.keys.map { it.target }.distinct()) {
            val source = linkedWorkers.callee(target).sourceInterface
            admit(target, source.arguments, source.returnType, source.contract)
        }
        for ((target, method) in body.calls.boundSignatures) {
            val signature = method.signature
            signature.contract?.let { admit(target, signature.arguments, signature.returnType, it) }
        }
    }
    val usesVirtualAdmissions = virtualAdmissions.isNotEmpty() || body.registeredCalls.keys.any { call ->
        linkedWorkers.callee(call.target).publicNominalAdmissions.completionAdmissions().isNotEmpty()
    }
    val needsPositions = ownObjects.hasPositions || callObjects.isNotEmpty() || usesVirtualAdmissions
    val proveHeapRequests = body.proofPoints.hasNominalHeapRequests
    val proveHeapDirectives = body.proofPoints.hasHeapProof
    val measured = sir.measure != null && body.recursiveSlots.isNotEmpty()
    val invokesCallback = body.calls.callbackInvocations.isNotEmpty()
    val createsFactories = body.factorySlots.isNotEmpty() || body.callbackSlots.isNotEmpty() || body.callbackAdapterSlots.isNotEmpty()
    // The existing value-call interface has no admission binders at the entry state.
    // A standalone value law may also quantify over nominal arguments.
    // It must then prove the result without using any allocation witnesses.
    val jointValues = valuePosts.takeIf { heapPosts == null && (!ownObjects.hasPositions || runProof == RunProof.Exit) &&
        !usesVirtualAdmissions && !measured }.orEmpty()
    if (measured || invokesCallback || body.registeredCalls.isNotEmpty() || createsFactories || body.calls.hasVirtualCalls ||
        body.proofPoints.accessibleLoops.isNotEmpty() ||
        proveHeapRequests || needsPositions || heapPosts != null || proveHeapDirectives || jointValues.isNotEmpty()) {
        // A saved portable proof can already exclude a handler that contains a registered call.
        val firstPremise = generateSequence(supplied) { (it as? LymTerm.Lam)?.body }
            .drop(body.context.size).firstOrNull() as? LymTerm.Lam
        if (measured || needsPositions || firstPremise?.domain != type(0) || heapPosts != null || proveHeapDirectives || jointValues.isNotEmpty()) {
            // Resolve these while preparing the goal so saved proofs have the same checked references on replay.
            val heapAccessors = if (proveHeapRequests || needsPositions || heapPosts != null || proveHeapDirectives ||
                createsFactories || invokesCallback || jointValues.isNotEmpty()) buildMap {
                completionHeapProjections.associateWithTo(this, accessor)
                if (ownObjects.openEntries.isNotEmpty() || callObjects.values.any { it.openEntries.isNotEmpty() }) {
                    completionBorrowedFieldProjections.associateWithTo(this, accessor)
                }
                if (measured || body.partialLoops.isNotEmpty() || body.registeredCalls.isNotEmpty() ||
                    createsFactories || body.calls.hasVirtualCalls ||
                    body.calls.callbackInvocations.isNotEmpty()) {
                    completionTransportProjections.associateWithTo(this, accessor)
                }
                if (createsFactories || usesVirtualAdmissions || body.calls.callbackInvocations.isNotEmpty() || body.registeredCalls.keys.any { call ->
                        linkedWorkers.callee(call.target).let { it.returnsContractedClosure || it.returnedCompletion(runProof) != null }
                    }) put(liveRegistryProjection, accessor(liveRegistryProjection))
            } else emptyMap()
            return linkedCompletionGoal(kernel, linkedWorkers, accessor, heapAccessors, admissions, ownObjects, callObjects,
                recordCalledPost, recordFrame, heapPosts, heapLayouts, savePoint, includeReturnedPosition, runProof, virtualAdmissions, jointValues,
                callbackPolicies)
        }
    }
    val levels = listOf(rank, rank.succ())
    val workerContext = body.context
    val system = linkedWorkers.systemAt(workerContext)
    val error = linkedWorkers.errorAt(workerContext)
    val machineDomain = applyConstant(machineType, levels,
        listOf(system.weaken(3), bound(2), bound(1), error.weaken(3), bound(0)))
    val context = workerContext.extend("code", type(0))
        .extend("specification", LymTerm.Pi(bound(0), LymTerm.Const(codeSpec, listOf(rank))))
        .extend("state", type(levels.last()))
        .extend("machine", machineDomain)
        .extend("before", bound(1))
    val added = context.size - workerContext.size
    val machine = CompletionMachine(levels, listOf(system.weaken(added), bound(4), bound(3), error.weaken(added), bound(2), bound(1)))
    val result = body.resultAt(context)
    val worker = completionWorker(sir, context, added)
    val before = CompletionState(bound(0))
    val proposition = machine.apply(hasCompletion, listOf(result, worker, before.value))
    return EffectCompletionGoal(context, proposition) {
        EffectCompletionProof(kernel, savePoint = savePoint).prove(context, machine, result, linkedWorkers.entry(added),
            before, CompletionDemand.Finish)
    }
}

private fun linkedCompletionGoal(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, accessor: (LName) -> LName, heapAccessors: Map<LName, LName>,
    admissions: NominalCompletionAdmissions, ownObjects: CompletionObjectSignature,
    callObjects: Map<LName, CompletionObjectSignature>, recordCalledPost: (SirHeapPost) -> Unit, recordFrame: (CheckedAccessPolicy) -> Unit,
    heapPosts: Pair<List<IndexedValue<SirHeapPost>>, HeapObservationLayouts>?,
    heapLayouts: HeapObservationLayouts?, savePoint: SaveCompletionPoint?, includeReturnedPosition: Boolean, runProof: RunProof,
    virtualAdmissions: List<CheckedNominalAdmission>,
    valuePosts: List<IndexedValue<SirValuePost>>, callbackPolicies: Map<Int, CheckedAccessPolicy>,
): EffectCompletionGoal {
    val body = linkedWorkers.body
    val sir = linkedWorkers.sir
    val rank = body.workUniverse
    val valueClosures = body.registeredCalls.keys.filterTo(linkedSetOf()) { site ->
        val producer = linkedWorkers.callee(site.target)
        heapLayouts != null && runProof == RunProof.Exit && (producer.forwardsValueClosure ||
            valuePosts.isNotEmpty() && ownObjects.hasPositions && producer.returnsContractedClosure &&
            EffectCallbackType.shape(producer.sourceInterface.returnType)?.hasTerminalValue(1) == true)
    }
    val returnedCalls = body.registeredCalls.keys.filterTo(linkedSetOf()) { site ->
        heapLayouts != null && site !in valueClosures && linkedWorkers.callee(site.target).returnsContractedClosure
    }
    val runBuilder = if (returnedCalls.isEmpty()) null else
        ReturnedRunBuilder(kernel, admissions, checkNotNull(heapLayouts), accessor, recordCalledPost)
    val returnedClosures = body.registeredCalls.keys.mapNotNull { site ->
        linkedWorkers.callee(site.target).returnedCompletion(runProof)?.let { site to it }
    }.toMap()
    // A caller can have an exceptional obligation after a state change. A normal-exit
    // theorem rules out failure of the body, even if its post only describes success.
    val observeNormal = heapPosts?.first?.any { it.value.exit == SirPostExit.RAISED } == true ||
        (heapPosts != null || body.proofPoints.hasHeapProof) && effectTerminators(sir.blocks).any {
            it is SirEffectTerminator.Handling || it is SirEffectTerminator.Cleanup
        }
    val targets = body.registeredCalls.keys.filter { site ->
        val contract = linkedWorkers.callee(site.target).sourceInterface.contract
        site in returnedClosures || site in returnedCalls || site in valueClosures || contract.hasRunLaw(runProof) ||
            observeNormal && runProof == RunProof.Exit && contract.guarantees.noThrow
    }
    val factories = body.factorySlots.keys.toList()
    val invoked = body.calls.callbackInvocations.values.mapNotNullTo(mutableSetOf()) { it.parameter }
    val requirements = LinkedWorkerRequirements(targets, factories, loops = body.proofPoints.accessibleLoops,
        callbackParameters = normalCallbackParameters(body.arguments).filter { it in invoked || valueClosures.isNotEmpty() },
        callbacks = body.callbackSlots.keys.toList(), callbackAdapters = body.callbackAdapterSlots.keys.toList())
    // Only request callee observations when this proof actually consumes
    // them. E.g. an open receiver needs field admission for termination,
    // with its value post proved separately outside this run law.
    val observingCalls = heapPosts != null || valuePosts.isNotEmpty() || body.proofPoints.hasHeapProof ||
        callObjects.values.any { it.selectedInputs.isNotEmpty() }
    val boundTargets = if (heapLayouts == null || !observingCalls) emptySet() else body.calls.directSites
        .filterIsInstance<SirEffectTerminator.InvokeBound>().mapNotNull { invocation ->
            val method = body.calls.boundSignatures.getValue(invocation.target)
            if (method.allocationSlot != null) return@mapNotNull null
            val callee = linkedWorkers.callee(invocation.target)
            method.signature.instance.takeIf { callee.virtualMethod == null && callee.sourceInterface.contract.hasRunLaw(runProof) }
        }.toSet()
    val posts = if (heapLayouts == null || !observingCalls) emptyMap() else buildMap {
        val sourceClaims = mutableMapOf<LName, List<SirHeapPost>>()
        for (target in (targets + boundTargets).distinct()) {
            val source = linkedWorkers.callee(target.target).sourceInterface
            val claims = sourceClaims.getOrPut(target.target) {
                source.postconditions.mapNotNull(SirEffectPost::observedExit).onEach(recordCalledPost)
            }
            val receivers = source.contract.entryReceivers()
            if (claims.isEmpty() && receivers.isEmpty()) continue
            val universes = source.universeParameters.zip(target.universeArguments).toMap()
            put(target, CompletionCallPosts(claims.map { it.copy(proposition = it.proposition.instantiateLevels(universes)) },
                heapLayouts, source.contract.entryObservations, receivers))
        }
    }
    val factoryCreation = if (runProof == RunProof.Completion) {
        { reference: LinkedFactoryWorkerReference -> linkedFactoryCreationCompletes(reference, accessor) }
    } else null
    val factoryLaws = LinkedFactoryCompletionPremises(factoryCreation) { scope, reference ->
        val signature = reference.method.signature
        val instance = signature.instance
        if (signature.contract?.hasRunLaw(runProof) != true) null
        else linkedFactoryCompletionLaw(kernel, scope, reference, callObjects[signature.name], admissions, accessor,
            posts[instance].takeIf { instance in boundTargets }, runProof)
    }
    // A value-only conclusion can use a callee's exit observation. Its
    // frame belongs to the invocation even when the final goal is pure.
    fun SirHeapPost.readsExit() = observations.any { it.phase == SirHeapPhase.EXIT }
    // Even a procedure with no postcondition may need its callback
    // to preserve a snapshot for the next iteration.
    val needsFrames = body.proofPoints.hasHeapInvariant || body.proofPoints.hasFrozenReads ||
        heapPosts?.first?.any { it.value.readsExit() } == true
    val frameAccess = if (!observingCalls) emptySet() else targets.filterTo(linkedSetOf()) { target ->
        val callee = linkedWorkers.callee(target.target)
        if (!needsFrames && posts[target]?.claims?.any { it.readsExit() } != true) return@filterTo false
        callee.accessPolicy?.contract?.modifies != null
    }
    val forwardsAccess = frameAccess.any { linkedWorkers.callee(it.target).callbackPolicies.isNotEmpty() }
    for (target in frameAccess) recordFrame(checkNotNull(linkedWorkers.callee(target.target).accessPolicy))
    val calls = LinkedWorkerCalls.prepare(body.context, linkedWorkers, requirements, accessor, factoryCompletion = factoryLaws,
        directAccess = frameAccess, observeNormal = observeNormal) { scope, reference, _ ->
        if (reference.instance in valueClosures) {
            return@prepare linkedInvocationReturnedClosureType(kernel, scope, reference, accessor,
                linkedWorkers.callee(reference.instance.target).returnedClosureDepth, withValues = true)
        }
        if (reference.instance in returnedCalls) {
            return@prepare checkNotNull(runBuilder).law(scope, reference, linkedWorkers.callee(reference.instance.target).sourceInterface)
        }
        returnedClosures[reference.instance]?.let { returned ->
            return@prepare linkedInvocationReturnedClosureCompletionType(kernel, scope, reference, returned, accessor)
        }
        val objects = callObjects[reference.instance.target]
        val post = posts[reference.instance]
        if (post == null) linkedCompletionLaw(scope, reference, objects, admissions, accessor, runProof)
        else linkedHeapCompletionLaw(kernel, scope, reference, objects, admissions, accessor, post, runProof)
    }
    val registry = calls.registry()
    var prepared = calls.context
    val callbackLaws = mutableMapOf<Int, CallbackRunLaws>()
    if (heapLayouts != null) {
        for ((index, shape) in body.arguments.callbackParameters) {
            val callsDirectly = index in invoked && (runProof != RunProof.Completion || shape.bounds?.terminating == true)
            if (!callsDirectly && !forwardsAccess) continue
            val frame = callbackPolicies[index]?.takeIf {
                (forwardsAccess || needsFrames || observingCalls && shape.observesHeap) && it.contract.modifies != null
            }?.let { policy ->
                recordFrame(policy)
                CallbackAccess(prepared, linkedWorkers, calls, index, policy).also {
                    prepared = prepared.extend("callbackAccess", it.law)
                }
            }
            val exit = if (callsDirectly && (runProof == RunProof.Completion || EffectCallbackType.hasPosts(shape.errorType))) {
                callbackHeapLaw(kernel, prepared, linkedWorkers, calls, index, shape,
                    admissions, accessor, heapLayouts, recordCalledPost, runProof).also {
                    prepared = prepared.extend("callbackExit", it.type)
                }
            } else null
            if (exit != null || frame != null) callbackLaws[index] = CallbackRunLaws(exit, frame)
        }
    }
    val initial = prepared
    val system = linkedWorkers.systemAt(initial)
    val error = linkedWorkers.errorAt(initial)
    val link = CompletionLink(registry, calls.tableAt(initial), calls.baseAt(initial))
    val machine = linkedCompletionMachine(system, error, rank, link, runProof)
    if (sir.measure != null && body.recursiveSlots.isNotEmpty()) {
        return measuredWorkerCompletionGoal(kernel, linkedWorkers, initial, machine, accessor, heapAccessors, admissions,
            ownObjects, callObjects, posts, heapPosts, heapLayouts, savePoint, includeReturnedPosition)
    }
    val before = initial.extend("before", machine.stateType)
    val growthType = machine.map { it.weaken(1) }.readyAt(bound(0))
    val entry = before.extend("grew", growthType)
    val entryMachine = machine.map { it.weaken(2) }
    val virtual = openCompletionSlots(entry, entryMachine, bound(1), virtualAdmissions, admissions, accessor) {
        body.arguments.parameterTypes.indices.map { index ->
            entry.termAt(body.context.size - body.arguments.workerDomains.size + index)
        }
    }
    val context = virtual.context
    val opened = virtual.slots.size
    val current = entryMachine.map { it.weaken(opened) }
    val state = CompletionState(bound(1 + opened), bound(opened), virtual = CompletionVirtualReceipts(slots = virtual.slots))
    val added = context.size - body.context.size
    val result = body.resultAt(context)
    val returned = ownObjects.result?.let { layout ->
        CompletionDemand.ReturnedPosition(admissions.shape(context, rank, layout, result), heapAccessors.getValue(liveHeapProjection))
    }
    val proposition = current.completed(result, completionWorker(sir, context, added), state.value, returned)
    val demand = returned ?: CompletionDemand.Finish
    val proof = EffectCompletionProof(kernel, heapAccessors, admissions, callObjects,
        trackProjectionChanges = observingCalls,
        callPosts = posts, argumentAccessor = accessor, callbackLaws = callbackLaws, runBuilder = runBuilder,
        valueClosures = valueClosures,
        heapLayouts = heapLayouts, savePoint = savePoint)
    if (valuePosts.isNotEmpty()) {
        val authoredSlots = body.typeSlots + (body.context.size - body.arguments.workerDomains.size until body.context.size)
        val authored = authoredSlots.map(initial::termAt)
        val contracts = valuePosts.map { (index, post) ->
            IndexedValue(index, ReachedHeapPostcondition(SirPostExit.RETURNED, post.proposition, authored.map { it.weaken(2) }, emptyList()))
        }
        val observed = CompletionDemand.Observed(sir.name, contracts, heapAccessors.getValue(liveHeapProjection))
        val worker = completionWorker(sir, initial, initial.size - body.context.size)
        val workerAtEntry = worker.weaken(2)
        // An exit-only value law is checked individually. There is no
        // terminating run to choose, and no conjunct to project from it.
        val projections = if (runProof == RunProof.Completion) {
            observed.projections(current, result, workerAtEntry, state.value)
        } else {
            require(valuePosts.size == 1)
            emptyMap()
        }
        val resultAtInitial = body.resultAt(initial)
        val values = valuePosts.associate { (index, post) ->
            val predicate = LymTerm.Lam("result", resultAtInitial,
                post.proposition.instantiateArguments(authored.map { it.weaken(1) } + bound(0)))
            val projection = projections[index]
            val statement = linkedNormalValuePostType(system, error, resultAtInitial, link.table, link.base, worker, predicate, rank)
            index to CompletedValueProjection(initial, predicate, CompletionProjection(statement) { finished ->
                val selected = if (projection == null) finished else projection.prove(finished)
                val complete = LymTerm.Lam("before", machine.stateType, LymTerm.Lam("grew", growthType, selected))
                applyConstant(runProof.rule(linkedCompletedNormalValuePost, linkedExitNormalValuePost), listOf(rank),
                    listOf(system, error, resultAtInitial, link.table, link.base, worker, predicate, complete))
            })
        }
        val goal = current.completed(result, workerAtEntry, state.value, observed)
        return EffectCompletionGoal(context, goal, valueProjections = values) {
            proof.prove(context, current, result, linkedWorkers.entry(added), state, observed)
        }
    }
    if (heapPosts != null || ownObjects.selectedInputs.isNotEmpty()) {
        val claims = heapPosts?.first.orEmpty()
        val layouts = checkNotNull(heapLayouts)
        val first = body.context.size - body.arguments.workerDomains.size
        checkCompletionHeapClaims(kernel, sir, claims, layouts)
        val world = current.parameters.first()
        val heapAccessor = heapAccessors.getValue(liveHeapProjection)
        val beforeHeap = current.heapAt(state.value, heapAccessor)
        val values = body.arguments.parameterTypes.indices.map { index -> bound(context.size - first - index - 1) }
        val places = ownObjects.entries.keys.zip(admissions.places(context, rank, ownObjects.entries, values)).toMap()
        val packet = body.arguments.decodeOperands(
            body.arguments.workerDomains.indices.map { index -> bound(context.size - 1 - first - index) },
            body.typeSlots.map { bound(context.size - 1 - it) },
        )
        val paths = body.arguments.entryObservations.map { EffectEntryPath(it.parameter, it.projection) }
        val (observed, objects, facts, selectedInputs) = HeapEntryReads(paths, layouts, ownObjects.selectedInputs)
            .open(kernel, context, world, rank, beforeHeap, packet, places)
        val extra = observed.size - context.size
        val suppliedArguments = packet.map { it.weaken(extra) }
        val entered = current.map { it.weaken(extra) }
        val actual = state.mapWithObjects(objects.values + selectedInputs.values) { it.weaken(extra) }.copy(facts = facts)
        val reply = body.resultAt(observed)
        if (claims.isEmpty()) {
            return EffectCompletionGoal(observed, proposition.weaken(extra)) {
                proof.prove(observed, entered, reply, linkedWorkers.entry(added + extra), actual, demand.map { it.weaken(extra) })
            }
        }
        val position = returned?.let { it.copy(shape = it.shape.map { term -> term.weaken(extra) }) }
        val resultObservation = position?.let { HeapPostResult(reply, it.shape) }
        val contracts = claims.map { (index, claim) -> IndexedValue(index, checkHeapClaim(sir.name, index) {
            reachedHeapPost(kernel, observed, world.weaken(extra), rank, beforeHeap.weaken(extra), suppliedArguments,
                objects, claim, layouts, resultObservation, selectedInputs)
        }) }
        val reached = CompletionDemand.Observed(sir.name, contracts, heapAccessor, position.takeIf { includeReturnedPosition })
        val worker = completionWorker(sir, observed, added + extra)
        val goal = entered.completed(reply, worker, actual.value, reached)
        val projections = if (runProof == RunProof.Exit || claims.size == 1 && !includeReturnedPosition) emptyMap() else
            reached.projections(entered, reply, worker, actual.value)
        return EffectCompletionGoal(observed, goal, projections) {
            proof.prove(observed, entered, reply, linkedWorkers.entry(added + extra), actual, reached)
        }
    }
    fun prove(scope: CoreContext, machine: CompletionMachine, state: CompletionState): LymTerm =
        proof.prove(scope, machine, body.resultAt(scope), linkedWorkers.entry(scope.size - body.context.size),
            state, demand.map { it.weaken(scope.size - context.size) })
    if (ownObjects.entries.isEmpty() && ownObjects.openEntries.isEmpty()) {
        return EffectCompletionGoal(context, proposition) { prove(context, current, state) }
    }
    val first = body.context.size - body.arguments.workerDomains.size
    val values = body.arguments.parameterTypes.indices.map { index -> bound(context.size - first - index - 1) }
    val places = admissions.places(context, rank, ownObjects.entries, values)
    val world = current.parameters.first()
    val heap = current.heapAt(state.value, heapAccessors.getValue(liveHeapProjection))
    val fields = admissions.openFields(context, ownObjects.openEntries, values)
    val exact = if (places.isEmpty()) context else
        context.extend("nominalArguments", allocationReadiness(world, rank, heap, places, LymTerm.Const(truth)))
    val admitted = fields.fold(exact) { at, field ->
        at.extend("receiverField", field.witnessType(world, rank, heap).weaken(at.size - context.size))
    }
    val depth = admitted.size - context.size
    val goal = proposition.weaken(depth)
    val borrowed = fields.mapIndexed { index, field ->
        field.map { it.weaken(depth) }.witnessObject(world.weaken(depth), rank, heap.weaken(depth),
            bound(fields.lastIndex - index), heapAccessors::getValue)
    }
    fun withObjects(scope: CoreContext, present: List<CompletionObject>): LymTerm {
        val extra = scope.size - context.size
        val actual = present + borrowed.map { it.map { term -> term.weaken(extra - depth) } }
        return prove(scope, current.map { it.weaken(extra) }, state.mapWithObjects(actual) { it.weaken(extra) })
    }
    return EffectCompletionGoal(admitted, goal) {
        if (places.isEmpty()) withObjects(admitted, emptyList())
        else useAllocationReadiness(admitted, world.weaken(depth), rank, heap.weaken(depth), places.map { it.map { term -> term.weaken(depth) } },
            LymTerm.Const(truth), bound(fields.size), goal) { scope, present, _ ->
            withObjects(scope, present)
        }
    }
}

private fun checkCompletionHeapClaims(
    kernel: LymKernel, sir: SirEffectFunction, claims: List<IndexedValue<SirHeapPost>>, layouts: HeapObservationLayouts,
) {
    val arguments = sir.arguments
    val authored = arguments.typeParameters.fold(CoreContext.empty) { scope, binding -> scope.extend(binding.nameHint, binding.type) }
    val parameters = arguments.workerDomains.fold(authored) { scope, domain -> scope.extend(null, domain) }
    val normal = parameters
        .extend("result", arguments.resultInWorkerScope(sir.returnType))
    for ((index, claim) in claims) checkHeapClaim(sir.name, index) {
        val postScope = if (claim.exit == SirPostExit.RETURNED) normal else parameters.extend("error",
            sir.coreErrorType ?: throw CoreKernelException("exception postcondition is missing the checked error carrier"))
        checkHeapPostcondition(kernel, postScope, authored.size, arguments.parameterTypes.size, claim, layouts)
    }
}

/** Check the selected worker under induction over its actual source packet. */
private fun measuredWorkerCompletionGoal(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, initial: CoreContext, machine: CompletionMachine,
    accessor: (LName) -> LName, heapAccessors: Map<LName, LName>, admissions: NominalCompletionAdmissions,
    ownObjects: CompletionObjectSignature, callObjects: Map<LName, CompletionObjectSignature>,
    callPosts: Map<EffectCallInstance, CompletionCallPosts>,
    heapPosts: Pair<List<IndexedValue<SirHeapPost>>, HeapObservationLayouts>?, heapLayouts: HeapObservationLayouts?,
    savePoint: SaveCompletionPoint?, includeReturnedPosition: Boolean,
): EffectCompletionGoal {
    val sir = linkedWorkers.sir
    val body = linkedWorkers.body
    val self = body.recursiveSlots[sir.name]
    if (self == null || body.recursiveSlots.size != 1) {
        throw CoreKernelException("a measured group needs checked induction premises for all its recursive members")
    }
    val telescope = body.arguments
    val first = body.context.size - telescope.workerDomains.size
    val family = telescope.resultFamily(sir.returnType, accessor)
    val domain = family.domain
    val rank = body.workUniverse
    val levels = listOf(rank)
    val link = checkNotNull(machine.linked)
    val arguments = listOf(linkedWorkers.systemAt(initial), machine.errorType, link.table, domain, family, initial.termAt(self))
    val unpacked = telescope.unpack(bound(0), accessor)
    val worker = LymTerm.Lam(domain, applyConstant(sir.name, sir.workerUniverses,
        List(first) { initial.termAt(it).weaken(1) } + unpacked))
    val actualArguments = List(telescope.workerDomains.size) { initial.termAt(first + it) }
    val induction = WorkerInduction.forWorker(sir)
    val measures = induction.parameters + induction.projection(sir, domain, unpacked)
    val packet = telescope.pack(actualArguments, accessor)
    val selectedType = applyConstant(selectedWorkerFrom, levels, arguments + listOf(worker, link.base))
    val selected = initial.extend("selectedWorker", selectedType)
    val objectInputs = RecursiveObjectInputs(ownObjects.entries, admissions, heapAccessors[liveHeapProjection])
    val theoremLevels = listOf(rank, if (ownObjects.entries.isEmpty()) level(0) else rank.succ(), induction.level)
    val claims = heapPosts?.first.orEmpty()
    if (claims.isNotEmpty()) checkCompletionHeapClaims(kernel, sir, claims, checkNotNull(heapLayouts))
    val observedCalls = heapPosts?.let { (posts, layouts) -> CompletionCallPosts(posts.map { it.value }, layouts) }

    fun demandAt(
        scope: CoreContext, current: CompletionMachine, state: LymTerm, operands: EffectCallPacketArguments,
        objects: Map<SirHeapReceiver.Parameter, CompletionObject>, result: LymTerm,
    ): CompletionDemand {
        val returned = ownObjects.result?.let { layout ->
            CompletionDemand.ReturnedPosition(admissions.shape(scope, rank, layout, result), heapAccessors.getValue(liveHeapProjection))
        }
        if (claims.isEmpty()) return returned ?: CompletionDemand.Finish
        val heapAccessor = heapAccessors.getValue(liveHeapProjection)
        val heap = current.heapAt(state, heapAccessor)
        val world = current.parameters.first()
        val resultObservation = returned?.let { HeapPostResult(result, it.shape) }
        val contracts = claims.map { (index, claim) -> IndexedValue(index, checkHeapClaim(sir.name, index) {
            reachedHeapPost(kernel, scope, world, rank, heap, operands, objects, claim, checkNotNull(heapLayouts), resultObservation)
        }) }
        return CompletionDemand.Observed(sir.name, contracts, heapAccessor, returned.takeIf { includeReturnedPosition })
    }

    val abstractPacket = initial.extend("packet", domain)
    val abstractState = abstractPacket.extend("before", machine.stateType.weaken(1))
    val packetMachine = machine.map { it.weaken(2) }
    val abstractArguments = telescope.decode(bound(1), accessor)
    val inputs = objectInputs.at(abstractState, packetMachine, bound(0), abstractArguments.values)
    val ready = LymTerm.Lam(domain, LymTerm.Lam(machine.stateType.weaken(1), inputs.packet.type))
    val postScope = abstractState.extend("prepared", inputs.packet.type)
    val postMachine = machine.map { it.weaken(3) }
    val abstractResult = family.weaken(3).applyKnownLambdas(listOf(bound(2)))
    val abstractPrepared = inputs.unpack(bound(0), accessor, addedBinders = 1)
    val abstractDemand = demandAt(postScope, postMachine, bound(1), abstractArguments.map { it.weaken(1) }, abstractPrepared, abstractResult)
    val post = LymTerm.Lam(domain, LymTerm.Lam(machine.stateType.weaken(1),
        LymTerm.Lam(inputs.packet.type, abstractDemand.post(postMachine, abstractResult))))

    val eachScope = selected.extend("packet", domain.weaken(1))
    val eachMachine = machine.map { it.weaken(2) }
    fun applyEach(): LymTerm = LymTerm.Lam(domain.weaken(1), eachMachine.abstractState(eachScope) { at, current, before ->
        val currentPacket = at.termAt(selected.size)
        val values = telescope.decode(currentPacket, accessor)
        val prepared = objectInputs.at(at, current, before.value, values.values)
        val admitted = at.extend("prepared", prepared.packet.type)
        val extra = admitted.size - initial.size
        val smallerType = applyConstant(linkedSmallerCompletion, theoremLevels,
            (arguments + link.base + measures + listOf(ready, post)).map { it.weaken(extra) } + admitted.termAt(selected.size))
        val inside = admitted.extend("smaller", smallerType)
        val actual = values.map { it.weaken(2) }
        val actualMachine = current.map { it.weaken(2) }
        val objects = prepared.unpack(bound(1), accessor, addedBinders = 2)
        val state = before.mapWithObjects(objects.values.toList()) { it.weaken(2) }
        val codeOperands = List(first, inside::termAt) + actual.workerOperands
        val code = linkedWorkers.entry(0).specialize { it.instantiateArguments(codeOperands) }
        val result = family.weaken(inside.size - initial.size).applyKnownLambdas(listOf(inside.termAt(selected.size)))
        val demand = demandAt(inside, actualMachine, state.value, actual, objects, result)
        val returnedLayout = ownObjects.result.takeIf { claims.isEmpty() || includeReturnedPosition }
        val hypothesis = RecursiveCompletionHypothesis(inside.size, bound(0), objectInputs,
            link.base.weaken(inside.size - initial.size), post.weaken(inside.size - initial.size),
            observedCalls, returnedLayout)
        val proof = EffectCompletionProof(kernel, heapAccessors, admissions, callObjects,
            trackProjectionChanges = claims.isNotEmpty() || body.proofPoints.hasHeapProof, callPosts = callPosts,
            argumentAccessor = accessor, heapLayouts = heapLayouts, savePoint = savePoint, recursiveHypotheses = mapOf(sir.name to hypothesis))
        LymTerm.Lam(prepared.packet.type, LymTerm.Lam(smallerType, proof.prove(inside, actualMachine, result, code, state, demand)))
    })

    val entered = selected.extend("before", machine.stateType.weaken(1))
    val reached = entered.extend("grew", machine.map { it.weaken(2) }.readyAt(bound(0)))
    val reachedMachine = machine.map { it.weaken(3) }
    val reachedArguments = telescope.decodeOperands(actualArguments.map { it.weaken(3) })
    val rootInputs = objectInputs.at(reached, reachedMachine, bound(1), reachedArguments.values)
    val (context, objects) = if (rootInputs.places.isEmpty()) HeapPostObjects(reached, emptyMap()) else {
        val world = reachedMachine.parameters.first()
        val heap = reachedMachine.heapAt(bound(1), heapAccessors.getValue(liveHeapProjection))
        openHeapPostObjects(reached, world, rank, heap, rootInputs.places)
    }
    val extra = context.size - reached.size
    val added = context.size - initial.size
    val current = machine.map { it.weaken(added) }
    val before = bound(extra + 1)
    val result = body.resultAt(context)
    val computation = completionWorker(sir, context, context.size - body.context.size)
    val actual = reachedArguments.map { it.weaken(extra) }
    val demand = demandAt(context, current, before, actual, objects, result)
    val proposition = current.completed(result, computation, before, demand.takeUnless { it == CompletionDemand.Finish })
    val projections = (demand as? CompletionDemand.Observed)?.projections(current, result, computation, before).orEmpty()
    return EffectCompletionGoal(context, proposition, projections) {
        applyConstant(linkedMeasuredCompletion, theoremLevels,
            (arguments + listOf(worker, link.base) + measures + listOf(ready, post)).map { it.weaken(added) } +
                listOf(context.termAt(initial.size), applyEach().weaken(added - 1), packet.weaken(added), before, bound(extra),
                    rootInputs.pack(objects, addedBinders = extra), induction.witness(sir, actualArguments).weaken(added)))
    }
}

private class RecursiveObjectInputs(
    private val entries: Map<SirHeapReceiver.Parameter, CheckedNominalClass>, private val admissions: NominalCompletionAdmissions,
    private val heapProjection: LName?,
) {
    fun at(scope: CoreContext, machine: CompletionMachine, state: LymTerm, actuals: List<LymTerm>): RecursivePositionPacket {
        if (entries.isEmpty()) return RecursivePositionPacket(emptyMap(), EffectValuePacket(emptyList()))
        val rank = machine.levels.first()
        val world = machine.parameters.first()
        val heap = machine.heapAt(state, checkNotNull(heapProjection))
        val places = entries.keys.zip(admissions.places(scope, rank, entries, actuals)).toMap()
        val fields = places.values.flatMap { place -> listOf(place.positionType(world, rank, heap), place.descriptionType(world, rank, heap)) }
        val sorts = places.values.flatMap { listOf(rank.succ().succ(), level(0)) }
        return RecursivePositionPacket(places, EffectValuePacket(fields, sorts))
    }
}

private class RecursivePositionPacket(val places: Map<SirHeapReceiver.Parameter, CompletionObjectPlace>, val packet: EffectValuePacket) {
    fun pack(objects: Map<SirHeapReceiver.Parameter, CompletionObject>, addedBinders: Int = 0): LymTerm =
        packet.pack(places.keys.flatMap { key -> objects.getValue(key).let { listOf(it.position, it.declaration) } }, addedBinders)

    fun unpack(value: LymTerm, accessor: (LName) -> LName, addedBinders: Int): Map<SirHeapReceiver.Parameter, CompletionObject> {
        val values = packet.unpack(value, accessor, addedBinders)
        return places.entries.mapIndexed { index, (parameter, place) ->
            parameter to CompletionObject(place.map { it.weaken(addedBinders) }, values[2 * index], values[2 * index + 1])
        }.toMap()
    }
}

private data class RecursiveCompletionHypothesis(
    val depth: Int, val prior: LymTerm, val objects: RecursiveObjectInputs, val base: LymTerm, val post: LymTerm,
    val claims: CompletionCallPosts?, val resultLayout: CheckedNominalClass?,
    val decrease: (CheckedRecursiveDescent) -> LymTerm = CheckedRecursiveDescent::proof,
)

/** One member of a measured group, interpreted in the shared handle and registry telescope.
 * The induction premise concerns the callee's packet and the heap where the call is reached. */
internal class MeasuredPeer(
    private val group: MeasuredWorkerGroup, private val member: MeasuredWorkerGroup.Member,
    contract: CallableContract, private val heapAccessors: Map<LName, LName>, private val admissions: NominalCompletionAdmissions,
) {
    val name = member.name
    private val linked = member.linked
    private val family = member.family
    private val accessor = group.accessor
    private val registry = group.registry
    private val initial = group.initial
    private val rank = linked.body.workUniverse
    private val machine = linkedCompletionMachine(linked.systemAt(initial), linked.errorAt(initial), rank,
        CompletionLink(null, initial.termAt(registry.tableSlot), initial.termAt(registry.baseSlot)))
    private val arguments = linked.body.arguments
    private val domain = family.domain
    private val entries = admissions.parameters(arguments, contract)
    private val inputs = RecursiveObjectInputs(entries, admissions, heapAccessors[liveHeapProjection])
    private val returned = admissions.layoutOf(linked.sir.returnType)
    private val levels = listOf(rank, if (entries.isEmpty()) level(0) else rank.succ(), group.order.level)
    private val packetScope = initial.extend("packet", domain)
    private val stateScope = packetScope.extend("before", machine.stateType.weaken(1))
    private val atState = machine.map { it.weaken(2) }
    private val input = inputs.at(stateScope, atState, bound(0), arguments.decode(bound(1), accessor).values)
    private val ready = LymTerm.Lam(domain, LymTerm.Lam(machine.stateType.weaken(1), input.packet.type))

    private fun demand(scope: CoreContext, result: LymTerm): CompletionDemand = returned?.let {
        CompletionDemand.ReturnedPosition(admissions.shape(scope, rank, it, result), heapAccessors.getValue(liveHeapProjection))
    } ?: CompletionDemand.Finish

    private val post: LymTerm = run {
        val scope = stateScope.extend("prepared", input.packet.type)
        val result = family.weaken(3).applyKnownLambdas(listOf(bound(2)))
        val goal = demand(scope, result).post(machine.map { it.weaken(3) }, result)
        LymTerm.Lam(domain, LymTerm.Lam(machine.stateType.weaken(1), LymTerm.Lam(input.packet.type, goal)))
    }

    private fun premise(caller: LName, scope: CoreContext, prior: LymTerm) = RecursiveCompletionHypothesis(
        scope.size, prior, inputs, scope.termAt(registry.baseSlot), post.weaken(scope.size - initial.size), null, returned) {
        group.order.decrease(caller, name, it)
    }

    /** The step introduces the simultaneous claim at this packet's bound.
     * The final theorem obtains exactly that claim by applying the checked group induction. */
    fun goal(
        kernel: LymKernel, peers: List<MeasuredPeer>, induction: MeasuredWorkerGroup.Induction, atEntry: Boolean,
    ): MeasuredProofGoal {
        val scope = if (atEntry) group.selected else initial
        val offset = scope.size - initial.size
        val entered = scope.extend("packet", domain).extend("before", machine.stateType.weaken(offset + 1))
            .extend("grew", atState.readyAt(bound(0)).weaken(offset, 2))
            .extend("prepared", input.packet.type.weaken(1).weaken(offset, 3))
        val claims = if (atEntry) null else induction.claimAt(LymTerm.App(member.measure, entered.termAt(scope.size)),
            entered.size - initial.size)
        val inside = if (claims == null) entered else entered.extend("smaller", claims.type)
        val added = inside.size - initial.size
        val packet = inside.termAt(scope.size)
        val before = inside.termAt(scope.size + 1)
        val result = family.applyKnownLambdas(listOf(packet))
        val computation = LymTerm.App(member.worker.weaken(added), packet)
        val current = machine.map { it.weaken(added) }
        val target = demand(inside, result)
        val statement = current.completed(result, computation, before, target.takeUnless { it == CompletionDemand.Finish })
        return MeasuredProofGoal(inside, statement) {
            if (claims == null) {
                val readyCalls = induction.atEntry(member, inside, packet)
                val stepArguments = List(initial.size, inside::termAt) + (scope.size until entered.size).map(inside::termAt)
                applyConstant(stepName, emptyList(), stepArguments + readyCalls)
            } else {
                val hypotheses = claims.map { it.weaken(1) }.projections(bound(0))
                val calls = peers.mapIndexedNotNull { index, peer ->
                    if (peer.name !in linked.body.recursiveSlots) null else peer.name to peer.premise(name, inside, hypotheses[index])
                }.toMap()
                val operands = member.prefix.map { it.weaken(added) } + arguments.unpack(packet, accessor)
                val code = linked.entry(0).specialize { it.instantiateArguments(operands) }
                val objects = input.unpack(inside.termAt(scope.size + 3), accessor, addedBinders = 3)
                val state = CompletionState(before, inside.termAt(scope.size + 2), objects = objects.values.toList())
                EffectCompletionProof(kernel, heapAccessors, admissions, argumentAccessor = accessor,
                    recursiveHypotheses = calls).prove(inside, current, result, code, state, target)
            }
        }
    }

    val stepName = name.child("\$terminationStep")
    val law = MeasuredInvocationLaw(member, stepName, levels, listOf(ready, post))
}

private fun linkedCompletionLaw(
    scope: CoreContext, reference: LinkedCallReference, objects: CompletionObjectSignature?,
    admissions: NominalCompletionAdmissions, accessor: (LName) -> LName, runProof: RunProof,
): LymTerm {
    val entered = reference.weaken(1)
    val argument = bound(0)
    val result = entered.resultFamily.applyKnownLambdas(listOf(argument))
    val program = entered.invoke(argument)
    val machine = linkedCompletionMachine(entered.system, entered.error, entered.universe,
        CompletionLink(null, entered.table, entered.base), runProof)
    val decoded by lazy(LazyThreadSafetyMode.NONE) { entered.arguments.decode(argument, accessor) }
    val virtual = if (runProof == RunProof.Completion) entered.nominalAdmissions.completionAdmissions() else emptyList()
    val law = linkedCompletionEntryLaw(scope.extend("argument", reference.argumentType), machine, program, result,
        objects, admissions, accessor, entered.outcomeCarrier, { entered.authoredResult(decoded.workerOperands) }, virtual) { decoded.values }
    return LymTerm.Pi("argument", reference.argumentType, law)
}

internal fun linkedFactoryCreationCompletes(reference: LinkedFactoryWorkerReference, accessor: (LName) -> LName): LymTerm =
    applyConstant(factoryCreationCompletes, listOf(reference.universe),
        reference.method.factoryParameters(reference.system, reference.error, accessor) +
            listOf(reference.table, reference.base, reference.ticket))

private fun linkedFactoryCompletionLaw(
    kernel: LymKernel, scope: CoreContext, reference: LinkedFactoryWorkerReference, objects: CompletionObjectSignature?,
    admissions: NominalCompletionAdmissions, accessor: (LName) -> LName, post: CompletionCallPosts?, runProof: RunProof,
): LymTerm {
    val method = reference.method
    val family = method.factoryResultFamily(bound(0), accessor)
    val argumentType = family.domain
    val parameters = scope.extend("capture", method.captureType).extend("argument", argumentType)
    val entered = reference.weaken(2)
    val machine = linkedCompletionMachine(entered.system, entered.error, entered.universe,
        CompletionLink(null, entered.table, entered.base), runProof)
    val worker = LymTerm.App(LymTerm.App(entered.adapter, bound(1)), bound(0))
    val arguments by lazy(LazyThreadSafetyMode.NONE) {
        method.signature.arguments.decodeOperands(method.sourceArgumentsFromCapture(bound(1), bound(0), accessor))
    }
    val law = if (post == null) {
        linkedCompletionEntryLaw(parameters, machine, worker, family.body, objects,
            admissions, accessor, method.outcomeCarrier, { method.returnType.weaken(2) }) { arguments.values }
    } else {
        val invocation = HeapCompletionInvocation(worker, arguments, method.returnType.weaken(2), family.body,
            method.outcomeCarrier)
        linkedHeapCompletionEntryLaw(kernel, parameters, machine, invocation, objects, admissions, accessor, post)
    }
    return LymTerm.Pi("capture", method.captureType, LymTerm.Pi("argument", argumentType, law))
}

private fun linkedCompletionEntryLaw(
    scope: CoreContext, machine: CompletionMachine, program: LymTerm, result: LymTerm,
    objects: CompletionObjectSignature?, admissions: NominalCompletionAdmissions, accessor: (LName) -> LName,
    outcomeCarrier: LymTerm?, authoredResult: () -> LymTerm, virtualAdmissions: List<CheckedNominalAdmission> = emptyList(),
    dataArguments: () -> List<LymTerm>,
): LymTerm {
    if (objects == null && virtualAdmissions.isEmpty() && machine.runProof == RunProof.Completion) {
        return machine.applyLinked(linkedCompletes, result, listOf(program))
    }
    val state = machine.map { it.weaken(1) }
    val growth = state.readyAt(bound(0))
    val before = scope.extend("before", machine.stateType).extend("grew", growth)
    val atHeap = state.map { it.weaken(1) }
    val rank = machine.levels.first()
    val reply = result.weaken(2)
    val completion = if (objects?.result == null) atHeap.completed(reply, program.weaken(2), bound(1), null) else {
        val authored = if (outcomeCarrier == null) reply else authoredResult().weaken(2)
        val returned = CompletionDemand.ReturnedPosition(admissions.shape(before, rank, objects.result, authored), accessor(liveHeapProjection))
        val post = returned.normalPost(atHeap, authored, outcomeCarrier)
        atHeap.apply(atHeap.runProof.proposition, listOf(reply, program.weaken(2), bound(1), post))
    }
    val checked = if (objects == null || objects.entries.isEmpty() && objects.openEntries.isEmpty()) completion else {
        val values = dataArguments().map { it.weaken(2) }
        val world = atHeap.parameters.first()
        val heap = atHeap.heapAt(bound(1), accessor(liveHeapProjection))
        val fields = admissions.openFields(before, objects.openEntries, values)
        val opened = fields.foldRightIndexed(completion.weaken(fields.size)) { index, field, tail ->
            LymTerm.Pi("receiverField", field.witnessType(world, rank, heap).weaken(index), tail)
        }
        val places = admissions.places(before, rank, objects.entries, values)
        if (places.isEmpty()) opened else {
            val required = allocationReadiness(world, rank, heap, places, LymTerm.Const(truth))
            LymTerm.Pi("nominalArguments", required, opened.weaken(1))
        }
    }
    val virtual = openCompletionSlots(before, atHeap, bound(1), virtualAdmissions, admissions, accessor) {
        dataArguments().map { it.weaken(2) }
    }
    val admitted = (before.size until virtual.context.size).reversed().fold(checked.weaken(virtual.slots.size)) { tail, slot ->
        val binding = checkNotNull(virtual.context.lookup(virtual.context.size - 1 - slot))
        LymTerm.Pi(binding.nameHint, binding.type, tail)
    }
    return LymTerm.Pi("before", machine.stateType, LymTerm.Pi("grew", growth, admitted))
}

private class CallbackRunLaws(val exit: CallbackHeapLaw?, val frame: CallbackAccess?) {
    val invocation = exit?.invocation ?: checkNotNull(frame).invocation
}

private class CallbackHeapLaw(
    val invocation: CallbackInvocation, val objects: CompletionObjectSignature, val posts: CompletionCallPosts, val type: LymTerm,
)

/** Use exactly the invoking worker's type arguments and preceding values. The heap
 * and its allocation witnesses are quantified anew on each callback invocation. */
private fun callbackHeapLaw(
    kernel: LymKernel, scope: CoreContext, workers: CheckedLinkedWorkers, calls: LinkedWorkerCalls,
    parameter: Int, declaration: EffectCallbackType.Shape, admissions: NominalCompletionAdmissions,
    accessor: (LName) -> LName, layouts: HeapObservationLayouts, record: (SirHeapPost) -> Unit, runProof: RunProof,
): CallbackHeapLaw {
    val body = workers.body
    val callback = CallbackInvocation(scope, workers, parameter)
    val entered = callback.entered
    val reply = callback.reply
    val (objects, posts) = callbackExitSpec(kernel, entered, parameter, declaration, callback.decoded, reply,
        admissions, layouts, record)
    val invocation = HeapCompletionInvocation(callback.program, callback.decoded, reply, reply, null)
    val machine = linkedCompletionMachine(callback.system, callback.error, body.workUniverse,
        CompletionLink(null, calls.tableAt(entered), calls.baseAt(entered)), runProof)
    val entry = linkedHeapCompletionEntryLaw(kernel, entered, machine, invocation, objects, admissions, accessor, posts)
    return CallbackHeapLaw(callback, objects, posts, callback.quantify(entry))
}

private data class CallbackExitSpec(val objects: CompletionObjectSignature, val posts: CompletionCallPosts)

private fun callbackExitSpec(
    kernel: LymKernel, entered: CoreContext, parameter: Int, declaration: EffectCallbackType.Shape,
    decoded: EffectCallPacketArguments, reply: LymTerm, admissions: NominalCompletionAdmissions,
    layouts: HeapObservationLayouts, record: (SirHeapPost) -> Unit,
    positions: Map<SirHeapReceiver.Parameter, CheckedNominalClass> = emptyMap(),
): CallbackExitSpec {
    val clauses = declaration.contractPosts((0 until parameter).reversed().map(::bound)).map {
        it.observedExit()?.also(record) ?: throw CoreKernelException("a callback needs a checked exit observation")
    }
    val paths = declaration.entryObservations.map { EffectEntryPath(parameter + it.parameter, it.projection) }
    val access = declaration.bounds?.access((0 until parameter).reversed().map(::bound))
    val selected = (clauses.entryReceivers() + access.entryReceivers()).distinct()
    val posts = CompletionCallPosts(clauses, layouts, paths, selected)
    val receivers = clauses.flatMap { it.observations }.mapNotNull { it.receiver as? SirHeapReceiver.Parameter } +
        paths.map { SirHeapReceiver.Parameter(it.parameter) } + selected.map { it.root }
    val entries = positions + receivers.distinct().filterNot { it in positions }.sortedBy { it.index }.associateWith { path ->
        val input = decoded.values.getOrNull(path.index)
            ?: throw CoreKernelException("callback observation needs an actual receiver")
        val value = layouts.select(kernel, entered, path, input)
        admissions.layoutOf(kernel.whnf(entered, kernel.infer(entered, value)))
            ?: throw CoreKernelException("callback observation needs a known receiver layout")
    }
    val returned = if (clauses.any { it.observesResult }) admissions.layoutOf(reply) else null
    val objects = CompletionObjectSignature(entries, returned, emptyMap(), selected)
    return CallbackExitSpec(objects, posts)
}

/** Body of the receipt under the selected worker, current registry and packet. */
internal fun returnedInvocationEntry(
    builder: ReturnedRunBuilder, entered: CoreContext, signature: LinkedCallbackReceiptSignature, call: ReturnedInvocation,
): LymTerm {
    val (system, error) = signature.indices
    // The adapter joins growth at the invocation state. Its projection
    // must also be resolved when replay supplies the complete proof.
    builder.accessor(liveRegistryProjection)
    val decoded = call.decode(bound(0), builder.accessor)
    val reply = call.shape.resultAt(bound(0))
    val (objects, posts) = callbackExitSpec(builder.kernel, entered, call.prefixSize, call.declaration,
        decoded, reply, builder.admissions, builder.layouts, builder.record, call.positions)
    val machine = linkedCompletionMachine(system, error, signature.levels.first(),
        CompletionLink(null, signature.indices.last(), bound(1)), call.proof)
    val invocation = HeapCompletionInvocation(LymTerm.App(bound(2), bound(0)), decoded, reply, reply, null)
    return linkedHeapCompletionEntryLaw(builder.kernel, entered, machine, invocation, objects, builder.admissions, builder.accessor, posts)
}

/** Independently build the registered worker premise from the installed
 * target. The factory adapter must transport this very law to the public view. */
internal fun returnedWorkerLaw(
    builder: ReturnedRunBuilder, scope: CoreContext, reference: LinkedCallReference, source: CheckedEffectInterface, terminating: Boolean,
): LymTerm {
    val proof = if (terminating) RunProof.Completion else RunProof.Exit
    if (!source.contract.hasRunLaw(proof)) throw CoreKernelException("a returned callback needs an installed worker contract")
    val levels = source.universeParameters.zip(reference.instance.universeArguments).toMap()
    val claims = source.postconditions.mapNotNull(SirEffectPost::observedExit).onEach(builder.record).map {
        it.copy(proposition = it.proposition.instantiateLevels(levels))
    }
    val paths = source.contract.entryReceivers()
    val posts = CompletionCallPosts(claims, builder.layouts, source.contract.entryObservations, paths)
    val returned = if (claims.any { it.observesResult }) builder.admissions.layoutOf(source.returnType) else null
    val objects = CompletionObjectSignature(builder.admissions.parameters(source.arguments, source.contract), returned, emptyMap(), paths)
    return linkedHeapCompletionLaw(builder.kernel, scope, reference, objects, builder.admissions, builder.accessor, posts, proof)
}

private fun linkedHeapCompletionLaw(
    kernel: LymKernel, scope: CoreContext, reference: LinkedCallReference,
    objects: CompletionObjectSignature?, admissions: NominalCompletionAdmissions, accessor: (LName) -> LName,
    post: CompletionCallPosts, runProof: RunProof,
): LymTerm {
    val domains = reference.arguments.workerDomains
    val parameters = domains.fold(scope) { at, domain -> at.extend(null, domain) }
    val entered = reference.weaken(domains.size)
    val operands = domains.indices.reversed().map(::bound)
    val arguments = entered.arguments.decodeOperands(operands)
    // The logical law takes the checked fields; the registered computation still takes its packet.
    val packet = entered.arguments.pack(operands, accessor)
    val program = entered.invoke(packet)
    val result = entered.authoredResult(operands)
    val reply = if (entered.outcomeCarrier == null) result else entered.resultFamily.applyKnownLambdas(listOf(packet))
    val invocation = HeapCompletionInvocation(program, arguments, result, reply, entered.outcomeCarrier)
    val machine = linkedCompletionMachine(entered.system, entered.error, entered.universe,
        CompletionLink(null, entered.table, entered.base), runProof)
    val entry = linkedHeapCompletionEntryLaw(kernel, parameters, machine, invocation, objects, admissions, accessor, post)
    return domains.foldRight(entry) { domain, tail -> LymTerm.Pi(domain, tail) }
}

private data class HeapCompletionInvocation(
    val program: LymTerm, val arguments: EffectCallPacketArguments, val normalType: LymTerm, val reply: LymTerm,
    val outcomeCarrier: LymTerm?,
)

private fun linkedHeapCompletionEntryLaw(
    kernel: LymKernel, scope: CoreContext, machine: CompletionMachine, invocation: HeapCompletionInvocation,
    objects: CompletionObjectSignature?, admissions: NominalCompletionAdmissions, accessor: (LName) -> LName, post: CompletionCallPosts,
): LymTerm {
    val rank = machine.levels.first()
    val growth = machine.map { it.weaken(1) }.readyAt(bound(0))
    val before = scope.extend("before", machine.stateType).extend("grew", growth)
    val atHeap = machine.map { it.weaken(2) }
    val entries = objects?.entries.orEmpty()
    val values = invocation.arguments.values.map { it.weaken(2) }
    val places = entries.keys.zip(admissions.places(before, rank, entries, values)).toMap()
    val world = atHeap.parameters.first()
    val heapAccessor = accessor(liveHeapProjection)
    val heap = atHeap.heapAt(bound(1), heapAccessor)
    val observed = post.entry.open(kernel, before, world, rank, heap, invocation.arguments.map { it.weaken(2) }, places)
    val added = observed.context.size - before.size
    val actual = atHeap.map { it.weaken(added) }
    val decoded = invocation.arguments.map { it.weaken(2 + added) }
    val authoredReply = invocation.normalType.weaken(2 + added)
    val reply = invocation.reply.weaken(2 + added)
    val returned = objects?.result?.let { layout ->
        CompletionDemand.ReturnedPosition(admissions.shape(observed.context, rank, layout, authoredReply), heapAccessor)
    }
    val predicate = post.predicateAt(kernel, observed.context, actual, heap.weaken(added), decoded, observed,
        authoredReply, heapAccessor, invocation.outcomeCarrier, returned)
    val condition = actual.apply(actual.runProof.proposition, listOf(reply, invocation.program.weaken(2 + added), bound(1 + added), predicate))
    val admitted = (0 until added).fold(condition) { tail, slot ->
        val binding = checkNotNull(observed.context.lookup(slot))
        LymTerm.Pi(binding.nameHint, binding.type, tail)
    }
    return LymTerm.Pi("before", machine.stateType, LymTerm.Pi("grew", growth, admitted))
}

private fun linkedCompletionMachine(
    system: LymTerm, error: LymTerm, rank: CoreLevel, link: CompletionLink, runProof: RunProof = RunProof.Completion,
): CompletionMachine {
    val levels = listOf(rank)
    val table = listOf(system, error, link.table)
    return CompletionMachine(listOf(rank, rank.succ()), listOf(system, applyConstant(codeKey, levels, table),
        applyConstant(tableShape, levels, table), error, applyConstant(entryState, levels, table),
        applyConstant(entryMachine, levels, table)), link, runProof)
}

internal fun linkedCheckedCompletion(
    call: LinkedCallReference, result: LymTerm, program: LymTerm, before: LymTerm, post: LymTerm,
): LymTerm = linkedCompletionMachine(call.system, call.error, call.universe, CompletionLink(null, call.table, call.base))
    .apply(completionPost, listOf(result, program, before, post))

/** Prove one installed field worker under its actual smaller-call hypothesis. */
internal fun measuredFieldCompletionGoal(
    kernel: LymKernel, workers: CheckedLinkedWorkers, field: CheckedFieldCallbackAdmission,
    model: MeasuredFieldValueModel, accessor: (LName) -> LName,
): EffectCompletionGoal {
    val body = workers.body
    val rank = body.workUniverse
    val sourceDepth = body.context.size
    val slots = workers.registry(body.context)
    val initial = slots.scope
    val world = workers.systemAt(initial)
    val error = workers.errorAt(initial)
    val table = initial.termAt(slots.tableSlot)
    val base = initial.termAt(slots.baseSlot)
    val first = sourceDepth - body.arguments.workerDomains.size
    val place = field.at(kernel, initial, initial.termAt(first + field.parameter), rank)
    val signature = place.signature(kernel, initial, world, error, table, rank)
    val parent = initial.termAt(first + body.arguments.parameterTypes.lastIndex)
    val measured = MeasuredFieldCompletionScope(kernel, initial, world, error, table, base, parent,
        LinkedCallbackField(place, signature), model.map { it.weaken(initial.size - sourceDepth) }, accessor)
    val context = measured.context
    val link = CompletionLink(null, table, base)
    val machine = linkedCompletionMachine(world, error, rank, link).map { it.weaken(context.size - initial.size) }
    val result = body.resultAt(context)
    val added = context.size - sourceDepth
    val program = completionWorker(workers.sir, context, added)
    val post = CompletionDemand.MeasuredField(measured.reachedModel, measured.post)
    val goal = machine.completed(result, program, measured.before, post)
    val accessors = (completionHeapProjections + completionBorrowedFieldProjections + completionTransportProjections +
        liveRegistryProjection).associateWith(accessor)
    val proof = EffectCompletionProof(kernel, accessors, trackProjectionChanges = true, argumentAccessor = accessor)
    return EffectCompletionGoal(context, goal) {
        val placed = checkNotNull(measured.reachedGuard.field.place.allocation)
        val heap = machine.heapAt(measured.before, accessors.getValue(liveHeapProjection))
        val system = machine.parameters.first()
        val (_, clauses) = checkNotNull(kernel.whnf(context, kernel.infer(context, measured.held)).constantApplication())
        val (declared, held) = ProofConjunction(clauses).projections(measured.held)
        val fieldPlace = measured.reachedGuard.field.place
        val available = applyConstant(heldNominalAllocation, listOf(rank), listOf(system, fieldPlace.type, heap,
            placed.address, fieldPlace.key, placed.descriptor, measured.handle, declared, held))
        val initialState = CompletionState(measured.before, measured.grew, reentry = MeasuredFieldReentry(
            measured.reachedGuard, measured.handle, measured.parent, measured.held, measured.prior, measured.reachedPostFamily,
            checkNotNull(machine.linked).base))
        useAllocationReadiness(context, system, rank, heap, listOf(placed), LymTerm.Const(truth), available, goal) { inner, objects, _ ->
            val depth = inner.size - context.size
            val shift: (LymTerm) -> LymTerm = { it.weaken(depth) }
            proof.prove(inner, machine.map(shift), shift(result), workers.entry(added + depth),
                initialState.map(shift).copy(objects = objects), post.map(shift))
        }
    }
}

private fun completionWorker(sir: SirEffectFunction, context: CoreContext, added: Int): LymTerm =
    applyConstant(sir.name, sir.workerUniverses, (context.size - 1 downTo added).map(::bound))

private data class CompletionLink(val registry: LinkedProofRegistry?, val table: LymTerm, val base: LymTerm)

/** A round with no back edge needs no successor in the accessibility tree. */
private fun singleRoundAccessibility(state: LymTerm, initial: LymTerm, universe: CoreLevel): CheckedLoopAccessibility {
    val empty = LymTerm.Const(CorePrelude.FALSE_PROP)
    val relation = LymTerm.Lam(state, LymTerm.Lam(state.weaken(1), empty))
    val next = applyConstant(accessibilityTree, listOf(universe), listOf(state.weaken(2), relation.weaken(2), bound(1)))
    val impossible = applyConstant(falseElim, listOf(universe.succ()), listOf(next, bound(0)))
    val below = LymTerm.Lam(state, LymTerm.Lam(empty, impossible))
    val access = applyConstant(accessibilityStep, listOf(universe), listOf(state, relation, initial, below))
    return CheckedLoopAccessibility(relation, access)
}

private data class CompletedMeasuredFieldCall(
    val before: LymTerm, val after: LymTerm, val reply: LymTerm, val evidence: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm) =
        CompletedMeasuredFieldCall(transform(before), transform(after), transform(reply), transform(evidence))
}

private data class MeasuredFieldReentry(
    val guard: LinkedMeasuredFieldGuarantee, val handle: LymTerm, val parent: LymTerm, val readiness: LymTerm?,
    val prior: LymTerm, val postFamily: LymTerm, val base: LymTerm,
    val writes: List<CompletedProjectionChange.Write> = emptyList(),
    val returned: CompletedMeasuredFieldCall? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm) =
        MeasuredFieldReentry(guard.map(transform), transform(handle), transform(parent), readiness?.let(transform),
            transform(prior), transform(postFamily), transform(base), writes.map { it.map(transform) }, returned?.map(transform))
}

private data class IssuedMeasuredFieldCompletion(
    val guard: LinkedMeasuredFieldGuarantee, val handle: LymTerm, val registry: LymTerm, val receipt: LymTerm,
    val readyPredicate: LymTerm, val postFamily: LymTerm, val readyUniverse: CoreLevel, val readiness: LymTerm? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm) = IssuedMeasuredFieldCompletion(
        guard.map(transform), transform(handle), transform(registry), transform(receipt), transform(readyPredicate),
        transform(postFamily), readyUniverse, readiness?.let(transform))
}

private data class CompletionState(
    val value: LymTerm, val growth: LymTerm? = null, val progress: LymTerm? = null, val objects: List<CompletionObject> = emptyList(),
    val projectionChanges: List<CompletedProjectionChange> = emptyList(),
    val facts: List<LymTerm> = emptyList(),
    val frozen: Map<Int, ProofHeapValue> = emptyMap(),
    val reachedHeap: LymTerm? = null,
    val virtual: CompletionVirtualReceipts = CompletionVirtualReceipts(),
    val reentry: MeasuredFieldReentry? = null,
    val issuedCallbacks: List<IssuedMeasuredFieldCompletion> = emptyList(),
    val returnedRuns: List<IssuedRun> = emptyList(),
    val returnedValues: List<IssuedValueClosure> = emptyList(),
) {
    val hasVirtualReceipts get() = !virtual.isEmpty
    val needsCallGrowth get() = hasVirtualReceipts || returnedRuns.isNotEmpty() || returnedValues.isNotEmpty()

    /** Bind evidence whose term or type depends on the reply in the
     * selection motive. Keep unrelated facts outside to avoid copying
     * the heap into each arm. */
    fun branchFacts(kernel: LymKernel, scope: CoreContext, subject: LymTerm?): List<LymTerm> {
        val held = listOfNotNull(reentry?.prior, reentry?.readiness, reentry?.returned?.evidence)
        if (subject == null) return held
        fun mentions(term: LymTerm): Boolean = when (subject) {
            is LymTerm.BVar -> term.usesOuterBinder(subject.index)
            else -> term.abstractOccurrences(subject) != null
        }
        return held + facts.filter { mentions(it) || mentions(kernel.observationFactType(scope, it)) }
    }

    /** The same proof may justify a framed read, a frozen assertion
     * and a local fact. Substitute its new binder at all three uses. */
    fun inBranch(specialize: (LymTerm) -> LymTerm, original: List<LymTerm>, evidence: List<LymTerm>): CompletionState {
        if (original.isEmpty()) return map(specialize)
        val proofs = original.zip(evidence).toMap()
        return map { term -> proofs[term] ?: specialize(term) }
    }

    fun map(transform: (LymTerm) -> LymTerm): CompletionState =
        mapWithObjects(objects.map { it.map(transform) }, transform)

    fun mapWithObjects(objects: List<CompletionObject>, transform: (LymTerm) -> LymTerm): CompletionState =
        CompletionState(transform(value), growth?.let(transform), progress?.let(transform), objects,
            projectionChanges.map { it.map(transform) }, facts.map(transform), frozen.mapValues { it.value.map(transform) },
            reachedHeap?.let(transform), virtual.map(transform), reentry?.map(transform), issuedCallbacks.map { it.map(transform) },
            returnedRuns.map { it.map(transform) }, returnedValues.map { it.map(transform) })
}

private data class CompletionVirtualSlot(val spec: VirtualCompletionSpec, val address: LymTerm, val receipt: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm): CompletionVirtualSlot =
        CompletionVirtualSlot(spec.map(transform), transform(address), transform(receipt))
}

private data class BoundCompletionSlot(
    val spec: VirtualCompletionSpec, val address: LymTerm, val handle: LymTerm, val law: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm): BoundCompletionSlot =
        BoundCompletionSlot(spec.map(transform), transform(address), transform(handle), transform(law))
}

private data class CompletionVirtualReceipts(
    val slots: List<CompletionVirtualSlot> = emptyList(),
    val bindings: List<BoundCompletionSlot> = emptyList(),
) {
    val isEmpty get() = slots.isEmpty() && bindings.isEmpty()

    fun map(transform: (LymTerm) -> LymTerm): CompletionVirtualReceipts =
        CompletionVirtualReceipts(slots.map { it.map(transform) }, bindings.map { it.map(transform) })

    fun atRegistry(base: LymTerm): CompletionVirtualReceipts = CompletionVirtualReceipts(
        slots.map { it.copy(spec = it.spec.atBase(base)) }, bindings.map { it.copy(spec = it.spec.atBase(base)) })

    fun propositions(at: LymTerm): List<LymTerm> = slots.map { it.spec.receipt(it.address, at) } +
        bindings.map { it.spec.handleLaw(it.address, it.handle) }

    fun proofsFrom(reached: CompletionVirtualReceipts): List<LymTerm> =
        reached.slots.take(slots.size).map { it.receipt } + reached.bindings.take(bindings.size).map { it.law }

    fun withProofs(proofs: List<LymTerm>): CompletionVirtualReceipts = CompletionVirtualReceipts(
        slots.mapIndexed { index, slot -> slot.copy(receipt = proofs[index]) },
        bindings.mapIndexed { index, binding -> binding.copy(law = proofs[slots.size + index]) })
}

private data class CompletionSlotScope(val context: CoreContext, val slots: List<CompletionVirtualSlot>)

private fun openCompletionSlots(
    scope: CoreContext, machine: CompletionMachine, before: LymTerm, entries: List<CheckedNominalAdmission>,
    admissions: NominalCompletionAdmissions, accessor: (LName) -> LName, dataArguments: () -> List<LymTerm>,
): CompletionSlotScope {
    if (entries.isEmpty()) return CompletionSlotScope(scope, emptyList())
    val arguments = dataArguments()
    val base = machine.registryAt(before, accessor)
    var context = scope
    val slots = entries.mapIndexed { index, entry ->
        val spec = machine.virtualSpec(scope, entry.call, base, admissions, accessor)
        val address = entry.address(arguments[entry.parameter])
        context = context.extend("virtualSlot", spec.receipt(address, before).weaken(index))
        CompletionVirtualSlot(spec.map { it.weaken(entries.size) }, address.weaken(entries.size), bound(entries.lastIndex - index))
    }
    return CompletionSlotScope(context, slots)
}

private data class ProofHeapValue(
    val value: LymTerm, val rewrite: ObservedHeapEquality? = null, val images: Map<List<LName>, ProofHeapValue> = emptyMap(),
    val reader: HeapObservationReader,
) {
    fun saved() = HeapObservationValue.Saved(value, reader)

    fun map(transform: (LymTerm) -> LymTerm): ProofHeapValue =
        ProofHeapValue(transform(value), rewrite?.map(transform), images.mapValues { it.value.map(transform) }, reader.map(transform))
}

private data class LoopHeapInvariant(val predicate: CheckedProofHeapPredicate, val frozen: Map<Int, ProofHeapValue>) {
    fun map(transform: (LymTerm) -> LymTerm) = LoopHeapInvariant(
        predicate.map(transform), frozen.mapValues { it.value.map(transform) })
}

private data class RetainedCompletionObject(val place: CompletionObjectPlace, val slots: List<EffectProofVirtualSlot>) {
    fun map(transform: (LymTerm) -> LymTerm): RetainedCompletionObject =
        RetainedCompletionObject(place.map(transform), slots.map { it.copy(handle = transform(it.handle)) })
}

private data class CompletionReadiness(
    val predicate: LymTerm, val base: LymTerm, val objects: List<RetainedCompletionObject>, val virtual: CompletionVirtualReceipts,
) {
    val needsOpening get() = objects.isNotEmpty() || !virtual.isEmpty

    fun map(transform: (LymTerm) -> LymTerm): CompletionReadiness =
        CompletionReadiness(transform(predicate), transform(base), objects.map { it.map(transform) }, virtual.map(transform))

    fun post(machine: CompletionMachine, result: LymTerm): LymTerm =
        LymTerm.Lam(machine.exitType(result), predicate.weaken(1))
}

private data class CompletionMachine(
    val levels: List<CoreLevel>, val parameters: List<LymTerm>, val linked: CompletionLink? = null,
    val runProof: RunProof = RunProof.Completion,
) {
    fun apply(rule: LName, arguments: List<LymTerm>): LymTerm = applyConstant(rule, levels, parameters + arguments)

    fun exitType(result: LymTerm): LymTerm =
        applyConstant(EffectCore.exit, listOf(levels.first()), listOf(errorType, result))

    fun exit(result: LymTerm, step: EffectProofStep.Exit): LymTerm {
        val constructor = EffectCore.exit.child(if (step.raised) "failed" else "ok")
        return applyConstant(constructor, listOf(levels.first()), listOf(errorType, result, step.value))
    }

    val errorType: LymTerm get() = parameters[3]
    val stateType: LymTerm get() = parameters[4]

    fun postBranch(payload: LymTerm, body: LymTerm): LymTerm =
        LymTerm.Lam(payload, LymTerm.Lam(stateType.weaken(1), body))

    fun normalPost(result: LymTerm, post: LymTerm, outcomeCarrier: LymTerm? = null): LymTerm {
        fun onReturn(error: LymTerm, reply: LymTerm, predicate: LymTerm): LymTerm =
            applyConstant(normalCompletionPost, levels, listOf(error, reply, stateType, predicate))
        if (outcomeCarrier == null) return onReturn(errorType, result, post)
        val outcome = applyConstant(EffectCore.exit, listOf(levels.first()), listOf(outcomeCarrier, result))
        return onReturn(errorType, outcome, onReturn(outcomeCarrier, result, post))
    }

    fun observedPost(result: LymTerm, normal: List<LymTerm>, failed: List<LymTerm>?, outcomeCarrier: LymTerm? = null): LymTerm {
        val returned = postBranch(result, ProofConjunction(normal).type)
        if (failed == null) return normalPost(result, returned, outcomeCarrier)
        val error = outcomeCarrier ?: errorType
        val raised = postBranch(error, ProofConjunction(failed).type)
        val post = applyConstant(exitCondition, levels, listOf(error, result, stateType, returned, raised))
        if (outcomeCarrier == null) return post
        val outcome = applyConstant(EffectCore.exit, listOf(levels.first()), listOf(outcomeCarrier, result))
        return normalPost(outcome, post)
    }

    fun heapAt(state: LymTerm, accessor: LName): LymTerm =
        applyConstant(accessor, listOf(levels.first()), parameters.take(3) + state)

    fun registryAt(state: LymTerm, accessor: (LName) -> LName): LymTerm =
        linkedNormalStateRegistry(parameters.first(), errorType, checkNotNull(linked).table, state, levels.first(), accessor)

    fun virtualSpec(scope: CoreContext, call: VirtualEffectCall, base: LymTerm,
                    admissions: NominalCompletionAdmissions, accessor: (LName) -> LName): VirtualCompletionSpec =
        VirtualCompletionSpec(scope, call, parameters.first(), errorType, checkNotNull(linked).table, base, stateType,
            levels.first(), admissions, accessor)

    fun sameRegistry(registry: LymTerm): LymTerm =
        applyConstant(sameNormalRegistry, listOf(levels.first()), parameters.take(3) + registry)

    fun completed(
        result: LymTerm, program: LymTerm, before: LymTerm, returned: CompletionDemand?,
    ): LymTerm {
        val operands = listOf(result, program, before)
        return if (returned == null && runProof == RunProof.Completion) apply(hasCompletion, operands)
        else apply(runProof.proposition, operands + (returned ?: CompletionDemand.Finish).post(this, result))
    }

    fun readyAt(state: LymTerm, base: LymTerm? = linked?.base): LymTerm {
        val link = linked ?: return LymTerm.Const(truth)
        return applyConstant(linkedGrowth, listOf(levels.first()), listOf(parameters[0], errorType, link.table, checkNotNull(base), state))
    }

    fun readyProof(state: CompletionState): LymTerm =
        if (linked == null) LymTerm.Const(truth.child("intro")) else checkNotNull(state.growth)

    fun readyPredicate(): LymTerm = LymTerm.Lam(stateType, map { it.weaken(1) }.readyAt(bound(0)))

    fun readyPost(result: LymTerm): LymTerm = LymTerm.Lam(exitType(result), map { it.weaken(1) }.readyPredicate())

    fun abstractState(
        scope: CoreContext, prove: (CoreContext, CompletionMachine, CompletionState) -> LymTerm,
    ): LymTerm {
        val ready = map { it.weaken(1) }.readyAt(bound(0))
        val inner = scope.extend("state", stateType).extend("ready", ready)
        val atState = map { it.weaken(2) }
        val state = CompletionState(bound(1), bound(0).takeIf { linked != null })
        return LymTerm.Lam(stateType, LymTerm.Lam(ready, prove(inner, atState, state)))
    }

    fun applyLinked(rule: LName, result: LymTerm, arguments: List<LymTerm>): LymTerm =
        applyLinked(rule, listOf(result), arguments)

    fun applyLinked(rule: LName, types: List<LymTerm>, arguments: List<LymTerm>): LymTerm {
        val link = checkNotNull(linked)
        return applyConstant(rule, listOf(levels.first()),
            listOf(parameters[0], errorType) + types + listOf(link.table, link.base) + arguments)
    }

    fun map(transform: (LymTerm) -> LymTerm): CompletionMachine = copy(parameters = parameters.map(transform),
        linked = linked?.let { it.copy(table = transform(it.table), base = transform(it.base)) })
}

private enum class CompletionEdge(val onFailure: Boolean, val post: LName, val rule: LName, val exitPost: LName, val exitRule: LName) {
    Bind(false, semantics.child("bindCompletionPost"), semantics.child("continueBindCompletion"),
        semantics.child("bindObservedExitCondition"), semantics.child("bindObservedExitPost")),
    Handle(true, semantics.child("handlerCompletionPost"), semantics.child("continueHandlerCompletion"),
        semantics.child("handleObservedExitCondition"), semantics.child("handleObservedExitPost"));

    fun types(input: LymTerm, output: LymTerm): List<LymTerm> = if (onFailure) listOf(output) else listOf(input, output)
}

private val EffectProofStep.Exit.postExit: SirPostExit
    get() = if (raised) SirPostExit.RAISED else SirPostExit.RETURNED

/** Carry the reached continuation and its proof obligation together during case specialization. */
private sealed interface CompletionDemand {
    data object Finish : CompletionDemand
    data class MeasuredField(val model: MeasuredFieldValueModel, val predicate: LymTerm) : CompletionDemand
    data class Observed(
        val owner: LName, val contracts: List<IndexedValue<ReachedHeapPostcondition>>, val heapProjection: LName,
        val returned: ReturnedPosition? = null,
    ) : CompletionDemand {
        fun contractsAt(exit: SirPostExit): List<IndexedValue<ReachedHeapPostcondition>> =
            contracts.filter { it.value.exit == exit }

        private fun clauses(machine: CompletionMachine, exit: SirPostExit): List<LymTerm> =
            completionClauses(machine, heapProjection, contractsAt(exit).map { it.value },
                returned.takeIf { exit == SirPostExit.RETURNED })

        fun exitPost(machine: CompletionMachine, result: LymTerm): LymTerm =
            machine.observedPost(result, clauses(machine, SirPostExit.RETURNED),
                clauses(machine, SirPostExit.RAISED).takeIf { it.isNotEmpty() })

        fun projections(
            machine: CompletionMachine, result: LymTerm, worker: LymTerm, before: LymTerm,
        ): Map<Int, CompletionProjection> {
            val normal = clauses(machine, SirPostExit.RETURNED)
            val failed = clauses(machine, SirPostExit.RAISED)
            if (failed.isEmpty()) return normalProjections(machine, result, worker, before, normal)
            val prior = machine.observedPost(result, normal, failed)
            fun branch(payload: LymTerm, clauses: List<LymTerm>, selected: Int?): LymTerm {
                val joined = ProofConjunction(clauses).type
                val evidence = if (selected == null) LymTerm.Const(truth.child("intro")) else
                    ProofConjunction(clauses.map { it.weaken(1) }).project(selected, bound(0))
                return machine.postBranch(payload, LymTerm.Lam(joined, evidence))
            }
            return buildMap {
                for (exit in SirPostExit.entries) {
                    for ((slot, contract) in contractsAt(exit).withIndex()) {
                        val onReturn = slot.takeIf { exit == SirPostExit.RETURNED }
                        val onRaise = slot.takeIf { exit == SirPostExit.RAISED }
                        val requested = machine.observedPost(result, onReturn?.let { listOf(normal[it]) }.orEmpty(),
                            onRaise?.let { listOf(failed[it]) })
                        val proposition = machine.apply(completionPost, listOf(result, worker, before, requested))
                        put(contract.index, CompletionProjection(proposition) { known ->
                            val convert = applyConstant(mapExitCondition, machine.levels,
                                listOf(machine.errorType, result, machine.stateType, prior, requested,
                                    branch(result, normal, onReturn), branch(machine.errorType, failed, onRaise)))
                            machine.apply(mapCompletionPost, listOf(result, worker, before, prior, requested, known, convert))
                        })
                    }
                }
            }
        }

        private fun normalProjections(
            machine: CompletionMachine, result: LymTerm, worker: LymTerm, before: LymTerm, clauses: List<LymTerm>,
        ): Map<Int, CompletionProjection> {
            val joined = ProofConjunction(clauses).type
            val previous = machine.postBranch(result, joined)
            val assumed = ProofConjunction(clauses.map { it.weaken(1) })
            return contracts.mapIndexed { slot, (index, _) ->
                val requested = machine.postBranch(result, clauses[slot])
                val proposition = machine.apply(completionPost, listOf(result, worker, before, machine.normalPost(result, requested)))
                index to CompletionProjection(proposition) { known ->
                    if (clauses.size == 1) known else {
                        val convert = machine.postBranch(result, LymTerm.Lam(joined, assumed.project(slot, bound(0))))
                        machine.apply(mapNormalCompletionPost, listOf(result, worker, before, previous, requested, known, convert))
                    }
                }
            }.toMap()
        }
    }
    data class ReturnedPosition(val shape: CompletionObjectShape, val heapProjection: LName) : CompletionDemand {
        fun readiness(machine: CompletionMachine, state: LymTerm, value: LymTerm): LymTerm =
            allocationReadiness(machine.parameters.first(), machine.levels.first(), machine.heapAt(state, heapProjection),
                listOf(shape.at(value)), LymTerm.Const(truth))

        fun normalPost(machine: CompletionMachine, result: LymTerm, outcomeCarrier: LymTerm? = null): LymTerm {
            val entered = machine.map { it.weaken(2) }
            val atExit = copy(shape = shape.map { it.weaken(2) })
            val normal = LymTerm.Lam(result, LymTerm.Lam(machine.stateType.weaken(1), atExit.readiness(entered, bound(0), bound(1))))
            return machine.normalPost(result, normal, outcomeCarrier)
        }
    }
    data class PreserveState(val ready: CompletionReadiness?) : CompletionDemand

    data class Iteration(
        val state: LymTerm, val result: LymTerm, val relation: LymTerm, val current: LymTerm, val ready: CompletionReadiness?,
        val invariant: AccessibleIterationInvariant? = null,
    ) : CompletionDemand

    data class MeasuredIteration(
        val state: LymTerm, val result: LymTerm, val measure: LymTerm, val current: LymTerm,
        val invariant: LymTerm, val ready: CompletionReadiness?, val exit: RequiredCompletion,
        val heapInvariant: LoopHeapInvariant? = null,
        val receivers: List<CheckedVirtualJoin> = emptyList(),
    ) : CompletionDemand

    data class Continue(
        val edge: CompletionEdge, val output: LymTerm, val owner: EffectProofCode.Continuations, val next: LymTerm,
        val tail: RequiredCompletion,
    ) : CompletionDemand

    data class EnterCleanup(
        val savedType: LymTerm, val family: LymTerm.Lam, val output: LymTerm, val owner: EffectProofCode.Continuations,
        val cleanup: LymTerm, val resume: LymTerm, val tail: RequiredCompletion,
    ) : CompletionDemand

    data class ResumeCleanup(
        val pending: LymTerm, val output: LymTerm, val owner: EffectProofCode.Continuations, val resume: LymTerm, val tail: RequiredCompletion,
    ) : CompletionDemand

    fun map(transform: (LymTerm) -> LymTerm): CompletionDemand = when (this) {
        Finish -> this
        is MeasuredField -> MeasuredField(model.map(transform), transform(predicate))
        is Observed -> copy(contracts = contracts.map { (index, contract) -> IndexedValue(index, contract.map(transform)) },
            returned = returned?.copy(shape = returned.shape.map(transform)))
        is ReturnedPosition -> copy(shape = shape.map(transform))
        is PreserveState -> PreserveState(ready?.map(transform))
        is Iteration -> Iteration(transform(state), transform(result), transform(relation), transform(current), ready?.map(transform),
            invariant?.map(transform))
        is MeasuredIteration -> MeasuredIteration(transform(state), transform(result), transform(measure), transform(current),
            transform(invariant), ready?.map(transform), exit.map(transform), heapInvariant?.map(transform), receivers.map { it.map(transform) })
        is Continue -> copy(output = transform(output), owner = owner.specialize(transform), next = transform(next), tail = tail.map(transform))
        is EnterCleanup -> copy(savedType = transform(savedType), family = transform(family) as LymTerm.Lam,
            output = transform(output), owner = owner.specialize(transform), cleanup = transform(cleanup), resume = transform(resume),
            tail = tail.map(transform))
        is ResumeCleanup -> copy(pending = transform(pending), output = transform(output), owner = owner.specialize(transform),
            resume = transform(resume), tail = tail.map(transform))
    }

    fun post(machine: CompletionMachine, result: LymTerm): LymTerm = when (this) {
        Finish -> LymTerm.Lam(machine.exitType(result), LymTerm.Lam(machine.stateType.weaken(1), LymTerm.Const(truth)))
        is MeasuredField -> predicate
        is Observed -> exitPost(machine, result)
        is ReturnedPosition -> normalPost(machine, result)
        is PreserveState -> ready?.post(machine, result) ?: machine.readyPost(result)
        is Iteration -> when {
            invariant != null -> applyConstant(accessibleIterationInvariantPost, machine.levels,
                listOf(machine.errorType, machine.stateType, state, this.result, invariant.ready, relation, current, invariant.exit.predicate))
            ready != null -> applyConstant(accessibleIterationPost, machine.levels,
                listOf(machine.errorType, machine.stateType, state, this.result, ready.predicate, relation, current))
            else -> machine.applyLinked(accessibleIterationReady, listOf(state, this.result), listOf(relation, current))
        }
        is MeasuredIteration -> applyConstant(measuredIterationPost, machine.levels,
            listOf(machine.errorType, machine.stateType, state, this.result, measure, current, invariant, exit.predicate))
        is Continue -> machine.apply(machine.runProof.rule(edge.post, edge.exitPost), edge.types(result, output) + listOf(next, tail.predicate))
        is EnterCleanup -> machine.apply(machine.runProof.rule(cleanupCompletionPost, cleanupObservedExitCondition),
            listOf(savedType, family, output, cleanup, resume, tail.predicate))
        is ResumeCleanup -> machine.apply(machine.runProof.rule(CompletionEdge.Bind.post, CompletionEdge.Bind.exitPost),
            listOf(result, output, LymTerm.App(resume, pending), tail.predicate))
    }

    fun at(machine: CompletionMachine, result: LymTerm): RequiredCompletion = RequiredCompletion(this, post(machine, result))

    fun framedReads(
        current: (HeapObservationReader) -> LymTerm?, atRound: (LoopHeapInvariant, LymTerm) -> HeapStatePredicate,
    ): List<HeapObservationReader> = when (this) {
        is Observed -> contracts.flatMap { it.value.framedReads(current) }
        is Continue -> tail.demand.framedReads(current, atRound)
        is EnterCleanup -> tail.demand.framedReads(current, atRound)
        is ResumeCleanup -> tail.demand.framedReads(current, atRound)
        is Iteration -> invariant?.exit?.demand?.framedReads(current, atRound).orEmpty()
        is MeasuredIteration -> exit.demand.framedReads(current, atRound) +
            heapInvariant?.let { atRound(it, this.current).framedReads(current) }.orEmpty()
        else -> emptyList()
    }
}

/** Use the same reached postcondition in the goal, its proof, and any continuation rule. */
private data class RequiredCompletion(val demand: CompletionDemand, val predicate: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm): RequiredCompletion = RequiredCompletion(demand.map(transform), transform(predicate))
}

private data class AccessibleIterationInvariant(
    val ready: LymTerm, val exit: RequiredCompletion, val receivers: List<CheckedVirtualJoin>,
) {
    fun map(transform: (LymTerm) -> LymTerm): AccessibleIterationInvariant =
        AccessibleIterationInvariant(transform(ready), exit.map(transform), receivers.map { it.map(transform) })
}

/** The current round's additional evidence, in the scope of its packet and live state. */
private data class IterationAdmission(val packet: PacketCompletionReadiness, val heap: IterationHeapAdmission?) {
    val conditions = ProofConjunction(listOfNotNull(packet.facts.type, heap?.proposition))
    val proposition: LymTerm get() = conditions.type

    fun predicate(state: LymTerm, live: LymTerm): LymTerm = LymTerm.Lam(state, LymTerm.Lam(live.weaken(1), proposition))
}
private data class IterationHeapAdmission(val proposition: LymTerm, val observed: List<CompletionObjectPlace?>)

private data class RequiredLoopSlot(val spec: VirtualCompletionSpec, val address: LymTerm)

private class PacketCompletionReadiness(private val fixed: LymTerm, val slots: List<RequiredLoopSlot>, private val live: LymTerm) {
    val facts = ProofConjunction(listOf(fixed) + slots.map { it.spec.receipt(it.address, live) })

    fun weaken(count: Int): PacketCompletionReadiness = PacketCompletionReadiness(fixed.weaken(count),
        slots.map { RequiredLoopSlot(it.spec.map { term -> term.weaken(count) }, it.address.weaken(count)) }, live.weaken(count))
}

private data class IterationCompletion(
    val result: LymTerm,
    val code: EffectProofCode,
    val target: RequiredCompletion,
    val frozen: Map<Int, ProofHeapValue>,
    val program: LymTerm = code.computation,
) {
    fun weaken(count: Int): IterationCompletion {
        if (count == 0) return this
        val reached = code.weaken(count)
        return IterationCompletion(result.weaken(count), reached, target.map { it.weaken(count) },
            frozen.mapValues { it.value.map { term -> term.weaken(count) } },
            if (program === code.computation) reached.computation else program.weaken(count))
    }

    fun proposition(machine: CompletionMachine, state: LymTerm): LymTerm =
        machine.apply(machine.runProof.proposition, listOf(result, program, state, target.predicate))
}

private class EffectCompletionProof(
    private val kernel: LymKernel,
    private val heapAccessors: Map<LName, LName> = emptyMap(),
    private val admissions: NominalCompletionAdmissions? = null,
    private val callObjects: Map<LName, CompletionObjectSignature> = emptyMap(),
    private val trackProjectionChanges: Boolean = false,
    private val callPosts: Map<EffectCallInstance, CompletionCallPosts> = emptyMap(),
    private val argumentAccessor: ((LName) -> LName)? = null,
    private val heapLayouts: HeapObservationLayouts? = null,
    private val savePoint: SaveCompletionPoint? = null,
    private val recursiveHypotheses: Map<LName, RecursiveCompletionHypothesis> = emptyMap(),
    private val callbackLaws: Map<Int, CallbackRunLaws> = emptyMap(),
    private val runBuilder: ReturnedRunBuilder? = null,
    private val valueClosures: Set<EffectCallInstance> = emptySet(),
) {
    // Keep an independently checked leaf. As construction unwinds, group the
    // adjacent proof fragments to avoid abstracting the same context at every
    // step. Explicit source assertions always have their own replay evidence.
    private var stepsToPoint = 1

    private fun saveReached(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm, before: CompletionState,
        predicate: LymTerm, proof: LymTerm,
    ): LymTerm {
        if (savePoint is JoinAssertions) return proof
        val save = savePoint ?: return proof
        if (--stepsToPoint > 0) return proof
        stepsToPoint = 8
        val actual = program.openCompletionHead()
        val proposition = machine.apply(machine.runProof.proposition, listOf(result, actual, before.value, predicate))
        return save.save(scope, proposition, true) { proof }
    }

    fun prove(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode, before: CompletionState,
        demand: CompletionDemand,
    ): LymTerm = proveAt(scope, machine, result, code, before, demand.at(machine, result))

    private fun proveAt(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode, before: CompletionState,
        target: RequiredCompletion, saveAtEntry: Boolean = false,
    ): LymTerm {
        val directives = code.proofDirectives()
        // Static checks and heap assertions can justify the same exit. Retain the checked
        // proposition, including its indices, even if the proof infers a convertible type.
        val checked = code.staticFacts()
        val known = if (checked.isEmpty()) before else before.copy(facts = before.facts + checked.map { it.ascribed() })
        val reached = if (directives.isEmpty()) known else followProofDirectives(scope, machine, known, directives)
        return proveStep(scope, machine, result, code, reached, target, saveAtEntry)
    }

    private fun proveStep(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode, before: CompletionState,
        target: RequiredCompletion, saveAtEntry: Boolean,
    ): LymTerm {
        val post = target.predicate
        fun compose(edge: CompletionEdge, input: LymTerm, first: LymTerm, next: LymTerm, step: EffectProofStep.Bind? = null): LymTerm {
            val returned = step?.returned
            if (returned != null) {
                val observed = step.observedDone?.takeIf { it.matches(returned) }
                val reached = if (observed == null) code.resume(next, returned) else code.resumeObserved(next, returned, observed)
                val tail = proveAt(scope, machine, result, reached, before, target,
                    saveAtEntry = step.checkedJoin is CheckedEffectJoin.Packed)
                if (observed != null) {
                    return machine.apply(machine.runProof.rule(bindObservedDoneCompletion, bindObservedDoneExitPost),
                        listOf(observed.data, result, post, observed.predicate,
                        observed.value, observed.witness, observed.continuation, before.value, tail))
                }
                return machine.apply(machine.runProof.rule(bindDoneCompletion, bindKnownDoneExitPost),
                    listOf(input, result, post, returned, next, before.value, tail))
            }
            val singleExitGoal = target.demand == CompletionDemand.Finish || target.demand is CompletionDemand.PreserveState
            if (machine.runProof == RunProof.Completion && edge == CompletionEdge.Bind && step?.checkedJoin != null &&
                code.first(first).checkedSelection() != null &&
                (singleExitGoal || code.hasLaterBranchJoin())) {
                trySharedJoin(scope, machine, result, code, before, target, step)?.let { return it }
            }
            val continuation = CompletionDemand.Continue(edge, result, code.continuations, next, target).at(machine, input)
            val named = step?.invocation as? EffectProofInvocation.Named
            val captured = step?.capturedInvocation
            val capturedNamed = captured?.site as? EffectProofInvocation.Named
            val boundCall = step?.invocation as? EffectProofInvocation.Bound
            val recursive = (step?.invocation ?: captured?.site) as? EffectProofInvocation.Recursive
            val callback = step?.invocation as? EffectProofInvocation.Callback
            val virtual = step?.virtualCall
            val prefix = when {
                step?.loop is EffectProofLoop.Recursive -> {
                    check(machine.runProof == RunProof.Exit)
                    proveUnconstrainedExit(scope, machine, input, first, before, continuation)
                }
                virtual != null -> proveVirtualCall(scope, machine, input, first, virtual, before, continuation)
                named != null -> {
                    val proof = proveCall(scope, machine, input, first, named, before, continuation)
                    if (named.instance != null && named.checked != null) {
                        saveReached(scope, machine, input, first, before, continuation.predicate, proof)
                    } else proof
                }
                capturedNamed != null -> proveCall(scope, machine, captured.reply, captured.call, capturedNamed,
                    before, continuation, capturesFailure = true)
                boundCall != null -> proveBoundCall(scope, machine, input, first, boundCall, before, continuation)
                recursive != null -> proveRecursiveCall(scope, machine, captured?.reply ?: input,
                    captured?.call ?: first, recursive, before, continuation, capturesFailure = captured != null)
                callback != null && callback.parameter in callbackLaws -> proveCallbackExit(scope, machine, input, first, callback,
                    callbackLaws.getValue(checkNotNull(callback.parameter)), before, continuation)
                callback != null && callback.parameter == null && before.returnedValues.any { it.handle == callback.handle } ->
                    proveIssuedValue(scope, machine, input, first, callback, before, continuation)
                callback != null && callback.parameter == null && before.returnedRuns.any { it.handle == callback.handle } ->
                    proveIssuedRun(scope, machine, input, first, callback, before, continuation)
                callback != null && callback.parameter == null && before.reentry == null && before.issuedCallbacks.isEmpty() ->
                    proveLocalCallbackExit(scope, machine, input, first, callback, before, continuation)
                callback != null -> proveMeasuredFieldCall(scope, machine, input, first, callback, before, continuation)
                else -> proveAt(scope, machine, input, code.first(first), before, continuation)
            }
            return machine.apply(machine.runProof.rule(edge.rule, edge.exitRule),
                edge.types(input, result) + listOf(post, first, next, before.value, prefix))
        }
        val checked = if (saveAtEntry && savePoint != null) code.checkedStep() else null
        val proof = when (val step = checked ?: code.step(kernel, scope)) {
            is EffectProofStep.Exit -> proveExit(scope, machine, result, before, step, target)
            is EffectProofStep.Bind -> {
                if (step.methodCreation != null || step.callbackCreation != null || step.callbackAdaptation != null) {
                    proveFactoryCreation(scope, machine, result, code, before, target, step)
                } else {
                    val invocation = step.capturedInvocation?.site ?: step.invocation
                    if (invocation != null && invocation !is EffectProofInvocation.Named && invocation !is EffectProofInvocation.Bound &&
                        !(invocation is EffectProofInvocation.Recursive && invocation.target in recursiveHypotheses) &&
                        !(invocation is EffectProofInvocation.Callback && (invocation.parameter in callbackLaws ||
                            invocation.parameter == null || before.reentry != null || before.issuedCallbacks.isNotEmpty()))) {
                        reject("a call needs a checked termination guarantee at the selected invocation")
                    }
                    when (val loop = step.loop) {
                        is EffectProofLoop.Measured -> proveMeasuredLoop(scope, machine, result, code, before, target, step, loop)
                        is EffectProofLoop.Recursive -> if (machine.runProof == RunProof.Exit) {
                            compose(CompletionEdge.Bind, step.reply, step.first, step.next, step)
                        } else proveAccessibleLoop(scope, machine, result, code, before, target, step, loop)
                        null -> compose(CompletionEdge.Bind, step.reply, step.first, step.next, step)
                    }
                }
            }
            is EffectProofStep.Handle -> compose(CompletionEdge.Handle, result, step.first, step.handler)
            is EffectProofStep.Elimination -> {
                val subject = (step as? EffectProofStep.Selection)?.takeUnless { it.observesSubject }?.subject
                val available = before.branchFacts(kernel, scope, subject)
                proveObservedSelection(kernel, scope, code, step, { selected ->
                    machine.apply(machine.runProof.proposition, listOf(result, selected, before.value, post))
                }, available) { inner, specialize, arm, evidence ->
                    val actual = machine.map(specialize)
                    val reply = specialize(result)
                    val reached = before.inBranch(specialize, available, evidence)
                    proveAt(inner, actual, reply, arm, reached,
                        target.map(specialize), saveAtEntry = true)
                } ?: reject("cannot establish completion for the selected computation")
            }
            is EffectProofStep.Request -> proveRequest(scope, machine, result, code, before, target, step)
            is EffectProofStep.Cleanup -> {
                val entered = CompletionDemand.EnterCleanup(step.protectedType, step.cleanupFamily, result, code.continuations,
                    step.cleanup, step.resume, target)
                val completed = prove(scope, machine, step.protectedType, code.first(step.first), before, entered)
                machine.apply(machine.runProof.rule(continueAfterCleanupCompletion, continueAfterCleanupExitPost),
                    listOf(step.protectedType, step.cleanupFamily, result,
                    step.first, step.cleanup, step.resume, before.value, post, completed))
            }
            null -> reject("cannot establish completion for the entered computation")
        }
        // A named call already has a point for its actual continuation.
        // Its enclosing bind and terminal arms can use that evidence directly.
        if (checked == null || checked is EffectProofStep.Exit ||
            checked is EffectProofStep.Bind && checked.invocation is EffectProofInvocation.Named) return proof
        // Correspondence already opened the actual elimination in this scope.
        val program = if (checked is EffectProofStep.Selection) {
            val (head, operands) = checked.application
            applyConstant(head.name, head.levels, operands)
        } else code.computation
        return saveReached(scope, machine, result, program, before, post, proof)
    }

    private fun proofHeapReader(scope: CoreContext, machine: CompletionMachine, observation: CheckedProofHeapObservation): HeapObservationReader {
        val type = kernel.whnf(scope, kernel.infer(scope, observation.receiver))
        val known = checkNotNull(admissions)
        val layout = known.layoutOf(type) ?: reject("heap proof needs the exact allocation layout of its receiver")
        val world = machine.parameters.first()
        val rank = machine.levels.first()
        val place = known.shape(scope, rank, layout, type).at(observation.receiver)
        return heapObservationReader(kernel, scope, world, rank, observation.receiver, place, observation.projection, checkNotNull(heapLayouts))
    }

    private fun selectProofHeapReader(
        scope: CoreContext, machine: CompletionMachine, field: LymTerm, projections: List<LName>,
    ): HeapObservationReader {
        val layouts = checkNotNull(heapLayouts)
        val rank = machine.levels.first()
        val selected = layouts.select(kernel, scope, SirHeapReceiver.Parameter(0, projections), field)
        val place = layouts.place(kernel, scope, rank, selected)
        return heapObservationReader(kernel, scope, machine.parameters.first(), rank, selected, place, SirHeapProjection.IndexedContents, layouts)
    }

    private fun proofHeapValue(scope: CoreContext, machine: CompletionMachine, state: CompletionState, reader: HeapObservationReader): ProofHeapValue {
        val actual = knownPosition(scope, state, reader.place) ?: reject("heap proof needs its actual receiver in the reached heap")
        val heap = heapAt(machine, state)
        val rank = machine.levels.first()
        val facts by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, state.facts, includeLocalProofs = true) }
        return ProofHeapValue(reader.observe(rank, heap, actual.position),
            reader.afterWrites(kernel, scope, rank, heap, actual, state.projectionChanges) { facts }, reader = reader)
    }

    /** Establish the field equality independently, before choosing a dependent
     * type, address and value. Substituting only the field in an already
     * instantiated assertion would leave its array in the wrong fibre. */
    private fun selectingField(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, field: ProofHeapValue, paths: List<List<LName>>,
    ): ProofHeapValue {
        val update = field.rewrite ?: return field
        // A called postcondition can supply witnesses for the precise exit
        // field. Keep that value to consume its dependent facts directly.
        if (paths.all { path -> knownPosition(scope, state, selectProofHeapReader(scope, machine, field.value, path).place) != null }) {
            return field.copy(rewrite = null)
        }
        kernel.checkTerm(scope, update.proof, CorePrelude.eqType(update.type, field.value, update.value, machine.levels.first().succ()))
        return field.copy(value = update.value, rewrite = null)
    }

    private fun proofHeapValues(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, inputs: List<CheckedProofHeapInput>,
    ): List<ProofHeapValue> = buildList {
        val selectors = inputs.filterIsInstance<CheckedProofHeapInput.Selected>().groupBy({ it.source }, { it.projections })
        for ((slot, input) in inputs.withIndex()) add(when (input) {
            is CheckedProofHeapInput.Frozen -> state.frozen[input.id] ?: reject("heap proof needs the executed frozen observation")
            is CheckedProofHeapInput.Reached -> {
                val field = proofHeapValue(scope, machine, state, proofHeapReader(scope, machine, input.observation))
                selectors[slot]?.let { selectingField(scope, machine, state, field, it) } ?: field
            }
            is CheckedProofHeapInput.Selected -> {
                val field = get(input.source)
                when (inputs[input.source]) {
                    is CheckedProofHeapInput.Frozen -> field.images[input.projections] ?: reject("heap proof needs the frozen array observation")
                    is CheckedProofHeapInput.Reached -> proofHeapValue(scope, machine, state,
                        selectProofHeapReader(scope, machine, field.value, input.projections))
                    is CheckedProofHeapInput.Selected -> reject("heap proof needs the selecting field")
                }
            }
        })
    }

    private fun loopHeapContract(
        scope: CoreContext, machine: CompletionMachine, invariant: LoopHeapInvariant, packet: LymTerm,
    ): HeapStatePredicate {
        val applied = invariant.predicate.at(packet)
        val values = buildList<HeapObservationValue> {
            for (input in applied.inputs) add(when (input) {
                is CheckedProofHeapInput.Frozen -> invariant.frozen[input.id]?.saved()
                    ?: reject("loop invariant needs the executed frozen observation")
                is CheckedProofHeapInput.Reached -> HeapObservationValue.Reached(proofHeapReader(scope, machine, input.observation))
                is CheckedProofHeapInput.Selected -> when (val field = applied.inputs[input.source]) {
                    is CheckedProofHeapInput.Frozen -> invariant.frozen[field.id]?.images?.get(input.projections)?.saved()
                        ?: reject("loop invariant needs the frozen array observation")
                    is CheckedProofHeapInput.Reached -> {
                        val domain = (get(input.source) as HeapObservationValue.Reached).reader.type
                        HeapObservationValue.Selected(input.source, domain, selectProofHeapReader(
                            scope.extend("observed", domain), machine.map { it.weaken(1) }, bound(0), input.projections))
                    }
                    is CheckedProofHeapInput.Selected -> reject("loop invariant needs the selecting field")
                }
            })
        }
        val proposition = applied.predicate.weaken(values.size).applyKnownLambdas(values.indices.reversed().map(::bound))
        return HeapStatePredicate(proposition, emptyList(), values)
    }

    private fun establishInvariant(
        scope: CoreContext, machine: CompletionMachine, invariant: LoopHeapInvariant, packet: LymTerm, state: CompletionState,
    ): HeapStatePredicate.Proof = heapProofPhase("establish the heap invariant") {
        val contract = loopHeapContract(scope, machine, invariant, packet)
        contract.prove(ReachedHeap(kernel, scope, machine.parameters.first(), machine.levels.first(), heapAt(machine, state),
            state.projectionChanges, state.facts) { place ->
            knownPosition(scope, state, place) ?: reject("loop invariant needs the receiver's current heap position")
        })
    }

    /** Opening a dependent array brings its allocation into scope for the entire continuation. */
    private fun openHeapObservations(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, places: List<CompletionObjectPlace?>, evidence: LymTerm,
        proposition: LymTerm, goal: LymTerm, resume: (CoreContext, CompletionMachine, CompletionState, LymTerm) -> LymTerm,
    ): LymTerm {
        fun take(inner: CoreContext, current: CompletionState, slot: Int, fact: LymTerm, statement: LymTerm): LymTerm {
            val extra = inner.size - scope.size
            val actual = machine.map { it.weaken(extra) }
            if (slot == places.size) {
                // The binder telescope already gave the type of this fact.
                // Keep it on the proof so each subsequent search can inspect
                // the type without inferring the whole chain of eliminators.
                val typed = if (fact is LymTerm.BVar) fact else LymTerm.Let(statement, fact, bound(0))
                return resume(inner, actual, current, typed)
            }
            val world = actual.parameters.first()
            val rank = actual.levels.first()
            val heap = heapAt(actual, current)
            val binders = HeapObservationBinders.of(statement)
            // All observations of the same allocation in this heap must
            // use one position. Independent existentials do not give
            // definitionally equal reads, even when the addresses agree.
            val direct = places[slot]
            val frame = current.projectionChanges.lastOrNull() as? CompletedProjectionChange.Framed
            if (direct == null && frame != null) {
                binders.alignSelection(rank, statement, fact, frame)?.let { aligned ->
                    return take(inner, current, slot, aligned, aligned.type)
                }
            }
            val place = direct?.map { it.weaken(extra) } ?: binders.selectedPlace(world, rank, heap)
            val known = knownPosition(inner, current, place)
            if (known != null) {
                return take(inner, current, slot + 1, binders.open(world, rank, heap, known, fact), binders.at(known))
            }
            if (direct != null) reject("heap observation needs its actual current receiver")
            return binders.useSelected(inner, place, rank, fact, goal.weaken(extra)) { entered, position, proofAt, claimAt ->
                val next = current.map { it.weaken(entered.size - inner.size) }
                take(entered, next.copy(objects = next.objects + position), slot + 1, proofAt, claimAt)
            }
        }
        return take(scope, state, 0, evidence, proposition)
    }

    private fun proveHeapAssertion(
        scope: CoreContext, rank: CoreLevel, state: CompletionState, values: List<ProofHeapValue>, assertion: CheckedEffectProofDirective.Assert,
        goal: LymTerm,
    ): LymTerm {
        val args = values.map { it.value }
        val updates = values.mapIndexedNotNull { index, value -> value.rewrite?.let { IndexedValue(index, it) } }
        val proposition = assertion.predicate.predicate
        fun solve(): LymTerm {
            val known = ExitObservationProofs(kernel, scope, state.facts + updates.mapNotNull { it.value.readBack },
                includeLocalProofs = true)
            // An explicit lemma may consume a local fact about the exact
            // frozen reads. Rewriting its inputs first can move the premise
            // away from that fact, especially across a framed call.
            val explicit = assertion.proof as? SirHeapAssertionProof.Explicit
            if (explicit != null && updates.isNotEmpty()) {
                val proofs = explicit.premises.map { known.findProof(it.applyKnownLambdas(args)) }
                if (proofs.all { it != null }) return (args + proofs.filterNotNull()).fold(explicit.term, LymTerm::App)
            }
            val weakened = if (updates.isEmpty()) proposition else proposition.weaken(1)
            return proveWithHeapObservations(rank, args, updates, weakened::applyKnownLambdas) { actual ->
                when (val proof = assertion.proof) {
                    SirHeapAssertionProof.Search -> known.prove(proposition.applyKnownLambdas(actual))
                    SirHeapAssertionProof.Reflexivity -> {
                        val equality = proposition.applyKnownLambdas(actual)
                        val (head, operands) = kernel.whnf(scope, equality).constantApplication()
                            ?: reject("heap reflexivity needs an equality at the reached state")
                        if (head.name != CorePrelude.EQ || operands.size != 3 || head.levels.size != 1) {
                            reject("heap reflexivity needs an equality at the reached state")
                        }
                        val (type, left, right) = operands
                        if (!kernel.isDefEq(scope, type, left, right)) reject("heap reflexivity failed for the actual observations")
                        CorePrelude.eqRefl(type, left, head.levels.single())
                    }
                    is SirHeapAssertionProof.Explicit -> {
                        val proofs = proof.premises.map { premise -> known.prove(premise.applyKnownLambdas(actual)) }
                        // The explicit proof was checked under its formal observation binders.
                        (actual + proofs).fold(proof.term, LymTerm::App)
                    }
                }
            }
        }
        return if (assertion.proof == SirHeapAssertionProof.Search && state.facts.isNotEmpty()) {
            try { solveExitObservation(kernel, scope, goal, state.facts) } catch (_: CoreKernelException) { solve() }
        } else solve()
    }

    /** Heap directives add evidence about the reached state. They introduce no program binder. */
    private fun followProofDirectives(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, directives: List<CheckedEffectProofDirective>,
    ): CompletionState {
        var state = before
        for (directive in directives) {
            when (directive) {
                is CheckedEffectProofDirective.Freeze -> {
                    val reader = proofHeapReader(scope, machine, directive.observation)
                    val reached = proofHeapValue(scope, machine, state, reader)
                    val field = if (directive.images.isEmpty()) reached else selectingField(scope, machine, state, reached, directive.images)
                    val value = if (directive.images.isEmpty()) field else field.copy(images = directive.images.associateWith { projections ->
                        proofHeapValue(scope, machine, state, selectProofHeapReader(scope, machine, field.value, projections))
                    })
                    state = state.copy(frozen = state.frozen + (directive.id to value))
                }
                is CheckedEffectProofDirective.Assert -> {
                    val values = proofHeapValues(scope, machine, state, directive.predicate.inputs)
                    val goal = directive.predicate.predicate.applyKnownLambdas(values.map { it.value })
                    val obligation = directive.invariant?.let {
                        "restore open class invariant '${it.property.spelling}' before observation of ${it.subject}"
                    }
                        ?: if (directive.predicate.inputs.isEmpty()) "prove the assertion at the reached return"
                        else "prove the heap assertion"
                    val prove = { heapProofPhase(obligation) {
                        proveHeapAssertion(scope, machine.levels.first(), state, values, directive, goal)
                    } }
                    // The worker has a separate replay point for each assertion.
                    // An independent exit theorem may also need the same fact,
                    // under its own entry arguments and reached continuation.
                    val fact = savePoint?.save(scope, goal, directive.proof != SirHeapAssertionProof.Search, prove)
                        ?: LymTerm.Let(goal, prove(), bound(0))
                    state = state.copy(facts = state.facts + fact)
                }
            }
        }
        return state
    }

    private fun proveRequest(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Request,
        selected: Pair<LymTerm, LymTerm>? = null, located: ProjectedPosition? = null,
    ): LymTerm {
        val link = machine.linked ?: reject("a heap request needs a checked entry machine")
        val rank = machine.levels.first()
        val levels = listOf(rank)
        val world = machine.parameters.first()
        val heap = heapAt(machine, before)
        val binding = step.virtualBinding
        val measured = before.reentry
        val access = step.field
        val available = measured?.readiness
        fun matches(place: CallbackFieldPlace, field: EffectProofField): Boolean =
            place.key == field.key && kernel.isDefEq(scope, measuredCallbackArgument, place.address, field.receiver) &&
                kernel.isTypeDefEq(scope, place.type, field.type)
        if (machine.runProof == RunProof.Completion && access != null && access.written == null) {
            val known = if (measured != null && available != null && matches(measured.guard.field.place, access)) {
                measured.handle to available
            } else before.issuedCallbacks.lastOrNull { it.readiness != null && matches(it.guard.field.place, access) }
                ?.let { it.handle to checkNotNull(it.readiness) }
            if (known != null) {
                val (handle, ready) = known
                val (_, clauses) = checkNotNull(kernel.whnf(scope, kernel.infer(scope, ready)).constantApplication())
                val held = ProofConjunction(clauses).project(1, ready)
                val tail = proveAt(scope, machine, result, code.afterRequest(step, handle), before, target)
                return applyConstant(linkedKnownNominalReadCompletion, levels,
                    listOf(world, machine.errorType, step.reply, result, link.table, access.receiver, access.key,
                        before.value, handle, held, step.next, target.predicate, tail))
            }
        }
        if (binding != null && selected == null) {
            val receipt = admittedVirtualSlot(scope, before, binding.call, binding.address)
            if (receipt != null) {
                val goal = machine.apply(machine.runProof.proposition,
                    listOf(result, code.computation, before.value, target.predicate))
                val open = applyConstant(withVirtualSlotCompletion, levels, receipt.spec.arguments +
                    listOf(receipt.address, receipt.spec.key, before.value, goal, receipt.receipt))
                val use = (kernel.whnf(scope, kernel.infer(scope, open)) as LymTerm.Pi).domain
                var inner = scope
                var remaining = use
                val binders = listOf("handle", "slot", "complete").map { name ->
                    val binder = kernel.whnf(inner, remaining) as LymTerm.Pi
                    inner = inner.extend(name, binder.domain)
                    remaining = binder.codomain
                    binder.domain
                }
                val shifted = before.map { it.weaken(binders.size) }
                val captured = BoundCompletionSlot(receipt.spec.map { it.weaken(binders.size) },
                    receipt.address.weaken(binders.size), bound(2), bound(0))
                val reached = shifted.copy(virtual = shifted.virtual.copy(bindings = shifted.virtual.bindings + captured))
                val codeAt = code.weaken(binders.size)
                val proof = proveRequest(inner, machine.map { it.weaken(binders.size) }, result.weaken(binders.size), codeAt,
                    reached, target.map { it.weaken(binders.size) }, codeAt.checkedStep() as EffectProofStep.Request,
                    bound(2) to bound(1))
                return LymTerm.App(open, binders.foldRight(proof, LymTerm::Lam))
            }
        }
        val projection = step.projection
        val position = located ?: projection?.allocation(kernel, scope, rank, before.objects)
        if (projection != null && position == null && machine.runProof == RunProof.Exit) {
            // A run through this request has a typed position, even when
            // the caller supplied no allocation witness for termination.
            val open = applyConstant(withProjectedRequestExit, levels,
                listOf(world, machine.errorType, step.reply, result, projection.cellType, link.table,
                    step.operation, step.next, before.value, target.predicate, projection.reference))
            val locate = (kernel.whnf(scope, kernel.infer(scope, open)) as LymTerm.Pi).domain as LymTerm.Pi
            val prefix = LymTerm.App(open, LymTerm.Lam(locate.domain, bound(0)))
            val use = (kernel.whnf(scope, kernel.infer(scope, prefix)) as LymTerm.Pi).domain as LymTerm.Pi
            val inner = scope.extend("position", use.domain)
            val shifted = code.weaken(1)
            val tail = proveRequest(inner, machine.map { it.weaken(1) }, result.weaken(1), shifted,
                before.map { it.weaken(1) }, target.map { it.weaken(1) }, shifted.checkedStep() as EffectProofStep.Request,
                located = ProjectedPosition(projection.receiverAddress.weaken(1), bound(0)))
            return LymTerm.App(prefix, LymTerm.Lam(use.domain, tail))
        }
        val completed = if (binding == null) {
            completeHeapRequest(kernel, scope, world, rank, heap, step, before.objects, trackProjectionChanges,
                heapAccessors::getValue, position)
        } else {
            val (handle, declared) = selected ?: virtualSlotAt(scope, machine, before, binding.call, binding.address)
                .let { (slot, proof) -> slot.handle to proof }
            val key = CorePrelude.textLiteral(binding.call.slot.value)
            val stepProof = applyConstant(virtualSlotReplyStep, levels,
                listOf(world, step.reply, heap, binding.address, key, handle, declared))
            CompletionHeapStep(handle, heap, stepProof, before.objects)
        }
        val after = applyConstant(withEntryHeap, levels,
            listOf(world, machine.errorType, link.table, before.value, completed.heap))
        val change = completed.projectionChange
        val projectionChanges = if (change == null) before.projectionChanges else before.projectionChanges + change
        val readEquality = completed.read?.let { read ->
            val known by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, before.facts, includeLocalProofs = true) }
            read.projection.afterWrites(kernel, scope, rank, heap, read.receiver, before.projectionChanges) {
                known
            }
        }
        val readFact = readEquality?.let { equality ->
            val proposition = CorePrelude.eqType(equality.type, completed.reply, equality.value, rank.succ())
            LymTerm.Let(proposition, equality.proof, bound(0))
        }
        val atomic by lazy(LazyThreadSafetyMode.NONE) {
            applyConstant(entryHeapAtomicStep, levels, listOf(world, machine.errorType, step.reply,
                link.table, step.operation, before.value, completed.reply, completed.heap, completed.evidence))
        }
        val nextMeasure = measured?.let { active ->
            val readiness = if (available == null || access == null) null else {
                active.guard.field.frameReadiness(kernel, scope, active.handle, available, access, before.value, completed.reply, after, atomic)
            }
            val written = (change as? CompletedProjectionChange.Write)?.takeIf { it.nominal != null }
            active.copy(readiness = readiness, writes = active.writes + listOfNotNull(written))
        }
        val issuedCallbacks = before.issuedCallbacks.map { issued ->
            val field = issued.guard.field
            val stored = access?.written
            val ready = if (access != null && stored != null && matches(field.place, access) &&
                kernel.isDefEq(scope, field.place.type, stored, issued.handle)) {
                val place = checkNotNull(field.place.allocation)
                val receiver = findCompletionObject(kernel, scope, place, completed.objects)
                    ?: reject("selected closure write needs its actual captured allocation")
                val held = applyConstant(entryAtomicNominalFieldWritten, levels,
                    listOf(world, machine.errorType, access.type, link.table, access.receiver, access.key, stored,
                        before.value, completed.reply, after, atomic))
                val readyType = field.readiness(issued.handle, after)
                val (_, clauses) = checkNotNull(kernel.whnf(scope, readyType).constantApplication())
                ProofConjunction(clauses).introduce(listOf(receiver.declaration, held))
            } else if (access != null) {
                issued.readiness?.let {
                    field.frameReadiness(kernel, scope, issued.handle, it, access, before.value, completed.reply, after, atomic)
                }
            } else null
            issued.copy(readiness = ready)
        }
        val reached = before.copy(value = after, objects = completed.objects, projectionChanges = projectionChanges,
            reachedHeap = completed.heap, facts = if (readFact == null) before.facts else before.facts + readFact,
            reentry = nextMeasure, issuedCallbacks = issuedCallbacks)
        val directory = if (before.virtual.slots.isNotEmpty() && completed.heap != heap) {
            applyConstant(entryHeapKeepsDescriptions, levels, listOf(world, machine.errorType, step.reply, link.table,
                step.operation, before.value, completed.reply, completed.heap, completed.evidence))
        } else null
        val current = carryRegisteredReceipts(machine, before, reached, directory)
        fun resume(reply: LymTerm) = proveAt(scope, machine, result, code.afterRequest(step, reply), current, target)
        // When the reply can select an address, rewrite the continuation,
        // not just the final proposition. The concrete step still returns
        // exactly the value read from the reached heap.
        val selected = readEquality?.takeIf {
            val type = kernel.whnf(scope, it.type)
            admissions?.layoutOf(type) != null ||
                nominalTypeHead(type)?.name?.let(kernel.environment::lookupInductive) is LRecordClass
        }
        val tail = if (selected == null) resume(completed.reply) else {
            proveWithHeapObservations(rank, listOf(completed.reply), listOf(IndexedValue(0, selected)), { values ->
                machine.map { it.weaken(1) }.apply(machine.runProof.proposition, listOf(result.weaken(1),
                    LymTerm.App(step.next.weaken(1), values.single()), after.weaken(1), target.predicate.weaken(1)))
            }) { values -> resume(values.single()) }
        }
        return applyConstant(machine.runProof.rule(entryHeapRequestCompletion, entryHeapRequestExitPost), levels,
            listOf(world, machine.errorType, step.reply, result,
            link.table, step.operation, step.next, before.value, completed.reply, completed.heap, target.predicate,
            completed.evidence, tail))
    }

    private fun heapAt(machine: CompletionMachine, state: LymTerm): LymTerm =
        machine.heapAt(state, heapAccessors.getValue(liveHeapProjection))

    private fun heapAt(machine: CompletionMachine, state: CompletionState): LymTerm =
        state.reachedHeap ?: heapAt(machine, state.value)

    private fun carryRegisteredReceipts(
        machine: CompletionMachine, before: CompletionState, after: CompletionState,
        directory: LymTerm? = null, growth: LymTerm? = null,
    ): CompletionState {
        if (!before.needsCallGrowth) return after
        val levels = listOf(machine.levels.first())
        val base = growth?.let { machine.registryAt(after.value, heapAccessors::getValue) }
        val returned = if (growth == null) before.returnedRuns else
            before.returnedRuns.map { it.carry(checkNotNull(base), growth) }
        val values = if (growth == null || before.returnedValues.isEmpty()) before.returnedValues else {
            val previous = machine.registryAt(before.value, heapAccessors::getValue)
            before.returnedValues.map { it.carry(machine.parameters.take(3), levels.first(), previous, checkNotNull(base), growth) }
        }
        if (!before.hasVirtualReceipts) return after.copy(returnedRuns = returned, returnedValues = values)
        val slots = before.virtual.slots.map { slot ->
            val spec = slot.spec
            val held = if (directory == null) slot.receipt else
                applyConstant(retainVirtualSlotCompletion, levels,
                    spec.arguments + listOf(slot.address, spec.key, before.value, after.value, directory, slot.receipt))
            if (growth == null) slot.copy(receipt = held) else {
                val nextBase = checkNotNull(base)
                val moved = applyConstant(virtualSlotCompletionAfterGrowth, levels,
                    spec.arguments + listOf(nextBase, slot.address, spec.key, after.value, growth, held))
                slot.copy(spec = spec.atBase(nextBase), receipt = moved)
            }
        }
        val bindings = if (growth == null) before.virtual.bindings else before.virtual.bindings.map { bound ->
            val nextBase = checkNotNull(base)
            val moved = applyConstant(virtualHandleCompletionAfterGrowth, levels,
                bound.spec.arguments + listOf(nextBase, bound.address, bound.handle, growth, bound.law))
            bound.copy(spec = bound.spec.atBase(nextBase), law = moved)
        }
        return after.copy(virtual = CompletionVirtualReceipts(slots, bindings), returnedRuns = returned, returnedValues = values)
    }

    /** A region carries the positions, root slots and captured handles established at its entry. */
    private fun stateReadiness(machine: CompletionMachine, before: CompletionState): CompletionReadiness? {
        val base = machine.linked?.base ?: return null
        val objects = before.objects.map { RetainedCompletionObject(it.place, it.slots) }
        val virtual = before.virtual
        if (objects.isEmpty() && virtual.isEmpty) return CompletionReadiness(machine.readyPredicate(), base, objects, virtual)
        val entered = machine.map { it.weaken(1) }
        val state = bound(0)
        val atState = virtual.map { it.weaken(1) }.atState(entered, state)
        val tail = readinessConjunction(entered, state, base.weaken(1), atState).type
        val ready = allocationReadiness(entered.parameters.first(), entered.levels.first(), heapAt(entered, state),
            objects.map { it.place.map { term -> term.weaken(1) } }, tail)
        return CompletionReadiness(LymTerm.Lam(machine.stateType, ready), base, objects, virtual)
    }

    private fun CompletionVirtualReceipts.atState(machine: CompletionMachine, state: LymTerm): CompletionVirtualReceipts =
        if (isEmpty) this else atRegistry(machine.registryAt(state, heapAccessors::getValue))

    private fun readinessConjunction(
        machine: CompletionMachine, state: LymTerm, base: LymTerm, virtualAtState: CompletionVirtualReceipts,
    ): ProofConjunction = ProofConjunction(virtualAtState.propositions(state) + machine.readyAt(state, base))

    private fun stateReadyProof(scope: CoreContext, machine: CompletionMachine, state: CompletionState, ready: CompletionReadiness?): LymTerm {
        if (ready == null) return machine.readyProof(state)
        val growth = growthFor(scope, machine, state, ready.base)
        if (!ready.needsOpening) return growth
        val atState = ready.virtual.atState(machine, state.value)
        val tail = readinessConjunction(machine, state.value, ready.base, atState)
        val evidence = tail.introduce(ready.virtual.proofsFrom(state.virtual) + growth)
        return allocationReadinessProof(machine.parameters.first(), machine.levels.first(), heapAt(machine, state),
            state.objects.take(ready.objects.size), tail.type, evidence)
    }

    private fun packetReadiness(
        scope: CoreContext, machine: CompletionMachine, ready: CompletionReadiness?,
        packet: LymTerm, live: LymTerm, receivers: List<CheckedVirtualJoin>,
    ): PacketCompletionReadiness {
        val fixed = ready?.predicate?.applyKnownLambdas(listOf(live)) ?: machine.readyAt(live)
        val slots = if (receivers.isEmpty()) emptyList() else {
            val base = machine.registryAt(live, heapAccessors::getValue)
            val specs = receivers.flatMap { it.slots }.distinct().associateWith { call ->
                machine.virtualSpec(scope, call, base, checkNotNull(admissions), checkNotNull(argumentAccessor))
            }
            receivers.flatMap { receiver ->
                val value = receiver.receiver.applyKnownLambdas(listOf(packet))
                receiver.slots.map { call -> RequiredLoopSlot(specs.getValue(call), LymTerm.App(call.receiverAddress, value)) }
            }
        }
        return PacketCompletionReadiness(fixed, slots, live)
    }

    private fun packetReadyProof(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, ready: CompletionReadiness?,
        packet: LymTerm, receivers: List<CheckedVirtualJoin>,
    ): Pair<LymTerm, LymTerm> {
        val actual = packetReadiness(scope, machine, ready, packet, before.value, receivers)
        val fixed = stateReadyProof(scope, machine, before, ready)
        val receipts = actual.slots.map { slot ->
            val call = slot.spec.call
            admittedVirtualSlot(scope, before, call, slot.address)?.receipt
                ?: localVirtualCompletionReceipt(scope, machine, before, call, slot.address)
        }
        return actual.facts.type to actual.facts.introduce(listOf(fixed) + receipts)
    }

    private fun iterationAdmission(
        scope: CoreContext, machine: CompletionMachine, state: LymTerm, ready: CompletionReadiness?,
        receivers: List<CheckedVirtualJoin>, heap: LoopHeapInvariant? = null,
    ): IterationAdmission {
        val entered = scope.extend("current", state).extend("state", machine.stateType.weaken(1))
        val actual = machine.map { it.weaken(2) }
        val packet = packetReadiness(entered, actual, ready?.map { it.weaken(2) }, bound(1), bound(0),
            receivers.map { it.map { term -> term.weaken(2) } })
        val observed = heap?.let { source ->
            val contract = loopHeapContract(entered, actual, source.map { it.weaken(2) }, bound(1))
            val holds = contract.atHeap(actual.parameters.first(), actual.levels.first(), heapAt(actual, bound(0)))
            IterationHeapAdmission(holds, contract.observedPlaces)
        }
        return IterationAdmission(packet, observed)
    }

    private fun openReadiness(
        scope: CoreContext, machine: CompletionMachine, state: LymTerm, ready: CompletionReadiness?, evidence: LymTerm, goal: LymTerm,
        prove: (CoreContext, CompletionMachine, CompletionState) -> LymTerm,
    ): LymTerm {
        if (ready == null) return prove(scope, machine, CompletionState(state, evidence.takeIf { machine.linked != null }))
        val atState = ready.virtual.atState(machine, state)
        val tail = readinessConjunction(machine, state, ready.base, atState)
        return useAllocationReadiness(scope, machine.parameters.first(), machine.levels.first(), heapAt(machine, state),
            ready.objects.map { it.place }, tail.type, evidence, goal) { opened, present, retained ->
            val added = opened.size - scope.size
            val shift = { term: LymTerm -> term.weaken(added) }
            val reached = machine.map(shift)
            val actual = shift(state)
            val virtualAtExit = atState.map(shift)
            val claims = if (atState.isEmpty) listOf(retained) else tail.map(shift).projections(retained)
            val objects = present.mapIndexed { index, located ->
                located.copy(slots = ready.objects[index].slots.map { it.copy(handle = shift(it.handle)) })
            }
            prove(opened, reached, CompletionState(actual, claims.last(), objects = objects,
                virtual = virtualAtExit.withProofs(claims)))
        }
    }

    private fun abstractReadyState(
        scope: CoreContext, machine: CompletionMachine, ready: CompletionReadiness?,
        goal: (CoreContext, CompletionMachine, LymTerm) -> LymTerm,
        prove: (CoreContext, CompletionMachine, CompletionState) -> LymTerm,
    ): LymTerm {
        if (ready == null || !ready.needsOpening) return machine.abstractState(scope, prove)
        val admission = ready.predicate.weaken(1).applyKnownLambdas(listOf(bound(0)))
        val entry = scope.extend("state", machine.stateType).extend("ready", admission)
        val actual = machine.map { it.weaken(2) }
        val state = bound(1)
        val proof = openReadiness(entry, actual, state, ready.map { it.weaken(2) }, bound(0), goal(entry, actual, state), prove)
        return LymTerm.Lam(machine.stateType, LymTerm.Lam(admission, proof))
    }

    private fun completeIteration(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        ready: CompletionReadiness?, demand: CompletionDemand,
        frozen: Map<Int, ProofHeapValue> = emptyMap(),
        roundAdmission: IterationAdmission? = null,
    ): LymTerm {
        val required = demand.at(machine, result)
        if (roundAdmission == null) {
            val round = IterationCompletion(result, code, required, frozen)
            return abstractReadyState(scope, machine, ready, goal = { inner, actual, state ->
                val added = inner.size - scope.size
                actual.apply(actual.runProof.proposition, listOf(result.weaken(added), code.computation.weaken(added), state,
                    required.predicate.weaken(added)))
            }) { inner, actual, state ->
                proveIterationAt(inner, actual, round.weaken(inner.size - scope.size), state)
            }
        }
        val heapAdmission = roundAdmission.heap
        val selected = if (heapAdmission == null) code else selectedIterationEntry(scope, code)
        val program = if (selected === code) code.computation else selected.computation.openCompletionHead()
        val round = IterationCompletion(result, selected, required, frozen, program).weaken(2)
        val admission = roundAdmission.proposition
        val entry = scope.extend("state", machine.stateType).extend("loopReady", admission)
        val actual = machine.map { it.weaken(2) }
        val state = bound(1)
        val fixed = ready?.map { it.weaken(2) }
        val packet = roundAdmission.packet.weaken(1)
        val claim = heapAdmission?.proposition?.weaken(1)
        val pieces = roundAdmission.conditions.map { it.weaken(1) }.projections(bound(0))
        val evidence = packet.facts.projections(pieces.first())
        val conclusion = round.proposition(actual, state)
        val proof = openReadiness(entry, actual, state, fixed, evidence.first(), conclusion) {
            opened, reached, openedState ->
            val added = opened.size - entry.size
            val slots = packet.slots.mapIndexed { index, slot ->
                CompletionVirtualSlot(slot.spec.map { it.weaken(added) }, slot.address.weaken(added), evidence[index + 1].weaken(added))
            }
            val before = openedState.copy(virtual = openedState.virtual.copy(slots = openedState.virtual.slots + slots))
            if (heapAdmission == null) proveIterationAt(opened, reached, round.weaken(added), before) else {
                val observed = before.copy(reachedHeap = heapAt(actual, state).weaken(added))
                heapProofPhase("open the heap invariant") {
                    val places = heapAdmission.observed.map { it?.map { term -> term.weaken(1 + added) } }
                    openHeapObservations(opened, reached, observed, places, pieces.last().weaken(added), checkNotNull(claim).weaken(added),
                        conclusion.weaken(added)) { inner, current, at, fact ->
                        proveIterationAt(inner, current, round.weaken(inner.size - entry.size), at.copy(facts = listOf(fact)))
                    }
                }
            }
        }
        val checkedStep = if (selected === code) proof else
            completionForActualStep(actual, round, state, code.computation.weaken(2), proof)
        return LymTerm.Lam(machine.stateType, LymTerm.Lam(admission, checkedStep))
    }

    private fun proveIterationAt(
        scope: CoreContext, machine: CompletionMachine, round: IterationCompletion, before: CompletionState,
    ): LymTerm = proveAt(scope, machine, round.result, round.code, before.copy(frozen = round.frozen), round.target)

    private fun selectedIterationEntry(scope: CoreContext, code: EffectProofCode): EffectProofCode {
        var reached = code
        while (reached.proofDirectives().isEmpty() && reached.staticFacts().isEmpty()) {
            val selection = reached.checkedSelection() ?: break
            val (case, fields) = selection.knownConstructor(kernel, scope) ?: break
            reached = reached.selectUnder(case, 0, fields)
        }
        return reached
    }

    /** Check the known selection against the actual step once, outside the opened heap witnesses. */
    private fun completionForActualStep(
        machine: CompletionMachine, round: IterationCompletion, before: LymTerm, actual: LymTerm, proof: LymTerm,
    ): LymTerm {
        val rank = machine.levels.first()
        val type = applyConstant(EffectCore.computation, listOf(rank), listOf(machine.parameters.first(), machine.errorType, round.result))
        val family = LymTerm.Lam(type, machine.map { it.weaken(1) }.apply(machine.runProof.proposition,
            listOf(round.result.weaken(1), bound(0), before.weaken(1), round.target.predicate.weaken(1))))
        val sort = rank.succ().succ()
        val identity = CorePrelude.eqRefl(type, round.program, sort)
        return applyConstant(proofTransport, listOf(sort, level(0)), listOf(type, family, round.program, actual, identity, proof))
    }

    private fun proveMeasuredLoop(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind, loop: EffectProofLoop.Measured,
    ): LymTerm {
        val ready = stateReadiness(machine, before)
        val receivers = terminatingLoopReceivers(machine, code, before)
        if (trackProjectionChanges || machine.runProof == RunProof.Exit || receivers != null) {
            return proveMeasuredLoopPost(scope, machine, result, code, before, target, step, loop, ready, receivers?.header.orEmpty())
        }
        val each = code.proveIteration(scope, loop, step.reply) { inner, action, iteration ->
            val atRound = ready?.map { it.weaken(1) }
            completeIteration(inner, machine.map { it.weaken(1) }, action, iteration,
                atRound, CompletionDemand.PreserveState(atRound))
        }
        val completed = machine.apply(measuredCompletion, listOf(loop.state, step.reply, loop.measure, loop.step,
            ready?.predicate ?: machine.readyPredicate(), each, loop.initial, before.value, stateReadyProof(scope, machine, before, ready)))
        return resumeCompletedPrefix(scope, machine, result, code, before, target, step, ready) { completed }
    }

    private fun terminatingLoopReceivers(
        machine: CompletionMachine, code: EffectProofCode, before: CompletionState,
    ): CheckedLoopVirtualReceivers? {
        if (machine.runProof != RunProof.Completion || (!before.hasVirtualReceipts && before.objects.none { it.slots.isNotEmpty() })) return null
        val receivers = code.virtualLoopReceivers({ it.contract.guarantees.terminating }) { type ->
            machine.linked?.registry?.nominalCallsOn(type).orEmpty()
        } ?: return null
        fun terminating(joins: List<CheckedVirtualJoin>): List<CheckedVirtualJoin> = joins.mapNotNull { receiver ->
            val slots = receiver.slots.filter { it.contract.guarantees.terminating }
            receiver.copy(slots = slots).takeIf { slots.isNotEmpty() }
        }
        return CheckedLoopVirtualReceivers(terminating(receivers.header), terminating(receivers.exit))
            .takeIf { it.header.isNotEmpty() || it.exit.isNotEmpty() }
    }

    private fun proveMeasuredLoopPost(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind, loop: EffectProofLoop.Measured,
        ready: CompletionReadiness?, receivers: List<CheckedVirtualJoin>,
    ): LymTerm {
        val continuation = CompletionDemand.Continue(CompletionEdge.Bind, result, code.continuations, step.next, target)
            .at(machine, step.reply)
        val heap = loop.heapInvariant?.let { LoopHeapInvariant(it, before.frozen) }
        val readyPredicate = ready?.predicate ?: machine.readyPredicate()
        val admission = if (heap == null && receivers.isEmpty()) null else heapProofPhase("prepare the heap invariant") {
            iterationAdmission(scope, machine, loop.state, ready, receivers, heap)
        }
        val invariant = admission?.predicate(loop.state, machine.stateType) ?: LymTerm.Lam(loop.state, readyPredicate.weaken(1))
        val exit = continuation.predicate
        val each = code.proveIteration(scope, loop, step.reply) { inner, action, iteration ->
            val atRound = ready?.map { it.weaken(1) }
            val round = CompletionDemand.MeasuredIteration(loop.state.weaken(1), step.reply.weaken(1),
                loop.measure.weaken(1), bound(0), invariant.weaken(1), atRound, continuation.map { it.weaken(1) },
                heap?.map { it.weaken(1) }, receivers.map { it.map { term -> term.weaken(1) } })
            completeIteration(inner, machine.map { it.weaken(1) }, action, iteration,
                atRound, round,
                before.frozen.mapValues { it.value.map { term -> term.weaken(1) } }, admission)
        }
        val (readyAt, initialReady) = packetReadyProof(scope, machine, before, ready, loop.initial, receivers)
        val initial = if (heap == null) initialReady else {
            val holds = establishInvariant(scope, machine, heap, loop.initial, before)
            ProofConjunction(listOf(readyAt, holds.proposition)).introduce(listOf(initialReady, holds.evidence))
        }
        val prefix = machine.apply(machine.runProof.rule(measuredStateCompletion, measuredStateExitPost),
            listOf(loop.state, step.reply, loop.measure, loop.step, invariant, exit, each, loop.initial, before.value, initial))
        return machine.apply(machine.runProof.rule(CompletionEdge.Bind.rule, CompletionEdge.Bind.exitRule),
            listOf(step.reply, result, target.predicate, step.first, step.next, before.value, prefix))
    }

    private fun proveAccessibleLoop(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind, loop: EffectProofLoop.Recursive,
    ): LymTerm {
        val accessibility = loop.accessibility ?: if (!loop.hasBackEdge) singleRoundAccessibility(loop.state, loop.initial, loop.universe)
            else reject("a loop needs a checked termination proof for its actual iterations")
        val linked = checkNotNull(machine.linked)
        val (deployed, selected) = checkNotNull(linked.registry).recursiveLoop(scope, loop.ordinal)
        val rounds = deployed.rounds(loop.state, step.reply, loop.captures, linked.base, selected)
        val ready = stateReadiness(machine, before)
        val receivers = terminatingLoopReceivers(machine, code, before)
        if (receivers != null) {
            return proveAccessibleLoopPost(scope, machine, result, code, before, target, step, loop, accessibility, rounds, ready,
                receivers.header)
        }
        val atRound = ready?.map { it.weaken(1) }
        val goal = CompletionDemand.Iteration(loop.state.weaken(1), step.reply.weaken(1), accessibility.relation.weaken(1), bound(0), atRound)
        val each = code.proveRecursiveIteration(scope, loop, step.reply, rounds.step) { inner, action, iteration ->
            completeIteration(inner, machine.map { it.weaken(1) }, action, iteration,
                atRound, goal)
        }
        val growth = abstractReadyState(scope, machine, ready,
            goal = { _, actual, state -> actual.readyAt(state) }
        ) { _, actual, state -> actual.readyProof(state) }
        val completed = machine.applyLinked(recursiveLoopCompletion, listOf(loop.state, step.reply),
            listOf(rounds.call, rounds.step, rounds.again, rounds.stable, rounds.enter, accessibility.relation,
                ready?.predicate ?: machine.readyPredicate(), growth, each, loop.initial, before.value,
                stateReadyProof(scope, machine, before, ready), accessibility.initial))
        return resumeCompletedPrefix(scope, machine, result, code, before, target, step, ready) { completed }
    }

    private fun proveAccessibleLoopPost(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind, loop: EffectProofLoop.Recursive,
        accessibility: CheckedLoopAccessibility, rounds: LinkedLoopRounds, ready: CompletionReadiness?, receivers: List<CheckedVirtualJoin>,
    ): LymTerm {
        val continuation = CompletionDemand.Continue(CompletionEdge.Bind, result, code.continuations, step.next, target)
            .at(machine, step.reply)
        val admission = iterationAdmission(scope, machine, loop.state, ready, receivers)
        val invariant = AccessibleIterationInvariant(admission.predicate(loop.state, machine.stateType), continuation, receivers)
        val each = code.proveRecursiveIteration(scope, loop, step.reply, rounds.step) { inner, action, iteration ->
            val atRound = ready?.map { it.weaken(1) }
            val goal = CompletionDemand.Iteration(loop.state.weaken(1), step.reply.weaken(1), accessibility.relation.weaken(1), bound(0),
                atRound, invariant.map { it.weaken(1) })
            completeIteration(inner, machine.map { it.weaken(1) }, action, iteration, atRound, goal,
                before.frozen.mapValues { it.value.map { term -> term.weaken(1) } }, admission)
        }
        val fixedGrowth = abstractReadyState(scope, machine, ready,
            goal = { _, actual, state -> actual.readyAt(state) }
        ) { _, actual, state -> actual.readyProof(state) }
        val heldPacket = admission.conditions.map { it.weaken(1) }.project(0, bound(0))
        val fixed = admission.packet.facts.map { it.weaken(1) }.project(0, heldPacket)
        val growth = LymTerm.Lam(loop.state, LymTerm.Lam(machine.stateType.weaken(1), LymTerm.Lam(admission.proposition,
            fixedGrowth.weaken(3).applyKnownLambdas(listOf(bound(1), fixed)))))
        val (_, initial) = packetReadyProof(scope, machine, before, ready, loop.initial, receivers)
        val prefix = machine.applyLinked(recursiveLoopInvariantCompletion, listOf(loop.state, step.reply),
            listOf(rounds.call, rounds.step, rounds.again, rounds.stable, rounds.enter, accessibility.relation, invariant.ready,
                growth, continuation.predicate, each, loop.initial, before.value, initial, accessibility.initial))
        return machine.apply(CompletionEdge.Bind.rule,
            listOf(step.reply, result, target.predicate, step.first, step.next, before.value, prefix))
    }

    /** Prove the suffix once for every actual reply and state satisfying the prefix guarantee.
     * With a stronger exit goal and no further branch, use the two precise paths directly. */
    private fun trySharedJoin(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind,
    ): LymTerm? {
        val points = JoinAssertions(savePoint, kernel)
        val trial = EffectCompletionProof(kernel, heapAccessors, admissions, callObjects, trackProjectionChanges,
            callPosts, argumentAccessor, heapLayouts, points, recursiveHypotheses, callbackLaws, runBuilder, valueClosures)
        val ready = stateReadiness(machine, before)
        val joined = try {
            val proof = trial.resumeCompletedPrefix(scope, machine, result, code, before, target, step, ready) {
                trial.prove(scope, machine, step.reply, code.first(step.first), before, CompletionDemand.PreserveState(ready))
            }
            if (savePoint !is JoinAssertions) {
                val statement = machine.apply(completionPost, listOf(result, code.computation, before.value, target.predicate))
                kernel.checkTerm(scope, proof, statement)
            }
            proof
        } catch (_: CoreKernelException) {
            return null
        } catch (_: EffectPostconditionException) {
            return null
        }
        points.publish()
        return joined
    }

    private fun resumeCompletedPrefix(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind, ready: CompletionReadiness?,
        completed: () -> LymTerm,
    ): LymTerm {
        val continuation = CompletionDemand.Continue(CompletionEdge.Bind, result, code.continuations, step.next, target)
            .at(machine, step.reply)
        fun resume(payload: LymTerm, raised: Boolean): LymTerm {
            val exitScope = scope.extend("exitValue", payload)
            return LymTerm.Lam(payload, abstractReadyState(exitScope, machine.map { it.weaken(1) }, ready?.map { it.weaken(1) },
                goal = { inner, actual, state ->
                    val added = inner.size - scope.size
                    val reply = step.reply.weaken(added)
                    val exit = actual.exit(reply, EffectProofStep.Exit(bound(added - 1), raised))
                    LymTerm.App(LymTerm.App(continuation.predicate.weaken(added), exit), state)
                }
            ) { inner, actual, state ->
                val added = inner.size - scope.size
                val reached = state.copy(facts = before.facts.map { it.weaken(added) },
                    frozen = before.frozen.mapValues { it.value.map { term -> term.weaken(added) } })
                finish(inner, actual, reached, EffectProofStep.Exit(bound(added - 1), raised), continuation.demand.map { it.weaken(added) })
            })
        }
        val continued = resume(step.reply, raised = false)
        val failed = resume(machine.errorType, raised = true)
        return machine.apply(bindCompletionWithPost, listOf(step.reply, result, ready?.post(machine, step.reply) ?: machine.readyPost(step.reply),
            target.predicate, step.first, step.next, before.value, completed(), continued, failed))
    }

    private fun growthFor(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, from: LymTerm? = null,
    ): LymTerm {
        val growth = checkNotNull(state.growth)
        val link = checkNotNull(machine.linked)
        if (from == link.base) return growth
        val registry = checkNotNull(link.registry)
        val system = machine.parameters.first()
        val actual = linkedNormalStateRegistry(system, machine.errorType, link.table, state.value, machine.levels.first(),
            heapAccessors::getValue)
        return if (from == null) registry.growthAt(scope, system, machine.errorType, actual, growth)
            else registry.growthAt(scope, system, machine.errorType, actual, growth, from)
    }

    private fun proveFactoryCreation(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, code: EffectProofCode,
        before: CompletionState, target: RequiredCompletion, step: EffectProofStep.Bind,
    ): LymTerm {
        val link = checkNotNull(machine.linked)
        val registry = checkNotNull(link.registry)
        val system = machine.parameters.first()
        val growth = checkNotNull(before.growth)
        val method = step.methodCreation
        val premises = if (machine.runProof == RunProof.Completion) {
            val scopedLaw = if (method == null) registry.callbackCreationCompletion(scope, step)
                else registry.factoryCreationCompletion(scope, method)
            val grew = machine.map { it.weaken(1) }.readyAt(bound(0))
            val entered = scope.extend("entry", machine.stateType).extend("grew", grew)
            val atEntry = machine.map { it.weaken(2) }
            val entry = CompletionState(bound(1), bound(0))
            val creationLaw = LymTerm.Lam(machine.stateType, LymTerm.Lam(grew,
                LymTerm.App(LymTerm.App(scopedLaw.weaken(2), entry.value), growthFor(entered, atEntry, entry))))
            listOf(creationLaw, target.predicate)
        } else listOf(target.predicate)
        val tail = FactoryProofContinuation.Observing(before.value, growth) { inner, continuation, issued, delta ->
            val added = inner.size - scope.size
            val shifted = machine.map { it.weaken(added) }
            val issuedBase = issued.baseAt(inner)
            val atIssued = shifted.copy(linked = CompletionLink(issued, link.table.weaken(added), issuedBase))
            val indices = shifted.parameters.take(3)
            val heap = heapAt(machine, before).weaken(added)
            val after = applyConstant(liveState.child("intro"), listOf(machine.levels.first()), indices + listOf(issuedBase, heap))
            val grown = applyConstant(sameNormalRegistry, listOf(machine.levels.first()), indices + issuedBase)
            val entered = before.map { it.weaken(added) }
            val state = carryRegisteredReceipts(atIssued, entered, entered.copy(value = after, growth = grown), growth = delta)
            proveAt(inner, atIssued, result.weaken(added), continuation, state, target.map { it.weaken(added) }, saveAtEntry = true)
        }
        if (method == null) {
            val rule = machine.runProof.rule(bindCallbackCompletion, bindCallbackExit)
            return registry.bindCallbackRun(kernel, scope, system, machine.errorType, result, code, step, rule, premises, tail)
        }
        val rule = machine.runProof.rule(bindFactoryCompletion, bindFactoryExit)
        return registry.bindFactory(kernel, scope, system, machine.errorType, code, step, method, rule,
            listOf(system, machine.errorType, result, link.table, link.base), premises, tail)
    }

    private fun callPositions(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, target: LName, arguments: List<LymTerm>,
    ): Map<SirHeapReceiver.Parameter, CompletionObject> {
        return callPositions(scope, machine, before, target.value, arguments, callObjects[target]?.entries.orEmpty())
    }

    private inline fun callPositions(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, target: String,
        arguments: List<LymTerm>, positions: Map<SirHeapReceiver.Parameter, CheckedNominalClass>, unavailable: (String) -> Nothing = { reject(it) },
    ): Map<SirHeapReceiver.Parameter, CompletionObject> {
        if (positions.isEmpty()) return emptyMap()
        val places = checkNotNull(admissions).places(scope, machine.levels.first(), positions, arguments)
        return positions.keys.zip(places.map { required ->
            knownPosition(scope, before, required)
                ?: unavailable("selected call to '$target' needs the actual nominal argument's current heap position")
        }).toMap()
    }

    private fun callReadiness(
        machine: CompletionMachine, before: CompletionState, known: Map<SirHeapReceiver.Parameter, CompletionObject>,
    ): List<LymTerm> = if (known.isEmpty()) emptyList() else listOf(allocationReadinessProof(machine.parameters.first(),
        machine.levels.first(), heapAt(machine, before), known.values.toList(), LymTerm.Const(truth), LymTerm.Const(truth.child("intro"))))

    /** Without a position for an entry selection the call law is
     * unavailable. A partial exit proof may proceed with no observation. */
    private fun enterCall(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, known: Map<SirHeapReceiver.Parameter, CompletionObject>,
        post: CompletionCallPosts?, arguments: EffectCallPacketArguments, law: LymTerm, values: List<LymTerm> = arguments.values,
    ): LymTerm? {
        if (post == null) return callReadiness(machine, before, known).fold(law, LymTerm::App)
        val admitted = known.values.fold(law) { current, at -> LymTerm.App(LymTerm.App(current, at.position), at.declaration) }
        return post.entry.apply(kernel, scope, machine.parameters.first(), machine.levels.first(), heapAt(machine, before.value),
            values, arguments.observations, known, before.projectionChanges, before.facts, before.objects, post.claims, admitted)
            ?: if (machine.runProof == RunProof.Exit) null else
                reject("selected call needs the current heap position of the reference in its entry field")
    }

    private fun callOpenFields(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, target: LName, arguments: List<LymTerm>,
    ): List<LymTerm> {
        val entries = callObjects[target]?.openEntries.orEmpty()
        if (entries.isEmpty()) return emptyList()
        val world = machine.parameters.first()
        val rank = machine.levels.first()
        val heap = heapAt(machine, before)
        return checkNotNull(admissions).openFields(scope, entries, arguments).map { field ->
            val known = field.find(kernel, scope, before.objects)
                ?: reject("selected call to '$target' needs the actual nominal field's current heap position")
            field.witness(world, rank, heap, known)
        }
    }

    private fun callResultPosition(
        scope: CoreContext, machine: CompletionMachine, layout: CheckedNominalClass, result: LymTerm,
    ): CompletionDemand.ReturnedPosition = CompletionDemand.ReturnedPosition(
        checkNotNull(admissions).shape(scope, machine.levels.first(), layout, result), heapAccessors.getValue(liveHeapProjection))

    private fun callObservation(
        scope: CoreContext, machine: CompletionMachine, target: LName, call: CheckedCallOperands,
        completed: LymTerm, post: CompletionCallPosts?, known: Map<SirHeapReceiver.Parameter, CompletionObject>,
    ): ObservedCallExit? {
        val returned = callObjects[target]?.result?.let { callResultPosition(scope, machine, it, call.normalType) }
        if (post == null) return returned?.let {
            ObservedCallExit(it.normalPost(machine, call.normalType, call.outcomeCarrier), emptyMap(), it)
        }
        return observedExit(scope, machine, completed, post, known, returned)
    }

    private fun observedExit(
        scope: CoreContext, machine: CompletionMachine, completed: LymTerm, post: CompletionCallPosts,
        known: Map<SirHeapReceiver.Parameter, CompletionObject>, returned: CompletionDemand.ReturnedPosition?,
    ): ObservedCallExit {
        // Use the predicate specialized by the registered law at the actual operands.
        val (head, operands) = kernel.infer(scope, completed).constantApplication()
            ?: reject("signed heap postcondition lacks its checked completion predicate")
        if (head.name != machine.runProof.proposition || operands.size != machine.parameters.size + 4) {
            reject("signed heap postcondition lacks its checked completion predicate")
        }
        return ObservedCallExit(operands.last(), post.observedReceivers(), returned, known.mapValues { it.value.place })
    }

    private fun virtualSlotAt(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, call: VirtualEffectCall, address: LymTerm,
    ): Pair<EffectProofVirtualSlot, LymTerm> {
        val owner = state.objects.lastOrNull { it.slots.isNotEmpty() &&
            kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), address, it.address) }
        val slot = owner?.slots?.firstOrNull { it.slot == call.slot }
            ?: reject("virtual slot '${call.slot}' needs allocation evidence for its actual receiver")
        val world = machine.parameters.first()
        val handleType = call.handleType(world, checkNotNull(argumentAccessor))
        return slot to slot.declaredAt(world, heapAt(machine, state), address, owner.descriptor, owner.declaration, handleType)
    }

    private fun admittedVirtualSlot(
        scope: CoreContext, state: CompletionState, call: VirtualEffectCall, address: LymTerm,
    ): CompletionVirtualSlot? = state.virtual.slots.lastOrNull {
        it.spec.call.slot == call.slot && kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), address, it.address)
    }

    private fun virtualReadiness(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, spec: VirtualCompletionSpec, packet: LymTerm,
    ): LymTerm {
        if (spec.entries.isEmpty()) return LymTerm.Const(truth.child("intro"))
        val actuals = spec.call.arguments.decode(packet, checkNotNull(argumentAccessor)).values
        val positions = spec.places(scope, actuals).map { place -> knownPosition(scope, state, place)
            ?: reject("virtual slot '${spec.call.slot}' needs the actual argument's current heap position") }
        return spec.prepared(heapAt(machine, state), positions)
    }

    private fun proveVirtualCall(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        invocation: EffectProofVirtualCall, before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val call = invocation.call
        val link = checkNotNull(machine.linked)
        val world = machine.parameters.first()
        val accessor = checkNotNull(argumentAccessor)
        val slot = if (invocation.selectedHandle == null) admittedVirtualSlot(scope, before, call, invocation.address) else null
        val binding = invocation.selectedHandle?.let { handle -> before.virtual.bindings.lastOrNull {
            it.spec.call.slot == call.slot && it.handle == handle &&
                kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), invocation.address, it.address)
        } }
        val spec = slot?.spec ?: binding?.spec
        if (spec != null) {
            val prepared = virtualReadiness(scope, machine, before, spec, invocation.packet)
            val same = machine.sameRegistry(spec.base)
            val proof = if (slot != null) {
                applyConstant(virtualSlotInvocationCompletion, listOf(machine.levels.first()), spec.arguments +
                    listOf(slot.address, spec.key, invocation.packet, before.value, same, slot.receipt, prepared))
            } else listOf(invocation.packet, before.value, same, prepared).fold(checkNotNull(binding).law, LymTerm::App)
            return composeInvocationAtExit(scope, machine, result, program, before, target, proof)
        }
        val selected = if (invocation.selectedHandle == null) virtualSlotAt(scope, machine, before, call, invocation.address) else null
        val handle = invocation.selectedHandle ?: checkNotNull(selected).first.handle
        val (invoked, observation) = invokeSelectedVirtual(scope, machine, before, call, invocation.address, handle, invocation.packet) { worker ->
            callReadiness(machine, before, callPositions(scope, machine, before, worker.target, worker.dataArguments()))
        }
        val post = observation?.predicate ?: CompletionDemand.Finish.post(machine, result)
        val proof = if (selected == null) invoked else {
            val family = call.resultFamily(accessor)
            applyConstant(linkedKnownVirtualInvokeCompletion, listOf(machine.levels.first()),
                listOf(world, machine.errorType, family.domain, family, link.table,
                    invocation.address, CorePrelude.textLiteral(call.slot.value), invocation.packet, before.value,
                    handle, selected.second, post, invoked))
        }
        return composeInvocationAtExit(scope, machine, result, program, before, target, proof, observation)
    }

    private fun invokeSelectedVirtual(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, call: VirtualEffectCall,
        address: LymTerm, handle: LymTerm, argument: LymTerm, readiness: (LinkedVirtualInvocation) -> List<LymTerm>,
    ): Pair<LymTerm, ObservedCallExit?> {
        val registry = checkNotNull(machine.linked?.registry)
        val packet = call.boundPacket(address, argument, checkNotNull(argumentAccessor))
        val worker = registry.virtualWorker(scope, machine.parameters.first(), machine.errorType, call.slot,
            handle, packet, FactoryWorkerGuarantee.COMPLETION)
        val completed = (listOf(before.value, growthFor(scope, machine, before)) + readiness(worker)).fold(worker.law, LymTerm::App)
        val returned = callObjects[worker.target]?.result?.let { callResultPosition(scope, machine, it, worker.result) }
        val observation = returned?.let { ObservedCallExit(it.normalPost(machine, worker.result), emptyMap(), it) }
        val post = observation?.predicate ?: CompletionDemand.Finish.post(machine, worker.result)
        val invoked = applyConstant(invokeCompletion, listOf(machine.levels.first()),
            worker.invokeArguments + listOf(worker.selection, before.value, checkNotNull(before.growth), post, completed))
        return invoked to observation
    }

    private fun virtualCallAdmissions(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, call: LinkedCallReference,
        actuals: List<LymTerm>,
    ): List<LymTerm> = call.nominalAdmissions.completionAdmissions().map { entry ->
        val address = entry.address(actuals[entry.parameter])
        admittedVirtualSlot(scope, before, entry.call, address)?.receipt
            ?: localVirtualCompletionReceipt(scope, machine, before, entry.call, address)
    }

    private fun localVirtualCompletionReceipt(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, call: VirtualEffectCall, address: LymTerm,
    ): LymTerm {
        val (slot, declared) = virtualSlotAt(scope, machine, before, call, address)
        val accessor = heapAccessors::getValue
        val base = machine.registryAt(before.value, accessor)
        val spec = machine.virtualSpec(scope, call, base, checkNotNull(admissions), checkNotNull(argumentAccessor))
        val afterArgument = scope.extend("argument", spec.argumentType)
        val afterState = afterArgument.extend("entry", machine.stateType.weaken(1))
        val state = machine.map { it.weaken(2) }
        val growth = state.readyAt(bound(0), base.weaken(2))
        val afterGrowth = afterState.extend("grew", growth)
        val ready = spec.ready.weaken(3).applyKnownLambdas(listOf(bound(2), bound(1)))
        val admitted = afterGrowth.extend("prepared", ready)
        val actual = machine.map { it.weaken(4) }
        val previous = before.map { it.weaken(4) }
        val combined = applyConstant(concatenateNormalRegistryGrowth, listOf(machine.levels.first()), actual.parameters.take(3) +
            listOf(checkNotNull(actual.linked).base, base.weaken(4), actual.registryAt(bound(2), accessor),
                checkNotNull(previous.growth), bound(1)))
        val (invoked, observed) = invokeSelectedVirtual(admitted, actual, CompletionState(bound(2), combined),
            call, address.weaken(4), slot.handle.weaken(4), bound(3)) {
            if (spec.entries.isEmpty()) emptyList() else listOf(bound(0))
        }
        val result = call.resultFamily(checkNotNull(argumentAccessor)).body.weaken(4, under = 1).instantiateArguments(listOf(bound(3)))
        val proof = if (observed == null) invoked else {
            val post = spec.map { it.weaken(4) }.postAt(bound(3), bound(2), bound(0))
            val packet = call.boundPacket(address.weaken(4), bound(3), checkNotNull(argumentAccessor))
            val invokedOperands = listOf(slot.handle.weaken(4), packet)
            val family = call.signature.boundResultFamily(checkNotNull(argumentAccessor))
            val program = applyConstant(EffectCore.invoke, listOf(machine.levels.first()),
                listOf(actual.parameters.first(), actual.errorType, family.domain, family) + invokedOperands)
            val convert = LymTerm.Lam(actual.exitType(result), LymTerm.Lam(actual.stateType.weaken(1),
                LymTerm.Lam(observed.predicate.weaken(2).applyKnownLambdas(listOf(bound(1), bound(0))), LymTerm.Const(truth.child("intro")))))
            actual.apply(mapCompletionPost, listOf(result, program, bound(2), observed.predicate, post, invoked, convert))
        }
        val law = LymTerm.Lam(spec.argumentType, LymTerm.Lam(machine.stateType.weaken(1),
            LymTerm.Lam(growth, LymTerm.Lam(ready, proof))))
        return applyConstant(virtualSlotCompletionIntro, listOf(machine.levels.first()),
            spec.arguments + listOf(address, spec.key, before.value, slot.handle, declared, law))
    }

    private fun proveBoundCall(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        invocation: EffectProofInvocation.Bound, before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val name = invocation.origin.target
        val registry = checkNotNull(machine.linked?.registry)
        val call = registry.completionInvocation(scope, machine.parameters.first(), machine.errorType, invocation)
            ?: return proveInvocationWithoutRunLaw(scope, machine, result, program, before, target, name)
        val post = callPosts[call.instance]
        val known = callPositions(scope, machine, before, name, call.dataArguments)
        val fields = if (post == null) callOpenFields(scope, machine, before, name, call.dataArguments) else emptyList()
        val law = listOf(before.value, growthFor(scope, machine, before)).fold(checkNotNull(call.lawAtEntry), LymTerm::App)
        val entered = enterCall(scope, machine, before, known, post, invocation.checked.arguments, law, call.dataArguments)
            ?: return proveUnconstrainedExit(scope, machine, result, program, before, target)
        val finished = fields.fold(entered, LymTerm::App)
        val observation = callObservation(scope, machine, name, invocation.checked, finished, post, known)
        val predicate = observation?.predicate ?: CompletionDemand.Finish.post(machine, result)
        val completion = applyConstant(machine.runProof.rule(invokeCompletion, invokeExit), listOf(machine.levels.first()),
            call.invokeArguments + listOf(call.selection, before.value, checkNotNull(before.growth), predicate, finished))
        return composeInvocationAtExit(scope, machine, result, program, before, target, completion, observation,
            returnsOutcome = invocation.checked.outcomeCarrier != null)
    }

    private fun proveLocalCallbackExit(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        site: EffectProofInvocation.Callback, before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val registry = checkNotNull(machine.linked?.registry)
        val selected = registry.selectedCallback(scope, site)
            ?: reject("a callback needs a checked exit contract for its actual binding")
        val call = registry.registered(scope, selected.call)
        val reference = call.reference
        val post = callPosts[reference.instance]
        if (post == null && machine.runProof == RunProof.Exit) reject("a callback needs an installed heap postcondition")
        // Open the checked adapter's nested capture and argument packets. Keep
        // projections out of the equality search for the reached heap.
        val args = reference.arguments.decode(call.argument, checkNotNull(argumentAccessor)).map { kernel.whnf(scope, it) }
        val known = callPositions(scope, machine, before, reference.instance.target, args.values)
        val growth = growthFor(scope, machine, before, reference.base)
        val operands = if (post == null) listOf(call.argument) else args.workerOperands
        val fields = if (post == null) callOpenFields(scope, machine, before, reference.instance.target, args.values) else emptyList()
        val law = (operands + listOf(before.value, growth)).fold(call.law, LymTerm::App)
        val entered = enterCall(scope, machine, before, known, post, args, law)
            ?: return proveUnconstrainedExit(scope, machine, result, program, before, target)
        val worker = fields.fold(entered, LymTerm::App)
        val observed = callObservation(scope, machine, reference.instance.target,
            CheckedCallOperands(args, result, null), worker, post, known)
        val predicate = observed?.predicate ?: CompletionDemand.Finish.post(machine, result)
        val actual = selected.lift(machine.runProof.rule(selectedClosureCompletionPostAt, selectedClosureExitPostAt),
            listOf(before.value, checkNotNull(before.growth), predicate, worker))
        return composeInvocationAtExit(scope, machine, result, program, before, target, actual, observed)
    }

    /** A completion covers any actual exit only for the deterministic
     * registered machine. An exit property never implies termination. */
    private fun CompletionMachine.atRequestedExit(
        result: LymTerm, program: LymTerm, before: LymTerm, post: LymTerm, proof: LymTerm, supplied: RunProof,
    ): LymTerm {
        if (runProof == supplied) return proof
        if (supplied == RunProof.Exit) reject("a returned callback needs its own #terminating guarantee")
        return applyConstant(linkedCompletedExit, listOf(levels.first()),
            listOf(parameters.first(), errorType, result, checkNotNull(linked).table, program, before, post, proof))
    }

    /** On a factory reply the post supplies the next receipt. Only the
     * final call exposes a value fact in the caller's continuation. */
    private fun proveIssuedValue(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm, site: EffectProofInvocation.Callback,
        before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val issued = before.returnedValues.last { it.handle == site.handle }
        val checked = listOf(site.argument, before.value, issued.growth).fold(issued.proof, LymTerm::App)
        val predicate = issued.predicate.applyKnownLambdas(listOf(site.argument))
        val observed = if (issued.depth == 1) {
            ObservedCallExit(predicate, mapOf(SirPostExit.RETURNED to listOf(emptyList())), null)
        } else {
            val shape = checkedCallbackShape(kernel, scope, result, issued.depth - 1)
                ?: reject("a returned factory needs the actual next callback signature")
            val signature = linkedCallbackNormalSignature(machine.parameters.first(), machine.errorType, checkNotNull(machine.linked).table,
                shape, machine.levels.first())
            val next = ReturnedClosureContract(signature, issued.depth - 1, values = checkNotNull(argumentAccessor))
            ObservedCallExit(predicate, emptyMap(), null, valueClosure = next)
        }
        return composeInvocationAtExit(scope, machine, result, program, before, target, checked, observed)
    }

    private fun proveIssuedRun(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm, site: EffectProofInvocation.Callback,
        before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val issued = before.returnedRuns.last { it.handle == site.handle }
        val run = issued.run
        val builder = checkNotNull(runBuilder)
        val current = machine.registryAt(before.value, heapAccessors::getValue)
        val (system, error) = run.signature.indices
        val registryType = linkedNormalRegistryType(system, error, run.signature.indices.last(), run.signature.levels.first())
        if (!kernel.isDefEq(scope, registryType, issued.registry, current)) {
            reject("a returned callback needs checked growth from its actual receipt")
        }
        val invocation = run.invocation
        val arguments = invocation.decode(site.argument, builder.accessor)
        val (objects, posts) = callbackExitSpec(kernel, scope, invocation.prefixSize, invocation.declaration, arguments, result,
            builder.admissions, builder.layouts, builder.record, invocation.positions)
        val known = callPositions(scope, machine, before, "returned callback", arguments.values, objects.entries)
        val same = machine.sameRegistry(current)
        // Open the existential only under the motive supplied to the selection
        // lemma. Neither the worker nor its proof may escape into the result.
        val property = run.property.weaken(1).applyKnownLambdas(listOf(bound(0), current.weaken(1)))
        val inner = scope.extend("worker", run.workerType).extend("contract", property)
        val law = listOf(site.argument, before.value, same).fold(bound(0) as LymTerm) { term, next ->
            LymTerm.App(term, next.weaken(2))
        }
        val at = machine.map { it.weaken(2) }.copy(runProof = invocation.proof)
        val entered = enterCall(inner, at, before.map { it.weaken(2) }, known.mapValues { it.value.map { term -> term.weaken(2) } },
            posts, arguments.map { it.weaken(2) }, law)
            ?: return proveUnconstrainedExit(scope, machine, result, program, before, target)
        val specialized = observedExit(inner, at, entered, posts, emptyMap(), null)
        val predicate = specialized.predicate.withoutInnerBinders(2)
            ?: reject("a returned callback's public postcondition depends on its private worker")
        val returned = objects.result?.let { callResultPosition(scope, machine, it, result) }
        val observation = specialized.copy(predicate = predicate, returned = returned, arguments = known.mapValues { it.value.place })
        val apply = LymTerm.Lam("worker", run.workerType, LymTerm.Lam("contract", property, entered))
        val checked = applyConstant(invocation.proof.rule(selectedCompletion, selectedExit), run.signature.levels,
            run.indices + listOf(issued.registry, site.handle, site.argument, before.value, same, predicate, issued.receipt, apply))
        val proof = machine.atRequestedExit(result, program, before.value, predicate, checked, invocation.proof)
        val actual = withEntryReads(scope, machine, before, arguments, known, posts)
        return composeInvocationAtExit(scope, machine, result, program, actual, target, proof, observation)
    }

    /** The same read can have a new allocation position after registration.
     * Retain its equality to the previous read before the next call changes the heap. */
    private fun withEntryReads(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, arguments: EffectCallPacketArguments,
        positions: Map<SirHeapReceiver.Parameter, CompletionObject>, posts: CompletionCallPosts,
    ): CompletionState {
        if (before.projectionChanges.isEmpty()) return before
        val world = machine.parameters.first()
        val rank = machine.levels.first()
        val heap = heapAt(machine, before)
        val facts by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, before.facts, includeLocalProofs = true) }
        val proofs = posts.claims.flatMap { it.observations }.distinct().mapNotNull { input ->
            if (input.phase != SirHeapPhase.ENTRY) return@mapNotNull null
            val parameter = input.receiver as? SirHeapReceiver.Parameter ?: return@mapNotNull null
            val position = positions.getValue(parameter)
            val selected = posts.layouts.select(kernel, scope, parameter, arguments.values[parameter.index])
            val reader = heapObservationReader(kernel, scope, world, rank, selected, position.place, input.projection, posts.layouts)
            reader.afterWrites(kernel, scope, rank, heap, position, before.projectionChanges) { facts }?.let { equality ->
                // Keep the projection used by the post rather than the
                // equivalent nominal reader inside the transport theorem.
                val type = CorePrelude.eqType(equality.type, equality.actual, equality.value, rank.succ())
                LymTerm.Let(type, equality.proof, bound(0))
            }
        }
        return if (proofs.isEmpty()) before else before.copy(facts = before.facts + proofs)
    }

    private fun proveCallbackExit(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        site: EffectProofInvocation.Callback, laws: CallbackRunLaws, before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val actual = laws.invocation.actual(scope, site, checkNotNull(argumentAccessor))
        val growth = growthFor(scope, machine, before)
        val law = laws.exit
        val entered = law?.let {
            val known = callPositions(scope, machine, before, "callback", actual.values, it.objects.entries)
            val registered = listOf(before.value, growth).fold(it.invocation.apply(scope, actual), LymTerm::App)
            val completed = enterCall(scope, machine, before, known, it.posts, actual, registered) ?: return@let null
            val returned = it.objects.result?.let { shape -> callResultPosition(scope, machine, shape, result) }
            completed to observedExit(scope, machine, completed, it.posts, known, returned)
        }
        val completed = entered?.first ?: run {
            check(machine.runProof == RunProof.Exit)
            machine.apply(unconstrainedExitPost, listOf(result, program, before.value))
        }
        val observation = entered?.second
        val framed = laws.frame?.let { frame ->
            addInvocationFrames(scope, machine, result, program, before, target, growth,
                frame.invocation.apply(scope, actual), frame.policy, emptyMap(), completed, observation, actual, law?.posts)
        }
        // The worker returns its tagged reply normally. A user exception is
        // still an ordinary reply here and must pass the caller's dispatch.
        val registry = checkNotNull(machine.linked?.registry)
        val normal = registry.callbackNormal(scope, site)
        val atEntry = LymTerm.App(LymTerm.App(normal, before.value), checkNotNull(before.growth))
        return composeInvocationAtExit(scope, machine, result, program, before, target, completed, observation,
            framed = framed, normalRun = atEntry)
    }

    private fun proveCall(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        invocation: EffectProofInvocation.Named, before: CompletionState, targetPost: RequiredCompletion,
        capturesFailure: Boolean = false,
    ): LymTerm {
        val target = invocation.instance ?: reject("a registered call needs an independently checked invocation site")
        val checked = invocation.checked ?: reject("a registered call needs independently checked operands")
        val registry = checkNotNull(machine.linked?.registry)
        if (!registry.hasRegisteredLaw(target)) {
            return proveInvocationWithoutRunLaw(scope, machine, result, program, before, targetPost, target.target, capturesFailure)
        }
        val call = registry.registered(scope, invocation)
        val outcomeCarrier = checked.outcomeCarrier
        val growth = growthFor(scope, machine, before, call.reference.base)
        if (target in valueClosures) {
            val layers = call.callee.returnedClosureDepth
            val accessor = checkNotNull(argumentAccessor)
            val signature = call.reference.returnedClosureSignature(kernel, scope, call.argument, accessor, layers)
            val chain = ReturnedClosureContract(signature, layers, values = accessor)
            val premises = registry.callbackPremises(scope, call.reference, invocation.actualArguments)
            val entered = if (premises.isEmpty()) growth else growthFor(scope, machine, before, registry.baseAt(scope))
            val proof = (listOf(call.argument) + premises + listOf(before.value, entered)).fold(call.law, LymTerm::App)
            val observed = ObservedCallExit(chain.observation(), emptyMap(), null, valueClosure = chain)
            return composeInvocationAtExit(scope, machine, result, program, before, targetPost, proof, observed, capturesFailure)
        }
        if (call.callee.returnsContractedClosure && runBuilder != null) {
            val receipt = runBuilder.at(scope, call.reference, call.callee.sourceInterface, call.argument)
            val completed = listOf(call.argument, before.value, growth).fold(call.law, LymTerm::App)
            val post = receipt.post(before.value)
            val observed = ObservedCallExit(post, emptyMap(), null, returnedRun = receipt)
            val proof = machine.atRequestedExit(result, program, before.value, post, completed, RunProof.Completion)
            return composeInvocationAtExit(scope, machine, result, program, before, targetPost, proof, observed, capturesFailure)
        }
        call.callee.returnedCompletion(machine.runProof)?.let { returned ->
            val receipt = call.reference.returnedClosureCompletionAt(kernel, scope, call.argument, returned, checkNotNull(argumentAccessor))
            val completed = listOf(call.argument, before.value, growth).fold(call.law, LymTerm::App)
            val observation = ObservedCallExit(receipt.post(before.value), emptyMap(), null, factoryCompletion = receipt)
            return composeInvocationAtExit(scope, machine, result, program, before, targetPost, completed, observation,
                capturesFailure, returnsOutcome = outcomeCarrier != null)
        }
        fun compose(completed: LymTerm, observation: ObservedCallExit?): LymTerm {
            val framed = registry.registeredAccessLaw(scope, target)?.let { access ->
                frameInvocation(scope, machine, result, program, before, targetPost, call, checked, growth, access, completed, observation)
            }
            val normal = call.normalLaw?.let { law ->
                listOf(call.argument, before.value, growth).fold(law, LymTerm::App)
            }
            return composeInvocationAtExit(scope, machine, result, program, before, targetPost, completed, observation,
                capturesFailure, returnsOutcome = outcomeCarrier != null, framed = framed, normalRun = normal)
        }
        val known = callPositions(scope, machine, before, target.target.value, invocation.actualArguments,
            callObjects[target.target]?.entries.orEmpty()) {
            // Missing admission prevents using the completion and result law.
            // The independently checked prefix access law still applies at
            // every reached exit, without assuming that any exit is reached.
            if (machine.runProof == RunProof.Completion) reject(it)
            return compose(machine.apply(unconstrainedExitPost, listOf(result, program, before.value)), null)
        }
        val post = callPosts[target]
        val lawArguments = if (post == null) listOf(call.argument) else {
            checked.arguments.workerOperands
        }
        val fields = if (post == null) callOpenFields(scope, machine, before, target.target, invocation.actualArguments) else emptyList()
        val virtual = if (machine.runProof == RunProof.Completion && post == null) {
            virtualCallAdmissions(scope, machine, before, call.reference, invocation.actualArguments)
        } else emptyList()
        val law = (lawArguments + listOf(before.value, growth) + virtual).fold(call.law, LymTerm::App)
        val entered = enterCall(scope, machine, before, known, post, checked.arguments, law)
            ?: return compose(machine.apply(unconstrainedExitPost, listOf(result, program, before.value)), null)
        val completed = fields.fold(entered, LymTerm::App)
        return compose(completed, callObservation(scope, machine, target.target, checked, completed, post, known))
    }

    private data class FramedCallCompletion(
        val proof: LymTerm, val post: LymTerm, val fields: List<InvocationNominalFrame>,
    )

    private fun frameInvocation(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm, before: CompletionState,
        target: RequiredCompletion, call: RegisteredProofCall, checked: CheckedCallOperands, growth: LymTerm,
        access: LymTerm, completed: LymTerm, observation: ObservedCallExit?,
    ): FramedCallCompletion? {
        val reference = call.reference
        val arguments = checked.arguments
        val policy = checkNotNull(call.callee.accessPolicy)
        val levels = call.callee.sourceInterface.universeParameters.zip(reference.instance.universeArguments).toMap()
        val receipts = if (call.callee.callbackPolicies.isEmpty()) emptyList() else {
            val registry = checkNotNull(machine.linked?.registry)
            val applications = LinkedAccessApplications(registry, checkNotNull(argumentAccessor),
                callbackLaws.values.mapNotNull { it.frame }) { inner, child ->
                registry.registeredAccessLaw(inner, child.reference.instance)
            }
            applications.callbackEvidence(kernel, scope, call, arguments) ?: return null
        }
        val fromBase = if (receipts.isEmpty()) growth else checkNotNull(before.growth)
        val applied = arguments.workerOperands.fold(access, LymTerm::App)
        val law = if (policy.boundary.allocatedResult == null) applied else {
            val terms = policy.boundary.at(reference.universe, reference.system, arguments.values, emptyList(), arguments.generics, levels)
            invocationAccessClaims(reference, result, call.argument, terms).member(applied, 0)
        }
        return addInvocationFrames(scope, machine, result, program, before, target, fromBase,
            law, policy, levels, completed, observation, arguments,
            callPosts[reference.instance], receipts)
    }

    private fun addInvocationFrames(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm, before: CompletionState,
        target: RequiredCompletion, growth: LymTerm, access: LymTerm, policy: CheckedAccessPolicy, levels: Map<Int, CoreLevel>,
        completed: LymTerm, observation: ObservedCallExit?, arguments: EffectCallPacketArguments, posts: CompletionCallPosts?,
        receipts: List<LymTerm> = emptyList(),
    ): FramedCallCompletion? {
        val universe = machine.levels.first()
        val rank = listOf(universe)
        val entryHeap = heapAt(machine, before)
        val system = machine.parameters.first()
        val known by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, before.facts, includeLocalProofs = true) }
        val readers = target.demand.framedReads({ reader ->
            val owner = knownPosition(scope, before, reader.place) ?: return@framedReads null
            reader.afterWrites(kernel, scope, universe, entryHeap, owner, before.projectionChanges) { known }?.value
                ?: reader.observe(universe, entryHeap, owner.position)
        }) { heap, packet -> loopHeapContract(scope, machine, heap, packet) }.toMutableList()
        // An intermediate assertion may compare a saved field or indexed
        // image with the heap after this call, even if the final contract
        // only mentions its entry value. Frame the original place, never
        // an array obtained by re-evaluating the qualifier on the new heap.
        for (frozen in before.frozen.values) {
            readers.add(frozen.reader)
            frozen.images.values.mapTo(readers) { it.reader }
        }
        if (posts != null && observation != null) {
            for (input in posts.claims.flatMap { it.observations }.distinct()) {
                if (input.phase != SirHeapPhase.EXIT) continue
                val parameter = input.receiver as? SirHeapReceiver.Parameter ?: continue
                val place = observation.arguments[parameter] ?: continue
                val selected = posts.layouts.select(kernel, scope, parameter, arguments.values[parameter.index])
                readers.add(heapObservationReader(kernel, scope, system, universe, selected, place,
                    input.projection, posts.layouts))
            }
        }
        if (readers.isEmpty() && policy.prefixes.isEmpty()) return null
        val frame = policy.frameAt(kernel, scope, system, universe, entryHeap, before.value, arguments, levels, before.objects,
            before.projectionChanges, { known }, access, growth, receipts) ?: return null
        // A later call can need the same qualifier even when the current
        // result claim mentions only the separately updated object.
        readers.addAll(frame.selectors)
        val fields = readers.distinctBy { it.root.reference to it.root.path }.mapNotNull { reader ->
            val actual = knownPosition(scope, before, reader.place) ?: return@mapNotNull null
            frameNominalRead(kernel, scope, system, universe, entryHeap, frame.terms.writes, reader, actual, before.facts,
                before.projectionChanges, before.objects)
        }
        if (fields.isEmpty()) return null
        val parameters = listOf(system, machine.errorType, result, checkNotNull(machine.linked).table)
        var proof = completed
        var predicate = observation?.predicate ?: CompletionDemand.Finish.post(machine, result)
        for (field in fields) {
            proof = field.extendProof(machine.runProof, rank, parameters, program, before.value, frame.terms, frame.checked, predicate, proof)
            predicate = field.extendPost(rank, parameters, predicate)
        }
        return FramedCallCompletion(proof, predicate, fields)
    }

    private fun proveInvocationWithoutRunLaw(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        before: CompletionState, target: RequiredCompletion, name: LName, capturesFailure: Boolean = false,
    ): LymTerm {
        if (machine.runProof == RunProof.Completion) reject("selected call to '$name' needs a signed #terminating guarantee")
        return proveUnconstrainedExit(scope, machine, result, program, before, target, capturesFailure)
    }

    private fun proveUnconstrainedExit(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        before: CompletionState, target: RequiredCompletion, capturesFailure: Boolean = false,
    ): LymTerm {
        val exits = machine.apply(unconstrainedExitPost, listOf(result, program, before.value))
        return composeInvocationAtExit(scope, machine, result, program, before, target, exits, capturesFailure = capturesFailure)
    }

    private fun proveRecursiveCall(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        invocation: EffectProofInvocation.Recursive, before: CompletionState, target: RequiredCompletion, capturesFailure: Boolean,
    ): LymTerm {
        val hypothesis = recursiveHypotheses[invocation.target]
            ?: reject("selected recursive call to '${invocation.target}' needs a checked induction hypothesis")
        val descent = invocation.descent ?: reject("selected recursive call needs checked descent")
        val inputs = hypothesis.objects.at(scope, machine, before.value, invocation.actualArguments)
        val objects = inputs.places.mapValues { (_, required) ->
            knownPosition(scope, before, required)
                ?: reject("recursive call to '${invocation.target}' needs its actual argument's current heap position")
        }
        val prepared = inputs.pack(objects)
        val added = scope.size - hypothesis.depth
        val growth = growthFor(scope, machine, before, hypothesis.base.weaken(added))
        val values = listOf(invocation.argument, before.value, hypothesis.decrease(descent), growth, prepared)
        val completed = values.fold(hypothesis.prior.weaken(added), LymTerm::App)
        val post = hypothesis.post.weaken(added)
            .applyKnownLambdas(listOf(invocation.argument, before.value, prepared))
        val returned = hypothesis.resultLayout?.let { callResultPosition(scope, machine, it, result) }
        val observations = hypothesis.claims?.observedReceivers().orEmpty()
        val observation = if (observations.isEmpty() && returned == null) null else
            ObservedCallExit(post, observations, returned, objects.mapValues { it.value.place })
        return composeInvocationAtExit(scope, machine, result, program, before, target, completed, observation, capturesFailure)
    }

    private fun proveMeasuredFieldCall(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        invocation: EffectProofInvocation.Callback, before: CompletionState, target: RequiredCompletion,
    ): LymTerm {
        val measured = before.reentry
        if (measured == null) {
            val issued = before.issuedCallbacks.lastOrNull {
                kernel.isDefEq(scope, it.guard.field.place.type, invocation.handle, it.handle)
            } ?: reject("selected callback needs the checked completion receipt of its actual handle")
            val ready = issued.readiness ?: reject("selected callback needs its actual captured field at entry")
            val current = machine.registryAt(before.value, heapAccessors::getValue)
            val signature = issued.guard.signature
            val (system, error) = signature.indices
            val registryType = linkedNormalRegistryType(system, error, signature.indices[5], signature.levels.first())
            if (!kernel.isDefEq(scope, registryType, issued.registry, current)) {
                reject("selected callback needs checked growth from its actual receipt")
            }
            val completed = applyConstant(linkedSelectedMeasuredClosureCompletion, signature.levels + issued.readyUniverse,
                signature.indices + listOf(issued.registry, issued.guard.measure, issued.readyPredicate, issued.postFamily,
                    issued.handle, invocation.argument, before.value, machine.sameRegistry(current), ready, issued.receipt))
            val post = listOf(issued.handle, invocation.argument, before.value, ready).fold(issued.postFamily, LymTerm::App)
            val observation = ObservedCallExit(post, emptyMap(), null, measuredReentry = true)
            return composeInvocationAtExit(scope, machine, result, program, before, target, completed, observation)
        }
        val ready = measured.readiness ?: reject("selected recursive callback needs its actual captured field at entry")
        if (!kernel.isDefEq(scope, measured.guard.field.place.type, invocation.handle, measured.handle)) {
            reject("selected recursive callback changes the actual measured handle")
        }
        val child = LymTerm.App(measured.guard.measure, invocation.argument)
        val descent = checkedCallbackDescent(kernel, scope, measured.parent, child)
        val growth = growthFor(scope, machine, before, measured.base)
        val completed = listOf(invocation.argument, before.value, descent, growth, ready).fold(measured.prior, LymTerm::App)
        val post = listOf(measured.handle, invocation.argument, before.value, ready).fold(measured.postFamily, LymTerm::App)
        val observation = ObservedCallExit(post, emptyMap(), null, measuredReentry = true)
        return composeInvocationAtExit(scope, machine, result, program, before, target, completed, observation)
    }

    /**
     * Continue the actual invocation using its completion or exit law. The proof concerns the original
     * program, result and entry state. The composition rule supplies the reached exit, heap and registry growth.
     * An absent observation carries only the guarantees inherent to an actual exit.
     */
    private fun composeInvocationAtExit(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, program: LymTerm,
        before: CompletionState, target: RequiredCompletion, completed: LymTerm,
        observation: ObservedCallExit? = null, capturesFailure: Boolean = false, returnsOutcome: Boolean = false,
        framed: FramedCallCompletion? = null, normalRun: LymTerm? = null,
    ): LymTerm {
        val entry = listOf(program, before.value, checkNotNull(before.growth))
        val conclusion = target.predicate
        if (normalRun == null && machine.runProof == RunProof.Completion && observation == null && framed == null &&
            before.objects.isEmpty() && !before.needsCallGrowth && before.issuedCallbacks.isEmpty()) {
            val reply = if (capturesFailure) machine.exitType(result) else result
            val normal = continueAtExit(scope, machine, reply, target.demand, raised = false, before.frozen)
            val arguments = entry + listOf(completed, conclusion, normal)
            if (capturesFailure) return machine.applyLinked(linkedCapturePost, result, arguments)
            val raised = continueAtExit(scope, machine, machine.errorType, target.demand, raised = true, before.frozen)
            return machine.applyLinked(linkedPost, result, arguments + raised)
        }
        val signed = framed?.post ?: observation?.predicate
        // A heap request installs its reached heap in a new entry state.
        // Reuse the same term for the next call's entry observations. This
        // keeps a read between two calls from hiding a previous equality
        // under a projection of withEntryHeap. Kernel conversion checks it.
        val knownPost = when {
            signed == null -> CompletionDemand.Finish.post(machine, result)
            before.reachedHeap == null -> signed
            else -> CoreOccurrenceSpecialization(heapAt(machine, before.value), before.reachedHeap, 0)(signed)
        }
        val run = framed?.proof ?: completed
        val (post, proof) = if (normalRun == null) knownPost to run else {
            val normal = applyConstant(normalExit, listOf(machine.levels.first()),
                listOf(machine.errorType.weaken(2), result.weaken(2), bound(1)))
            val held = knownPost.weaken(2).applyKnownLambdas(listOf(bound(1), bound(0)))
            val strengthened = machine.postBranch(machine.exitType(result), ProofConjunction(listOf(held, normal)).type)
            val establish = machine.runProof.rule(completedWithNormalExit, reachedWithNormalExit)
            strengthened to machine.apply(establish, listOf(result, program, before.value, knownPost, run, normalRun))
        }
        val exit = RetainedCallExit(before, result, capturesFailure, post, observation, returnsOutcome, framed?.fields.orEmpty(),
            normalRun != null)
        val normal = continueRetainingObjects(scope, machine, exit, target, raised = false)
        val raised = continueRetainingObjects(scope, machine, exit, target, raised = true)
        val rule = when {
            before.needsCallGrowth && capturesFailure ->
                machine.runProof.rule(linkedAllocatedCapturePostWithGrowth, linkedAllocatedCaptureExitPostWithGrowth)
            before.needsCallGrowth -> machine.runProof.rule(linkedAllocatedPostWithGrowth, linkedAllocatedExitPostWithGrowth)
            capturesFailure -> machine.runProof.rule(linkedAllocatedCapturePost, linkedAllocatedCaptureExitPost)
            else -> machine.runProof.rule(linkedAllocatedPost, linkedAllocatedExitPost)
        }
        return machine.applyLinked(rule, result, entry + listOf(post, proof, conclusion, normal, raised))
    }

    private data class ObservedCallExit(
        val predicate: LymTerm, val observations: Map<SirPostExit, List<List<SirHeapReceiver>>>,
        val returned: CompletionDemand.ReturnedPosition?,
        val arguments: Map<SirHeapReceiver.Parameter, CompletionObjectPlace> = emptyMap(),
        val measuredReentry: Boolean = false,
        val factoryCompletion: ReturnedClosureCompletionAt? = null,
        val returnedRun: ReturnedRun? = null,
        val valueClosure: ReturnedClosureContract? = null,
        val entryReads: List<ObservedHeapEquality> = emptyList(),
    ) {
        fun map(transform: (LymTerm) -> LymTerm): ObservedCallExit = ObservedCallExit(transform(predicate),
            observations, returned?.let { it.copy(shape = it.shape.map(transform)) },
            arguments.mapValues { it.value.map(transform) }, measuredReentry, factoryCompletion?.map(transform), returnedRun?.map(transform),
            valueClosure?.map(transform), entryReads.map { it.map(transform) })
    }

    private class RetainedCallExit(
        val before: CompletionState, val result: LymTerm, val capturesFailure: Boolean,
        val knownPost: LymTerm, val observation: ObservedCallExit?, val returnsOutcome: Boolean,
        val frames: List<InvocationNominalFrame>, val normalRun: Boolean,
    ) {
        // Both exit continuations capture the same call inputs. Transport to each reached heap
        // still needs that exit's own positions, directory, growth and observation.
        private val captures = mutableMapOf<Int, CompletionState>()

        fun capturedAt(added: Int): CompletionState = captures.getOrPut(added) {
            CompletionState(before.value, objects = before.objects, facts = before.facts,
                frozen = before.frozen, virtual = before.virtual, reentry = before.reentry,
                issuedCallbacks = before.issuedCallbacks, returnedRuns = before.returnedRuns, returnedValues = before.returnedValues,
                projectionChanges = before.projectionChanges).map { it.weaken(added) }
        }
    }

    private fun continueAtExit(
        scope: CoreContext, machine: CompletionMachine, payload: LymTerm, demand: CompletionDemand, raised: Boolean,
        frozen: Map<Int, ProofHeapValue>,
    ): LymTerm = LymTerm.Lam(payload, machine.map { it.weaken(1) }.abstractState(scope.extend("exitValue", payload)) { inner, actual, after ->
        val added = inner.size - scope.size
        val exit = EffectProofStep.Exit(bound(added - 1), raised)
        val reached = after.copy(frozen = frozen.mapValues { it.value.map { term -> term.weaken(added) } })
        finish(inner, actual, reached, exit, demand.map { it.weaken(added) })
    })

    private fun continueRetainingObjects(
        scope: CoreContext, machine: CompletionMachine, call: RetainedCallExit, target: RequiredCompletion, raised: Boolean,
    ): LymTerm {
        val payload = if (raised) machine.errorType else call.result
        val body = machine.map { it.weaken(1) }.abstractState(scope.extend("exitValue", payload)) { inner, actual, after ->
            val added = inner.size - scope.size
            val exit = EffectProofStep.Exit(bound(added - 1), raised)
            val rank = machine.levels.first()
            val levels = listOf(rank)
            val world = actual.parameters.first()
            val priorHeap = heapAt(machine, call.before).weaken(added)
            val reachedHeap = heapAt(actual, after.value)
            val endpoints = listOf(world, priorHeap, reachedHeap)
            val result = call.result.weaken(added)
            val outcome = actual.exit(result, exit)
            val reply = if (call.capturesFailure) actual.exitType(result) else result
            val delivered = if (call.capturesFailure) EffectProofStep.Exit(outcome, raised = false) else exit
            val post = target.predicate.weaken(added)
            val goal = post.applyKnownLambdas(listOf(actual.exit(reply, delivered), after.value))
            val transport = applyConstant(allocationTransport, levels, endpoints)
            val known = call.knownPost.weaken(added).applyKnownLambdas(listOf(outcome, after.value))
            val delta = if (call.before.needsCallGrowth) {
                actual.readyAt(after.value, actual.registryAt(call.before.value.weaken(added), heapAccessors::getValue))
            } else null
            val growth = delta?.let { inner.extend("callGrowth", it) } ?: inner
            val growthDepth = growth.size - inner.size
            val admitted = growth.extend("transport", transport.weaken(growthDepth)).extend("callPost", known.weaken(growthDepth + 1))
            val joined = if (call.normalRun) {
                val (head, clauses) = checkNotNull(known.constantApplication())
                check(head.name == conjunction && clauses.size == 2)
                if (raised) {
                    val inconsistent = ProofConjunction(clauses).map { it.weaken(growthDepth + 2) }.project(1, bound(0))
                    val absurd = applyConstant(falseElimProp, emptyList(), listOf(goal.weaken(growthDepth + 2), inconsistent))
                    val continuation = LymTerm.Lam(transport.weaken(growthDepth), LymTerm.Lam(known.weaken(growthDepth + 1), absurd))
                    return@abstractState delta?.let { LymTerm.Lam(it, continuation) } ?: continuation
                }
                clauses
            } else null
            val positions = applyConstant(completionPositionType, levels, endpoints).weaken(growthDepth + 2)
            val directory = applyConstant(completionDirectoryType, levels, endpoints).weaken(growthDepth + 3)
            val reached = admitted.extend("positions", positions).extend("directory", directory)
            val depth = reached.size - inner.size
            val scopedDepth = added + depth
            val captured = call.capturedAt(scopedDepth)
            val restored = transportCompletionObjects(world.weaken(depth), rank, priorHeap.weaken(depth), reachedHeap.weaken(depth),
                bound(1), bound(0), captured.objects, heapAccessors::getValue)
            var knownProof = joined?.let { ProofConjunction(it).map { term -> term.weaken(depth) }.project(0, bound(2)) } ?: bound(2)
            var knownType = (joined?.first() ?: known).weaken(depth)
            val frameFacts = call.frames.asReversed().map { frame ->
                val (head, conjuncts) = kernel.whnf(reached, knownType).constantApplication()
                    ?: reject("signed call frame lacks its checked conjunction")
                if (head.name != conjunction || conjuncts.size != 2) reject("signed call frame changes its checked conjunction")
                val arguments = conjuncts + knownProof
                knownProof = applyConstant(conjunction.child("left"), emptyList(), arguments)
                knownType = conjuncts.first()
                val held = applyConstant(conjunction.child("right"), emptyList(), arguments)
                val moved = frame.map { it.weaken(scopedDepth) }
                val actualObject = findCompletionObject(kernel, reached, moved.place, restored)
                    ?: reject("signed call frame needs the preserved allocation")
                moved.open(rank, reachedHeap.weaken(depth), actualObject, held)
            }
            val reentry = captured.reentry?.let { active ->
                val called = if (call.observation?.measuredReentry == true && !raised) {
                    CompletedMeasuredFieldCall(captured.value, after.value.weaken(depth), exit.value.weaken(depth), knownProof)
                } else active.returned
                active.copy(readiness = null, returned = called)
            }
            val atReach = actual.map { it.weaken(depth) }
            val factory = call.observation?.factoryCompletion?.takeUnless { raised }?.map { it.weaken(scopedDepth) }
            var history: List<CompletedProjectionChange> = if (frameFacts.isEmpty()) emptyList() else listOf(
                CompletedProjectionChange.Framed(priorHeap.weaken(depth), reachedHeap.weaken(depth), frameFacts))
            val receipt = call.observation?.returnedRun?.takeUnless { raised }?.map { it.weaken(scopedDepth) }
            val selection = if (factory == null && receipt == null) null else {
                val registry = atReach.registryAt(after.value.weaken(depth), heapAccessors::getValue)
                val (_, clauses) = checkNotNull(kernel.whnf(reached, knownType).constantApplication())
                val (selected, same) = ProofConjunction(clauses).projections(knownProof)
                history = captured.projectionChanges + CompletedProjectionChange.SameHeap(priorHeap.weaken(depth), reachedHeap.weaken(depth),
                    same, captured.objects)
                registry to selected
            }
            val issued = factory?.let {
                val (registry, selected) = checkNotNull(selection)
                IssuedMeasuredFieldCompletion(it.guard, exit.value.weaken(depth), registry, selected,
                    it.ready, it.model.postFamily(it.guard, it.ready), level(0))
            }
            val run = receipt?.let {
                val (registry, selected) = checkNotNull(selection)
                IssuedRun(it, exit.value.weaken(depth), registry, selected)
            }
            val observedAfter = after.mapWithObjects(restored) { it.weaken(depth) }
                .copy(facts = captured.facts + frameFacts.map { it.proof }, frozen = captured.frozen, reentry = reentry,
                    projectionChanges = history,
                    issuedCallbacks = captured.issuedCallbacks.map { it.copy(readiness = null) } + listOfNotNull(issued))
            val carried = carryRegisteredReceipts(atReach, captured, observedAfter, bound(0), delta?.let { bound(depth - 1) })
            val entryFrame = captured.projectionChanges.lastOrNull() as? CompletedProjectionChange.Framed
            val observed = call.observation?.map { it.weaken(scopedDepth) }?.copy(entryReads = entryFrame?.reads.orEmpty())
            val chain = observed?.valueClosure?.takeUnless { raised }
            val state = when {
                run != null -> carried.copy(returnedRuns = carried.returnedRuns + run)
                chain != null -> {
                    val registry = atReach.registryAt(carried.value, heapAccessors::getValue)
                    val handle = exit.value.weaken(depth)
                    val receipt = IssuedValueClosure(handle, chain.depth, registry, atReach.sameRegistry(registry),
                        chain.indices.last(), chain.post(registry, handle, knownProof))
                    carried.copy(returnedValues = carried.returnedValues + receipt)
                }
                else -> carried
            }
            fun resume(at: CoreContext, state: CompletionState): LymTerm {
                val nextDepth = at.size - inner.size
                return finish(at, actual.map { it.weaken(nextDepth) }, state,
                    delivered.copy(value = delivered.value.weaken(nextDepth)), target.demand.map { it.weaken(added + nextDepth) })
            }
            val answer = when {
                raised && (observed?.returnedRun != null || observed?.factoryCompletion != null || observed?.valueClosure != null) ->
                    applyConstant(falseElimProp, emptyList(), listOf(goal.weaken(depth), knownProof))
                observed == null || call.returnsOutcome && raised -> resume(reached, state)
                call.returnsOutcome -> continueObservedOutcome(reached, atReach, state, target.demand.map { it.weaken(scopedDepth) },
                    delivered.value.weaken(depth), reply.weaken(depth), observed, knownType, knownProof, goal.weaken(depth))
                else -> useCallObservation(reached, atReach, state, observed, exit.copy(value = exit.value.weaken(depth)),
                    knownType, knownProof, goal.weaken(depth), ::resume)
            }
            val opened = applyConstant(useAllocationTransport, levels,
                endpoints.map { it.weaken(growthDepth + 2) } +
                    listOf(goal.weaken(growthDepth + 2), bound(1), LymTerm.Lam(positions, LymTerm.Lam(directory, answer))))
            val continuation = LymTerm.Lam(transport.weaken(growthDepth), LymTerm.Lam(known.weaken(growthDepth + 1), opened))
            delta?.let { LymTerm.Lam(it, continuation) } ?: continuation
        }
        return LymTerm.Lam(payload, body)
    }

    private fun useCallObservation(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, observation: ObservedCallExit,
        exit: EffectProofStep.Exit, proposition: LymTerm, evidence: LymTerm, goal: LymTerm,
        resume: (CoreContext, CompletionState) -> LymTerm,
    ): LymTerm {
        val returned = observation.returned.takeUnless { exit.raised }
        val observations = observation.observations[exit.postExit].orEmpty()
        var remainder = evidence
        var remainingClaims = if (observations.isEmpty()) proposition else kernel.whnf(scope, proposition)
        val claims = observations.mapIndexed { index, receivers ->
            val places = receivers.map { receiver ->
                when (receiver) {
                    is SirHeapReceiver.Observed -> null
                    is SirHeapReceiver.Parameter -> observation.arguments[receiver]
                        ?: reject("heap postcondition needs its actual observation receiver")
                    SirHeapReceiver.Result -> returned?.shape?.at(exit.value)
                        ?: reject("heap postcondition needs its actual result receiver")
                }
            }
            if (index == observations.lastIndex && returned == null) return@mapIndexed Triple(places, remainder, remainingClaims)
            val (head, terms) = remainingClaims.constantApplication()
                ?: reject("signed heap postcondition does not contain its declared conjuncts")
            if (head.name != conjunction || terms.size != 2) reject("signed heap postcondition changes its declared conjuncts")
            val (claim, tail) = terms
            val qualified = listOf(claim, tail, remainder)
            remainingClaims = tail
            remainder = applyConstant(conjunction.child("right"), emptyList(), qualified)
            Triple(places, applyConstant(conjunction.child("left"), emptyList(), qualified), claim)
        }
        fun resumeWithClaims(at: CoreContext, reached: CompletionState, index: Int = 0): LymTerm {
            val depth = at.size - scope.size
            if (index == claims.size) {
                val facts = if (claims.isEmpty() && !observation.measuredReentry) reached.facts else {
                    val packageProof = if (evidence is LymTerm.BVar) evidence else LymTerm.Let(proposition, evidence, bound(0))
                    reached.facts + packageProof.weaken(depth)
                }
                return resume(at, reached.copy(facts = facts))
            }
            val (places, proof, claim) = claims[index]
            return openHeapObservations(at, machine.map { it.weaken(depth) }, reached, places.map { it?.map { term -> term.weaken(depth) } },
                proof.weaken(depth), claim.weaken(depth), goal.weaken(depth)) { inner, _, current, fact ->
                // A compound property may use the selected image together with
                // other fields, such as a logical length. Preserve the original
                // fact and also express all its reads at their checked values.
                val exitReads = (current.projectionChanges.lastOrNull() as? CompletedProjectionChange.Framed)?.reads.orEmpty()
                val atEntry = observation.entryReads.map { it.map { term -> term.weaken(inner.size - scope.size) } }
                val aligned = (exitReads + atEntry).fold(fact) { prior, read ->
                    read.transportProof(machine.levels.first(), kernel.observationFactType(inner, prior), prior) ?: prior
                }
                val facts = if (aligned === fact) current.facts + fact else current.facts + fact + aligned
                resumeWithClaims(inner, current.copy(facts = facts), index + 1)
            }
        }
        if (returned == null) return resumeWithClaims(scope, state)
        val place = returned.shape.at(exit.value)
        val reachedHeap = machine.heapAt(state.value, returned.heapProjection)
        return useAllocationReadiness(scope, machine.parameters.first(), machine.levels.first(), reachedHeap, listOf(place),
            LymTerm.Const(truth), remainder, goal) { opened, valid, _ ->
            val entered = state.map { it.weaken(opened.size - scope.size) }
            resumeWithClaims(opened, entered.copy(objects = entered.objects + valid.single()))
        }
    }

    private fun continueObservedOutcome(
        scope: CoreContext, machine: CompletionMachine, state: CompletionState, demand: CompletionDemand,
        outcome: LymTerm, outcomeType: LymTerm, observation: ObservedCallExit, proposition: LymTerm, evidence: LymTerm, goal: LymTerm,
    ): LymTerm {
        val continuation = demand as? CompletionDemand.Continue ?: reject("call outcome needs its checked continuation")
        val code = continuation.owner.resume(continuation.next, outcome)
        val dispatch = code.checkedSelection()?.takeIf { it.subject == outcome }
            ?: reject("registered call outcome changes its checked exit dispatch")
        val family = LymTerm.Lam(outcomeType, proposition.abstractOccurrences(outcome)
            ?: reject("signed call postcondition changes its checked outcome"))
        val selected = dispatch.copy(appliedArgument = EffectSelectionArgument(evidence, family))
        val available = state.branchFacts(kernel, scope, outcome)
        return proveObservedSelection(kernel, scope, code, selected, { goal }, available) { inner, specialize, arm, proofs ->
            val actual = machine.map(specialize)
            val reached = state.inBranch(specialize, available, proofs)
            fun resume(at: CoreContext, entered: CompletionState): LymTerm {
                val added = at.size - inner.size
                return proveAt(at, actual.map { it.weaken(added) }, specialize(continuation.output).weaken(added), arm.weaken(added),
                    entered, continuation.tail.map(specialize).map { it.weaken(added) }, saveAtEntry = true)
            }
            val (constructor, operands) = specialize(outcome).constantApplication()
                ?: reject("registered call outcome needs its checked exit constructor")
            val selectedExit = CapturedCallExit.entries.singleOrNull { it.constructor == constructor.name }
                ?: reject("registered call outcome changes its checked exit constructor")
            val exit = EffectProofStep.Exit(operands.last(), raised = selectedExit == CapturedCallExit.Raised)
            useCallObservation(inner, actual, reached, observation.map(specialize), exit,
                specialize(proposition), specialize(evidence), specialize(goal), ::resume)
        } ?: reject("cannot establish completion for the selected registered call outcome")
    }

    private fun proveExit(
        scope: CoreContext, machine: CompletionMachine, result: LymTerm, before: CompletionState,
        exit: EffectProofStep.Exit, target: RequiredCompletion,
    ): LymTerm {
        // A lexical transfer can pass through a checked packet before it becomes the iteration reply.
        val state = exit.progress?.let { before.copy(progress = it) } ?: before
        val holds = finish(scope, machine, state, exit, target.demand)
        val rule = if (exit.raised) machine.runProof.rule(raisedCompletion, raisedExitPost)
        else machine.runProof.rule(doneCompletion, returnedExitPost)
        return machine.apply(rule, listOf(result, target.predicate, exit.value, before.value, holds))
    }

    private fun finish(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, exit: EffectProofStep.Exit, demand: CompletionDemand,
    ): LymTerm = when (demand) {
        CompletionDemand.Finish -> LymTerm.Const(truth.child("intro"))
        is CompletionDemand.MeasuredField -> {
            if (exit.raised) LymTerm.Const(truth.child("intro")) else {
                val reentry = before.reentry ?: reject("the measured worker lost its actual field readiness")
                val write = reentry.writes.singleOrNull() ?: reject("the measured worker needs its one observed field update")
                val outcome = machine.exit(kernel.infer(scope, exit.value), exit)
                val goal = LymTerm.App(LymTerm.App(demand.predicate, outcome), before.value)
                proveMeasuredFieldPost(kernel, scope, machine.parameters.first(), machine.levels.first(), demand.model, goal,
                    write, reentry.returned?.evidence, before.facts, checkNotNull(argumentAccessor))
            }
        }
        is CompletionDemand.Observed -> {
            val reached = before.reachedHeap ?: machine.heapAt(before.value, demand.heapProjection)
            val heap = ReachedHeap(kernel, scope, machine.parameters.first(), machine.levels.first(), reached,
                before.projectionChanges, before.facts) { place ->
                knownPosition(scope, before, place) ?: reject("postcondition needs the observed object's position in the reached heap")
            }
            val claims = demand.contractsAt(exit.postExit).map { (index, contract) ->
                checkHeapClaim(demand.owner, index) { contract.atExitValue(exit.value).prove(heap) }
            }
            val position = demand.returned.takeUnless { exit.raised }
            val types = claims.map(HeapStatePredicate.Proof::proposition) +
                listOfNotNull(position?.readiness(machine, before.value, exit.value))
            val proofs = claims.map(HeapStatePredicate.Proof::evidence) +
                listOfNotNull(position?.let { finish(scope, machine, before, exit, it) })
            ProofConjunction(types).introduce(proofs)
        }
        is CompletionDemand.ReturnedPosition -> {
            val rest = LymTerm.Const(truth.child("intro"))
            if (exit.raised) rest else {
                val place = demand.shape.at(exit.value)
                val actual = knownPosition(scope, before, place)
                    ?: reject("normal return needs the actual nominal result's position in the reached heap")
                allocationReadinessProof(machine.parameters.first(), machine.levels.first(), heapAt(machine, before.value),
                    listOf(actual), LymTerm.Const(truth), rest)
            }
        }
        is CompletionDemand.PreserveState -> stateReadyProof(scope, machine, before, demand.ready)
        is CompletionDemand.Iteration -> finishIteration(scope, machine, before, exit, demand)
        is CompletionDemand.MeasuredIteration -> finishMeasuredIteration(scope, machine, before, exit, demand)
        is CompletionDemand.Continue -> if (exit.raised == demand.edge.onFailure) {
            val tail = demand.owner.resume(demand.next, exit.value, exceptional = exit.raised)
            proveAt(scope, machine, demand.output, tail, before, demand.tail, saveAtEntry = true)
        } else finish(scope, machine, before, exit, demand.tail.demand)
        is CompletionDemand.EnterCleanup -> {
            val pending = machine.exit(demand.savedType, exit)
            val actual = demand.owner.cleanup(demand.cleanup, pending)
            val resume = CompletionDemand.ResumeCleanup(pending, demand.output, demand.owner, demand.resume, demand.tail)
            val reply = demand.family.body.instantiateArguments(listOf(pending))
            prove(scope, machine, reply, actual, before, resume)
        }
        is CompletionDemand.ResumeCleanup -> if (exit.raised) finish(scope, machine, before, exit, demand.tail.demand) else {
            val resumed = demand.owner.resumeCleanup(demand.resume, demand.pending, exit.value)
            proveAt(scope, machine, demand.output, resumed, before, demand.tail)
        }
    }

    private fun knownPosition(scope: CoreContext, state: CompletionState, place: CompletionObjectPlace): CompletionObject? =
        findCompletionObject(kernel, scope, place, state.objects)

    private fun finishIteration(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, exit: EffectProofStep.Exit,
        demand: CompletionDemand.Iteration,
    ): LymTerm {
        val invariant = demand.invariant
        if (invariant != null) return when (val transfer = iterationTransfer(kernel, scope, exit)) {
            is LoopIterationTransfer.Back -> {
                val progress = before.progress ?: reject("the actual loop back edge needs checked progress evidence")
                val relation = LymTerm.App(LymTerm.App(demand.relation, transfer.next), demand.current)
                val (readyAt, ready) = packetReadyProof(scope, machine, before, demand.ready, transfer.next, invariant.receivers)
                ProofConjunction(listOf(relation, readyAt)).introduce(listOf(progress, ready))
            }
            is LoopIterationTransfer.Normal -> finish(scope, machine, before,
                EffectProofStep.Exit(transfer.reply, raised = false), invariant.exit.demand)
            is LoopIterationTransfer.Raised -> finish(scope, machine, before, exit, invariant.exit.demand)
        }
        val ready = stateReadyProof(scope, machine, before, demand.ready)
        if (exit.raised) return ready
        val (constructor, operands) = kernel.whnf(scope, exit.value).constantApplication() ?: return ready
        if (constructor.name != EffectRegionResult.family.child("next")) return ready
        val progress = before.progress ?: reject("the actual loop back edge needs checked progress evidence")
        val relation = LymTerm.App(LymTerm.App(demand.relation, operands.last()), demand.current)
        val readyAt = demand.ready?.let { it.predicate.applyKnownLambdas(listOf(before.value)) } ?: machine.readyAt(before.value)
        return applyConstant(conjunction.child("intro"), emptyList(), listOf(relation, readyAt, progress, ready))
    }

    private fun finishMeasuredIteration(
        scope: CoreContext, machine: CompletionMachine, before: CompletionState, exit: EffectProofStep.Exit,
        demand: CompletionDemand.MeasuredIteration,
    ): LymTerm {
        fun next(state: LymTerm): LymTerm {
            val (readyAt, ready) = packetReadyProof(scope, machine, before, demand.ready, state, demand.receivers)
            val heap = demand.heapInvariant ?: return ready
            val holds = establishInvariant(scope, machine, heap, state, before)
            return ProofConjunction(listOf(readyAt, holds.proposition)).introduce(listOf(ready, holds.evidence))
        }
        return when (val transfer = iterationTransfer(kernel, scope, exit, IterationMeasure(demand.state, demand.measure, demand.current),
            argumentAccessor ?: { it })) {
            is LoopIterationTransfer.Back -> next(transfer.next)
            is LoopIterationTransfer.Normal -> finish(scope, machine, before,
                EffectProofStep.Exit(transfer.reply, raised = false), demand.exit.demand)
            is LoopIterationTransfer.Raised -> finish(scope, machine, before, exit, demand.exit.demand)
        }
    }

    private fun reject(detail: String): Nothing = throw CoreKernelException(detail)
}
