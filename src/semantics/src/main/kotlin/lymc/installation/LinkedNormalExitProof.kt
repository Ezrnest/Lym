package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.succ
import lymc.core.instantiateArguments
import lymc.core.leq
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectCallbackType
import lymc.signature.NominalFieldName
import lymc.sir.EffectCore
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallOperands
import lymc.sir.EffectRegionOutput
import lymc.sir.EffectRegionResult
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.VirtualEffectCall
import lymc.sir.effectTerminators

internal val workerNormalExits = LName("lym.program.semantics.WorkerNormalExits")
internal val checkedWorkerNormalExits = LName("lym.program.semantics.checkedWorkerNormalExits")
private val workerPerformNormal = LName("lym.program.semantics.workerPerformNormal")
private val workerBindNormal = LName("lym.program.semantics.workerBindNormal")
private val workerHandleNormal = LName("lym.program.semantics.workerHandleNormal")
private val workerConditionWith = LName("lym.program.semantics.WorkerConditionWith")
private val workerConditionDoneWith = LName("lym.program.semantics.workerConditionDoneWith")
private val workerConditionRaiseWith = LName("lym.program.semantics.workerConditionRaiseWith")
private val workerConditionPerformWith = LName("lym.program.semantics.workerConditionPerformWith")
private val workerConditionBindWith = LName("lym.program.semantics.workerConditionBindWith")
private val workerConditionDoneBindWith = LName("lym.program.semantics.workerConditionDoneBindWith")
private val workerConditionNormalImpliesWith = LName("lym.program.semantics.workerConditionNormalImpliesWith")
private val workerConditionEveryExitWith = LName("lym.program.semantics.workerConditionEveryExitWith")
private val workerContinueAfterCleanupIndexedNormal = LName("lym.program.semantics.workerContinueAfterCleanupIndexedNormal")
private val measuredNormal = LName("lym.program.loop.measuredComputationNormal")
private val callable = LName("lym.program.semantics.callable")
internal val linkedWorkerNormalExits = callable.child("LinkedWorkerNormalExits")
private val linkedWorkerExistingNormal = LName("lym.program.semantics.callable.linkedWorkerExistingNormal")
private val linkedWorkerPerformNormal = LName("lym.program.semantics.callable.linkedWorkerPerformNormal")
private val linkedWorkerBindNormal = LName("lym.program.semantics.callable.linkedWorkerBindNormal")
private val workerDoneBindNormal = LName("lym.program.semantics.workerDoneBindNormal")
private val linkedWorkerDoneBindNormal = callable.child("linkedWorkerDoneBindNormal")
private val linkedWorkerHandleNormal = LName("lym.program.semantics.callable.linkedWorkerHandleNormal")
private val linkedWorkerContinueAfterCleanupIndexedNormal = callable.child("linkedWorkerContinueAfterCleanupIndexedNormal")
private val linkedWorkerBindFactoryNormal = callable.child("linkedWorkerBindFactoryNormal")
internal val linkedWorkerInvokeNormal = callable.child("linkedWorkerInvokeNormal")
internal val linkedWorkerNormalAfterGrowth = callable.child("linkedWorkerNormalAfterGrowth")
internal val linkedWorkerNormalCondition = callable.child("LinkedWorkerNormalCondition")
private val closedLinkedNormalCondition = callable.child("closedLinkedWorkerNormalCondition")
private val linkedWorkerObservedExit = callable.child("LinkedWorkerObservedExit")
private val closedLinkedWorkerObservation = callable.child("closedLinkedWorkerObservation")
private val linkedWorkerExitFromCondition = callable.child("linkedWorkerExitFromCondition")
private val linkedConditionPerform = callable.child("linkedConditionPerformNormal")
private val linkedConditionBind = callable.child("linkedConditionBindNormal")
private val linkedConditionHandle = callable.child("linkedConditionHandleNormal")
private val linkedConditionFactory = callable.child("linkedFactoryBindNormalCondition")
private val linkedConditionCleanup = callable.child("linkedConditionContinueAfterCleanupIndexedNormal")
private val linkedConditionAfterNormalCleanup = callable.child("linkedConditionContinueAfterNormalCleanupIndexed")
private val linkedConditionAfterConditionalCleanup = callable.child("linkedConditionContinueAfterConditionalCleanupIndexed")
private val linkedWorkerConditionWith = callable.child("LinkedWorkerConditionWith")
private val linkedConditionDoneWith = callable.child("linkedConditionDoneWith")
private val linkedConditionRaiseWith = callable.child("linkedConditionRaiseWith")
private val linkedConditionAlways = callable.child("linkedConditionAlways")
private val linkedConditionEveryExitWith = callable.child("linkedConditionEveryExitWith")
private val linkedConditionPerformWith = callable.child("linkedConditionPerformWith")
private val linkedConditionPerformObservingAt = callable.child("linkedConditionPerformObservingAt")
private val linkedConditionDoneObservingAt = callable.child("linkedConditionDoneObservingAt")
private val linkedConditionRaiseObservingAt = callable.child("linkedConditionRaiseObservingAt")
private val linkedConditionDoneBindObservingAt = callable.child("linkedConditionDoneBindObservingAt")
private val linkedConditionDoneBindWith = callable.child("linkedConditionDoneBindWith")
private val linkedConditionBindObservingAt = callable.child("linkedConditionBindObservingAt")
private val linkedConditionObserveNormalRepliesAt = callable.child("linkedConditionObserveNormalRepliesAt")
private val linkedConditionBindCaptureObservingAt = callable.child("linkedConditionBindCaptureObservingAt")
private val linkedWorkerConditionAtObserving = callable.child("LinkedWorkerConditionAtObserving")
private val linkedKnownVirtualSelectionConditionObservingAt = callable.child("linkedKnownVirtualSelectionConditionObservingAt")
private val linkedFactoryBindConditionObservingAt = callable.child("linkedFactoryBindConditionObservingAt")
private val linkedVirtualSlotNormalAt = callable.child("LinkedVirtualSlotNormalAt")
private val linkedVirtualHandleNormalAt = callable.child("LinkedVirtualHandleNormalAt")
private val linkedVirtualSlotNormalIntro = callable.child("linkedVirtualSlotNormalIntro")
private val withLinkedVirtualSlotNormal = callable.child("withLinkedVirtualSlotNormal")
private val linkedVirtualSlotInvocationConditionAt = callable.child("linkedVirtualSlotInvocationConditionAt")
private val linkedVirtualSlotNormalAfterRun = callable.child("linkedVirtualSlotNormalAfterRun")
private val linkedVirtualSlotNormalAfterAtomic = callable.child("linkedVirtualSlotNormalAfterAtomic")
private val linkedVirtualHandleNormalAfterGrowth = callable.child("linkedVirtualHandleNormalAfterGrowth")
private val linkedVirtualSlotNormalAfterRegistryGrowth = callable.child("linkedVirtualSlotNormalAfterRegistryGrowth")
private val linkedInvokeNormalAt = callable.child("linkedInvokeNormalAt")
private val semantics = LName("lym.program.semantics")
private val liveState = semantics.child("LiveState")
private val entryNominalAllocationDescription = semantics.child("entryNominalAllocationDescription")
private val entryRunKeepsNominalDescription = semantics.child("entryRunKeepsNominalDescription")
private val entryAtomicKeepsNominalDescription = semantics.child("entryAtomicKeepsNominalDescription")
private val entryRunKeepsRegistry = semantics.child("entryRunKeepsRegistry")
private val entryAtomicKeepsRegistry = semantics.child("entryAtomicKeepsRegistry")
private val codeKey = LName("lym.program.linking.CodeKey")
private val normalExit = semantics.child("normalExit")
private val option = LName("lym.core.Option")
private val and = LName("lym.logic.And")
private val trueIntro = LymTerm.Const(LName("lym.core.True.intro"))
private val linkedConditionBindWith = callable.child("linkedConditionBindWith")
private val linkedConditionHandleWith = callable.child("linkedConditionHandleWith")
private val linkedConditionBindCaptureWith = callable.child("linkedConditionBindCaptureWith")
private val linkedConditionCleanupWith = callable.child("linkedConditionContinueAfterCleanupIndexed")
private val linkedConditionNormalImpliesWith = callable.child("linkedConditionNormalImpliesWith")
private val linkedFactoryBindConditionWith = callable.child("linkedFactoryBindConditionWith")
internal val linkedNativeClosureFactoryBindConditionWith = callable.child("linkedNativeClosureFactoryBindConditionWith")
internal val linkedNativeClosureFactoryBindConditionObservingAt = callable.child("linkedNativeClosureFactoryBindConditionObservingAt")
internal val sameNormalRegistry = semantics.child("RegistryGrowth").child("same")
internal val concatenateNormalRegistryGrowth = semantics.child("concatenateGrowth")
internal val linkedNonthrowingIdentityReceipt = callable.child("linkedNonthrowingIdentityReceipt")
internal val linkedClosureNormalReceipt = callable.child("LinkedClosureNormalReceipt")
internal val selectedClosureNormalReceipt = callable.child("selectedClosureNormalReceipt")
internal val selectedClosureNormalConditionAt = callable.child("selectedClosureNormalConditionAt")
internal val carryLinkedClosureNormalReceipt = callable.child("carryLinkedClosureNormalReceipt")
internal val linkedClosureReceiptNormal = callable.child("linkedClosureReceiptNormal")
internal val callbackNormalExitReferences = setOf(linkedNativeClosureFactoryBindConditionWith, linkedNativeClosureFactoryBindConditionObservingAt,
    linkedNonthrowingIdentityReceipt, linkedClosureNormalReceipt, selectedClosureNormalReceipt, selectedClosureNormalConditionAt, carryLinkedClosureNormalReceipt, linkedClosureReceiptNormal,
    lymc.sir.RegisteredEffectCallback.registeredCallbackWorker,
    EffectCore.invoke, EffectCore.function, EffectCore.exit, normalExit, sameNormalRegistry, concatenateNormalRegistryGrowth)
private val noNormalCalls = callable.child("noNormalCalls")
internal val staticLinkedNormalCalls = callable.child("staticLinkedNormalCalls")
internal val linkedNormalCallPolicy = callable.child("LinkedNormalCallPolicy")
private val linkedWorkerNormalFromCondition = callable.child("linkedWorkerNormalFromCondition")
private val falseElim = LName("lym.logic.falseElimProp")
private val linkedAssumeNormalCall = callable.child("linkedAssumeNormalCall")
private val measuredLinkedNormal = LName("lym.program.loop.measuredComputationLinkedNormal")
private val measuredLinkedConditionAt = LName("lym.program.loop.measuredComputationLinkedConditionAt")
private val measuredLinkedConditionWithInvariantAt = LName("lym.program.loop.measuredComputationLinkedConditionWithInvariantAt")
private val measuredIterationPost = LName("lym.program.loop.measuredIterationPost")
private val recursiveLoopNormal = callable.child("linkedWorkerLoopNormalFromEntry")
private val recursiveLoopReadyNormal = callable.child("linkedWorkerLoopNormalFromEntryWith")
private val recursiveLoopObservedNormal = callable.child("linkedWorkerLoopNormalObservingAt")
private val iterationPost = semantics.child("loopIterationPost")
private val normalLoopExitPost = callable.child("normalLoopExitPost")
private val linkedWorkerExitFromConditionAt = callable.child("linkedWorkerExitFromConditionAt")
private val closedLinkedWorkerConditionAtObserving = callable.child("closedLinkedWorkerConditionAtObserving")
private val closedLinkedNormalConditionAt = callable.child("closedLinkedWorkerNormalConditionAt")
private val rank = listOf(level(0))

internal val linkedNormalExitReferences = linkedCallReferences + setOf(
    checkedWorkerNormalExits, linkedWorkerNormalExits, linkedWorkerExistingNormal,
    linkedWorkerPerformNormal, linkedWorkerBindNormal, linkedWorkerDoneBindNormal, linkedWorkerHandleNormal,
    linkedWorkerContinueAfterCleanupIndexedNormal, measuredLinkedNormal,
)

internal val portableControlNormalReferences = setOf(workerPerformNormal, workerBindNormal, workerDoneBindNormal, workerHandleNormal,
    workerContinueAfterCleanupIndexedNormal, measuredNormal, workerConditionWith, workerConditionDoneWith,
    workerConditionRaiseWith, workerConditionPerformWith, workerConditionBindWith, workerConditionDoneBindWith,
    workerConditionNormalImpliesWith, workerConditionEveryExitWith) + exitObservationReferences
internal val boundNormalExitReferences = linkedFactoryReferences + setOf(linkedWorkerBindFactoryNormal,
    linkedWorkerInvokeNormal, linkedWorkerNormalAfterGrowth)
internal val recursiveLoopNormalReferences = linkedRecursiveLoopReferences + setOf(
    recursiveLoopNormal, recursiveLoopReadyNormal, CorePrelude.EQ.child("refl"))
internal val linkedConditionReferences = linkedCallReferences + linkedFactoryReferences + setOf(linkedWorkerNormalCondition, closedLinkedNormalCondition,
    linkedConditionPerform, linkedConditionBind, linkedConditionHandle, linkedConditionFactory,
    linkedConditionCleanup, linkedConditionAfterNormalCleanup, linkedConditionAfterConditionalCleanup, linkedAssumeNormalCall, linkedWorkerExistingNormal,
    linkedWorkerInvokeNormal, normalExitConditionWithCalls) + exitObservationReferences + setOf(linkedWorkerConditionWith,
    linkedConditionDoneWith, linkedConditionRaiseWith, linkedConditionAlways, linkedConditionEveryExitWith,
    linkedConditionPerformWith, linkedConditionBindWith, linkedConditionDoneBindWith,
    linkedConditionHandleWith, linkedConditionBindCaptureWith, linkedConditionCleanupWith, linkedConditionNormalImpliesWith,
    linkedFactoryBindConditionWith, noNormalCalls, staticLinkedNormalCalls, linkedWorkerNormalFromCondition)
internal val virtualNormalExitReferences = linkedConditionReferences + declaredVirtualSlotReferences + setOf(
    measuredLinkedConditionAt, measuredLinkedConditionWithInvariantAt, measuredIterationPost,
    recursiveLoopObservedNormal, iterationPost, normalLoopExitPost, linkedWorkerExitFromConditionAt, closedLinkedWorkerConditionAtObserving,
    closedLinkedNormalConditionAt, linkedWorkerNormalFromConditionAt,
    and, and.child("intro"), and.child("left"), and.child("right"),
    linkedConditionPerformObservingAt, linkedConditionDoneObservingAt, linkedConditionRaiseObservingAt,
    linkedConditionDoneBindObservingAt, linkedConditionBindObservingAt, linkedConditionObserveNormalRepliesAt,
    linkedConditionBindCaptureObservingAt,
    linkedWorkerConditionAtObserving, linkedKnownVirtualSelectionConditionObservingAt,
    EffectCore.exit.child("ok"), EffectCore.exit.child("failed"), EffectCore.bind,
    linkedFactoryBindConditionObservingAt, linkedVirtualSlotNormalAt, linkedVirtualHandleNormalAt,
    linkedVirtualSlotNormalIntro, withLinkedVirtualSlotNormal, semantics.child("VirtualSlotReply"),
    linkedVirtualSlotInvocationConditionAt, linkedVirtualSlotNormalAfterRun, linkedVirtualSlotNormalAfterAtomic,
    linkedVirtualSlotNormalAfterRegistryGrowth, linkedInvokeNormalAt, entryRunKeepsRegistry, entryAtomicKeepsRegistry,
    linkedVirtualHandleNormalAfterGrowth,
    linkedWorkerNormalAfterGrowth,
    entryNominalAllocationDescription, semantics.child("RegisteredDescription"),
    liveState.child("intro"), sameNormalRegistry,
    entryRunKeepsNominalDescription, entryAtomicKeepsNominalDescription,
    option, option.child("some"), CorePrelude.EQ.child("refl"),
    EffectCore.exit, codeKey, semantics.child("tableShape"), normalExit, semantics.child("EntryState"),
    semantics.child("EntryAtomicStep"), semantics.child("EntryRuns"), semantics.child("entryRegistration"),
    EffectCore.exit.child("ok"), preludeName("lym.program.linking.linkEntry"),
)

private val entryAtomicNominalFieldWritten = semantics.child("entryAtomicNominalFieldWritten")
private val entryNominalAllocationField = semantics.child("entryNominalAllocationField")
private val linkedKnownNominalRead = callable.child("linkedKnownNominalReadConditionObservingAt")
internal val fieldCallbackNormalReferences = virtualNormalExitReferences + nominalNormalReferences +
    completionHeapReferences + setOf(entryAtomicNominalFieldWritten, entryNominalAllocationField, linkedKnownNominalRead,
        linkedCallbackFieldNormalAt, linkedCallbackFieldNormalIntro, withLinkedCallbackFieldNormal, semantics.child("nominalFieldHolds"),
        carryCallbackFieldAfterRead, carryCallbackFieldAfterSiblingWrite, semantics.child("nominalFieldKeysApart"))

internal data class NormalExitGoal(
    val context: CoreContext,
    val proposition: LymTerm,
    val prove: () -> LymTerm,
)

/** The actual linked computation and context to which the normal-exit certificate applies. */
internal class LinkedNormalExit(
    val calls: LinkedWorkerCalls, system: LymTerm, error: LymTerm, result: LymTerm, program: LymTerm,
    val nominalEntry: LinkedNominalEntry?,
) {
    val context = calls.context
    val universe = calls.universe
    val table = calls.tableAt(context)
    val base = calls.baseAt(context)
    val operands = listOf(system, error, result, table, base, program)
    val proposition: LymTerm get() = nominalEntry?.type(operands[2], operands[5])
        ?: applyConstant(linkedWorkerNormalExits, listOf(universe), operands)
}

internal class LinkedNormalExitGoal(val exit: LinkedNormalExit, val prove: () -> LymTerm)

internal fun normalCallbackParameters(arguments: EffectArgumentTelescope): List<Int> =
    arguments.callbackParameters.keys.toList()

internal fun linkedNormalRegistryType(system: LymTerm, error: LymTerm, table: LymTerm, universe: CoreLevel): LymTerm =
    applyConstant(semantics.child("LinkedRegistry"), listOf(universe), listOf(system, error, table))

internal fun linkedNormalRegistryGrowth(
    system: LymTerm, error: LymTerm, table: LymTerm, earlier: LymTerm, later: LymTerm, universe: CoreLevel,
): LymTerm = applyConstant(semantics.child("RegistryGrowth"), listOf(universe),
    linkedNormalRegistryIndices(system, error, table, universe) + listOf(earlier, later))

internal fun linkedNormalRegistryIndices(system: LymTerm, error: LymTerm, table: LymTerm, universe: CoreLevel): List<LymTerm> =
    listOf(system, applyConstant(codeKey, listOf(universe), listOf(system, error, table)),
        applyConstant(semantics.child("tableShape"), listOf(universe), listOf(system, error, table)))

internal fun linkedCallbackReceiptTypes(
    arguments: EffectArgumentTelescope, actuals: EffectCallPacketArguments, system: LymTerm, error: LymTerm, table: LymTerm,
    registry: LymTerm, universe: CoreLevel, parameters: List<Int> = normalCallbackParameters(arguments),
): List<LymTerm> = linkedCallbackReceipts(arguments, actuals, system, error, table, universe, parameters).map { it.type(registry) }

internal fun linkedCallbackReceipts(
    arguments: EffectArgumentTelescope, actuals: EffectCallPacketArguments, system: LymTerm, error: LymTerm, table: LymTerm,
    universe: CoreLevel, parameters: List<Int> = normalCallbackParameters(arguments),
): List<LinkedCallbackReceipt> = parameters.map { index ->
    val shape = checkNotNull(arguments.callbackShapeForPacket(index, actuals))
    LinkedCallbackReceipt(linkedCallbackNormalSignature(system, error, table, shape, universe), actuals.values[index])
}

internal class LinkedCallbackReceipt(private val signature: LinkedCallbackReceiptSignature, private val handle: LymTerm) {
    fun type(registry: LymTerm): LymTerm =
        applyConstant(linkedClosureNormalReceipt, signature.levels, signature.indices + listOf(registry, handle))

    fun carry(earlier: LymTerm, later: LymTerm, receipt: LymTerm, growth: LymTerm): LymTerm =
        applyConstant(carryLinkedClosureNormalReceipt, signature.levels, signature.indices + listOf(earlier, later, handle, receipt, growth))
}

internal class LinkedCallbackReceiptSignature(val levels: List<CoreLevel>, val indices: List<LymTerm>) {
    /** Replace only F in S, E, F, A, B, table. No invocation data changes. */
    fun nonthrowingView(): LinkedCallbackReceiptSignature =
        LinkedCallbackReceiptSignature(levels, indices.mapIndexed { i, type -> if (i == 2) EffectCallbackType.publicError else type })

    fun weaken(count: Int): LinkedCallbackReceiptSignature =
        LinkedCallbackReceiptSignature(levels, indices.map { it.weaken(count) })
}

internal fun linkedCallbackNormalSignature(
    system: LymTerm, error: LymTerm, table: LymTerm, shape: EffectCallbackType.Shape, universe: CoreLevel,
): LinkedCallbackReceiptSignature {
    if (!shape.hasSupportedBound || !shape.payloadUniverse.leq(universe)) {
        throw CoreKernelException("#nothrow callback payload exceeds the ambient computation's checked universe")
    }
    return LinkedCallbackReceiptSignature(listOf(universe, shape.argumentUniverse, shape.resultUniverse),
        listOf(system, error, shape.errorType, shape.argumentType, shape.resultFamily, table))
}

internal fun linkedInvocationNormalType(
    call: LinkedCallReference, accessor: (LName) -> LName, callbackFields: List<LinkedCallbackField> = emptyList(),
): LymTerm {
    fun conclusion(opened: LinkedCallReference, packet: LymTerm, at: LymTerm): LymTerm =
        applyConstant(linkedWorkerNormalExits, opened.rank, listOf(opened.system, opened.error,
            LymTerm.App(opened.resultFamily, packet), opened.table, at, opened.invoke(packet)))

    val underPacket = call.weaken(1)
    if (call.hasEntryAdmissions) {
        if (callbackFields.size != call.fieldAdmissions.size) {
            throw CoreKernelException("call to '${call.instance.target}' needs checked callback field receipts at its actual entry")
        }
        val packet = bound(0)
        val entry = LinkedNominalEntry(underPacket.system, underPacket.error, underPacket.table, underPacket.base,
            call.universe, accessor, call.nominalAdmissions, underPacket.arguments.decode(packet, accessor).values, callbackFields)
        return LymTerm.Pi("argument", call.argumentType, entry.type(LymTerm.App(underPacket.resultFamily, packet), underPacket.invoke(packet)))
    }
    return linkedInvocationWithReceipts(call, accessor) { added, at ->
        conclusion(underPacket.weaken(added), bound(added), at)
    }
}

/** Open the actual packet. A worker accepting callbacks is available in every
 * later registry where each supplied handle has a receipt. The conclusion
 * can describe the run itself or the particular handle returned by that run. */
internal fun linkedInvocationWithReceipts(
    call: LinkedCallReference, accessor: (LName) -> LName, conclusion: (addedUnderPacket: Int, registry: LymTerm) -> LymTerm,
): LymTerm {
    val underPacket = call.weaken(1)
    if (call.callbackParameters.isEmpty()) {
        return LymTerm.Pi("argument", call.argumentType, conclusion(0, underPacket.base))
    }
    val underRegistry = call.weaken(2)
    val underGrowth = call.weaken(3)
    val projected = underGrowth.arguments.decode(bound(2), accessor)
    val receipts = linkedCallbackReceiptTypes(underGrowth.arguments, projected, underGrowth.system, underGrowth.error,
        underGrowth.table, bound(1), underGrowth.universe, call.callbackParameters)
    val result = receipts.withIndex().reversed().fold(conclusion(2, bound(1)).weaken(receipts.size)) { body, (index, type) ->
        LymTerm.Pi("callbackNormal", type.weaken(index), body)
    }
    return LymTerm.Pi("argument", call.argumentType,
        LymTerm.Pi("registry", linkedNormalRegistryType(underPacket.system, underPacket.error, underPacket.table, call.universe),
            LymTerm.Pi("registryGrowth", linkedNormalRegistryGrowth(underRegistry.system, underRegistry.error, underRegistry.table,
                underRegistry.base, bound(0), call.universe), result)))
}

/** A published guarantee constrains the adapter selected by this factory at every accepted call. */
internal fun linkedFactoryWorkerNormalType(
    method: EffectBoundMethod, system: LymTerm, error: LymTerm, table: LymTerm, base: LymTerm, worker: LymTerm,
    accessor: (LName) -> LName,
): LymTerm = linkedFactoryWorkerType(method, accessor) { capture, packet ->
    val program = LymTerm.App(LymTerm.App(worker.weaken(2), capture), packet)
    val result = method.factoryResultFamily(bound(0), accessor).body
    applyConstant(linkedWorkerNormalExits, rank,
        listOf(system.weaken(2), error.weaken(2), result, table.weaken(2), base.weaken(2), program))
}

internal fun LinkedProofRegistry.advanceNormalFromEntry(
    scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, first: LymTerm, normal: LymTerm,
): LymTerm = advanceFromEntry(scope, normal) { before, after, growth, prior ->
    applyConstant(linkedWorkerNormalAfterGrowth, this.rank, listOf(system, error, result, tableAt(scope), before, after, first, prior, growth))
}

internal fun linkInvokedWorkerNormal(call: LinkedMethodInvocation, child: LymTerm): LymTerm =
    applyConstant(linkedWorkerInvokeNormal, rank, call.invokeArguments + listOf(call.selection, child))

internal data class NormalFailureRoute(val raw: Boolean, val packed: Boolean, val restoresPackets: Boolean)

private data class NormalExitSite(val terminator: SirEffectTerminator, val route: NormalFailureRoute)

private val SirEffectTerminator.Handling.bindsFailurePacket: Boolean
    get() = caughtType != null || state != null

private val SirEffectTerminator.Cleanup.bindsPendingPacket: Boolean
    get() = transfers.failure != null || state != null

/** Failures represented by a result packet and failures of the Core run have separate destinations. */
private fun normalExitTerminators(
    blocks: List<SirEffectBlock>, route: NormalFailureRoute, enterPartialLoops: Boolean,
    prunedHandlers: Set<SirEffectTerminator.Handling> = emptySet(),
): Sequence<NormalExitSite> = sequence {
    fun descend(region: SirEffectRegion, outgoing: NormalFailureRoute = route) =
        normalExitTerminators(region.blocks, outgoing, enterPartialLoops, prunedHandlers)
    for (block in blocks) {
        val end = block.end
        yield(NormalExitSite(end, route))
        when (end) {
            is SirEffectTerminator.Selection -> {
                yieldAll(descend(end.whenTrue))
                yieldAll(descend(end.whenFalse))
            }
            is SirEffectTerminator.Match -> for (case in end.cases) yieldAll(descend(case.region))
            is SirEffectTerminator.MatchException -> {
                yieldAll(descend(end.matched))
                yieldAll(descend(end.unmatched))
            }
            is SirEffectTerminator.UpcastException -> yieldAll(descend(end.body))
            is SirEffectTerminator.Handling -> {
                if (end.bindsFailurePacket) yieldAll(descend(end.protected, route.copy(packed = false, restoresPackets = false)))
                if (end !in prunedHandlers) yieldAll(descend(end.handler))
            }
            is SirEffectTerminator.Cleanup -> {
                val protected = when {
                    end.cleanupResult != null -> route.copy(packed = route.packed || (route.restoresPackets && end.transfers.failure != null))
                    end.bindsPendingPacket -> route.copy(packed = false, restoresPackets = false)
                    else -> route.copy(raw = false)
                }
                yieldAll(descend(end.protected, protected))
                yieldAll(descend(end.cleanup))
            }
            is SirEffectTerminator.Loop -> if (end.control !is SirLoopControl.Partial || (enterPartialLoops && route.raw)) {
                yieldAll(descend(end.iteration))
            }
            else -> Unit
        }
    }
}

internal data class NormalExitRequirements(
    val linked: LinkedWorkerRequirements, val peers: List<LName>, val restoresCleanup: Boolean,
    val loopRoutes: Map<Int, NormalFailureRoute>, val callbackCalls: Set<EffectCallInstance>, val hasMatch: Boolean,
)

internal fun normalExitRequirements(
    blocks: List<SirEffectBlock>, body: CheckedEffectBody, groupWorker: Boolean, hasRegisteredBackEdge: Boolean = false,
    inheritedRoute: NormalFailureRoute? = null,
    prunedHandlers: Set<SirEffectTerminator.Handling> = emptySet(),
    callbackParameters: List<Int> = emptyList(),
    namedCallbackParameters: (LName) -> List<Int> = { emptyList() },
    admitsNominalParameters: Boolean = false,
    entryAdmissions: List<CheckedNominalAdmission> = emptyList(),
    namedNominalAdmissions: (LName) -> List<CheckedNominalAdmission> = { emptyList() },
    namedFieldAdmissions: (LName) -> List<CheckedFieldCallbackAdmission> = { emptyList() },
): NormalExitRequirements? {
    val calls = mutableSetOf<EffectCallInstance>()
    val factories = mutableSetOf<LName>()
    val callbacks = mutableSetOf<EffectCallInstance>()
    val callbackAdapters = mutableSetOf<Int>()
    val callbackCalls = mutableSetOf<EffectCallInstance>()
    val returnedCalls = mutableSetOf<EffectCallInstance>()
    fun requireOriginalCallback(origin: CheckedCallbackSource?) {
        var source = origin
        while (source is CheckedCallbackSource.Binding) {
            when (val binding = source.site) {
                is SirEffectTerminator.BindFunction -> {
                    callbackCalls += binding.instance
                    return
                }
                is SirEffectTerminator.AdaptCallback -> source = body.callbackAdapterOrigins[binding.ordinal]
            }
        }
        while (source is CheckedCallbackSource.Returned) {
            when (val site = source.site) {
                is SirEffectTerminator.Invoke -> {
                    returnedCalls += site.instance
                    return
                }
                is SirEffectTerminator.InvokeCallback -> {
                    val parent = body.calls.callbackInvocations.getValue(site).origin
                    val binding = (parent as? CheckedCallbackSource.Binding)?.site as? SirEffectTerminator.BindFunction
                    if (binding != null) {
                        callbackCalls += binding.instance
                        returnedCalls += binding.instance
                        return
                    }
                    if (parent !is CheckedCallbackSource.Returned || parent.depth != source.depth + 1) {
                        throw CoreKernelException("a #nothrow proof needs a linked receipt for each returned callback")
                    }
                    source = parent
                }
                else -> throw CoreKernelException("a #nothrow proof needs a checked returning call")
            }
        }
    }
    val factoryNormals = mutableSetOf<LName>()
    val virtualSlots = mutableSetOf<LName>()
    val nominalAdmissions = entryAdmissions.associateByTo(linkedMapOf()) { it.parameter to it.call.slot }
    val fieldAdmissions = linkedMapOf<Pair<Int, NominalFieldName>, CheckedFieldCallbackAdmission>()
    val nominalCalls = linkedSetOf<EffectCallInstance>()
    fun requireVirtual(site: CheckedVirtualInvocationSite) {
        virtualSlots += site.call.slot
        if (admitsNominalParameters) site.nominalAdmission?.let {
            nominalAdmissions.putIfAbsent(it.parameter to it.call.slot, it)
        }
    }
    fun requireNominalCall(instance: EffectCallInstance, origins: Map<Int, Int>) {
        val admissions = namedNominalAdmissions(instance.target)
        if (admissions.isEmpty()) return
        nominalCalls += instance
        admissions.mapTo(virtualSlots) { it.call.slot }
        if (admitsNominalParameters) for (admission in admissions) {
            val parameter = origins[admission.parameter] ?: continue
            nominalAdmissions.putIfAbsent(parameter to admission.call.slot, admission.copy(parameter = parameter))
        }
    }
    val loops = sortedMapOf<Int, NormalFailureRoute>()
    var restoresCleanup = false
    var hasMatch = false
    var fieldCallbacks = false
    val root = inheritedRoute ?: NormalFailureRoute(raw = true, packed = !groupWorker, restoresPackets = true)
    val sites = normalExitTerminators(blocks, root, !groupWorker, prunedHandlers)
    for ((end, route) in sites) when (end) {
        is SirEffectTerminator.Invoke -> if ((end.instance in body.registeredCalls || end.target in body.recursiveSlots) &&
            route.raw && (route.packed || !end.capturesFailure || body.registeredCalls[end.instance]?.outcomeCarrier != null)) {
            calls += end.instance
            val actual = checkNotNull(body.calls.direct(end))
            requireNominalCall(end.instance, actual.nominalParameterOrigins)
            fieldCallbacks = fieldCallbacks || namedFieldAdmissions(end.target).isNotEmpty()
            actual.fieldCallbacks.forEach(::requireOriginalCallback)
            for (parameter in namedCallbackParameters(end.target)) {
                requireOriginalCallback(actual.callbackArguments[parameter])
            }
        }
        is SirEffectTerminator.InvokeBound -> if (route.raw && (route.packed || !end.capturesFailure ||
                body.calls.boundSignatures[end.target]?.outcomeCarrier != null)) {
            val virtual = body.calls.virtual(end)
            if (virtual == null) factoryNormals += end.target else requireVirtual(virtual)
        }
        is SirEffectTerminator.InvokeVirtual -> if (route.raw) requireVirtual(checkNotNull(body.calls.virtual(end)))
        is SirEffectTerminator.BindMethod -> if (end.virtual == null) factories += end.target
        is SirEffectTerminator.BindFunction -> callbacks += end.instance
        is SirEffectTerminator.AdaptCallback -> {
            callbackAdapters += end.ordinal
            requireOriginalCallback(body.callbackAdapterOrigins[end.ordinal])
        }
        is SirEffectTerminator.InvokeCallback -> if (route.raw) {
            val actual = body.calls.callbackInvocations.getValue(end)
            fieldCallbacks = fieldCallbacks || actual.fieldRead != null
            if (!groupWorker && callbackParameters.isEmpty()) actual.fieldAdmission?.let {
                fieldAdmissions.putIfAbsent(it.parameter to it.field, it)
            }
            requireOriginalCallback(actual.origin ?: actual.fieldSource)
            ((actual.origin as? CheckedCallbackSource.Binding)?.site as? SirEffectTerminator.BindFunction)?.let {
                requireNominalCall(it.instance, actual.nominalParameterOrigins)
            }
        }
        is SirEffectTerminator.AllocateObject -> factories += end.virtualFactories
        is SirEffectTerminator.Loop -> if (route.raw) {
            (end.control as? SirLoopControl.Partial)?.let { loops[it.ordinal] = route }
        }
        is SirEffectTerminator.Cleanup -> restoresCleanup = restoresCleanup || end.cleanupResult != null
        is SirEffectTerminator.Match -> hasMatch = true
        else -> Unit
    }
    factories.filterTo(factoryNormals) { target ->
        val factory = body.calls.boundSignatures.getValue(target)
        factory.signature.noThrow && factory.allocationSlot in virtualSlots
    }
    if (calls.isEmpty() && factories.isEmpty() && callbacks.isEmpty() && callbackAdapters.isEmpty() &&
        callbackCalls.isEmpty() && returnedCalls.isEmpty() && callbackParameters.isEmpty() && loops.isEmpty() &&
        nominalAdmissions.isEmpty() && !fieldCallbacks && !hasRegisteredBackEdge && !(groupWorker && hasMatch)) return null
    val linked = LinkedWorkerRequirements(body.registeredCalls.keys.filter { it in calls || it in callbackCalls || it in returnedCalls },
        body.factorySlots.keys.filter(factories::contains), loops.keys.toList(), factoryNormals.toSet(),
        callbacks = body.callbackSlots.keys.filter(callbacks::contains), callbackParameters = callbackParameters,
        callbackAdapters = body.callbackAdapterSlots.keys.filter(callbackAdapters::contains),
        nominalAdmissions = nominalAdmissions.values.sortedWith(compareBy({ it.parameter }, { it.call.slot.value })),
        nominalCalls = nominalCalls.toList(), fieldCallbacks = fieldCallbacks, returnedCalls = returnedCalls.toSet(),
        fieldAdmissions = fieldAdmissions.values.toList())
    return NormalExitRequirements(linked, body.recursiveSlots.keys.filter { EffectCallInstance(it) in calls }, restoresCleanup, loops.toMap(),
        callbackCalls.toSet(), hasMatch)
}

internal fun needsPortableControlNormal(sir: SirEffectFunction): Boolean =
    normalExitTerminators(sir.blocks, NormalFailureRoute(raw = true, packed = true, restoresPackets = true),
        enterPartialLoops = true).any { (it) ->
        it is SirEffectTerminator.Loop || it is SirEffectTerminator.Cleanup || it is SirEffectTerminator.Match ||
            it is SirEffectTerminator.Decide || (it is SirEffectTerminator.Handling && it.bindsFailurePacket)
    }

internal fun hasRestoredFailurePackets(sir: SirEffectFunction): Boolean = effectTerminators(sir.blocks).any {
    it is SirEffectTerminator.Cleanup && it.cleanupResult != null && it.transfers.failure != null
}

internal fun hasDiscardedRawExits(sir: SirEffectFunction): Boolean = effectTerminators(sir.blocks).any {
    it is SirEffectTerminator.Cleanup && !it.bindsPendingPacket && it.cleanupResult == null
}

internal fun linkedNormalExitGoal(
    kernel: LymKernel,
    linkedWorkers: CheckedLinkedWorkers,
    requirements: LinkedWorkerRequirements,
    accessor: (LName) -> LName,
    prunedHandlers: Set<SirEffectTerminator.Handling>,
): LinkedNormalExitGoal {
    val body = linkedWorkers.body
    val sir = linkedWorkers.sir
    val calls = LinkedWorkerCalls.prepare(body.context, linkedWorkers, requirements, accessor, kernel = kernel) { scope, call, callee ->
        // A registered outcome adapter returns either source exit as an ordinary reply.
        if (call.outcomeCarrier == null && !callee.hasNormalExitProof) {
            throw CoreKernelException("call to '${callee.name}' needs a checked #nothrow proof")
        }
        val packetScope = scope.extend("argument", call.argumentType)
        val underPacket = call.weaken(1)
        val arguments = underPacket.arguments.decode(bound(0), accessor).values
        val fields = call.fieldAdmissions.at(kernel, packetScope, arguments, underPacket.system, underPacket.error,
            underPacket.table, underPacket.universe)
        linkedInvocationNormalType(call, accessor, fields)
    }
    val context = calls.context
    val added = context.size - body.context.size
    val system = linkedWorkers.systemAt(context)
    val error = linkedWorkers.errorAt(context)
    val result = body.resultAt(context)
    val program = applyConstant(sir.name, sir.workerUniverses, (context.size - 1 downTo added).map { bound(it) })
    val firstValue = body.context.size - body.arguments.workerDomains.size
    val nominalEntry = if (requirements.nominalAdmissions.isNotEmpty() || requirements.fieldAdmissions.isNotEmpty()) {
        val arguments = body.arguments.parameterTypes.indices.map { bound(context.size - firstValue - 1 - it) }
        val table = calls.tableAt(context)
        val fields = requirements.fieldAdmissions.at(kernel, context, arguments, system, error, table, calls.universe)
        LinkedNominalEntry(system, error, table, calls.baseAt(context), calls.universe, accessor,
            requirements.nominalAdmissions, arguments, fields)
    } else null
    val exit = LinkedNormalExit(calls, system, error, result, program, nominalEntry)
    return LinkedNormalExitGoal(exit) {
        val code = linkedWorkers.entry(added)
        val registry = calls.registry()
        if (nominalEntry != null) {
            NormalExitProof(kernel, conditional = closedCallPolicy(context, error, registry), accessor = accessor,
                prunedHandlers = prunedHandlers, universe = registry.universe, fieldCallbacks = requirements.fieldCallbacks)
                .proveVirtual(context, system, error, result, code, registry, admitted = nominalEntry)
        } else if (body.calls.hasVirtualCalls || requirements.nominalCalls.isNotEmpty() || requirements.fieldCallbacks ||
            requirements.returnedCalls.isNotEmpty()) {
            proveWithoutOpenCalls(kernel, context, system, error, result, code, registry, accessor,
                prunedHandlers = prunedHandlers, virtual = true, fieldCallbacks = requirements.fieldCallbacks)
        } else if (hasRestoredFailurePackets(sir) || requirements.callbacks.isNotEmpty() ||
            requirements.callbackAdapters.isNotEmpty()) {
            proveWithoutOpenCalls(kernel, context, system, error, result, code, registry, accessor, prunedHandlers = prunedHandlers)
        } else NormalExitProof(kernel, accessor = accessor, prunedHandlers = prunedHandlers, universe = calls.universe)
            .prove(context, system, error, result, code, registry)
    }
}

private fun proveWithoutOpenCalls(
    kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm,
    code: EffectProofCode, registry: LinkedProofRegistry, accessor: ((LName) -> LName)? = null,
    facts: List<LymTerm> = emptyList(), acceptBindReply: LymTerm? = null,
    prunedHandlers: Set<SirEffectTerminator.Handling> = emptySet(),
    virtual: Boolean = false,
    fieldCallbacks: Boolean = false,
): LymTerm {
    val normal = NormalExitProof(kernel, conditional = closedCallPolicy(scope, error, registry), accessor = accessor,
        prunedHandlers = prunedHandlers, universe = registry.universe, fieldCallbacks = fieldCallbacks)
    val proof = if (virtual) normal.proveVirtual(scope, system, error, result, code, registry) else
        normal.prove(scope, system, error, result, code, registry, facts = facts, acceptBindReply = acceptBindReply)
    return applyConstant(linkedWorkerNormalFromCondition, registry.rank,
        listOf(system, error, result, registry.tableAt(scope), registry.baseAt(scope), code.computation, proof))
}

internal fun provePortableControlNormal(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, leafSearch: ScopedProofSearch?,
    prunedHandlers: Set<SirEffectTerminator.Handling>,
): LymTerm {
    val body = linkedWorkers.body
    val context = body.context
    val system = linkedWorkers.systemAt(context)
    val error = linkedWorkers.errorAt(context)
    return NormalExitProof(kernel, leafSearch = leafSearch, prunedHandlers = prunedHandlers, universe = body.workUniverse)
        .prove(context, system, error, body.resultType, linkedWorkers.entry(0))
}

internal class LinkedNormalCallPoint(
    val scope: CoreContext, val system: LymTerm, val error: LymTerm, val registry: LinkedProofRegistry,
    val operands: List<LymTerm>, val arguments: List<LymTerm>, val before: LymTerm, val tableAtCall: LymTerm, val growth: LymTerm,
)

internal class ConditionalNormalProof(
    val policy: (CoreContext) -> LymTerm, val closesCalls: Boolean = false,
    val permits: ((LinkedNormalCallPoint) -> LymTerm?)? = null,
)

internal fun linkedNormalStateType(system: LymTerm, error: LymTerm, table: LymTerm, universe: CoreLevel): LymTerm =
    applyConstant(semantics.child("EntryState"), listOf(universe), listOf(system, error, table))

internal fun linkedNormalStateRegistry(
    system: LymTerm, error: LymTerm, table: LymTerm, before: LymTerm, universe: CoreLevel, accessor: (LName) -> LName,
): LymTerm = applyConstant(accessor(semantics.child("LiveState").child("table")), listOf(universe),
    linkedNormalRegistryIndices(system, error, table, universe) + before)

internal fun closedCallPolicy(scope: CoreContext, error: LymTerm, registry: LinkedProofRegistry): ConditionalNormalProof =
    ConditionalNormalProof({ local ->
        val system = bound(local.size - 1)
        applyConstant(staticLinkedNormalCalls, registry.rank, listOf(system, error.weaken(local.size - scope.size),
            registry.tableAt(local), applyConstant(noNormalCalls, registry.rank, listOf(system))))
    }, closesCalls = true)

internal val normalValuePostReferences = portableControlNormalReferences + setOf(
    EffectCore.exit.child("ok"), EffectCore.exit.child("failed"), normalExit,
)

internal val linkedNormalValuePostReferences = normalValuePostReferences + linkedConditionReferences + setOf(
    linkedWorkerObservedExit, closedLinkedWorkerObservation, linkedWorkerExitFromCondition,
)

/** Qualify the normal reply of the actual worker. Exceptional exits impose no value postcondition. */
internal fun normalValuePostType(
    system: LymTerm, error: LymTerm, result: LymTerm, worker: LymTerm, predicate: LymTerm.Lam,
    universe: CoreLevel,
): LymTerm = applyConstant(workerConditionWith, listOf(universe),
    listOf(system, error, result, worker, ExitObservation(predicate, anyValue(error)).predicate(error, result, universe)))

internal fun linkedNormalValuePostType(
    system: LymTerm, error: LymTerm, result: LymTerm, table: LymTerm, base: LymTerm, worker: LymTerm, predicate: LymTerm.Lam,
    universe: CoreLevel,
): LymTerm = applyConstant(linkedWorkerObservedExit, listOf(universe),
    listOf(system, error, result, table, base, worker, ExitObservation(predicate, anyValue(error)).predicate(error, result, universe)))

internal fun proveNormalValuePost(
    kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm,
    code: EffectProofCode, predicate: LymTerm.Lam, universe: CoreLevel, registry: LinkedProofRegistry? = null,
): LymTerm {
    val observation = ExitObservation(predicate, anyValue(error))
    if (registry == null) return NormalExitProof(kernel, universe = universe)
        .prove(scope, system, error, result, code, observation = observation)
    val proof = NormalExitProof(kernel, conditional = closedCallPolicy(scope, error, registry), signedValuePosts = true, universe = universe)
        .prove(scope, system, error, result, code, registry, observation)
    return applyConstant(linkedWorkerExitFromCondition, registry.rank, listOf(system, error, result, registry.tableAt(scope),
        registry.baseAt(scope), code.computation, observation.predicate(error, result, universe), proof))
}

internal class HandlerExclusionUnproved(val failure: CoreKernelException) : RuntimeException(failure)

internal class NormalExitProof(
    private val kernel: LymKernel,
    private val leafSearch: ScopedProofSearch? = null,
    private val conditional: ConditionalNormalProof? = null,
    private val accessor: ((LName) -> LName)? = null,
    private val prunedHandlers: Set<SirEffectTerminator.Handling> = emptySet(),
    private val signedValuePosts: Boolean = false,
    private val universe: CoreLevel = level(0),
    private val fieldCallbacks: Boolean = false,
) {
    private val rank: List<CoreLevel> = listOf(universe)

    fun prove(
        scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, code: EffectProofCode,
        registry: LinkedProofRegistry? = null, observation: ExitObservation? = null, facts: List<LymTerm> = emptyList(),
        acceptBindReply: LymTerm? = null,
    ): LymTerm {
        // Facts belong to the incoming program point, including a bind whose
        // first computation is another invocation. Keep them under its reply.
        val checked = if (observation == null) emptyList() else code.staticFacts()
        val known = if (checked.isEmpty()) facts else facts + checked.map { it.ascribed() }
        return proveAt(scope, system, error, result, code, registry, observation, known, acceptBindReply)
    }

    private fun proveAt(
        scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, code: EffectProofCode,
        registry: LinkedProofRegistry?, observation: ExitObservation?, facts: List<LymTerm>, acceptBindReply: LymTerm?,
    ): LymTerm {
        val computation = code.computation
        val linkedParameters = registry?.let { listOf(it.tableAt(scope), it.baseAt(scope)) }.orEmpty()
        val linked = listOf(system, error, result) + linkedParameters
        val policy = conditional?.policy?.invoke(scope)
        val parameters = linked + listOfNotNull(policy)
        val observed = observation?.predicate(error, result, universe)
        val actualObservation = observation ?: normalObservation(error, result)
        fun applyRule(portable: LName, linked: LName, arguments: List<LymTerm>): LymTerm =
            applyConstant(if (registry == null) portable else linked, rank, arguments)

        fun compositionRule(portable: LName, linked: LName, open: LName, arguments: List<LymTerm>): LymTerm =
            if (policy == null) applyRule(portable, linked, arguments) else applyConstant(open, rank, arguments)

        fun goal(selected: LymTerm): LymTerm = if (observed == null) {
            compositionRule(workerNormalExits, linkedWorkerNormalExits, linkedWorkerNormalCondition, parameters + selected)
        } else applyRule(workerConditionWith, linkedWorkerConditionWith, parameters + listOf(selected, observed))

        fun fromNormal(evidence: LymTerm, type: LymTerm = result, selected: LymTerm = computation,
                       requested: ExitObservation? = observation): LymTerm {
            if (requested == null) return evidence
            val inner = scope.extend("value", type)
            val accepted = LymTerm.App(requested.ok.weaken(1), bound(0))
            val each = LymTerm.Lam(type, solveExitObservation(kernel, inner, accepted, facts.map { it.weaken(1) }))
            return applyRule(workerConditionNormalImpliesWith, linkedConditionNormalImpliesWith,
                listOf(system, error, type) + linkedParameters + listOfNotNull(policy) +
                    listOf(selected, requested.ok, requested.failed, evidence, each))
        }

        fun observeFromOrdinary(): LymTerm = fromNormal(prove(scope, system, error, result, code, facts = facts))

        fun assumedCall(first: LymTerm, site: EffectProofInvocation?): LymTerm? {
            val permit = conditional?.permits ?: return null
            val attached = registry ?: return null
            val allowed = policy ?: return null
            val raw = kernel.whnf(scope, first).constantApplication()
            if (raw?.first?.name != EffectCore.invoke || raw.second.size != 6) return null
            val operands = raw.second.drop(2)
            val values = when (site) {
                is EffectProofInvocation.Recursive -> site.actualArguments
                is EffectProofInvocation.Named -> site.actualArguments
                else -> emptyList()
            }
            val projection = checkNotNull(accessor)
            val before = linkedNormalStateType(system, error, attached.tableAt(scope), universe)
            val observed = scope.extend("before", before)
            val world = system.weaken(1)
            val failure = error.weaken(1)
            val table = attached.tableAt(observed)
            val at = linkedNormalStateRegistry(world, failure, table, bound(0), universe, projection)
            val growth = linkedNormalRegistryGrowth(world, failure, table, attached.baseAt(observed), at, universe)
            val witness = permit(LinkedNormalCallPoint(observed.extend("growth", growth), system.weaken(2), error.weaken(2),
                attached, operands.map { it.weaken(2) }, values.map { it.weaken(2) }, bound(1), at.weaken(1), bound(0))) ?: return null
            return applyConstant(linkedAssumeNormalCall, rank, listOf(system, error) + linkedParameters + allowed + operands +
                LymTerm.Lam("before", before, LymTerm.Lam("growth", growth, witness)))
        }

        fun structuralNormal(): LymTerm {
            assumedCall(computation, null)?.let { return fromNormal(it) }
            val condition = proveNormalExitCondition(kernel, scope, system, error, result, computation, leafSearch, universe)
            val law = applyConstant(checkedWorkerNormalExits, rank, listOf(system, error, result, computation, condition))
            val normal = if (registry == null) law else applyConstant(linkedWorkerExistingNormal, rank, linked + listOf(computation, law))
            return fromNormal(if (policy == null) normal else applyConstant(closedLinkedNormalCondition, rank, parameters + listOf(computation, normal)))
        }

        fun proveTail(reply: LymTerm, next: LymTerm): LymTerm {
            val tail = prove(scope.extend("reply", reply), system.weaken(1), error.weaken(1), result.weaken(1),
                code.resume(next, bound(0), addedBinders = 1), registry, observation?.weaken(1), facts.map { it.weaken(1) })
            return LymTerm.Lam(reply, tail)
        }

        fun bindProof(reply: LymTerm, first: LymTerm, next: LymTerm, prefix: LymTerm,
                      tail: LymTerm = proveTail(reply, next)): LymTerm =
            compositionRule(workerBindNormal, linkedWorkerBindNormal, linkedConditionBind,
                parameters + listOf(reply, first, next, prefix, tail))

        fun closedInvocation(site: EffectProofInvocation?, first: LymTerm, reply: LymTerm): LymTerm? {
            if (registry == null) return null
            if (signedValuePosts && (site is EffectProofInvocation.Named || site is EffectProofInvocation.Callback)) return null
            return closedInvocation(scope, system, error, reply, site, first, registry, policy) ?: assumedCall(first, site)
        }

        fun proveSignedObservation(
            site: EffectProofInvocation?, program: LymTerm, reply: LymTerm,
            compose: (LymTerm, LymTerm, LymTerm) -> LymTerm,
        ): LymTerm? {
            if (!signedValuePosts || registry == null) return null
            val signed = when (site) {
                is EffectProofInvocation.Named -> registry.valuePostAt(scope, site)
                is EffectProofInvocation.Callback -> registry.callbackValuePostAt(scope, system, error, reply, program, site)
                is EffectProofInvocation.Bound -> registry.boundValuePostAt(scope, system, error, reply, site)
                else -> null
            } ?: return null
            val premises = listOf(system, error, reply) + linkedParameters + checkNotNull(policy)
            val observation = ExitObservation(signed.predicate, anyValue(error)).predicate(error, reply, universe)
            val law = applyConstant(closedLinkedWorkerObservation, rank, premises + listOf(program, observation, signed.law))
            return try {
                compose(signed.predicate, observation, law)
            } catch (_: CoreKernelException) {
                null
            }
        }

        fun proveCaptured(step: EffectProofStep.Bind, captured: EffectCapturedInvocation): LymTerm {
            val output = checkNotNull(observed)
            val callParameters = listOf(system, error, captured.reply) + linkedParameters + listOfNotNull(policy)
            val outcome = step.reply
            fun compose(raw: LymTerm, proof: LymTerm): LymTerm {
                val property = LymTerm.App(raw.weaken(1), bound(0))
                val at = scope.extend("exit", outcome).extend("observed", property)
                val tail = prove(at, system.weaken(2), error.weaken(2), result.weaken(2),
                    code.resume(step.next, bound(1), addedBinders = 2), registry, actualObservation.weaken(2),
                    facts.map { it.weaken(2) } + bound(0))
                return applyConstant(linkedConditionBindCaptureWith, rank, callParameters + listOf(result, captured.call,
                    step.next, raw, output, proof, LymTerm.Lam(outcome, LymTerm.Lam(property, tail))))
            }
            val any = anyValue(outcome)
            try {
                return compose(any, applyConstant(linkedConditionAlways, rank, callParameters + captured.call))
            } catch (unproved: CoreKernelException) {
                // A handled exception may have no normal-exit premise. Do not mask
                // the continuation's failed obligation by seeking a nonexistent law.
                proveSignedObservation(captured.site, captured.call, captured.reply) { _, observation, law ->
                    compose(observation, law)
                }?.let { return it }
                val named = (captured.site as? EffectProofInvocation.Named)?.instance
                if (!signedValuePosts && (policy == null || conditional?.closesCalls == true) && named != null &&
                    registry?.hasRegisteredLaw(named) == false) {
                    throw CoreKernelException("cannot prove the continuation for every allowed exit of '${named.target}': " +
                        unproved.message).also { it.initCause(unproved) }
                }
                val normal = closedInvocation(captured.site, captured.call, captured.reply)
                    ?: prove(scope, system, error, captured.reply, EffectProofCode.structural(captured.call), registry)
                return compose(normalObservation(error, captured.reply).predicate(error, captured.reply, universe), normal)
            }
        }

        val step = code.step(kernel, scope)
        val impossible = facts.firstOrNull { kernel.whnf(scope, kernel.infer(scope, it)) == CorePrelude.falseType() }
        if (impossible != null) return applyConstant(falseElim, emptyList(), listOf(goal(computation), impossible))
        fun alwaysAccepts(type: LymTerm, predicate: LymTerm): Boolean =
            kernel.whnf(scope.extend("value", type), LymTerm.App(predicate.weaken(1), bound(0))) == LymTerm.Const(LName("lym.core.True"))
        if (observation != null && alwaysAccepts(result, observation.ok) && alwaysAccepts(error, observation.failed)) {
            val witness = LymTerm.Const(LName("lym.core.True.intro"))
            return applyRule(workerConditionEveryExitWith, linkedConditionEveryExitWith, parameters + listOf(computation,
                observation.ok, observation.failed, LymTerm.Lam(result, witness), LymTerm.Lam(error, witness)))
        }
        if (step is EffectProofStep.Exit && observed != null) {
            val fact = solveExitObservation(kernel, scope,
                LymTerm.App(observed, observedExit(error, result, step.raised, step.value, universe)), facts)
            val arguments = parameters + listOf(step.value, observed, fact)
            return if (step.raised) applyRule(workerConditionRaiseWith, linkedConditionRaiseWith, arguments)
                else applyRule(workerConditionDoneWith, linkedConditionDoneWith, arguments)
        }
        if (step is EffectProofStep.Request) {
            val (reply, request, next) = step
            if (policy != null && observed == null && registry != null &&
                step.allocation?.slots?.any(registry::hasVirtualWorkerNormal) == true) {
                return proveVirtual(scope, system, error, result, code, registry, facts)
            }
            if (observed != null) return applyRule(workerConditionPerformWith, linkedConditionPerformWith,
                parameters + listOf(reply, request, next, observed, proveTail(reply, next)))
            return compositionRule(workerPerformNormal, linkedWorkerPerformNormal, linkedConditionPerform,
                parameters + listOf(reply, request, next, proveTail(reply, next)))
        }
        if (step is EffectProofStep.Handle) {
            if (registry == null && observed != null) return observeFromOrdinary()
            val handler = code.resume(step.handler, bound(0), addedBinders = 1, exceptional = true)
            val recovered = prove(scope.extend("caught", error), system.weaken(1), error.weaken(1), result.weaken(1), handler,
                registry, observation?.weaken(1), facts.map { it.weaken(1) })
            if (observed != null) {
                val prefix = prove(scope, system, error, result, code.first(step.first), registry,
                    ExitObservation(actualObservation.ok, anyValue(error)), facts)
                return applyConstant(linkedConditionHandleWith, rank,
                    parameters + listOf(step.first, step.handler, observed, prefix, LymTerm.Lam(error, recovered)))
            }
            return compositionRule(workerHandleNormal, linkedWorkerHandleNormal, linkedConditionHandle,
                parameters + listOf(step.first, step.handler, LymTerm.Lam(error, recovered)))
        }
        if (step is EffectProofStep.Cleanup) {
            if (registry == null && observed != null) return observeFromOrdinary()
            val restoresException = step.resumedFlow.exceptional == null &&
                (step.protectedFlow.exceptional != null || step.cleanupFlow.exceptional != null)
            if (policy != null && (observed != null || restoresException)) {
                val savedType = step.protectedType
                val pendingType = step.cleanupFamily.domain
                val output = actualObservation.predicate(error, result, universe)
                fun compose(raw: LymTerm, first: LymTerm, acceptCleaned: LymTerm): LymTerm {
                    val property = LymTerm.App(raw.weaken(1), bound(0))
                    val atPending = scope.extend("saved", pendingType).extend("observed", property)
                    val accepted = LymTerm.App(acceptCleaned.weaken(2), bound(1))
                    val cleaned = step.cleanupTypeAt(bound(1), addedBinders = 2)
                    val second = prove(atPending, system.weaken(2), error.weaken(2), cleaned,
                        code.cleanup(step.cleanup, bound(1), addedBinders = 2), registry,
                        ExitObservation(accepted, actualObservation.failed.weaken(2)), facts.map { it.weaken(2) } + bound(0))
                    val cleanedFact = LymTerm.App(accepted.weaken(1), bound(0))
                    val atResume = atPending.extend("cleaned", cleaned).extend("observed", cleanedFact)
                    val restored = prove(atResume, system.weaken(4), error.weaken(4), result.weaken(4),
                        code.resumeCleanup(step.resume, bound(3), bound(1), addedBinders = 4), registry,
                        actualObservation.weaken(4), facts.map { it.weaken(4) } + listOf(bound(2), bound(0)))
                    return applyConstant(linkedConditionCleanupWith, rank,
                        listOf(system, error, savedType) + linkedParameters + listOf(policy, step.cleanupFamily, result,
                            step.first, step.cleanup, step.resume, raw, acceptCleaned, output, first,
                            LymTerm.Lam(pendingType, LymTerm.Lam(property, second)),
                            LymTerm.Lam(pendingType, LymTerm.Lam(property, LymTerm.Lam(cleaned, LymTerm.Lam(cleanedFact, restored))))))
                }
                val acceptsCleaned = LymTerm.Lam(pendingType, anyValue(step.cleanupFamily.body))
                fun withSuccess(accept: LymTerm, cleaned: LymTerm): LymTerm {
                    val required = ExitObservation(accept, noValue(error))
                    val first = prove(scope, system, error, savedType, code.first(step.first), registry, required, facts)
                    return compose(required.predicate(error, savedType, universe), first, cleaned)
                }
                try {
                    val always = applyConstant(linkedConditionAlways, rank,
                        listOf(system, error, savedType) + linkedParameters + listOf(policy, step.first))
                    return compose(anyValue(pendingType), always, acceptsCleaned)
                } catch (_: CoreKernelException) {
                    val acceptsSaved = excludesPackedFailure(step.protectedFlow)
                    try {
                        return withSuccess(anyValue(savedType), acceptsCleaned)
                    } catch (_: CoreKernelException) {
                        val clean = if (step.cleanupFlow.exceptional == null) acceptsCleaned else
                            LymTerm.Lam(pendingType, excludesPackedFailure(step.cleanupFlow))
                        return withSuccess(acceptsSaved, clean)
                    }
                }
            }
            if (step.discardsRawExit && policy == null) {
                return if (registry == null) structuralNormal()
                else proveWithoutOpenCalls(kernel, scope, system, error, result, code, registry, accessor, facts,
                    prunedHandlers = prunedHandlers)
            }
            val first = if (step.discardsRawExit) null else try {
                prove(scope, system, error, step.protectedType, code.first(step.first), registry, facts = facts)
            } catch (protectedNotNormal: CoreKernelException) {
                if (policy == null) {
                    // A cleanup can replace a pending failure. Check the completed computation in that case.
                    return try {
                        structuralNormal()
                    } catch (_: CoreKernelException) {
                        throw protectedNotNormal
                    }
                }
                null
            }
            val savedType = step.protectedType
            val observed = if (first == null) step.cleanupFamily.domain else savedType
            fun pending(depth: Int): LymTerm {
                val value = bound(depth - 1)
                return if (first == null) value else applyConstant(EffectCore.exit.child("ok"), rank,
                    listOf(error.weaken(depth), savedType.weaken(depth), value))
            }
            val atPending = scope.extend("saved", observed)
            val cleaned = step.cleanupTypeAt(pending(1), addedBinders = 1)
            val cleanup = LymTerm.Lam(observed, prove(atPending, system.weaken(1), error.weaken(1),
                cleaned, code.cleanup(step.cleanup, pending(1), addedBinders = 1), registry,
                facts = facts.map { it.weaken(1) }))
            val atResume = atPending.extend("cleaned", cleaned)
            val resume = code.resumeCleanup(step.resume, pending(2), bound(0), addedBinders = 2)
            val normal = if (policy == null) {
                proveNormalExitCondition(kernel, atResume, system.weaken(2), error.weaken(2), result.weaken(2),
                    resume.computation, workUniverse = universe, code = resume)
            } else {
                prove(atResume, system.weaken(2), error.weaken(2), result.weaken(2),
                    resume, registry, facts = facts.map { it.weaken(2) })
            }
            val resumed = LymTerm.Lam(observed, LymTerm.Lam(cleaned, normal))
            val arguments = listOf(system, error, savedType) + linkedParameters + listOfNotNull(policy) +
                listOf(step.cleanupFamily, result, step.first, step.cleanup, step.resume) + listOfNotNull(first) + listOf(cleanup, resumed)
            val condition = if (first == null) linkedConditionCleanup else linkedConditionAfterConditionalCleanup
            return compositionRule(workerContinueAfterCleanupIndexedNormal, linkedWorkerContinueAfterCleanupIndexedNormal, condition, arguments)
        }
        if (step is EffectProofStep.Bind) {
            val captured = step.capturedInvocation
            if (captured != null && observed != null) {
                return if (registry == null) observeFromOrdinary() else proveCaptured(step, captured)
            }
            step.callbackCreation?.let { creation ->
                val predicate = observed ?: normalPredicate(error, result)
                return checkNotNull(registry).bindCallback(kernel, scope, system, error, result, checkNotNull(policy),
                    predicate, code, step, creation, FactoryProofContinuation.Ordinary { inner, continuation, opened ->
                        val added = inner.size - scope.size
                        prove(inner, system.weaken(added), error.weaken(added), result.weaken(added), continuation, opened,
                            observation?.weaken(added), facts.map { it.weaken(added) })
                    })
            }
            step.callbackAdaptation?.let { adaptation ->
                val predicate = observed ?: normalPredicate(error, result)
                return checkNotNull(registry).adaptCallback(kernel, scope, system, error, result, checkNotNull(policy),
                    predicate, code, step, adaptation, FactoryProofContinuation.Ordinary { inner, continuation, opened ->
                        val added = inner.size - scope.size
                        prove(inner, system.weaken(added), error.weaken(added), result.weaken(added), continuation, opened,
                            observation?.weaken(added), facts.map { it.weaken(added) })
                    })
            }
            step.methodCreation?.let { creation ->
                val rule = when {
                    policy == null -> linkedWorkerBindFactoryNormal
                    observed == null -> linkedConditionFactory
                    else -> linkedFactoryBindConditionWith
                }
                return checkNotNull(registry).bindFactory(kernel, scope, system, error,
                    code, step, creation, rule, parameters, listOfNotNull(observed)) { inner, continuation, opened ->
                    val added = inner.size - scope.size
                    prove(inner, system.weaken(added), error.weaken(added), result.weaken(added), continuation, opened,
                        observation?.weaken(added), facts.map { it.weaken(added) })
                }
            }
            val (reply, first, next) = step
            val prefix = code.first(first)
            val returned = step.returned ?: prefix.checkedReturnValue()
            if (returned != null) {
                val proved = if (observed == null) emptyList() else prefix.staticFacts()
                val reached = if (proved.isEmpty()) facts else facts + proved.map { it.ascribed() }
                val tail = prove(scope, system, error, result, code.resume(next, returned), registry, observation, reached)
                val arguments = parameters + listOf(reply, returned, next)
                if (observed != null || policy != null) return applyRule(workerConditionDoneBindWith, linkedConditionDoneBindWith,
                    arguments + listOf(observed ?: actualObservation.predicate(error, result, universe), tail))
                return applyRule(workerDoneBindNormal, linkedWorkerDoneBindNormal, arguments + tail)
            }
            val headNormal = closedInvocation(step.invocation, first, reply)
                ?: loopHead(scope, system, error, code, registry, policy, step)
            fun observeBind(accepted: LymTerm, known: LymTerm? = null): LymTerm {
                val property = LymTerm.App(accepted.weaken(1), bound(0))
                val atReply = scope.extend("reply", reply).extend("observed", property)
                val tail = prove(atReply, system.weaken(2), error.weaken(2), result.weaken(2),
                    code.resume(next, bound(1), addedBinders = 2), registry, actualObservation.weaken(2),
                    facts.map { it.weaken(2) } + bound(0))
                val prefixObservation = ExitObservation(accepted, actualObservation.failed)
                val head = try {
                    known ?: headNormal?.let { fromNormal(it, reply, first, prefixObservation) }
                        ?: prove(scope, system, error, reply, prefix, registry, prefixObservation, facts)
                } catch (failure: CoreKernelException) {
                    if (step.unreachableHandler in prunedHandlers) throw HandlerExclusionUnproved(failure)
                    throw failure
                }
                val requested = observed ?: actualObservation.predicate(error, result, universe)
                return applyRule(workerConditionBindWith, linkedConditionBindWith,
                    parameters + listOf(reply, first, next, accepted, requested, head, LymTerm.Lam(reply, LymTerm.Lam(property, tail))))
            }
            if (acceptBindReply != null) return observeBind(acceptBindReply)
            val flow = step.replyFlow
            fun observeWithoutFailure(layout: EffectRegionOutput): LymTerm {
                val accepted = excludesPackedFailure(layout)
                if (registry != null && policy == null) {
                    return proveWithoutOpenCalls(kernel, scope, system, error, result, code, registry, accessor, facts,
                        accepted, prunedHandlers)
                }
                return observeBind(accepted)
            }
            if (step.unreachableHandler in prunedHandlers) return observeWithoutFailure(checkNotNull(flow))
            if (observed != null) {
                try {
                    return observeBind(anyValue(reply))
                } catch (genericFailure: CoreKernelException) {
                    if (signedValuePosts && alwaysAccepts(error, actualObservation.failed)) {
                        proveSignedObservation(step.invocation, first, reply) { accepted, _, law ->
                            observeBind(accepted, law)
                        }?.let { return it }
                    }
                    // A normal reply of the requested type can carry the result observation into the continuation.
                    if (kernel.isTypeDefEq(scope, reply, result)) {
                        try {
                            return observeBind(actualObservation.ok)
                        } catch (_: CoreKernelException) {
                            // The continuation may establish the observation only after specializing the selection.
                        }
                    }
                    if (flow is EffectRegionResult && (flow.exceptional != null || flow.outward != null)) {
                        val local = actualObservation.ok.takeIf { kernel.isTypeDefEq(scope, flow.normal, result) }
                        val outward = flow.outward?.takeIf { kernel.isTypeDefEq(scope, it, result) }?.let { actualObservation.ok }
                        if (local != null || outward != null) {
                            try {
                                return observeBind(observesPackedSuccess(flow, local, outward))
                            } catch (_: CoreKernelException) {
                                // The continuation may establish the condition after specializing the selection.
                            }
                        }
                    }
                    if (flow?.exceptional != null) {
                        try {
                            return observeBind(excludesPackedFailure(flow))
                        } catch (_: CoreKernelException) {
                            // The authored postcondition can also depend directly on the selected branch.
                        }
                    }
                    val selection = prefix.checkedSelection()
                    if (selection != null && !selection.observesSubject && selection.knownConstructor(kernel, scope) == null) {
                        proveObservedSelection(kernel, scope, prefix, selection, { goal(computation) }, facts) {
                            inner, specialize, _, selectedFacts ->
                            prove(inner, specialize(system), specialize(error), specialize(result), code.specialize(specialize),
                                registry, observation.map(specialize), selectedFacts)
                        }?.let { return it }
                    }
                    // A prefix that only raises cannot invoke a normal continuation.
                    try {
                        return observeBind(noValue(reply))
                    } catch (_: CoreKernelException) {
                        throw genericFailure
                    }
                }
            }
            if (headNormal == null) {
                proveEffectBindSelection(kernel, scope, code, prefix, { goal(computation) }) { inner, specialize, selected ->
                    prove(inner, specialize(system), specialize(error), specialize(result), selected, registry,
                        facts = facts.map(specialize))
                }?.let { return it }
            }
            if (flow?.exceptional != null) {
                val tail = try {
                    proveTail(reply, next)
                } catch (_: CoreKernelException) {
                    return observeWithoutFailure(flow)
                }
                val head = headNormal ?: prove(scope, system, error, reply, prefix, registry, facts = facts)
                return bindProof(reply, first, next, head, tail)
            }
            val head = headNormal ?: prove(scope, system, error, reply, prefix, registry, facts = facts)
            return bindProof(reply, first, next, head)
        }
        if (step is EffectProofStep.Elimination) {
            proveObservedSelection(kernel, scope, code, step, ::goal, facts) { inner, specialize, arm, selectedFacts ->
                prove(inner, specialize(system), specialize(error), specialize(result), arm, registry,
                    observation?.map(specialize), selectedFacts)
            }?.let { return it }
        }

        return structuralNormal()
    }

    private fun loopHead(
        scope: CoreContext, system: LymTerm, error: LymTerm, code: EffectProofCode, registry: LinkedProofRegistry?,
        policy: LymTerm?, step: EffectProofStep.Bind,
    ): LymTerm? {
        val loop = step.loop ?: return null
        if (policy != null && conditional?.closesCalls != true) return null
        val proof = loopNormal(scope, system, error, step.reply, code, registry, loop)
        if (policy == null) return proof
        val linked = checkNotNull(registry)
        return applyConstant(closedLinkedNormalCondition, rank,
            listOf(system, error, step.reply, linked.tableAt(scope), linked.baseAt(scope), policy, step.first, proof))
    }

    private fun loopNormal(
        scope: CoreContext, system: LymTerm, error: LymTerm, reply: LymTerm, code: EffectProofCode,
        registry: LinkedProofRegistry?, loop: EffectProofLoop,
    ): LymTerm {
        val linkedParameters = registry?.let { listOf(it.tableAt(scope), it.baseAt(scope)) }.orEmpty()
        fun iterationNormal(inner: CoreContext, action: LymTerm, iteration: EffectProofCode): LymTerm {
            val world = system.weaken(1)
            val failure = error.weaken(1)
            val proof = prove(inner, world, failure, action, iteration, registry)
            if (conditional == null) return proof
            val linked = checkNotNull(registry)
            return applyConstant(linkedWorkerNormalFromCondition, rank,
                listOf(world, failure, action, linked.tableAt(inner), linked.baseAt(inner), iteration.computation, proof))
        }
        return when (loop) {
            is EffectProofLoop.Measured -> {
                val each = code.proveIteration(scope, loop, reply, ::iterationNormal)
                applyConstant(if (registry == null) measuredNormal else measuredLinkedNormal, rank,
                    listOf(system, error, loop.state, reply) + linkedParameters + listOf(loop.measure, loop.step, each, loop.initial))
            }
            is EffectProofLoop.Recursive -> {
                val linked = checkNotNull(registry)
                val (deployed, selected) = linked.recursiveLoop(scope, loop.ordinal)
                val rounds = deployed.rounds(loop.state, reply, loop.captures, linked.baseAt(scope), selected)
                val each = code.proveRecursiveIteration(scope, loop, reply, rounds.step, ::iterationNormal)
                applyConstant(recursiveLoopNormal, rank, listOf(system, error, loop.state, reply) + linkedParameters +
                    listOf(rounds.call, rounds.step, rounds.again, rounds.enter, rounds.stable, each, loop.initial))
            }
        }
    }

    private data class PlacedAllocation(
        val descriptor: LymTerm, val address: LymTerm, val slots: List<EffectProofVirtualSlot>, val evidence: LymTerm,
    ) {
        fun map(transform: (LymTerm) -> LymTerm): PlacedAllocation = PlacedAllocation(
            transform(descriptor), transform(address), slots.map { it.copy(handle = transform(it.handle)) }, transform(evidence))
    }

    private data class SlotNormal(val call: VirtualEffectCall, val address: LymTerm, val proof: LymTerm) {
        fun map(transform: (LymTerm) -> LymTerm): SlotNormal = copy(address = transform(address), proof = transform(proof))
    }

    private data class BoundSlotNormal(
        val call: VirtualEffectCall, val address: LymTerm, val handle: LymTerm, val normal: LymTerm,
    ) {
        fun map(transform: (LymTerm) -> LymTerm): BoundSlotNormal =
            BoundSlotNormal(call, transform(address), transform(handle), transform(normal))
    }

    private data class NormalLoopRound(
        val observed: LymTerm, val measure: IterationMeasure?,
        val header: List<CheckedVirtualJoin>, val exit: List<CheckedVirtualJoin>,
        val base: LymTerm, val allocations: Int, val slots: Int, val bindings: Int,
    )

    private fun NormalLoopRound.map(transform: (LymTerm) -> LymTerm): NormalLoopRound =
        copy(observed = transform(observed), measure = measure?.map(transform),
            base = transform(base), header = header.map { it.map(transform) }, exit = exit.map { it.map(transform) })

    private sealed interface ObservedExitRoute {
        fun map(transform: (LymTerm) -> LymTerm): ObservedExitRoute

        data class Bind(val next: LymTerm) : ObservedExitRoute {
            override fun map(transform: (LymTerm) -> LymTerm) = Bind(transform(next))
        }

        data class Cleanup(val run: LymTerm, val resume: LymTerm, val family: LymTerm.Lam) : ObservedExitRoute {
            override fun map(transform: (LymTerm) -> LymTerm) =
                Cleanup(transform(run), transform(resume), transform(family) as LymTerm.Lam)
        }

        data class Restore(val resume: LymTerm, val saved: LymTerm) : ObservedExitRoute {
            override fun map(transform: (LymTerm) -> LymTerm) = Restore(transform(resume), transform(saved))
        }
    }

    private data class ObservedExitContinuation(
        val result: LymTerm, val owner: EffectProofCode.Continuations, val route: ObservedExitRoute,
        val observed: LymTerm, val receivers: List<CheckedVirtualJoin>, val round: NormalLoopRound?,
        val outer: ObservedExitContinuation?,
    ) {
        fun observesFailure(): Boolean = route is ObservedExitRoute.Cleanup || outer?.observesFailure() == true
    }

    private fun ObservedExitContinuation.map(transform: (LymTerm) -> LymTerm): ObservedExitContinuation =
        copy(result = transform(result), owner = owner.specialize(transform), route = route.map(transform), observed = transform(observed),
            receivers = receivers.map { it.map(transform) }, round = round?.map(transform), outer = outer?.map(transform))

    private data class HeldCallbackField(
        val type: LymTerm, val receiver: LymTerm, val key: LymTerm, val value: LymTerm, val held: LymTerm,
    ) {
        fun map(transform: (LymTerm) -> LymTerm) = HeldCallbackField(
            transform(type), transform(receiver), transform(key), transform(value), transform(held))
    }

    private data class FreshCallbackObject(
        val address: LymTerm, val descriptor: LymTerm, val contents: LymTerm,
        val before: LymTerm, val reply: LymTerm, val after: LymTerm, val step: LymTerm,
    ) {
        fun map(transform: (LymTerm) -> LymTerm) = FreshCallbackObject(transform(address), transform(descriptor),
            transform(contents), transform(before), transform(reply), transform(after), transform(step))
    }

    private data class AdmittedCallbackField(val place: CallbackFieldPlace, val receipt: LymTerm) {
        fun map(transform: (LymTerm) -> LymTerm) = AdmittedCallbackField(place.map(transform), transform(receipt))
    }

    private data class NormalProofPoint(
        val result: LymTerm, val state: LymTerm, val growth: LymTerm,
        val allocations: List<PlacedAllocation> = emptyList(),
        val slots: List<SlotNormal> = emptyList(), val bindings: List<BoundSlotNormal> = emptyList(),
        val returnedReceivers: List<CheckedVirtualJoin> = emptyList(),
        val facts: List<LymTerm> = emptyList(),
        val loopRound: NormalLoopRound? = null,
        val pending: ObservedExitContinuation? = null,
        val callbackField: HeldCallbackField? = null,
        val freshCallbackObject: FreshCallbackObject? = null,
        val admittedCallbackFields: List<AdmittedCallbackField> = emptyList(),
        val measuredField: MeasuredFieldNormalPoint? = null,
        val measuredClosures: List<ReceivedMeasuredClosure> = emptyList(),
    ) {
        fun leave(destination: ObservedExitContinuation) = copy(result = destination.result, returnedReceivers = destination.receivers,
            loopRound = destination.round, pending = destination.outer)
    }

    private fun NormalProofPoint.map(transform: (LymTerm) -> LymTerm): NormalProofPoint = NormalProofPoint(
        transform(result), transform(state), transform(growth), allocations.map { it.map(transform) },
        slots.map { it.map(transform) }, bindings.map { it.map(transform) },
        returnedReceivers.map { it.map(transform) }, facts.map(transform),
        loopRound?.map(transform), pending?.map(transform), callbackField?.map(transform), freshCallbackObject?.map(transform),
        admittedCallbackFields.map { it.map(transform) }, measuredField?.map(transform), measuredClosures.map { it.map(transform) },
    )

    private fun proofContinuation(
        scope: CoreContext, rule: LymTerm, names: List<String>, prove: (CoreContext) -> LymTerm,
    ): LymTerm {
        val callback = kernel.whnf(scope, kernel.infer(scope, rule)) as LymTerm.Pi
        var inner = scope
        var remaining = callback.domain
        val binders = names.map { name ->
            val binder = kernel.whnf(inner, remaining) as LymTerm.Pi
            inner = inner.extend(name, binder.domain)
            remaining = binder.codomain
            binder.domain
        }
        return LymTerm.App(rule, binders.foldRight(prove(inner)) { type, body -> LymTerm.Lam(type, body) })
    }

    fun proveVirtual(
        scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, code: EffectProofCode,
        registry: LinkedProofRegistry, facts: List<LymTerm> = emptyList(), admitted: LinkedNominalEntry? = null,
        measured: MeasuredFieldNormalEntry? = null, forward: ReturnedClosureContract? = null,
    ): LymTerm {
        val project = checkNotNull(accessor)
        val issued = forward?.observation()

        fun proveAt(
            inner: CoreContext, continuation: EffectProofCode, point: NormalProofPoint,
            currentRegistry: LinkedProofRegistry, step: EffectProofStep? = null,
        ): LymTerm {
            val returned = point.result
            val before = point.state
            val growth = point.growth
            val objects = point.allocations
            val depth = inner.size - scope.size
            val world = system.weaken(depth)
            val failure = error.weaken(depth)
            val allowed = checkNotNull(conditional).policy(inner)
            val table = currentRegistry.tableAt(inner)
            val base = currentRegistry.baseAt(inner)
            val live = linkedNormalRegistryIndices(world, failure, table, universe)
            val atState = listOf(world, failure, returned, table)
            val linked = atState + base + allowed
            val stateType = linkedNormalStateType(world, failure, table, universe)

            fun registryAt(state: LymTerm, added: Int = 0): LymTerm =
                linkedNormalStateRegistry(world.weaken(added), failure.weaken(added), table.weaken(added), state, universe, project)

            fun currentHeap(): LymTerm = applyConstant(project(liveState.child("heap")), rank, live + before)

            fun key(call: VirtualEffectCall): LymTerm = CorePrelude.textLiteral(call.slot.value)

            fun signature(call: VirtualEffectCall, added: Int = 0): List<LymTerm> {
                val family = call.resultFamily(project)
                return listOf(world.weaken(added), failure.weaken(added), family.domain, family, table.weaken(added))
            }

            fun slotType(call: VirtualEffectCall, address: LymTerm, state: LymTerm, added: Int = 0): LymTerm =
                applyConstant(linkedVirtualSlotNormalAt, rank, signature(call, added) + listOf(address, key(call), state))

            fun address(join: CheckedVirtualJoin, call: VirtualEffectCall, reply: LymTerm, added: Int = 0): LymTerm =
                LymTerm.App(call.receiverAddress, join.receiver.body.weaken(added, under = 1).instantiateArguments(listOf(reply)))

            fun receivers(joins: List<CheckedVirtualJoin>, reply: LymTerm, added: Int = 0): List<Pair<VirtualEffectCall, LymTerm>> =
                joins.flatMap { join -> join.slots.map { call -> call to address(join, call, reply, added) } }

            fun accepted(type: LymTerm, joins: List<CheckedVirtualJoin>): LymTerm {
                val predicates = receivers(joins, bound(1), 2).map { (call, receiver) -> slotType(call, receiver, bound(0), added = 2) }
                val joined = ProofConjunction(predicates + LymTerm.Const(LName("lym.core.True")))
                return LymTerm.Lam(type, LymTerm.Lam(stateType.weaken(1), joined.type))
            }

            fun observeReply(type: LymTerm, accepted: LymTerm, failed: LymTerm): LymTerm {
                val exitType = applyConstant(EffectCore.exit, rank, listOf(failure, type))
                return LymTerm.Lam(exitType, LymTerm.Lam(stateType.weaken(1), ExitObservation(
                    LymTerm.Lam(type.weaken(2), LymTerm.App(LymTerm.App(accepted.weaken(3), bound(0)), bound(1))),
                    LymTerm.Lam(failure.weaken(2), LymTerm.App(LymTerm.App(failed.weaken(3), bound(0)), bound(1))),
                ).predicate(failure.weaken(2), type.weaken(2), universe).let { LymTerm.App(it, bound(1)) }))
            }

            fun observeNormal(type: LymTerm, joins: List<CheckedVirtualJoin>): LymTerm = observeReply(type, accepted(type, joins),
                LymTerm.Lam(failure, LymTerm.Lam(stateType.weaken(1), CorePrelude.falseType())))

            fun observationOf(target: NormalProofPoint): LymTerm = target.pending?.observed
                ?: target.loopRound?.observed ?: issued?.weaken(depth) ?: observeNormal(target.result, target.returnedReceivers)

            fun watchFailure(type: LymTerm, observed: LymTerm): LymTerm {
                val raised = observedExit(failure.weaken(2), type.weaken(2), true, bound(1), universe)
                return LymTerm.Lam(failure, LymTerm.Lam(stateType.weaken(1),
                    LymTerm.App(LymTerm.App(observed.weaken(2), raised), bound(0))))
            }

            val observed = observationOf(point)
            fun goal(program: LymTerm): LymTerm = applyConstant(linkedWorkerConditionAtObserving, rank,
                atState + allowed + listOf(program, observed, before))

            fun invoked(call: VirtualEffectCall, address: LymTerm, handle: LymTerm, arg: LymTerm): List<LymTerm> {
                val packet = call.boundPacket(address, arg, project)
                val family = call.signature.boundResultFamily(project)
                return listOf(family.domain, family, handle, packet)
            }

            fun carriedBound(
                binding: BoundSlotNormal, added: Int, after: LymTerm, registryGrowth: LymTerm,
            ): BoundSlotNormal {
                val (call, address, handle, normal) = binding.map { it.weaken(added) }
                val carried = applyConstant(linkedVirtualHandleNormalAfterGrowth, rank, signature(call, added) +
                    listOf(address, before.weaken(added), after, handle, registryGrowth, normal))
                return BoundSlotNormal(call, address, handle, carried)
            }

            fun afterRun(
                prior: NormalProofPoint, type: LymTerm, program: LymTerm, reply: LymTerm, after: LymTerm,
                run: LymTerm, added: Int, knownGrowth: LymTerm? = null,
            ): NormalProofPoint {
                val out = observedExit(failure.weaken(added), type, false, reply, universe)
                val transition = listOf(program, prior.state, out, after)
                val operands = listOf(world.weaken(added), failure.weaken(added), type, table.weaken(added)) + transition
                val delta = if (knownGrowth == null || prior.bindings.isNotEmpty() || prior.measuredClosures.isNotEmpty()) {
                    applyConstant(entryRunKeepsRegistry, rank, operands + run)
                } else null
                val reached = knownGrowth ?: applyConstant(concatenateNormalRegistryGrowth, rank,
                    live.map { it.weaken(added) } + listOf(base.weaken(added), registryAt(prior.state, added),
                        registryAt(after, added), prior.growth, checkNotNull(delta)))
                val allocations = prior.allocations.map { known -> known.copy(evidence =
                    applyConstant(entryRunKeepsNominalDescription, rank,
                        operands + listOf(known.address, known.descriptor, known.evidence, run))) }
                val slots = prior.slots.map { slot -> slot.copy(proof = applyConstant(linkedVirtualSlotNormalAfterRun, rank,
                    signature(slot.call, added) + listOf(type, slot.address, key(slot.call)) +
                        transition + listOf(run, slot.proof))) }
                val bindings = prior.bindings.map { capture -> capture.copy(normal =
                    applyConstant(linkedVirtualHandleNormalAfterGrowth, rank, signature(capture.call, added) +
                        listOf(capture.address, prior.state, after, capture.handle, checkNotNull(delta), capture.normal))) }
                val closures = prior.measuredClosures.map { it.carry(registryAt(prior.state, added), registryAt(after, added), checkNotNull(delta)) }
                return prior.copy(state = after, growth = reached, allocations = allocations, slots = slots, bindings = bindings,
                    callbackField = null, freshCallbackObject = null, admittedCallbackFields = emptyList(), measuredField = null,
                    measuredClosures = closures)
            }

            fun readiness(
                at: NormalProofPoint, added: Int, extra: List<Pair<VirtualEffectCall, LymTerm>> = emptyList(),
                from: LymTerm = base.weaken(added),
            ): ProofConjunction {
                val indices = live.map { it.weaken(added) }
                val grew = linkedNormalRegistryGrowth(world.weaken(added), failure.weaken(added), table.weaken(added),
                    from, registryAt(at.state, added), universe)
                val heap = applyConstant(project(liveState.child("heap")), rank, indices + at.state)
                val nominal = at.allocations.map {
                    applyConstant(semantics.child("RegisteredDescription"), rank,
                        listOf(world.weaken(added), heap, it.address, it.descriptor))
                }
                val slots = at.slots.map { slotType(it.call, it.address, at.state, added) }
                val bindings = at.bindings.map {
                    applyConstant(linkedVirtualHandleNormalAt, rank,
                        signature(it.call, added) + listOf(it.address, at.state, it.handle))
                }
                val addedSlots = extra.map { (call, receiver) -> slotType(call, receiver, at.state, added) }
                return ProofConjunction(listOf(grew) + nominal + slots + bindings + addedSlots)
            }

            fun reopen(
                state: LymTerm, witness: LymTerm, added: Int, extra: List<Pair<VirtualEffectCall, LymTerm>> = emptyList(),
            ): NormalProofPoint {
                val at = point.map { it.weaken(added) }.copy(state = state, returnedReceivers = emptyList(), loopRound = null,
                    pending = null, callbackField = null, freshCallbackObject = null, admittedCallbackFields = emptyList(),
                    measuredField = null, measuredClosures = emptyList())
                val proofs = readiness(at, added, extra).projections(witness)
                var position = 1
                val allocations = at.allocations.map { it.copy(evidence = proofs[position++]) }
                val slots = at.slots.map { it.copy(proof = proofs[position++]) }
                val bindings = at.bindings.map { it.copy(normal = proofs[position++]) }
                val dynamic = extra.map { (call, receiver) -> SlotNormal(call, receiver, proofs[position++]) }
                return at.copy(growth = proofs.first(), allocations = allocations, slots = slots + dynamic, bindings = bindings)
            }

            fun packReady(
                at: NormalProofPoint, added: Int, extra: List<SlotNormal> = emptyList(), from: LymTerm = base.weaken(added),
            ): LymTerm = readiness(at, added, extra.map { it.call to it.address }, from).introduce(
                listOf(at.growth) + at.allocations.map { it.evidence } + at.slots.map { it.proof } +
                    at.bindings.map { it.normal } + extra.map { it.proof })

            fun loopReadiness(): ProofConjunction =
                readiness(point.map { it.weaken(1) }.copy(state = bound(0)), 1)

            fun readyIteration(
                round: CoreContext, action: LymTerm, code: EffectProofCode, closed: Boolean,
                header: List<CheckedVirtualJoin> = emptyList(), observation: ((Int) -> NormalLoopRound)? = null,
            ): LymTerm {
                val roundDepth = round.size - inner.size
                val entryDepth = roundDepth + 1
                val atEntry = point.map { it.weaken(entryDepth) }.copy(state = bound(0))
                val state = stateType.weaken(roundDepth)
                val admission = readiness(atEntry, entryDepth, receivers(header, bound(1), entryDepth)).type
                val entered = round.extend("state", state).extend("ready", admission)
                val added = entered.size - inner.size
                val reached = reopen(bound(1), bound(0), added, receivers(header, bound(2), added))
                    .copy(result = action.weaken(2), loopRound = observation?.invoke(added))
                val iteration = code.weaken(2)
                val proof = proveAt(entered, iteration, reached, currentRegistry)
                val checked = if (!closed) proof else {
                    val indices = listOf(world.weaken(added), failure.weaken(added), reached.result, table.weaken(added), iteration.computation)
                    val observed = reached.loopRound?.observed
                    val rule = if (observed == null) linkedWorkerNormalFromConditionAt else linkedWorkerExitFromConditionAt
                    applyConstant(rule, rank, indices + listOfNotNull(observed) + listOf(reached.state, proof))
                }
                return LymTerm.Lam(state, LymTerm.Lam(admission, checked))
            }

            fun retainAfterPrefix(rule: LymTerm): LymTerm = proofContinuation(inner, rule,
                listOf("result", "prefix", "before", "ready", "reply", "after", "run")) {
                val prior = reopen(bound(4), bound(3), 7)
                val reached = afterRun(prior, bound(6), bound(5), bound(2), bound(1), bound(0), 7)
                packReady(reached, 7)
            }

            fun measuredAt(step: EffectProofStep.Bind, loop: EffectProofLoop.Measured): LymTerm {
                val each = continuation.proveIteration(inner, loop, step.reply) { round, action, code ->
                    readyIteration(round, action, code, closed = false)
                }
                val rule = applyConstant(measuredLinkedConditionAt, rank,
                    listOf(world, failure, loop.state, step.reply, table, allowed, loop.measure, loop.step,
                        LymTerm.Lam(stateType, loopReadiness().type), each))
                return listOf(loop.initial, before, packReady(point, 0)).fold(retainAfterPrefix(rule), LymTerm::App)
            }

            fun recursiveAt(step: EffectProofStep.Bind, loop: EffectProofLoop.Recursive): LymTerm {
                val (deployed, selected) = currentRegistry.recursiveLoop(inner, loop.ordinal)
                val rounds = deployed.rounds(loop.state, step.reply, loop.captures, base, selected)
                val each = continuation.proveRecursiveIteration(inner, loop, step.reply, rounds.step) { round, action, code ->
                    readyIteration(round, action, code, closed = true)
                }
                val readiness = loopReadiness()
                val ready = LymTerm.Lam(stateType, readiness.type)
                val registryGrowth = LymTerm.Lam(stateType,
                    LymTerm.Lam(readiness.type, readiness.map { it.weaken(1) }.project(0, bound(0))))
                val rule = applyConstant(recursiveLoopReadyNormal, rank,
                    listOf(world, failure, loop.state, step.reply, table, base, rounds.call, rounds.step, rounds.again,
                        rounds.enter, rounds.stable, ready, registryGrowth, each))
                val proof = listOf(loop.initial, before, packReady(point, 0)).fold(retainAfterPrefix(rule), LymTerm::App)
                return applyConstant(closedLinkedNormalConditionAt, rank,
                    listOf(world, failure, step.reply, table, allowed, step.first, before, proof))
            }

            fun sameAddress(left: LymTerm, right: LymTerm): Boolean =
                kernel.isDefEq(inner, LymTerm.Const(CorePrelude.NAT), left, right)

            fun sameCallbackField(read: CallbackFieldPlace, address: LymTerm, key: LymTerm, type: LymTerm): Boolean =
                read.key == key && kernel.isTypeDefEq(inner, read.type, type) && sameAddress(read.address, address)

            fun sameDescription(first: LymTerm, second: LymTerm): Boolean =
                kernel.isDefEq(inner, kernel.infer(inner, first), first, second)

            fun admittedField(read: CallbackFieldPlace): AdmittedCallbackField? = point.admittedCallbackFields.firstOrNull {
                sameCallbackField(read, it.place.address, it.place.key, it.place.type) &&
                    (read.allocation == null || sameDescription(read.allocation.descriptor, checkNotNull(it.place.allocation).descriptor))
            }

            fun heldCallbackField(read: CallbackFieldPlace): HeldCallbackField? {
                point.callbackField?.takeIf { sameCallbackField(read, it.receiver, it.key, it.type) }?.let { return it }
                point.measuredField?.takeIf { sameCallbackField(read, it.field.address, it.field.key, it.field.type) }?.let { field ->
                    val pieces = checkNotNull(kernel.whnf(inner, kernel.infer(inner, field.available)).constantApplication()).second
                    return HeldCallbackField(read.type, read.address, read.key, field.handle,
                        ProofConjunction(pieces).project(1, field.available))
                }
                val fresh = point.freshCallbackObject?.takeIf { sameAddress(read.address, it.address) } ?: return null
                val field = CompletionField(world, universe, read.type, read.address, read.key, fresh.descriptor)
                val held = applyConstant(entryNominalAllocationField, rank,
                    listOf(world, failure, read.type, table, fresh.descriptor, fresh.contents, read.key,
                        field.member, fresh.before, fresh.reply, fresh.after, fresh.step))
                val value = checkNotNull(kernel.infer(inner, held).constantApplication()).second.last()
                return HeldCallbackField(read.type, read.address, read.key, kernel.whnf(inner, value), held)
            }

            fun receivedSlot(call: VirtualEffectCall, address: LymTerm): LymTerm? =
                point.slots.lastOrNull { it.call.slot == call.slot && sameAddress(address, it.address) }?.proof

            fun localSlot(call: VirtualEffectCall, address: LymTerm): Pair<LymTerm, LymTerm>? {
                val receiver = objects.lastOrNull { sameAddress(address, it.address) } ?: return null
                val slot = receiver.slots.firstOrNull { it.slot == call.slot && currentRegistry.hasVirtualWorkerNormal(it) }
                    ?: return null
                val handleType = call.handleType(world, project)
                val declared = slot.declaredAt(world, currentHeap(), address, receiver.descriptor, receiver.evidence, handleType)
                return slot.handle to declared
            }

            fun slotNormal(call: VirtualEffectCall, address: LymTerm): LymTerm? {
                receivedSlot(call, address)?.let { return it }
                val (handle, declared) = localSlot(call, address) ?: return null
                val family = call.resultFamily(project)
                val argumentType = family.domain
                val inside = inner.extend("argument", argumentType)
                val actual = bound(0)
                val packet = call.boundPacket(address.weaken(1), actual, project)
                val law = currentRegistry.virtualWorkerNormal(inside, world.weaken(1), failure.weaken(1), call.slot, handle.weaken(1), packet)
                val operation = applyConstant(EffectCore.invoke, rank, listOf(world.weaken(1), failure.weaken(1)) +
                    invoked(call, address.weaken(1), handle.weaken(1), actual))
                val extended = applyConstant(linkedWorkerNormalAfterGrowth, rank,
                    listOf(world.weaken(1), failure.weaken(1), family.body, table.weaken(1), base.weaken(1),
                        registryAt(before.weaken(1), 1), operation, law, growth.weaken(1)))
                return applyConstant(linkedVirtualSlotNormalIntro, rank, signature(call) +
                    listOf(address, key(call), before, handle, declared, LymTerm.Lam(argumentType, extended)))
            }

            fun proveReceivers(needs: List<Pair<VirtualEffectCall, LymTerm>>): List<SlotNormal> =
                needs.map { (call, receiver) ->
                    val receipt = slotNormal(call, receiver)
                        ?: throw CoreKernelException("virtual slot '${call.slot}' needs evidence for the actual carried or returned receiver")
                    SlotNormal(call, receiver, receipt)
                }

            fun exitEvidence(joins: List<CheckedVirtualJoin>, reply: LymTerm): LymTerm {
                val slots = proveReceivers(receivers(joins, reply))
                return ProofConjunction(slots.map { slotType(it.call, it.address, before) } + LymTerm.Const(LName("lym.core.True")))
                    .introduce(slots.map { it.proof } + trueIntro)
            }

            fun carriedReadiness(participants: CheckedLoopVirtualReceivers): ProofConjunction {
                val atEntry = point.map { it.weaken(2) }.copy(state = bound(0))
                return readiness(atEntry, 2, receivers(participants.header, bound(1), 2))
            }

            fun normalRound(
                added: Int, participants: CheckedLoopVirtualReceivers, post: LymTerm, measure: IterationMeasure? = null,
            ): NormalLoopRound = NormalLoopRound(post, measure,
                participants.header.map { it.map { term -> term.weaken(added) } },
                participants.exit.map { it.map { term -> term.weaken(added) } },
                base.weaken(added), point.allocations.size, point.slots.size, point.bindings.size)

            fun measuredWithReceivers(
                step: EffectProofStep.Bind, loop: EffectProofLoop.Measured, participants: CheckedLoopVirtualReceivers,
            ): LymTerm {
                val header = carriedReadiness(participants)
                val ready = LymTerm.Lam(loop.state, LymTerm.Lam(stateType.weaken(1), header.type))
                val exit = observeNormal(step.reply, participants.exit)
                val each = continuation.proveIteration(inner, loop, step.reply) { round, action, code ->
                    readyIteration(round, action, code, closed = false, header = participants.header) { added ->
                        val state = loop.state.weaken(added)
                        val measure = loop.measure.weaken(added)
                        val current = bound(2)
                        val post = applyConstant(measuredIterationPost, listOf(universe, universe.succ()),
                            listOf(failure.weaken(added), stateType.weaken(added), state, step.reply.weaken(added),
                                measure, current, ready.weaken(added), exit.weaken(added)))
                        normalRound(added, participants, post, IterationMeasure(state, measure, current))
                    }
                }
                val initial = packReady(point, 0, proveReceivers(receivers(participants.header, loop.initial)))
                return applyConstant(measuredLinkedConditionWithInvariantAt, rank,
                    listOf(world, failure, loop.state, step.reply, table, allowed, loop.measure, loop.step, ready, exit,
                        each, loop.initial, before, initial))
            }

            fun recursiveWithReceivers(
                step: EffectProofStep.Bind, loop: EffectProofLoop.Recursive, participants: CheckedLoopVirtualReceivers,
            ): LymTerm {
                val (deployed, selected) = currentRegistry.recursiveLoop(inner, loop.ordinal)
                val rounds = deployed.rounds(loop.state, step.reply, loop.captures, base, selected)
                val header = carriedReadiness(participants)
                val ready = LymTerm.Lam(loop.state, LymTerm.Lam(stateType.weaken(1), header.type))
                val registryGrowth = LymTerm.Lam(loop.state, LymTerm.Lam(stateType.weaken(1),
                    LymTerm.Lam(header.type, header.map { it.weaken(1) }.project(0, bound(0)))))
                val reply = accepted(step.reply, participants.exit)
                val observationLevels = listOf(universe, universe.succ())
                val exit = applyConstant(normalLoopExitPost, observationLevels, listOf(failure, stateType, step.reply, reply))
                val observed = applyConstant(iterationPost, observationLevels,
                    listOf(failure, stateType, loop.state, step.reply, ready, exit))
                val each = continuation.proveRecursiveIteration(inner, loop, step.reply, rounds.step) { round, action, code ->
                    readyIteration(round, action, code, closed = true, header = participants.header) { added ->
                        normalRound(added, participants, observed.weaken(added))
                    }
                }
                val initial = packReady(point, 0, proveReceivers(receivers(participants.header, loop.initial)))
                val proof = applyConstant(recursiveLoopObservedNormal, rank,
                    listOf(world, failure, loop.state, step.reply, table, base, rounds.call, rounds.step, rounds.again,
                        rounds.enter, rounds.stable, ready, registryGrowth, reply, each, loop.initial, before, initial))
                return applyConstant(closedLinkedWorkerConditionAtObserving, rank,
                    listOf(world, failure, step.reply, table, allowed, step.first, exit, before, proof))
            }

            fun loopAt(step: EffectProofStep.Bind, joins: List<CheckedVirtualJoin>, participants: CheckedLoopVirtualReceivers?): LymTerm? {
                val loop = step.loop
                if (loop is EffectProofLoop.Measured && participants != null) return measuredWithReceivers(step, loop, participants)
                if (loop is EffectProofLoop.Recursive && participants != null && conditional.closesCalls) {
                    return recursiveWithReceivers(step, loop, participants)
                }
                if (joins.isNotEmpty() || (point.slots.isEmpty() && point.bindings.isEmpty() && point.allocations.isEmpty())) return null
                return when (loop) {
                    is EffectProofLoop.Measured -> measuredAt(step, loop)
                    is EffectProofLoop.Recursive -> if (conditional.closesCalls) recursiveAt(step, loop) else null
                    null -> null
                }
            }

            fun loopRoundEvidence(round: NormalLoopRound, exit: EffectProofStep.Exit): LymTerm =
                when (val transfer = iterationTransfer(kernel, inner, exit, round.measure, project)) {
                    is LoopIterationTransfer.Back -> {
                        val retained = point.copy(
                            growth = currentRegistry.growthAt(inner, world, failure, registryAt(before), growth, from = round.base),
                            allocations = point.allocations.take(round.allocations),
                            slots = point.slots.take(round.slots),
                            bindings = point.bindings.take(round.bindings))
                        packReady(retained, 0, proveReceivers(receivers(round.header, transfer.next)), from = round.base)
                    }
                    is LoopIterationTransfer.Normal -> exitEvidence(round.exit, transfer.reply)
                    is LoopIterationTransfer.Raised -> throw CoreKernelException("an iteration may fail")
                }

            fun virtualHead(bind: EffectProofStep.Bind, virtual: EffectProofVirtualCall): LymTerm {
                val call = virtual.call
                val selected = virtual.selectedHandle
                if (selected == null) {
                    val receipt = slotNormal(call, virtual.address)
                        ?: throw CoreKernelException("virtual slot '${call.slot}' needs allocation evidence for its actual receiver")
                    return applyConstant(linkedVirtualSlotInvocationConditionAt, rank,
                        signature(call) + listOf(base, allowed, virtual.address, key(call), virtual.packet, before, growth, receipt))
                }
                val captured = point.bindings.lastOrNull { it.call.slot == call.slot && it.handle == selected }
                if (captured != null) {
                    val same = applyConstant(sameNormalRegistry, rank, live + registryAt(before))
                    val normal = LymTerm.App(LymTerm.App(LymTerm.App(captured.normal, virtual.packet), before), same)
                    return applyConstant(linkedInvokeNormalAt, rank, listOf(world, failure, table, allowed) +
                        invoked(call, virtual.address, selected, virtual.packet) + listOf(before, normal))
                }
                val packet = call.boundPacket(virtual.address, virtual.packet, project)
                val law = currentRegistry.virtualWorkerNormal(inner, world, failure, call.slot, selected, packet)
                val condition = applyConstant(closedLinkedNormalCondition, rank,
                    listOf(world, failure, bind.reply, table, base, allowed, bind.first, law))
                return LymTerm.App(LymTerm.App(condition, before), growth)
            }

            fun applyAdmittedCall(reference: LinkedCallReference, law: LymTerm, packet: LymTerm, actuals: List<LymTerm>): LymTerm {
                val receipts = reference.nominalAdmissions.map { admission ->
                    val receiver = admission.address(actuals[admission.parameter])
                    slotNormal(admission.call, receiver) ?: throw CoreKernelException(
                        "call to '${reference.instance.target}' needs a checked virtual slot for its actual argument ${admission.parameter + 1}")
                }
                val fields = reference.fieldAdmissions.at(kernel, inner, actuals, world, failure, table, universe).map { field ->
                    admittedField(field.place)?.receipt ?: run {
                        val known = heldCallbackField(field.place) ?: throw CoreKernelException(
                            "call to '${reference.instance.target}' needs a checked callback receipt for its actual field")
                        val descriptor = checkNotNull(field.place.allocation).descriptor
                        val declared = objects.lastOrNull { sameAddress(it.address, field.place.address) &&
                            sameDescription(it.descriptor, descriptor) }?.evidence ?: throw CoreKernelException(
                            "call to '${reference.instance.target}' needs the actual callback receiver's registered layout")
                        val normal = currentRegistry.callbackReceiptAfterGrowth(inner, known.value, registryAt(before), growth)
                        applyConstant(linkedCallbackFieldNormalIntro, field.signature.levels,
                            field.signature.indices + listOf(field.place.address, field.place.key, before, descriptor,
                                known.value, declared, known.held, normal))
                    }
                }
                val reached = currentRegistry.growthAt(inner, world, failure, registryAt(before), growth)
                return (listOf(packet, before, reached) + receipts + fields).fold(law, LymTerm::App)
            }

            fun admittedCallHead(bind: EffectProofStep.Bind): LymTerm? {
                val site = bind.invocation
                if (site is EffectProofInvocation.Callback) {
                    return currentRegistry.admittedCallbackNormalAt(inner, site, allowed, before, growth) { reference, law, packet ->
                        applyAdmittedCall(reference, law, packet, site.actualArguments)
                    }
                }
                if (site !is EffectProofInvocation.Named || site.instance?.let(currentRegistry::hasNominalLaw) != true) return null
                val registered = currentRegistry.registered(inner, site)
                val reference = registered.reference
                val checked = applyAdmittedCall(reference, registered.law, registered.argument, site.actualArguments)
                return applyConstant(linkedInvokeNormalAt, rank, listOf(world, failure, table, allowed,
                    reference.argumentType, reference.resultFamily, reference.handle(), registered.argument, before, checked))
            }

            fun measuredCallbackHead(bind: EffectProofStep.Bind): LymTerm? {
                val site = bind.invocation as? EffectProofInvocation.Callback ?: return null
                val field = point.measuredField ?: return null
                if (!kernel.isDefEq(inner, field.field.type, field.handle, site.handle)) return null
                val smaller = checkedCallbackDescent(kernel, inner, field.parent, LymTerm.App(field.measure, site.argument))
                val normal = listOf(site.argument, before, smaller, growth, field.available).fold(field.prior, LymTerm::App)
                return applyConstant(closedLinkedNormalConditionAt, rank,
                    listOf(world, failure, bind.reply, table, allowed, bind.first, before, normal))
            }

            fun receivedMeasuredHead(bind: EffectProofStep.Bind): LymTerm? {
                val site = bind.invocation as? EffectProofInvocation.Callback ?: return null
                val callback = point.measuredClosures.lastOrNull {
                    kernel.isDefEq(inner, it.guard.field.place.type, it.handle, site.handle)
                } ?: return null
                val guard = callback.guard
                val place = guard.field.place
                val field = heldCallbackField(place)?.takeIf { kernel.isDefEq(inner, place.type, it.value, site.handle) }
                    ?: throw CoreKernelException("the returned callback needs its actual captured field to hold this issued handle")
                val descriptor = checkNotNull(place.allocation).descriptor
                val owner = objects.lastOrNull { sameAddress(it.address, place.address) && sameDescription(it.descriptor, descriptor) }
                    ?: throw CoreKernelException("the returned callback needs its actual captured object's registered layout")
                val readyType = kernel.whnf(inner, guard.field.readiness(site.handle, before))
                val ready = ProofConjunction(checkNotNull(readyType.constantApplication()).second).introduce(listOf(owner.evidence, field.held))
                val issued = registryAt(before)
                val same = applyConstant(sameNormalRegistry, rank, live + issued)
                val normal = applyConstant(linkedMeasuredClosureNormalAt, guard.signature.levels, guard.signature.indices +
                    listOf(issued, guard.measure, guard.ready, site.handle, site.argument, before, same, ready, callback.receipt))
                return applyConstant(closedLinkedNormalConditionAt, rank,
                    listOf(world, failure, bind.reply, table, allowed, bind.first, before, normal))
            }

            fun resumeAfterFactory(
                reached: CoreContext, tail: EffectProofCode, issued: LinkedProofRegistry, actualGrowth: LymTerm,
            ): LymTerm {
                val added = reached.size - inner.size
                val parameters = live.map { it.weaken(added) }
                val issuedBase = issued.baseAt(reached)
                val same = applyConstant(sameNormalRegistry, rank, parameters + issuedBase)
                val after = applyConstant(liveState.child("intro"), rank, parameters + listOf(issuedBase, currentHeap().weaken(added)))
                val shifted = point.map { it.weaken(added) }
                return proveAt(reached, tail, shifted.copy(
                    state = after, growth = same,
                    slots = shifted.slots.map { slot -> slot.copy(proof = applyConstant(linkedVirtualSlotNormalAfterRegistryGrowth,
                        rank, signature(slot.call, added) +
                            listOf(slot.address, key(slot.call), before.weaken(added), issuedBase, actualGrowth, slot.proof))) },
                    bindings = point.bindings.map { carriedBound(it, added, after, actualGrowth) },
                    admittedCallbackFields = emptyList(),
                    measuredField = null,
                    measuredClosures = shifted.measuredClosures.map { it.carry(registryAt(before.weaken(added), added), issuedBase, actualGrowth) },
                ), issued)
            }

            fun continuationObservation(type: LymTerm, next: LymTerm, target: NormalProofPoint, output: LymTerm): LymTerm {
                val indexed = listOf(world, failure, target.result, table, allowed).map { it.weaken(2) }
                val law = applyConstant(linkedWorkerConditionAtObserving, rank, indexed +
                    listOf(LymTerm.App(next.weaken(2), bound(1)), output.weaken(2), bound(0)))
                return LymTerm.Lam(type, LymTerm.Lam(stateType.weaken(1), law))
            }

            fun finishAtRecordedTail(rule: LymTerm): LymTerm =
                proofContinuation(inner, rule, listOf("reply", "middle", "run", "growth", "tail")) { bound(0) }

            fun continueAtActualReplies(bind: EffectProofStep.Bind): LymTerm? {
                val flow = bind.replyFlow ?: return null
                val transfersLoop = (flow.loopExit != null || flow.loopBack != null) &&
                    (point.loopRound != null || point.pending != null)
                // A nested join cannot abstract a reply still needed by an enclosing continuation.
                val continuesPending = (point.pending != null && bind.normalJoin != null) || (forward != null && bind.checkedJoin != null)
                if (!transfersLoop && !continuesPending && !continuation.needsActualJoinedReply(currentRegistry::nominalCallsOn)) {
                    return null
                }
                val prefix = continuation.first(bind.first)
                val entry = prefix.checkedStep() ?: return null
                val accepts = continuationObservation(bind.reply, bind.next, point, observed)
                val pending = ObservedExitContinuation(returned, continuation.continuations, ObservedExitRoute.Bind(bind.next),
                    observeReply(bind.reply, accepts, watchFailure(returned, observed)),
                    point.returnedReceivers, point.loopRound, point.pending)
                val head = proveAt(inner, prefix, point.copy(result = bind.reply, returnedReceivers = emptyList(),
                    loopRound = null, pending = pending), currentRegistry, step = entry)
                val rule = applyConstant(linkedConditionBindObservingAt, rank,
                    linked + listOf(bind.reply, bind.first, bind.next, accepts, observed, before, growth, head))
                return finishAtRecordedTail(rule)
            }

            fun continueAfterCleanup(cleanup: EffectProofStep.Cleanup): LymTerm {
                val savedType = cleanup.cleanupFamily.domain
                val body = applyConstant(EffectCore.bind, rank, listOf(world.weaken(1), failure.weaken(1),
                    cleanup.cleanupFamily.body, returned.weaken(1), LymTerm.App(cleanup.cleanup.weaken(1), bound(0)),
                    LymTerm.App(cleanup.resume.weaken(1), bound(0))))
                val next = LymTerm.Lam(savedType, body)
                val capture = continuationObservation(savedType, next, point, observed)
                val pending = ObservedExitContinuation(returned, continuation.continuations,
                    ObservedExitRoute.Cleanup(cleanup.cleanup, cleanup.resume, cleanup.cleanupFamily), capture,
                    point.returnedReceivers, point.loopRound, point.pending)
                val protected = proveAt(inner, continuation.first(cleanup.first), point.copy(result = cleanup.protectedType,
                    returnedReceivers = emptyList(), loopRound = null, pending = pending), currentRegistry)
                val rule = applyConstant(linkedConditionBindCaptureObservingAt, rank,
                    listOf(world, failure, cleanup.protectedType, table, base, allowed, returned,
                        cleanup.first, next, capture, observed, before, growth, protected))
                return finishAtRecordedTail(rule)
            }

            fun exitObservationProof(exit: EffectProofStep.Exit, target: NormalProofPoint): LymTerm {
                val pending = target.pending
                if (pending == null) {
                    if (!exit.raised) return target.loopRound?.let { loopRoundEvidence(it, exit) }
                        ?: forward?.let { currentRegistry.forwardedReceipt(inner, exit.value, registryAt(before), it.depth) }
                        ?: exitEvidence(target.returnedReceivers, exit.value)
                    val actual = observedExit(failure, target.result, true, exit.value, universe)
                    return solveExitObservation(kernel, inner,
                        LymTerm.App(LymTerm.App(observationOf(target), actual), before), target.facts)
                }
                val resumed = target.leave(pending)
                return when (val route = pending.route) {
                    is ObservedExitRoute.Bind -> if (exit.raised) exitObservationProof(exit, resumed) else
                        proveAt(inner, pending.owner.resume(route.next, exit.value), resumed, currentRegistry)
                    is ObservedExitRoute.Restore -> if (exit.raised) exitObservationProof(exit, resumed) else
                        proveAt(inner, pending.owner.resumeCleanup(route.resume, route.saved, exit.value), resumed, currentRegistry)
                    is ObservedExitRoute.Cleanup -> {
                        // The actual protected exit and its reached state enter the finalizer together.
                        val saved = observedExit(failure, target.result, exit.raised, exit.value, universe)
                        val cleaned = instantiateCleanupFamily(route.family, saved)
                        val next = LymTerm.App(route.resume, saved)
                        val finalizer = pending.owner.cleanup(route.run, saved)
                        val output = observationOf(resumed)
                        val accepts = continuationObservation(cleaned, next, resumed, output)
                        val restore = pending.copy(route = ObservedExitRoute.Restore(route.resume, saved),
                            observed = observeReply(cleaned, accepts, watchFailure(resumed.result, output)))
                        val head = proveAt(inner, finalizer, target.copy(result = cleaned, pending = restore), currentRegistry)
                        val rule = applyConstant(linkedConditionBindObservingAt, rank,
                            listOf(world, failure, resumed.result, table, base, allowed, cleaned,
                                finalizer.computation, next, accepts, output, before, growth, head))
                        finishAtRecordedTail(rule)
                    }
                }
            }

            when (val next = step ?: continuation.step(kernel, inner)) {
                is EffectProofStep.Exit -> {
                    val proof = exitObservationProof(next, point)
                    val rule = if (next.raised) linkedConditionRaiseObservingAt else linkedConditionDoneObservingAt
                    return applyConstant(rule, rank,
                        atState + allowed + listOf(next.value, observed, before, proof))
                }
                is EffectProofStep.Cleanup -> return continueAfterCleanup(next)
                is EffectProofStep.Request -> {
                    val read = next.field?.takeIf { fieldCallbacks && it.written == null &&
                        EffectCallbackType.shape(kernel.whnf(inner, it.type))?.errorType == LymTerm.Const(CorePrelude.NOTHING) }
                    if (read != null) {
                        fun proveKnownRead(at: CoreContext, value: LymTerm, held: LymTerm, tail: LymTerm): LymTerm {
                            val added = at.size - inner.size
                            val arguments = listOf(world, failure, read.type, returned, table, base, allowed, read.receiver, read.key,
                                next.next, observed, before, growth).map { it.weaken(added) }
                            return applyConstant(linkedKnownNominalRead, rank, arguments + listOf(value, held, tail))
                        }
                        val place = CallbackFieldPlace(read.type, read.receiver, read.key)
                        heldCallbackField(place)?.let { known ->
                            val tail = proveAt(inner, continuation.resume(next.next, known.value), point, currentRegistry)
                            return proveKnownRead(inner, known.value, known.held, tail)
                        }
                        admittedField(place)?.let { admitted ->
                            val signature = place.signature(kernel, inner, world, failure, table, universe)
                            val use = applyConstant(withLinkedCallbackFieldNormal, signature.levels, signature.indices +
                                listOf(read.receiver, read.key, before, checkNotNull(admitted.place.allocation).descriptor,
                                    goal(continuation.computation), admitted.receipt))
                            return proofContinuation(inner, use, listOf("callback", "held", "normal")) { reached ->
                                val added = reached.size - inner.size
                                val value = bound(2)
                                val atRegistry = registryAt(before.weaken(added), added)
                                val registryWithReceipt = currentRegistry.withCallbackReceipt(reached, signature.weaken(added), value,
                                    atRegistry, growth.weaken(added), bound(0))
                                val same = applyConstant(sameNormalRegistry, rank, live.map { it.weaken(added) } + atRegistry)
                                val tail = proveAt(reached, continuation.resume(next.next, value, addedBinders = added),
                                    point.map { it.weaken(added) }.copy(growth = same), registryWithReceipt)
                                proveKnownRead(reached, value, bound(1), tail)
                            }
                        }
                    }
                    next.virtualBinding?.let { binding ->
                        val call = binding.call
                        fun select(opened: CoreContext, handle: LymTerm, declared: LymTerm, normal: LymTerm? = null): LymTerm {
                            val added = opened.size - inner.size
                            val established = point.map { it.weaken(added) }
                            val captured = normal?.let { BoundSlotNormal(call, binding.address.weaken(added), handle, it) }
                            val tail = proveAt(opened, continuation.resume(next.next, handle, addedBinders = added),
                                established.copy(bindings = established.bindings + listOfNotNull(captured)), currentRegistry)
                            return applyConstant(linkedKnownVirtualSelectionConditionObservingAt, rank,
                                listOf(world, failure, next.reply, returned, table, base, allowed,
                                    binding.address, key(call), next.next, observed, before, growth).map { it.weaken(added) } +
                                    listOf(handle, declared, tail))
                        }
                        localSlot(call, binding.address)?.let { (handle, declared) -> return select(inner, handle, declared) }
                        val receipt = receivedSlot(call, binding.address) ?: return@let
                        val eliminate = applyConstant(withLinkedVirtualSlotNormal, rank, signature(call) +
                            listOf(binding.address, key(call), before, goal(continuation.computation), receipt))
                        return proofContinuation(inner, eliminate, listOf("handle", "declared", "normal")) { opened ->
                            select(opened, bound(2), bound(1), bound(0))
                        }
                    }
                    val request = applyConstant(linkedConditionPerformObservingAt, rank,
                        linked + listOf(next.reply, next.operation, next.next, observed, before, growth))
                    return proofContinuation(inner, request, listOf("reply", "middle", "step", "growth")) { reached ->
                        val added = reached.size - inner.size
                        val reply = bound(3)
                        val after = bound(2)
                        val transition = bound(1)
                        val prior = before.weaken(added)
                        val operands = listOf(world, failure, next.reply, table, next.operation).map { it.weaken(added) } +
                            listOf(prior, reply, after, transition)
                        val shifted = point.map { it.weaken(added) }
                        val kept = shifted.allocations.map { known -> known.copy(evidence =
                            applyConstant(entryAtomicKeepsNominalDescription, rank,
                                operands + listOf(known.address, known.descriptor, known.evidence))) }
                        val placed = next.allocation?.takeIf { fieldCallbacks || it.slots.any(currentRegistry::hasVirtualWorkerNormal) }?.let { site ->
                            val descriptor = site.descriptor.weaken(added)
                            val address = LymTerm.App(site.replyAddress.weaken(added), reply)
                            val evidence = applyConstant(entryNominalAllocationDescription, rank,
                                listOf(world.weaken(added), failure.weaken(added), table.weaken(added), descriptor,
                                    site.value.weaken(added), prior, reply, after, transition))
                            PlacedAllocation(descriptor, address, site.slots.map { it.copy(handle = it.handle.weaken(added)) }, evidence)
                        }
                        val keptSlots = shifted.slots.map { slot -> slot.copy(proof = applyConstant(linkedVirtualSlotNormalAfterAtomic, rank,
                            signature(slot.call, added) + listOf(next.reply.weaken(added), slot.address, key(slot.call),
                                next.operation.weaken(added), prior, reply, after, transition, slot.proof))) }
                        val actualGrowth = applyConstant(entryAtomicKeepsRegistry, rank, operands)
                        val keptBindings = point.bindings.map { carriedBound(it, added, after, actualGrowth) }
                        val keptClosures = shifted.measuredClosures.map { it.carry(registryAt(prior, added), registryAt(after, added), actualGrowth) }
                        val written = next.field?.takeIf { fieldCallbacks }?.let { field ->
                            val value = field.written ?: return@let null
                            val shape = EffectCallbackType.shape(kernel.whnf(inner, field.type))
                            if (shape?.errorType != LymTerm.Const(CorePrelude.NOTHING)) return@let null
                            val (type, receiver, key, actual) = listOf(field.type, field.receiver, field.key, value).map { it.weaken(added) }
                            val evidence = applyConstant(entryAtomicNominalFieldWritten, rank,
                                listOf(world.weaken(added), failure.weaken(added), type, table.weaken(added),
                                    receiver, key, actual, prior, reply, after, transition))
                            HeldCallbackField(type, receiver, key, actual, evidence)
                        }
                        val initialized = next.allocation?.takeIf { fieldCallbacks }?.let { allocation ->
                            FreshCallbackObject(LymTerm.App(allocation.replyAddress.weaken(added), reply),
                                allocation.descriptor.weaken(added), allocation.value.weaken(added), prior, reply, after, transition)
                        }
                        val updated = next.field?.let { request ->
                            val (type, receiver, key) = listOf(request.type, request.receiver, request.key).map { it.weaken(added) }
                            val replacement = request.written?.weaken(added)
                            shifted.admittedCallbackFields.mapNotNull { field ->
                                val place = field.place
                                val allocation = checkNotNull(place.allocation)
                                val signature = place.signature(kernel, reached, world.weaken(added), failure.weaken(added),
                                    table.weaken(added), universe)
                                val prefix = signature.indices + listOf(type, place.address, place.key, prior, allocation.descriptor)
                                val receipt = if (replacement == null) {
                                    applyConstant(carryCallbackFieldAfterRead, signature.levels,
                                        prefix + listOf(receiver, key, reply, after, transition, field.receipt))
                                } else {
                                    if (!kernel.isDefEq(reached, LymTerm.Const(CorePrelude.NAT), receiver, place.address)) return@mapNotNull null
                                    val apart = distinctNominalFieldKeys(kernel, reached, place.key, key) ?: return@mapNotNull null
                                    applyConstant(carryCallbackFieldAfterSiblingWrite, signature.levels,
                                        prefix + listOf(key, replacement, reply, after, transition, field.receipt,
                                            checkNotNull(allocation.separatedLayout), apart))
                                }
                                field.copy(receipt = receipt)
                            }
                        }.orEmpty()
                        val measuredField = shifted.measuredField?.let { field ->
                            val request = next.field ?: return@let null
                            val map: (LymTerm) -> LymTerm = { it.weaken(added) }
                            val read = EffectProofField(map(request.type), map(request.receiver), map(request.key), request.written?.let(map))
                            val signature = field.field.signature(kernel, reached, map(world), map(failure), map(table), universe)
                            val kept = LinkedCallbackField(field.field, signature).frameReadiness(kernel, reached, field.handle,
                                field.available, read, prior, reply, after, transition) ?: return@let null
                            field.copy(available = kept)
                        }
                        proveAt(reached, continuation.resume(next.next, reply, addedBinders = added),
                            shifted.copy(state = after, growth = bound(0), allocations = kept + listOfNotNull(placed),
                                slots = keptSlots, bindings = keptBindings, callbackField = written, freshCallbackObject = initialized,
                                admittedCallbackFields = updated, measuredField = measuredField, measuredClosures = keptClosures), currentRegistry)
                    }
                }
                is EffectProofStep.Bind -> {
                    next.returned?.let { value ->
                        val evaluated = next.observedDone?.takeIf { it.matches(value) }
                        val reached = if (evaluated == null) continuation.resume(next.next, value)
                            else continuation.resumeObserved(next.next, value, evaluated)
                        val tail = proveAt(inner, reached, point, currentRegistry)
                        return applyConstant(linkedConditionDoneBindObservingAt, rank,
                            atState + allowed + listOf(next.reply, value, next.next, observed, before, tail))
                    }
                    next.methodCreation?.let { creation ->
                        return currentRegistry.bindFactory(kernel, inner, world, failure, continuation, next, creation,
                            linkedFactoryBindConditionObservingAt, linked, listOf(observed),
                            FactoryProofContinuation.Observing(before, growth, ::resumeAfterFactory))
                    }
                    next.callbackCreation?.let { creation ->
                        return currentRegistry.bindCallback(kernel, inner, world, failure, returned, allowed,
                            observed, continuation, next, creation,
                            FactoryProofContinuation.Observing(before, growth, ::resumeAfterFactory))
                    }
                    next.callbackAdaptation?.let { adaptation ->
                        return currentRegistry.adaptCallback(kernel, inner, world, failure, returned, allowed,
                            observed, continuation, next, adaptation,
                            FactoryProofContinuation.Observing(before, growth, ::resumeAfterFactory))
                    }
                    continueAtActualReplies(next)?.let { return it }
                    val participants = if (next.loop != null) {
                        continuation.virtualLoopReceivers({ it.contract.guarantees.noThrow }, currentRegistry::nominalCallsOn)
                    } else null
                    val joins = participants?.exit ?: continuation.virtualJoins(currentRegistry::nominalCallsOn)
                    val head = next.virtualCall?.let { virtualHead(next, it) }
                        ?: admittedCallHead(next)
                        ?: measuredCallbackHead(next)
                        ?: receivedMeasuredHead(next)
                        ?: loopAt(next, joins, participants)
                        ?: (closedInvocation(inner, world, failure, next.reply, next.invocation, next.first, currentRegistry, allowed)
                            ?: loopHead(inner, world, failure, continuation, currentRegistry, allowed, next))
                            ?.let { LymTerm.App(LymTerm.App(it, before), growth) }
                        ?: continuation.first(next.first).let { prefix ->
                            prefix.checkedStep()?.takeUnless { next.unreachableHandler in prunedHandlers }?.let { checked ->
                                proveAt(inner, prefix, point.copy(result = next.reply, returnedReceivers = joins, loopRound = null, pending = null),
                                    currentRegistry, step = checked)
                            }
                        }
                    if (head != null) {
                        val issued = when (val site = next.invocation) {
                            is EffectProofInvocation.Named -> currentRegistry.returnedClosureAt(kernel, inner, site, before, growth) {
                                currentRegistry.growthAt(inner, world, failure, registryAt(before), growth)
                            }
                            is EffectProofInvocation.Callback -> currentRegistry.nestedClosureAt(kernel, inner, site, next.reply,
                                before, registryAt(before), growth)
                            else -> null
                        }
                        val accepts = accepted(next.reply, joins)
                        val prefix = if (point.pending?.observesFailure() == true) {
                            applyConstant(linkedConditionObserveNormalRepliesAt, rank,
                                listOf(world, failure, next.reply, table, allowed, next.first, accepts,
                                    watchFailure(returned, observed), before, head))
                        } else head
                        val bind = applyConstant(linkedConditionBindObservingAt, rank,
                            linked + listOf(next.reply, next.first, next.next, accepts, observed, before, growth, prefix))
                        return proofContinuation(inner, bind, listOf("reply", "middle", "run", "growth", "accepted")) { reached ->
                            val added = reached.size - inner.size
                            val reply = bound(4)
                            val after = bound(3)
                            val shifted = point.map { it.weaken(added) }
                            val reachedPoint = afterRun(shifted, next.reply.weaken(added), next.first.weaken(added),
                                reply, after, bound(2), added, bound(1))
                            val joined = receivers(joins, reply, added)
                            val packet = ProofConjunction(joined.map { (call, receiver) -> slotType(call, receiver, after, added) } +
                                LymTerm.Const(LName("lym.core.True")))
                            val facts = packet.projections(bound(0))
                            val supplied = joined.mapIndexed { index, (call, receiver) -> SlotNormal(call, receiver, facts[index]) }
                            val out = reachedPoint.copy(slots = reachedPoint.slots + supplied)
                            val tail = continuation.resume(next.next, reply, addedBinders = added)
                            if (issued == null) {
                                proveAt(reached, tail, out, currentRegistry)
                            } else {
                                val (signature, post, measured) = issued
                                val actualExit = observedExit(failure.weaken(added), next.reply.weaken(added), false, reply, universe)
                                val receipt = listOf(actualExit, after, bound(2)).fold(post.weaken(added), LymTerm::App)
                                if (measured != null) {
                                    val obtained = ReceivedMeasuredClosure(measured.map { it.weaken(added) }, reply, receipt)
                                    return@proofContinuation proveAt(reached, tail, out.copy(measuredClosures = out.measuredClosures + obtained), currentRegistry)
                                }
                                val afterRegistry = registryAt(after, added)
                                val tailRegistry = currentRegistry.withCallbackReceipt(reached, signature.weaken(added), reply,
                                    afterRegistry, bound(1), receipt, issued.depth)
                                val same = applyConstant(sameNormalRegistry, rank, live.map { it.weaken(added) } + afterRegistry)
                                proveAt(reached, tail, out.copy(growth = same), tailRegistry)
                            }
                        }
                    }
                }
                is EffectProofStep.Elimination -> {
                    val assumptions = listOf(growth) + objects.map { it.evidence } + point.slots.map { it.proof } +
                        point.bindings.map { it.normal } + listOfNotNull(point.callbackField?.held, point.freshCallbackObject?.step) +
                        point.admittedCallbackFields.map { it.receipt } +
                        listOfNotNull(point.measuredField?.available, point.measuredField?.prior) +
                        point.measuredClosures.map { it.receipt } + point.facts
                    proveObservedSelection(kernel, inner, continuation, next, ::goal, assumptions) { branch, specialize, arm, evidence ->
                        val shifted = point.map(specialize)
                        var position = 1
                        val kept = shifted.allocations.map { it.copy(evidence = evidence[position++]) }
                        val slots = shifted.slots.map { it.copy(proof = evidence[position++]) }
                        val bindings = shifted.bindings.map { it.copy(normal = evidence[position++]) }
                        val callback = shifted.callbackField?.copy(held = evidence[position++])
                        val initialized = shifted.freshCallbackObject?.copy(step = evidence[position++])
                        val fieldReceipts = shifted.admittedCallbackFields.map { it.copy(receipt = evidence[position++]) }
                        val measuredField = shifted.measuredField?.copy(available = evidence[position++], prior = evidence[position++])
                        val measuredClosures = shifted.measuredClosures.map { it.copy(receipt = evidence[position++]) }
                        proveAt(branch, arm, shifted.copy(growth = evidence.first(), allocations = kept, slots = slots,
                            bindings = bindings, facts = evidence.drop(position), callbackField = callback,
                            freshCallbackObject = initialized, admittedCallbackFields = fieldReceipts, measuredField = measuredField,
                            measuredClosures = measuredClosures), currentRegistry)
                    }?.let { return it }
                }
                else -> Unit
            }
            if (point.returnedReceivers.isNotEmpty() || point.loopRound != null || point.pending != null) {
                throw CoreKernelException("computation needs checked evidence for its returned receiver")
            }
            val law = prove(inner, world, failure, returned, continuation, currentRegistry, facts = point.facts)
            return LymTerm.App(LymTerm.App(law, before), growth)
        }

        val table = registry.tableAt(scope)
        if (measured != null) {
            val point = NormalProofPoint(result, measured.before, measured.growth, facts = facts, measuredField = measured.point)
            val body = proveAt(scope, code, point, registry)
            return applyConstant(linkedWorkerNormalFromConditionAt, rank,
                listOf(system, error, result, table, code.computation, measured.before, body))
        }
        val entry = admitted ?: LinkedNominalEntry(system, error, table, registry.baseAt(scope), universe,
            project, emptyList(), emptyList())
        val added = entry.binders.size
        val slots = entry.admissions.mapIndexed { index, admission ->
            SlotNormal(admission.call, entry.address(index), entry.receipts[index])
        }
        val fields = entry.callbackFields.mapIndexed { index, field ->
            AdmittedCallbackField(field.place.map { it.weaken(added) }, entry.receipts[entry.admissions.size + index])
        }
        val point = NormalProofPoint(result.weaken(added), entry.before, entry.growth, slots = slots,
            facts = facts.map { it.weaken(added) }, admittedCallbackFields = fields)
        val codeAt = code.weaken(added)
        val proof = proveAt(entry.open(scope), codeAt, point, registry)
        if (issued != null) {
            return entry.close(applyConstant(linkedWorkerExitFromConditionAt, rank,
                listOf(system, error, result, table).map { it.weaken(added) } +
                    listOf(codeAt.computation, issued.weaken(added), entry.before, proof)))
        }
        if (admitted == null) return entry.close(proof)
        return entry.close(applyConstant(linkedWorkerNormalFromConditionAt, rank,
            listOf(system, error, result, table).map { it.weaken(added) } + listOf(codeAt.computation, entry.before, proof)))
    }

    private fun normalPredicate(error: LymTerm, result: LymTerm): LymTerm {
        val outcome = applyConstant(EffectCore.exit, rank, listOf(error, result))
        return LymTerm.Lam(outcome, applyConstant(normalExit, rank, listOf(error.weaken(1), result.weaken(1), bound(0))))
    }

    private fun closedInvocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, reply: LymTerm, site: EffectProofInvocation?,
        first: LymTerm, registry: LinkedProofRegistry, policy: LymTerm?,
    ): LymTerm? {
        val law = when (site) {
            is EffectProofInvocation.Bound -> invokeMethod(scope, system, error, reply, site, registry) ?: return null
            is EffectProofInvocation.Callback -> registry.callbackNormal(scope, site)
            is EffectProofInvocation.Named -> {
                if (policy != null && conditional?.closesCalls != true && site.instance?.let(registry::hasRegisteredLaw) != true) return null
                val registered = registry.registered(scope, site)
                registry.namedNormal(scope, system, error, reply, first, site, registered)
            }
            else -> return null
        }
        return if (policy == null) law else applyConstant(closedLinkedNormalCondition, rank,
            listOf(system, error, reply, registry.tableAt(scope), registry.baseAt(scope), policy, first, law))
    }

    private fun invokeMethod(
        scope: CoreContext, system: LymTerm, error: LymTerm, reply: LymTerm,
        site: EffectProofInvocation.Bound, registry: LinkedProofRegistry,
    ): LymTerm? {
        val call = registry.normalInvocation(scope, system, error, site) ?: return null
        val program = LymTerm.App(call.worker, site.argument)
        val atEntry = call.lawAtEntry
        val child = if (atEntry != null) {
            registry.advanceNormalFromEntry(scope, system, error, reply, program, atEntry)
        } else {
            val normal = (call.callee as? CheckedEffectProgram)?.normalExits ?: return null
            check(normal is CheckedEffectNormal.Portable) { "a checked factory targets a leaf method" }
            val certificate = applyConstant(normal.theorem, emptyList(), call.workerArguments)
            linkPortableWorkerNormal(listOf(system, error, reply, registry.tableAt(scope), registry.baseAt(scope)), program, certificate)
        }
        return linkInvokedWorkerNormal(call, child)
    }
}
