package lymc.installation

import java.util.Collections
import java.util.IdentityHashMap
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LDeclaration
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.abstractOccurrences
import lymc.core.equivalentTo
import lymc.core.firstUniverseParameterOutside
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.isTypeBinding
import lymc.core.leq
import lymc.core.level
import lymc.core.normalize
import lymc.core.prop
import lymc.core.succ
import lymc.core.termDependencies
import lymc.core.type
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.signature.NominalFieldName
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.preludeMember
import lymc.sir.AdaptedEffectCallback
import lymc.sir.EffectCallOperands
import lymc.sir.EffectCleanupBack
import lymc.sir.EffectCleanupExit
import lymc.sir.EffectCleanupOperands
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCallInstance
import lymc.sir.EffectEntryObservation
import lymc.sir.RuntimeGuardCallee
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectIterationResult
import lymc.sir.EffectLoopBack
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectMeasure
import lymc.sir.EffectRecursionOrder
import lymc.sir.EffectPartialLoopOperands
import lymc.sir.EffectValueRefinement
import lymc.sir.EffectValuePacket
import lymc.sir.EffectRegionOutput
import lymc.sir.EffectRegionResult
import lymc.sir.NominalAllocationOperand
import lymc.sir.NominalStorage
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.ReachedFieldValue
import lymc.sir.ReachedFieldLookup
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirHeapReceiver
import lymc.sir.entryFields
import lymc.sir.preludeText
import lymc.sir.reachingFieldValue
import lymc.sir.PartialLoopWorkerCandidate
import lymc.sir.ProgramLocalDefinition
import lymc.sir.EffectEvaluationObservation
import lymc.sir.IndexedObjectOperand
import lymc.sir.FieldMatchTelescope
import lymc.sir.matchCases
import lymc.sir.RecordFieldBinding
import lymc.sir.EffectArgumentTelescope
import lymc.sir.RegisteredEffectCallback
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCore
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.SirLoopRefinement
import lymc.sir.SirEffectProofDirective
import lymc.sir.SirHeapPredicate
import lymc.sir.SirHeapAssertionProof
import lymc.sir.SirHeapProjection
import lymc.sir.SirProofHeapInput
import lymc.sir.SirProofHeapObservation
import lymc.sir.SirPartialLoopSignature
import lymc.sir.SirValue
import lymc.sir.VirtualEffectCall
import lymc.sir.effectBoundTargets
import lymc.sir.effectPartialLoops
import lymc.sir.effectRegionExitsAtCalls
import lymc.sir.effectCallInstances
import lymc.sir.effectTerminators
import lymc.sir.effectCallableStaticDomainSort
import lymc.sir.isEffectTypeParameter
import lymc.sir.lexicalState
import lymc.sir.matchesLiteral
import lymc.sir.nominalTypeHead

internal class CheckedRegisteredEffectCall(
    private val signature: EffectCallSignature, val codeSlot: Int, private val typeScope: Int,
    private val resultFamily: LymTerm.Lam,
    val outcomeCarrier: LymTerm.Const?,
) {
    fun signatureAt(scopeSize: Int): EffectCallSignature = signature.weakenAmbient(scopeSize - typeScope)
    fun familyAt(scopeSize: Int): LymTerm.Lam = resultFamily.weaken(scopeSize - typeScope) as LymTerm.Lam
}

/** The public slot whose guarantee this call needs for an actual authored parameter. */
internal data class CheckedNominalAdmission(val parameter: Int, val call: VirtualEffectCall) {
    fun address(receiver: LymTerm): LymTerm = LymTerm.App(call.receiverAddress, receiver)
}

internal class CheckedEffectBody(
    val context: CoreContext,
    val computation: LymTerm,
    val arguments: EffectArgumentTelescope,
    /** The actual computation result type in the complete Core worker context. */
    val resultType: LymTerm,
    val workUniverse: CoreLevel,
    val typeSlots: List<Int>,
    val registeredCalls: Map<EffectCallInstance, CheckedRegisteredEffectCall>,
    val recursiveSlots: Map<LName, Int>,
    val factorySlots: Map<LName, Int>,
    val calls: CheckedEffectCalls,
    val values: CheckedEffectValues,
    val requests: Map<SirEffectTerminator.Request, CheckedHeapRequest>,
    val proofPoints: CheckedEffectPoints,
    val partialLoops: List<Pair<CheckedPartialLoopWorker, UncheckedDeclaration>>,
    val runtimeGuardEliminations: Map<LymTerm, CheckedRuntimeGuardReferences>,
    val staticCallApplications: Map<LymTerm, List<LymTerm>>,
    val failureViewReferences: Set<LName>,
    val callbackSlots: Map<EffectCallInstance, Int>,
    val callbackAdapterSlots: Map<Int, Int>,
    val callbackAdapterOrigins: Map<Int, CheckedCallbackSource>,
    val exceptionSites: CheckedExceptionSites,
) {
    fun resultAt(scope: CoreContext): LymTerm = resultType.weaken(scope.size - context.size)
}

internal class CheckedPartialLoopWorker(
    val ordinal: Int, val name: LName, val prefix: CoreContext,
    val signature: SirPartialLoopSignature, private val carriedTypes: List<LymTerm>,
    private val specification: SirLoopRefinement?, private val accessor: (LName) -> LName,
    val universe: CoreLevel, val universeParameters: List<Int>,
    private val errorCarrier: LymTerm?, private val typeSlots: List<Int>,
) {
    val slot: Int get() = prefix.size
    fun operands(at: (Int) -> LymTerm): EffectPartialLoopOperands =
        signature.operands(carriedTypes, specification, accessor, listOf(at(0), errorCarrier ?: at(1)) + typeSlots.map(at))

    fun unpackState(captures: List<LymTerm>, packet: LymTerm, operands: EffectPartialLoopOperands): List<LymTerm> {
        val refinement = operands.stateRefinement(captures)
        val raw = refinement?.value(packet, accessor) ?: packet
        val values = EffectCallOperands.unpack(operands.carriedAt(captures), raw, accessor)
        return if (refinement == null) values else values + refinement.property(packet, accessor)
    }

    fun unpackArguments(packed: LymTerm, operands: EffectPartialLoopOperands): List<LymTerm> {
        val (captures, state) = operands.unpack(packed)
        return captures + unpackState(captures, state, operands)
    }

    fun step(prefix: List<LymTerm>, accessor: (LName) -> LName): LymTerm {
        val operands = operands(prefix::get)
        return LymTerm.Lam(operands.argumentType, applyConstant(name, universeParameters.map { CoreLevel.Param(it) },
            prefix.map { it.weaken(1) } + unpackArguments(bound(0), operands.weaken(1))))
    }

    fun again(operands: EffectPartialLoopOperands): LymTerm {
        val packed = operands.weaken(1)
        val state = packed.stateType(packed.captures(bound(0)))
        return LymTerm.Lam(operands.argumentType, LymTerm.Lam(state, packed.weaken(1).repack(bound(1), bound(0))))
    }
}

private class PartialLoopBody(
    val iteration: LymTerm, val worker: CheckedPartialLoopWorker, val definition: UncheckedDeclaration,
)

internal class CheckedEffectDecision(val context: CoreContext, val type: LymTerm)

private sealed interface CapturedEffectCallable

private class CapturedBoundMethod(
    val origin: SirEffectTerminator.BindMethod, val receiverSlot: Int, val virtual: VirtualEffectCall?,
    val nominalAdmission: CheckedNominalAdmission?,
) : CapturedEffectCallable

/** Provenance identifies the checked source site that supplied the actual callback handle. */
internal sealed interface CheckedCallbackSource {
    data class Binding(val site: SirEffectTerminator.CallbackBinding) : CheckedCallbackSource
    data class Returned(val site: SirEffectTerminator, val depth: Int) : CheckedCallbackSource
}

private class CapturedCallback(val source: CheckedCallbackSource) : CapturedEffectCallable
private class ViewedParameter(val parameter: Int) : CapturedEffectCallable
private class ReadCallback(
    val field: SirEffectTerminator.ReadField,
    val source: CheckedCallbackSource?,
    val admission: CheckedFieldCallbackAdmission?,
) : CapturedEffectCallable

/** Without a compact String layout, follow the ordinary checked constructor and call operands. */
private fun matchesSignedText(
    text: String, value: SirValue, firstTemporary: Int, temporaries: List<SirValue>, used: MutableSet<Int>,
): Boolean {
    if (value is SirValue.Text) return value.value == text
    data class Pending(val source: SirValue, val expected: LymTerm, val before: Int)
    val pending = ArrayDeque<Pending>()
    pending.addLast(Pending(value, preludeText(text), temporaries.size))
    while (pending.isNotEmpty()) {
        val (source, expected, before) = pending.removeLast()
        fun operands(head: LymTerm.Const, static: List<LymTerm>, values: List<SirValue>): Boolean {
            val (callee, arguments) = expected.constantApplication() ?: return false
            if (callee != head || arguments.size != static.size + values.size || arguments.take(static.size) != static) return false
            for ((operand, field) in values.zip(arguments.drop(static.size))) {
                pending.addLast(Pending(operand, field, before))
            }
            return true
        }
        when (source) {
            is SirValue.Local -> {
                val slot = source.index - firstTemporary
                if (slot !in 0 until before) return false
                used.add(slot)
                pending.addLast(Pending(temporaries[slot], expected, slot))
            }
            is SirValue.Natural -> if (!source.matchesLiteral(expected)) return false
            is SirValue.Constructor -> {
                if (!operands(LymTerm.Const(source.name, source.universes), source.genericArguments, source.fields)) return false
            }
            is SirValue.Call -> {
                if (!operands(LymTerm.Const(source.name, source.universes), source.genericArguments, source.arguments)) return false
            }
            else -> return false
        }
    }
    return true
}

/** A checked callable's authored telescope followed by its premise binders. */
internal class RuntimeGuardTarget(
    val callee: RuntimeGuardCallee, val proofPosition: Int, val genericCount: Int,
    val argumentCount: Int, val proposition: LymTerm, val runtime: RuntimeRequirement,
    val universeParameters: List<Int> = emptyList(),
)

private class ActiveRuntimeGuard(
    val target: RuntimeGuardTarget,
    val requirementIndex: Int,
    val head: LymTerm.Const, val staticArguments: List<LymTerm>, val ordinaryArguments: List<LymTerm>, val scopeSize: Int,
    val preceding: ActiveRuntimeGuard?,
) {
    val proofPosition: Int get() = target.proofPosition
    val runtime: RuntimeRequirement get() = target.runtime
    var matchedCall: GuardedCall? = null
}

private class CheckedEntryRead(val requirement: Int, private val receiver: LymTerm.BVar, private val scopeSize: Int) {
    fun receiverAt(depth: Int): LymTerm = receiver.weaken(depth - scopeSize)
    fun replyAt(depth: Int): LymTerm = bound(depth - 1 - scopeSize)
    fun isReply(operand: LymTerm, depth: Int): Boolean = depth > scopeSize && operand == replyAt(depth)
}

/** Observations remain current on the checked entrance from the first request to its selected call. */
private class ObservedCallEntrance(val target: RuntimeGuardCallee, arguments: EffectArgumentTelescope) {
    val readOrder = buildMap {
        for (requirement in arguments.requirements.indices) {
            for (position in arguments.observationPositionsForRequirement(requirement).sorted()) putIfAbsent(position, requirement)
        }
    }.toList()
    val reads = linkedMapOf<Int, CheckedEntryRead>()
    var consumed = false
}

private class GuardedCall(val site: SirEffectTerminator, val operands: List<SirValue>, val projections: Map<LymTerm, LName>)

private class GuardFailureRaise(val site: SirEffectTerminator.Raise, val owner: LName)

private class HandlerExceptionOrigin(val binding: CoreBinding, val owner: LName)

/** A handler can use the origin only when all checked failures reaching it agree. */
private class ReachedExceptionOrigins {
    private var hasFailure = false
    var signedOwner: LName? = null
        private set

    fun include(owner: LName?) {
        signedOwner = if (!hasFailure || signedOwner == owner) owner else null
        hasFailure = true
    }
}

/** Locate the actual evaluated projections and their occurrences in the decision's checked lets. */
private fun recordRuntimeDecisionProjections(
    observed: LymTerm, scopeSize: Int, path: List<LName>, definitions: Map<Int, ProgramLocalDefinition>,
    occurrences: MutableMap<LymTerm, LName>,
    checkedRoot: ((LymTerm, Int) -> Boolean)? = null,
): Boolean {
    var operands = listOf(observed to scopeSize)
    for (accessor in path.asReversed()) {
        val visited = IdentityHashMap<LymTerm, MutableSet<Int>>()
        operands = buildList {
            for ((operand, size) in operands) {
                val use = operand as? LymTerm.Let ?: return false
                val local = use.value as? LymTerm.BVar ?: return false
                val slot = size - 1 - local.index
                val definition = definitions[slot] ?: return false
                if (use != definition.use(local.index)) return false
                for ((term, depth) in listOf(definition.initializer to slot, use.body to size + 1)) {
                    val (head, arguments) = term.constantApplication() ?: return false
                    if (head.name != accessor || arguments.isEmpty()) return false
                    occurrences[term] = accessor
                    if (visited.getOrPut(term, ::hashSetOf).add(depth)) add(arguments.last() to depth)
                }
            }
        }
    }
    return checkedRoot == null || operands.all { (operand, depth) -> checkedRoot(operand, depth) }
}

internal class CheckedEffectApplication(val context: CoreContext, val functionType: LymTerm, val replyType: LymTerm)

internal data class EffectConstructionSite(val terminator: SirEffectTerminator, val value: SirValue.Constructor)

internal class CheckedEffectValueType(val context: CoreContext, val type: LymTerm)

internal class CheckedEffectStableFieldRead(val receiver: CheckedEffectValueType, val slot: Int)

internal class CheckedCallbackInvocation(
    val origin: CheckedCallbackSource?, val parameter: Int?,
    val parameterTypes: List<CheckedEffectValueType>, val result: CheckedEffectValueType,
    val nominalParameterOrigins: Map<Int, Int>, val fieldRead: SirEffectTerminator.ReadField?,
    val fieldSource: CheckedCallbackSource?, val fieldAdmission: CheckedFieldCallbackAdmission?,
)

private data class LoopIteration(
    val scopeDepth: Int, val carried: List<LymTerm>, val back: EffectLoopBack,
    val backProgress: LoopBackProgress? = null,
) {
    fun backAt(depth: Int): EffectLoopBack = back.weaken(depth - scopeDepth)
    fun carriedAt(depth: Int): List<LymTerm> = carried.map { it.weaken(depth - scopeDepth) }
}

private data class LoopBackProgress(val carriedSlot: Int?, val relation: LymTerm, val current: LymTerm) {
    fun cursor(types: List<LymTerm>, get: (Int) -> LymTerm): LymTerm =
        carriedSlot?.let(get) ?: EffectCallOperands.pack(types, types.indices.map(get))

    fun goal(next: LymTerm, added: Int): LymTerm =
        LymTerm.App(LymTerm.App(relation.weaken(added), next), current.weaken(added))
}

private data class LoopProgress(val accessibility: CheckedLoopAccessibility, val back: LoopBackProgress)

private data class RestoredLoopProgress(val loop: LoopIteration, val cursor: LymTerm, val proof: LymTerm)

private val wellFounded = LName("lym.logic.wellfounded")
private val accessibilityTree = wellFounded.child("AccessibilityTree")
private val accessibilityPullback = wellFounded.preludeMember("accessibilityPullback")

private data class FrozenHeapType(val depth: Int, val type: LymTerm, val images: List<List<LName>>)

private data class RegionBindings(
    val context: CoreContext,
    val hidden: Set<Int>,
    val callables: Map<Int, CapturedEffectCallable> = emptyMap(),
    val coreOnly: List<Int> = emptyList(),
    val evaluated: Map<Int, ProgramLocalDefinition> = emptyMap(),
    val observations: Map<Int, SirEffectTerminator.Evaluate> = emptyMap(),
    val frozenHeapTypes: Map<Int, FrozenHeapType> = emptyMap(),
    val exceptionOrigins: List<HandlerExceptionOrigin> = emptyList(),
    val reachedFields: ReachedFieldLookup = { _, _ -> null },
    val initializedCallbacks: Map<Int, Map<String, CheckedCallbackSource>> = emptyMap(),
    val initialFields: Boolean = true,
    val writtenEntryFields: Set<LymTerm> = emptySet(),
)

/** Record erased replies and determine which pure observations supply executable operands. */
private class ObservationUses {
    private val observed = IdentityHashMap<SirEffectTerminator.Evaluate, MutableSet<SirEffectTerminator.Evaluate>>()
    private val needed = identitySet()
    private val proofReplies = IdentityHashMap<SirEffectTerminator.Evaluate, Boolean>()

    fun register(site: SirEffectTerminator.Evaluate, proofReply: Boolean, reject: (String) -> Nothing) {
        val previous = proofReplies.putIfAbsent(site, proofReply)
        if (previous != null && previous != proofReply) reject("reused evaluation changes its checked reply stage")
        if (site.logicObservation) observed.getOrPut(site, ::identitySet)
    }

    fun use(site: SirEffectTerminator, input: SirEffectTerminator.Evaluate) {
        if (site is SirEffectTerminator.Evaluate) {
            if (proofReplies[site] == true) return
            if (site.logicObservation) {
                observed.getValue(site).add(input)
                return
            }
        }
        needed.add(input)
    }

    fun erased(): Set<SirEffectTerminator.Evaluate> {
        val pending = ArrayDeque(needed)
        while (pending.isNotEmpty()) {
            for (input in observed.getValue(pending.removeFirst())) if (needed.add(input)) pending.addLast(input)
        }
        return Collections.unmodifiableSet(identitySet().also { erased ->
            observed.keys.filterTo(erased) { it !in needed }
            proofReplies.keys.filterTo(erased) { proofReplies.getValue(it) }
        })
    }

    private fun identitySet(): MutableSet<SirEffectTerminator.Evaluate> =
        Collections.newSetFromMap(IdentityHashMap())
}

private data class ScopedLoopExit(val refinement: EffectValueRefinement, val depth: Int) {
    fun at(scopeSize: Int): EffectValueRefinement = refinement.weaken(scopeSize - depth)
}

/** Slots of a nonlocal destination, in the Core scope where the destination was checked. */
private class TransferState(private val types: List<LymTerm>, private val depth: Int) {
    val size = types.size
    private val open = types.any { it.maxLooseBVarIndex >= 0 }

    fun at(scopeSize: Int): List<LymTerm> =
        if (scopeSize == depth || !open) types else types.map { it.weaken(scopeSize - depth) }
}

/** Nonlocal targets inherited by a branch, independently of its normal completion. */
private data class RegionTransfers(
    val returnedState: TransferState? = null,
    val failedState: TransferState? = null,
    val lexicalFailure: LymTerm? = null,
    val iteration: LoopIteration? = null,
    val leavingState: TransferState? = null,
    val pendingBackState: TransferState? = null,
    val exitRefinement: ScopedLoopExit? = null,
    val preservedBack: Map<Int, Int> = emptyMap(),
    val cleanupCapture: CheckedCleanupTarget? = null,
    val cleanupFailure: CheckedCleanupTarget? = null,
    val failureOrigins: ReachedExceptionOrigins? = null,
) {
    fun enterLoop(loop: LoopIteration, conclusion: ScopedLoopExit?): RegionTransfers =
        copy(iteration = loop, leavingState = null, pendingBackState = null, exitRefinement = conclusion, preservedBack = emptyMap())
}

private sealed interface CleanupCompletionProof {
    fun weaken(count: Int): CleanupCompletionProof

    data class Back(val certificate: EffectCleanupBack) : CleanupCompletionProof {
        override fun weaken(count: Int): CleanupCompletionProof = Back(certificate.weaken(count))
    }

    data class Exit(val effect: EffectCleanupExit, val guard: LymTerm) : CleanupCompletionProof {
        override fun weaken(count: Int): CleanupCompletionProof = Exit(effect.weaken(count), guard.weaken(count))
    }
}

internal enum class CleanupRoute { NORMAL, RETURN, BREAK, CONTINUE, FAILURE, RAISE }

/** Identity of the pending exit and the matching normal finalizer completion. */
internal class CheckedCleanupTarget

/** Exact operands in the original Core scope of a checked source exit. */
internal sealed interface CheckedCleanupTransfer {
    val target: CheckedCleanupTarget
    val locals: List<LymTerm>

    data class Saved(
        override val target: CheckedCleanupTarget, val route: CleanupRoute,
        override val locals: List<LymTerm>, val value: LymTerm?,
    ) : CheckedCleanupTransfer

    data class Completed(
        override val target: CheckedCleanupTarget, override val locals: List<LymTerm>,
    ) : CheckedCleanupTransfer
}

/** Sources of the actual outgoing operands of a checked restoration arm. */
internal data class CheckedCleanupRestoration(
    val target: CheckedCleanupTarget, val route: CleanupRoute, val updated: Map<LymTerm, Int>, val saved: LymTerm?,
)

/** A checked zero-state restoration that forwards the pending reply intact. */
internal data class CheckedCleanupForwarding(
    val normalTarget: CheckedJoinTarget?, val outerTargets: Map<CleanupRoute, CheckedCleanupTarget>,
)

internal data class CheckedCleanupTransition(
    val target: CheckedCleanupTarget, val entry: CheckedArmPacket.Projected?, val forwarded: CheckedCleanupForwarding?,
)

/** Identity of a join through every weakened copy of its incoming region. */
internal class CheckedJoinTarget

/** The result and carried slots on a checked normal edge, in its original source scope. */
internal data class CheckedJoinTransfer(val target: CheckedJoinTarget, val fields: List<LymTerm>)

/** The normal destination after opening any surrounding lexical transfer cases. */
internal data class CheckedNormalJoin(
    val target: CheckedJoinTarget, val outerDomains: List<LymTerm>, val entry: CheckedEffectJoin,
)

private data class EnteredJoin(val checked: CheckedEffectJoin, val normal: CheckedNormalJoin?)

/** A local join and a certified cleanup completion close different normal exits. */
private sealed interface RegionCompletion {
    val output: EffectRegionOutput
    val carried: List<LymTerm>
    val preserved: Map<Int, Int>
    val carriedSorts: List<CoreLevel>? get() = null
    val joinTarget: CheckedJoinTarget? get() = null
    val cleanupTransfer: ((LymTerm, List<LymTerm>) -> CheckedCleanupTransfer)? get() = null
    fun weaken(count: Int): RegionCompletion

    data class Ordinary(
        override val output: EffectRegionOutput, override val carried: List<LymTerm> = emptyList(),
        override val preserved: Map<Int, Int> = emptyMap(),
        override val carriedSorts: List<CoreLevel>? = null,
        override val joinTarget: CheckedJoinTarget? = null,
        override val cleanupTransfer: ((LymTerm, List<LymTerm>) -> CheckedCleanupTransfer)? = null,
    ) : RegionCompletion {
        override fun weaken(count: Int): RegionCompletion =
            copy(output = output.weaken(count), carried = carried.map { it.weaken(count) })
    }

    data class Cleanup(
        override val output: EffectRegionOutput, override val carried: List<LymTerm>, val proof: CleanupCompletionProof,
        override val preserved: Map<Int, Int> = emptyMap(),
        override val cleanupTransfer: ((LymTerm, List<LymTerm>) -> CheckedCleanupTransfer)? = null,
    ) : RegionCompletion {
        override fun weaken(count: Int): RegionCompletion =
            copy(output = output.weaken(count), carried = carried.map { it.weaken(count) }, proof = proof.weaken(count))
    }
}

/** Match the installed computation without reducing away a request, a binder, or an edge. */
internal fun checkEffectProgramCorrespondence(
    sir: SirEffectFunction,
    definition: LDeclaration,
    kernel: LymKernel,
    fieldAt: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    allocations: Map<SirEffectTerminator.AllocateObject, NominalAllocationOperand>,
    callees: Map<LName, EffectCallSignature>,
    argumentAccessor: (LName) -> LName,
    purePrograms: Map<LName, PureCallBinding> = emptyMap(),
    slotAt: (CoreContext, NominalFieldName, LymTerm) -> NominalArraySlotOperand? = { _, _, _ -> null },
    indexedSlotAt: (CoreContext, LymTerm) -> NominalArraySlotOperand? = { _, _ -> null },
    indexedAt: (CoreContext, LymTerm) -> IndexedObjectOperand? = { _, _ -> null },
    guardProjectionAt: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
    access: SirDeclaredAccess? = null,
    nominalAt: (LName) -> CheckedNominalClass? = { null },
    invariantReentry: InvariantReentry? = null,
    peerProtection: Map<LName, List<Int>> = emptyMap(),
    proofObservationFieldAt: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = fieldAt,
    selectedIndexedAt: (CoreContext, LymTerm) -> IndexedObjectOperand? = indexedAt,
    entryObservationFieldAt: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = fieldAt,
    ghostParametersOf: (LName) -> Set<Int>,
    loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
    peers: Map<LName, SirEffectFunction> = emptyMap(),
    peerArguments: Map<LName, EffectArgumentTelescope> = emptyMap(),
    escapingPeers: Set<LName> = emptySet(),
    runtimeGuardTargets: Map<SirEffectTerminator.Decide, RuntimeGuardTarget> = emptyMap(),
    exceptionViews: Map<SirEffectTerminator.MatchException, CheckedNominalView> = emptyMap(),
    exceptionUpcasts: Map<SirEffectTerminator.UpcastException, CheckedNominalUpcast> = emptyMap(),
    failureUpcast: (LymTerm, LymTerm, LName?) -> CheckedNominalUpcast? = { _, _, _ -> null },
    stableFieldAt: StableFieldResolver = { _, _, _ -> null },
    nominalUpcast: NominalUpcastResolver = { _, _, _ -> null },
    referenceIdentity: lymc.sir.ReferenceIdentityResolver = { _, _, _ -> null },
    superTargets: Map<LName, Boolean> = emptyMap(),
    virtualCalls: Map<SirEffectTerminator.InvokeVirtual, VirtualEffectCall> = emptyMap(),
    virtualBindings: Map<SirEffectTerminator.BindMethod, VirtualEffectCall> = emptyMap(),
    virtualBySlot: Map<LName, VirtualEffectCall> = emptyMap(),
    callbacks: Map<EffectCallInstance, RegisteredEffectCallback> = emptyMap(),
    recordAccessor: (LName) -> RecordFieldBinding? = { null },
    directCalls: Map<EffectCallInstance, EffectCallSignature> = emptyMap(),
    staticWorkers: Map<LName, CheckedStaticEffectWorker> = emptyMap(),
    allocationAt: (CoreContext, LymTerm) -> NominalAllocationOperand? = { _, _ -> null },
    lambdaPureCall: (LName) -> PureCallBinding? = purePrograms::get,
    admittedCallees: Map<LName, List<CheckedNominalAdmission>> = emptyMap(),
    checkStaticFactReferences: ((LymTerm, LymTerm) -> Unit)? = null,
    callbackFieldOwnerAt: (LName) -> CheckedNominalClass? = { null },
    calledFieldAdmissions: (LName) -> List<CheckedFieldCallbackAdmission> = { emptyList() },
    returnedCallbackDepths: Map<LName, Int> = emptyMap(),
): CheckedEffectBody {
    fun reject(reason: String): Nothing =
        throw CoreKernelException("program correspondence for '${sir.name}': $reason")

    val observationLayouts = HeapObservationLayouts(proofObservationFieldAt, indexedAt)
    // Only paths through a checked property may use the owner's indexed
    // layout without a source import. Direct heap reads keep source visibility.
    val selectedLayouts = HeapObservationLayouts(proofObservationFieldAt, selectedIndexedAt, recordAccessor = recordAccessor)
    val needsEntryFields = purePrograms.values.any { it.signature.observedFields.isNotEmpty() } ||
        callees.values.any { it.arguments.entryObservations.isNotEmpty() } ||
        directCalls.values.any { it.arguments.entryObservations.isNotEmpty() } ||
        peerArguments.values.any { it.entryObservations.isNotEmpty() } ||
        virtualBySlot.values.any { it.sourceArguments.entryObservations.isNotEmpty() } ||
        callees.keys.any { calledFieldAdmissions(it).isNotEmpty() } ||
        effectTerminators(sir.blocks).any { it is SirEffectTerminator.InvokeCallback }

    fun operands(term: LymTerm, head: LymTerm, count: Int): List<LymTerm> {
        fun headName() = checkNotNull(nominalTypeHead(head)).name
        var target = term
        val arguments = ArrayList<LymTerm>(count)
        repeat(count) {
            val application = target as? LymTerm.App ?: reject("missing operands of '${headName()}'")
            arguments.add(application.argument)
            target = application.function
        }
        if (target != head) reject("expected '${headName()}' at the SIR operation")
        return arguments.asReversed()
    }

    val noError = LymTerm.Const(CorePrelude.NOTHING)
    fun mayRaise(peer: SirEffectFunction?, callee: EffectCallSignature?): Boolean {
        val error = peer?.coreErrorType ?: callee?.takeUnless { it.noThrow }?.errorBound
        return error != null && error != noError
    }
    fun callMayFail(site: SirEffectTerminator.Invocation): Boolean = when (site) {
        is SirEffectTerminator.Invoke -> if (site.target in peers) mayRaise(peers.getValue(site.target), null)
            else mayRaise(null, callees.getValue(site.target))
        // A virtual-only binding has no ordinary callee signature. Public virtual slots require #nothrow.
        is SirEffectTerminator.InvokeBound -> mayRaise(null, callees[site.target])
        is SirEffectTerminator.InvokeVirtual -> false
    }

    val resultHead = generateSequence(definition.type) { (it as? LymTerm.Pi)?.codomain }.last().constantApplication()?.first
    val workUniverse = resultHead?.takeIf { it.name == EffectCore.computation }?.levels?.singleOrNull()
        ?: reject("checked worker needs a computation universe")
    if (sir.staticCalls != staticWorkers.keys || staticWorkers.isNotEmpty() && workUniverse != level(0)) {
        reject("a static call needs a checked leaf in the same computation universe")
    }
    fun coreHead(name: LName) = LymTerm.Const(name, listOf(workUniverse))
    val dataSort = type(0)
    val unit = LymTerm.Const(CorePrelude.UNIT)
    val reference = LymTerm.Const(EffectCore.reference, listOf(level(0), workUniverse))

    if (definition.kind != LDeclarationKind.CHECKED_DEFINITION || definition.name != sir.name ||
        definition.universeParameters != sir.universeParameters) {
        reject("checked definition identity differs from effectful SIR")
    }
    val closed = CoreContext.empty
    fun sortOf(scope: CoreContext, type: LymTerm): CoreLevel? =
        (kernel.whnf(scope, kernel.infer(scope, type)) as? LymTerm.Sort)?.level

    fun isDataType(scope: CoreContext, type: LymTerm, universe: CoreLevel = workUniverse): Boolean {
        val sort = sortOf(scope, type) ?: return false
        return sort.normalize() != level(0) && sort.leq(universe.succ()) &&
            kernel.whnf(scope, type) !is LymTerm.Sort
    }

    fun payloadSort(scope: CoreContext, type: LymTerm): CoreLevel? =
        sortOf(scope, type)?.normalize()?.takeIf { it.leq(workUniverse.succ()) && kernel.whnf(scope, type) !is LymTerm.Sort }

    fun isPayloadType(scope: CoreContext, type: LymTerm): Boolean = payloadSort(scope, type) != null

    fun requireClosedDataType(type: LymTerm, universe: CoreLevel = workUniverse) {
        if (type.maxLooseBVarIndex >= 0 || type.maxUniverseParameterId >= 0 ||
            !isDataType(closed, type, universe)) {
            reject("expected a closed data type")
        }
    }
    val typeParameters = sir.arguments.typeParameters
    val carrier = sir.errorType
    carrier?.let(::requireClosedDataType)
    val coreCarrier = sir.coreErrorType
    coreCarrier?.let(::requireClosedDataType)
    var signature = definition.type
    var body = definition.value ?: reject("missing checked body")
    var context = closed
    fun bindParameter(domain: LymTerm) {
        val typeBinder = signature as? LymTerm.Pi ?: reject("missing checked parameter")
        val valueBinder = body as? LymTerm.Lam ?: reject("missing checked parameter binding")
        if (typeBinder.domain != domain || valueBinder.domain != domain) reject("checked parameter changes the SIR type")
        signature = typeBinder.codomain
        body = valueBinder.body
        context = context.extend(typeBinder.nameHint, typeBinder.domain)
    }
    fun system(scopeSize: Int) = bound(scopeSize - 1)
    fun error(scopeSize: Int) = coreCarrier ?: bound(scopeSize - 2)
    fun staticTypes(scopeSize: Int) = listOf(system(scopeSize), error(scopeSize))
    fun apply(head: LymTerm.Const, arguments: List<LymTerm>) = arguments.fold(head as LymTerm, LymTerm::App)
    bindParameter(dataSort)
    if (coreCarrier == null) bindParameter(dataSort)
    val ambientOffset = context.size - EffectCore.ambientBinders
    val typeSlots = (context.size until context.size + typeParameters.size).toList()
    val runtimeTypeSlots = typeSlots.withIndex().filter { (index, _) -> isEffectTypeParameter(typeParameters[index].type) }
        .associate { (index, slot) -> slot to index }
    val valueIndexSorts = buildList {
        for (parameter in typeParameters) {
            val sort = kernel.effectCallableStaticDomainSort(context, parameter.type)
                ?: reject("invalid erased parameter telescope for a checked effect worker")
            if (!isEffectTypeParameter(parameter.type)) add(sort)
            bindParameter(parameter.type)
        }
    }
    val authoredTypeContext = context
    val typeScope = context.size
    val registeredCalls = linkedMapOf<EffectCallInstance, CheckedRegisteredEffectCall>()
    val factorySlots = linkedMapOf<LName, Int>()
    val canonicalTextType = LymTerm.Const(LName("lym.core.String"))
    val (recursiveTargets, directTargets) = effectCallInstances(sir.blocks, sir.staticCalls).partition { it.target in peers }
    for (instance in directTargets) {
        val name = instance.target
        val callee = directCalls[instance] ?: reject("no checked direct call instance of '$name'")
        val outcomeCarrier = callee.outcomeCarrier(coreCarrier)
        val family = callee.registeredResultFamily(argumentAccessor, outcomeCarrier, workUniverse)
        if (sortOf(authoredTypeContext, family.domain)?.leq(workUniverse.succ()) != true ||
            sortOf(authoredTypeContext.extend(null, family.domain), family.body)?.leq(workUniverse.succ()) != true) {
            reject("public call to '$name' does not fit the computation universe")
        }
        val call = CheckedRegisteredEffectCall(callee, context.size, typeScope, family, outcomeCarrier)
        registeredCalls[instance] = call
        bindParameter(apply(coreHead(EffectCore.publishedCode), staticTypes(context.size)))
        val owner = apply(callee.ownerAccessor.copy(levels = listOf(workUniverse)), staticTypes(context.size) + bound(0))
        bindParameter(CorePrelude.eqType(canonicalTextType, owner, callee.registeredOwner(context.size - typeScope)))
        val readyFamily = call.familyAt(context.size)
        bindParameter(apply(coreHead(EffectCore.registeredName), staticTypes(context.size) + readyFamily.domain + readyFamily + bound(1)))
    }
    val allocationFactories = allocations.values.asSequence().flatMap { it.virtualSlots.asSequence() }
        .map { it.factory }.associateBy { it.signature.name }
    val boundSignatures = effectBoundTargets(sir.blocks).associateWith { name ->
        allocationFactories[name] ?: callees[name]?.takeIf { it.name == name }?.let(EffectBoundMethod::resolve)
            ?: reject("no checked instance method for binding '$name'")
    }
    for ((name, method) in boundSignatures) {
        factorySlots[name] = context.size
        bindParameter(method.factoryType(system(context.size), error(context.size), argumentAccessor))
    }
    val callbackSlots = linkedMapOf<EffectCallInstance, Int>()
    val checkedCallbacks = callbacks.mapValues { (_, callback) -> callback.atUniverse(workUniverse) }
    for ((instance, callback) in checkedCallbacks) {
        val size = context.size
        val code = bound(size - 1 - registeredCalls.getValue(instance).codeSlot)
        callbackSlots[instance] = size
        bindParameter(callback.weakenAmbient(size - typeScope).factoryType(system(size), error(size), code, argumentAccessor))
    }
    val adaptationSites = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.AdaptCallback>()
        .sortedBy { it.ordinal }
    val callbackAdapterSlots = linkedMapOf<Int, Int>()
    val callbackAdapterOrigins = linkedMapOf<Int, CheckedCallbackSource>()
    val callbackAdapters = adaptationSites.mapIndexed { ordinal, site ->
        if (site.ordinal != ordinal) reject("callback adapters must have distinct ordered identities")
        fun checkedShape(type: LymTerm): EffectCallbackType.Shape {
            if (type.maxLooseBVarIndex >= typeScope || !isPayloadType(authoredTypeContext, type)) {
                reject("callback adapter needs a signature in the worker's static prefix")
            }
            return EffectCallbackType.shape(kernel.whnf(authoredTypeContext, type))
                ?.takeIf { it.hasSupportedBound && it.payloadUniverse.leq(workUniverse) }
                ?: reject("callback adapter needs a checked nonthrowing signature")
        }
        val source = checkedShape(site.sourceType)
        val target = checkedShape(site.targetType)
        val adapter = AdaptedEffectCallback.resolve(sir.name, ordinal, source, target,
            kernel.typeQueries(), authoredTypeContext, argumentAccessor)
            ?: reject("callback adapter changes a parameter type or the dependent result")
        val size = context.size
        callbackAdapterSlots[ordinal] = size
        bindParameter(adapter.weaken(size - typeScope).factoryType(workUniverse, system(size), error(size)))
        ordinal to adapter
    }.toMap()
    fun checkFactoryBind(
        actual: LymTerm, method: EffectBoundMethod, capture: LymTerm, result: LymTerm, scope: CoreContext,
        origin: SirEffectTerminator.BindMethod? = null,
    ): Pair<EffectProofStep.Bind, LymTerm.Lam> {
        val name = method.signature.name
        val size = scope.size
        val candidate = operands(actual, coreHead(EffectCore.bind), 6)
        val handleType = method.handleType(system(size), capture, argumentAccessor)
        val ticket = bound(size - 1 - factorySlots.getValue(name))
        if (candidate.take(4) != staticTypes(size) + handleType + result ||
            candidate[4] != method.create(system(size), error(size), ticket, capture, argumentAccessor)) {
            reject("factory binding changes the checked factory or capture for '$name'")
        }
        val next = candidate[5] as? LymTerm.Lam ?: reject("factory binding needs a handle continuation")
        if (next.domain != handleType) reject("factory binding changes the handle type for '$name'")
        val creation = EffectProofMethodCreation(name, ticket, capture, origin)
        return EffectProofStep.Bind(handleType, candidate[4], next, methodCreation = creation) to next
    }
    val recursiveSlots = linkedMapOf<LName, Int>()
    val recursionOrder = if (sir.measure is EffectMeasure.Natural) EffectRecursionOrder(peers.keys.toList()) else null
    fun peerTelescope(name: LName): EffectArgumentTelescope = peerArguments[name] ?: peers.getValue(name).arguments
    for (instance in recursiveTargets) {
        val name = instance.target
        if (instance != EffectCallInstance(name)) reject("a recursive effect call changes its registered worker instance")
        if (instance in callbacks) reject("a recursive effect call needs a direct invocation of its registered worker")
        val peer = peers.getValue(name)
        val slot = context.size
        recursiveSlots[name] = slot
        bindParameter(EffectCore.functionHandle(system(slot), peerTelescope(name).resultFamily(peer.returnType, argumentAccessor)))
    }
    fun authoredObservationArguments(target: RuntimeGuardCallee): EffectArgumentTelescope? {
        val instance = (target as? RuntimeGuardCallee.Effect)?.instance ?: return null
        val ordinaryInstance = instance == EffectCallInstance(instance.target)
        val arguments = when {
            ordinaryInstance && instance.target in virtualBySlot -> virtualBySlot.getValue(instance.target).sourceArguments
            ordinaryInstance && instance.target in recursiveSlots -> peerTelescope(instance.target)
            // Static leaves also have a checked direct signature and an entry
            // telescope, although their execution needs no registry slot.
            instance in directCalls -> callees[instance.target]?.arguments
            ordinaryInstance -> boundSignatures[instance.target]?.takeIf { it.allocationSlot == null }?.signature?.arguments
            else -> null
        }
        return arguments?.takeIf { it.entryObservations.isNotEmpty() }
    }
    val loops = effectPartialLoops(sir.blocks)
    if (loops.size != loopWorkers.size || sir.partialLoopSignatures.keys != loops.indices.toSet() ||
        loops.indices.any { loops[it].second.ordinal != it || loopWorkers[it].ordinal != it }) {
        reject("partial loops and auxiliary workers must have the same ordered identities")
    }
    val partialLoops = loops.zip(loopWorkers).map { (site, candidate) ->
        val (loop, control) = site
        val loopSignature = sir.partialLoopSignatures.getValue(control.ordinal)
        if (loopSignature.captureTypes.size != loopSignature.captures.size) reject("partial loop changes capture arity")
        val prefix = context
        val name = sir.name.child("\$loop${control.ordinal}")
        fun checkCaptures(types: List<LymTerm>, outer: CoreContext = closed): CoreContext {
            var scope = outer
            for (domain in types) {
                if (domain.maxLooseBVarIndex >= scope.size || domain.maxUniverseParameterId >= 0 ||
                    !isDataType(scope, domain, level(0))) reject("partial loop capture needs a well-scoped Type 0 data domain")
                scope = scope.extend(null, domain)
            }
            return scope
        }
        if (loopSignature.captureTypes.withIndex().any { (index, domain) ->
                domain.maxLooseBVarIndex >= index + EffectCore.ambientBinders + typeSlots.size }) {
            reject("partial loop capture uses a binder outside its ambient and fixed arguments")
        }
        fun atPrefix(slot: Int) = bound(prefix.size - 1 - slot)
        val parameters = typeSlots.map(::atPrefix)
        val ambient = staticTypes(prefix.size) + parameters
        val captureScope = checkCaptures(loopSignature.captureDomains(ambient), prefix)
        val captures = loopSignature.captures.map {
            (it as? SirValue.Local)?.index ?: reject("partial loop capture needs an actual local slot")
        }
        val frozen = control.refinement?.frozen.orEmpty()
        val frozenSlots = frozen.map { it.local.index }
        if (captures != captures.distinct().sorted() || frozenSlots != frozenSlots.distinct().sorted() ||
            frozenSlots.any { it !in captures }) reject("partial loop changes its fixed capture order")
        checkCaptures(frozen.map { it.type })
        // The worker is registered before we visit the lexical loop site. Recover the
        // state templates here, then check their specialization against SIR at that site.
        var iteration = candidate.iteration
        fun nextDomain(): LymTerm {
            val binder = iteration as? LymTerm.Lam ?: reject("partial loop worker needs its complete parameter bindings")
            iteration = binder.body
            return binder.domain
        }
        repeat(captureScope.size) { nextDomain() }
        val carried = loop.carriedTypes.indices.map { slot ->
            val type = nextDomain().withoutInnerBinders(slot)
                ?: reject("partial loop state cannot depend on a preceding carried value")
            if (type.maxLooseBVarIndex >= captureScope.size || type.maxUniverseParameterId >= 0 ||
                !isDataType(captureScope, type, level(0))) reject("partial loop state needs a data type on its fixed captures")
            // Reconstruct the template in the original type telescope. The
            // worker prefix also contains registrations, which are not indices.
            if (type.maxLooseBVarIndex < captures.size) type else {
                val projected = List(prefix.size) { position ->
                    val index = typeSlots.indexOf(position)
                    if (index >= 0) bound(typeSlots.lastIndex - index) else {
                        if (type.usesOuterBinder(captureScope.size - 1 - position))
                            reject("partial loop state refers to a hidden registration")
                        unit
                    }
                }
                type.instantiateArgumentsUnder(projected, captures.size)
            }
        }
        val worker = CheckedPartialLoopWorker(control.ordinal, name, prefix, loopSignature, carried,
            control.refinement, argumentAccessor, workUniverse, sir.universeParameters, coreCarrier, typeSlots)
        val operands = worker.operands(::atPrefix)
        val captureValues = captures.indices.reversed().map(::bound)
        val frozenValues = mutableListOf<LymTerm>()
        for (capture in frozen) {
            val value = captureValues[captures.indexOf(capture.local.index)]
            kernel.checkTerm(captureScope, value, capture.type.instantiateArguments(frozenValues))
            frozenValues.add(value)
        }
        operands.stateRefinement(captureValues, captures.size)?.let {
            kernel.checkTerm(captureScope, it.predicate, LymTerm.Pi(it.data, prop()))
        }
        val exitTemplate = loopSignature.actionType.instantiateArgumentsUnder(parameters, captures.size)
        if (loopSignature.actionType.maxLooseBVarIndex >= captures.size + typeSlots.size ||
            !isPayloadType(captureScope, exitTemplate)) reject("partial loop result does not fit the computation universe")
        val dataScope = operands.stateDomains.fold(captureScope) { scope, type -> scope.extend(null, type) }
        val fixed = captureValues.map { it.weaken(carried.size) }
        val refinement = operands.stateRefinement(fixed, captures.size + carried.size)
        val iterationScope = if (refinement == null) dataScope else {
            nextDomain()
            val dataPacket = EffectCallOperands.pack(operands.carriedAt(fixed, captures.size + carried.size), carried.indices.reversed().map(::bound))
            dataScope.extend(null, refinement.goal(dataPacket))
        }
        val localDepth = iterationScope.size - captureScope.size
        val state = operands.stateType(captureValues.map { it.weaken(localDepth) }, captures.size + localDepth)
        val action = EffectRegionResult(state, exitTemplate.weaken(localDepth), workUniverse = workUniverse).type
        val signature = apply(coreHead(EffectCore.computation), staticTypes(iterationScope.size) + action)
        var type = signature
        repeat(iterationScope.size) { offset ->
            val binder = checkNotNull(iterationScope.lookup(offset))
            type = LymTerm.Pi(binder.nameHint, binder.type, type)
        }
        kernel.checkTerm(closed, candidate.iteration, type)
        bindParameter(EffectCore.functionHandle(system(worker.slot), operands.resultFamily, workUniverse))
        PartialLoopBody(iteration, worker, UncheckedDeclaration(name, type, candidate.iteration,
            universeParameters = sir.universeParameters))
    }
    val firstLexicalValue = EffectCore.ambientBinders + typeParameters.size
    val valueOffset = context.size - firstLexicalValue
    val checkedArguments = checkedCallbackArguments(kernel, sir.arguments.withValueIndexSorts(valueIndexSorts))
    fun authoredInCore(term: LymTerm, precedingValues: Int): LymTerm =
        term.weaken(valueOffset - ambientOffset, under = precedingValues)
    val firstAuthoredValueSlot = context.size
    sir.parameterTypes.forEachIndexed { index, type ->
        val domain = authoredInCore(type, index)
        val selected = sir.arguments.parameterSorts[index]
        if (type.maxLooseBVarIndex >= typeParameters.size + index ||
            !isPayloadType(context, domain) || sortOf(context, domain)?.equivalentTo(selected) != true) {
            reject("effect argument type or its packet universe differs from the checked parameter")
        }
        bindParameter(domain)
    }
    val firstErasedValueSlot = context.size
    val authoredValueCount = sir.parameterTypes.size
    if (sir.returnType.maxLooseBVarIndex >= typeParameters.size + authoredValueCount) {
        reject("expected a result in the authored parameter scope")
    }
    val authoredResult = authoredInCore(sir.returnType, authoredValueCount)
    val functionResultSort = payloadSort(context, authoredResult)
        ?: reject("effect result does not fit the computation universe")
    val publication = ReferencePublication.check(kernel, access, checkedArguments, nominalAt)
    publication?.expose(context, authoredResult, "the return type")
    val entryObservations = sir.arguments.entryObservations
    val entryObservationLayouts = HeapObservationLayouts(entryObservationFieldAt, indexedAt)
    for ((index, observation) in entryObservations.withIndex()) {
        val precedingValues = authoredValueCount + index
        if (observation.parameter !in sir.parameterTypes.indices ||
            observation.type.maxLooseBVarIndex >= typeParameters.size + precedingValues ||
            (0 until index).any { observation.type.usesOuterBinder(it) } ||
            observation.type.firstUniverseParameterOutside(sir.universeParameters) != null) {
            reject("entry heap observation lies outside its authored parameter telescope")
        }
        val receiver = bound(context.size - 1 - firstAuthoredValueSlot - observation.parameter)
        val selected = entryObservationLayouts.type(context, observation.projection, kernel.infer(context, receiver))
        val domain = authoredInCore(observation.type, precedingValues)
        if (sortOf(context, selected)?.equivalentTo(observation.sort) != true || !kernel.isTypeDefEq(context, domain, selected)) {
            reject("entry heap observation changes the type or sort of the checked projection")
        }
        bindParameter(domain)
    }
    for ((index, requirement) in sir.arguments.requirements.withIndex()) {
        val precedingValues = authoredValueCount + entryObservations.size + index
        if (requirement.proposition.maxLooseBVarIndex >= typeParameters.size + precedingValues) {
            reject("precondition uses a binder outside its authored telescope")
        }
        val proposition = authoredInCore(requirement.proposition, precedingValues)
        kernel.checkTerm(context, proposition, prop())
        bindParameter(proposition)
    }
    val authoredMeasureSlots = typeSlots + (firstAuthoredValueSlot until context.size)
    fun entryArguments(depth: Int) = authoredMeasureSlots.map { bound(depth - 1 - it) }
    if (sir.measure != null) checkWorkerMeasure(kernel, context, sir, entryArguments(context.size))
    val ghostEntrySlots = sir.parameterTypes.indices.filter(checkedArguments::isGhostArgument).map { firstAuthoredValueSlot + it }
    val erasedEntrySlots = typeSlots.toSet() + (firstErasedValueSlot until context.size) + ghostEntrySlots
    val scopeSize = context.size
    val (systemType, errorType, workerResult) = operands(signature, coreHead(EffectCore.computation), 3)
    if (systemType != system(scopeSize) || errorType != error(scopeSize) ||
        workerResult != sir.arguments.resultInWorkerScope(authoredResult)) {
        reject("checked computation changes the ambient system, error or result type")
    }
    val checkedPureCalls = linkedMapOf<SirEffectTerminator, CheckedCallSite>()
    val callbackViews = linkedMapOf<LName, Int>()
    val applications = mutableMapOf<SirEffectTerminator.Evaluate, MutableList<CheckedEffectApplication>>()
    val decisions = linkedMapOf<SirEffectTerminator.Selection, CheckedEffectDecision>()
    val openReplies = IdentityHashMap<SirEffectTerminator, MutableList<CheckedEffectValueType>>()
    val openFinalizerReplies = IdentityHashMap<SirEffectTerminator.Cleanup, MutableList<CheckedEffectValueType>>()
    val openStates = IdentityHashMap<SirEffectTerminator, MutableList<List<CheckedEffectValueType>>>()
    val matches = IdentityHashMap<SirEffectTerminator.Match, MutableList<CheckedMatchOccurrence>>()
    val runtimeGuardEliminations = IdentityHashMap<LymTerm, CheckedRuntimeGuardReferences>()
    val staticCallApplications = IdentityHashMap<LymTerm, List<LymTerm>>()
    val failureViewReferences = linkedSetOf<LName>()
    val hasRuntimeChecks = runtimeGuardTargets.isNotEmpty() ||
        effectTerminators(sir.blocks).any { it is SirEffectTerminator.Decide && it.runtimeGuard != null }
    var runtimeGuardOrigins: Map<LymTerm, LymTerm> = emptyMap()
    val staticCallOrigins = IdentityHashMap<LymTerm, LymTerm>()
    fun specializedOrigins(original: LymTerm, specialized: LymTerm): Map<LymTerm, LymTerm> {
        // Telescope substitution preserves the tree except where it replaces a bound variable.
        val origins = IdentityHashMap<LymTerm, LymTerm>()
        val pending = ArrayDeque<Pair<LymTerm, LymTerm>>()
        pending.addLast(original to specialized)
        while (pending.isNotEmpty()) {
            val (source, target) = pending.removeLast()
            if (source === target || source is LymTerm.BVar || target in origins) continue
            origins[target] = source
            source.forEachChildIndexed { index, _, child ->
                pending.addLast(child to checkNotNull(target.childAt(index)))
            }
        }
        return origins
    }
    val constructions = mutableMapOf<EffectConstructionSite, MutableList<CheckedEffectValueType>>()
    val lambdas = IdentityHashMap<SirEffectTerminator.Evaluate, MutableList<CheckedPureExpression>>()
    val projections = IdentityHashMap<SirEffectTerminator.Evaluate, MutableList<CheckedEffectValueType>>()
    val requests = IdentityHashMap<SirEffectTerminator.Request, CheckedHeapRequest>()
    fun recordRequest(site: SirEffectTerminator.Request, checked: CheckedHeapRequest) {
        val previous = requests.putIfAbsent(site, checked) ?: return
        if (!previous.sameLayout(checked)) reject(when (site) {
            is SirEffectTerminator.AllocateObject -> "reused allocation changes its checked nominal instance"
            is SirEffectTerminator.FieldRequest -> "reused field site has different receiver or index types"
            is SirEffectTerminator.IndexedRequest -> "reused indexed site has a different checked type or scope"
        })
    }
    val stableFields = IdentityHashMap<SirEffectTerminator.Evaluate, CheckedEffectStableFieldRead>()
    val nominalUpcasts = IdentityHashMap<SirEffectTerminator.Evaluate, CheckedNominalUpcast>()
    val proofPoints = java.util.IdentityHashMap<LymTerm, EffectProofStep>()
    val proofDirectives = IdentityHashMap<LymTerm, List<CheckedEffectProofDirective>>()
    val staticFacts = IdentityHashMap<LymTerm, List<CheckedEffectStaticFact>>()
    val freezeIds = mutableSetOf<Int>()
    val recursiveIterations = mutableMapOf<Int, EffectProofLoop.Recursive>()
    val calls = CheckedEffectCalls.Builder(::reject)
    val observationUses = ObservationUses()
    val callbackParameters = checkedArguments.callbackParameters
    val raisedTypes = IdentityHashMap<SirEffectTerminator.Raise, MutableSet<LName>>()
    val exceptionBinders = IdentityHashMap<SirEffectTerminator, MutableSet<CheckedExceptionBinder>>()
    val exceptionAliases = IdentityHashMap<SirEffectTerminator.Evaluate, MutableSet<Int>>()
    fun recordStaticCallOrigins(original: LymTerm, specialized: LymTerm) {
        if (staticWorkers.isNotEmpty()) staticCallOrigins.putAll(specializedOrigins(original, specialized))
    }
    val packets = EffectPacketCorrespondence(argumentAccessor, ::operands, ::reject, ::recordStaticCallOrigins)
    fun checkRegion(
        blocks: List<SirEffectBlock>,
        candidate: LymTerm,
        bindings: RegionBindings,
        completion: RegionCompletion,
        transfers: RegionTransfers = RegionTransfers(),
        runtimeEntrance: ActiveRuntimeGuard? = null,
        guardFailure: GuardFailureRaise? = null,
        pendingObservations: ObservedCallEntrance? = null,
    ) {
        if (blocks.isEmpty()) reject("missing effect region entry")
        val (returnedState, failedState, lexicalFailure, resumingIteration, leavingState, pendingBackState) = transfers
        val incomingScope = bindings.context
        val coreOnlySlots = bindings.coreOnly.toMutableList()
        val functionResult = if (workerResult.maxLooseBVarIndex < 0) workerResult else
            workerResult.weaken(incomingScope.size - context.size)
        fun returnedStateAt(depth: Int) = returnedState?.at(depth).orEmpty()
        fun failedStateAt(depth: Int) = failedState?.at(depth).orEmpty()
        val returnPacket = EffectValuePacket(returnedStateAt(incomingScope.size)).prepend(functionResult, functionResultSort).type
        fun conclusionAt(depth: Int): EffectValueRefinement? = transfers.exitRefinement?.at(depth)
        fun leavingStateAt(depth: Int): List<LymTerm>? = resumingIteration?.carriedAt(depth) ?: leavingState?.at(depth)
        fun backStateAt(depth: Int): List<LymTerm>? = resumingIteration?.carriedAt(depth) ?: pendingBackState?.at(depth)
        fun leavingPacketAt(depth: Int): LymTerm? = conclusionAt(depth)?.type ?: leavingStateAt(depth)?.let(EffectCallOperands::argumentType)
        fun cleanupCapture(route: CleanupRoute): CheckedCleanupTarget? = when (route) {
            CleanupRoute.NORMAL -> null
            CleanupRoute.RETURN -> transfers.cleanupCapture
            CleanupRoute.BREAK -> transfers.cleanupCapture.takeIf { resumingIteration == null }
            CleanupRoute.CONTINUE -> transfers.cleanupCapture.takeIf { pendingBackState != null }
            CleanupRoute.FAILURE, CleanupRoute.RAISE -> transfers.cleanupFailure
        }
        fun savedCleanup(route: CleanupRoute, locals: List<LymTerm>, value: LymTerm? = null): CheckedCleanupTransfer? =
            cleanupCapture(route)?.let { CheckedCleanupTransfer.Saved(it, route, locals, value) }
        // Core continuation binders can exist in Core without occupying a source operand slot.
        fun coreSlot(lexicalSlot: Int, coreOnly: Collection<Int> = coreOnlySlots): Int {
            if (lexicalSlot < firstLexicalValue) return lexicalSlot + ambientOffset
            return coreOnly.fold(lexicalSlot + valueOffset) { slot, introduced ->
                if (introduced <= slot) slot + 1 else slot
            }
        }
        fun lexicalSize(size: Int, coreOnly: Collection<Int> = coreOnlySlots) =
            size - valueOffset - coreOnly.count { it < size }
        fun recordExceptionBinder(site: SirEffectTerminator, scopeSize: Int, type: LymTerm) {
            val name = nominalTypeHead(type)?.name ?: reject("exception binder needs its checked nominal type")
            exceptionBinders.getOrPut(site) { linkedSetOf() }.add(CheckedExceptionBinder(lexicalSize(scopeSize), name))
        }
        fun sourceArguments(originScope: Int, coreOnly: Collection<Int> = coreOnlySlots): List<LymTerm> =
            List(lexicalSize(originScope, coreOnly)) { slot ->
                when (slot) {
                    0 -> system(originScope)
                    1 -> error(originScope)
                    else -> bound(originScope - 1 - coreSlot(slot, coreOnly))
                }
            }
        fun specializeReply(type: LymTerm, originScope: Int, coreOnly: Collection<Int> = coreOnlySlots): LymTerm {
            val virtualScope = lexicalSize(originScope, coreOnly)
            if (type.maxLooseBVarIndex >= virtualScope) reject("reply type uses an out-of-scope SIR binder")
            val stablePrefix = if (valueOffset == ambientOffset) EffectCore.ambientBinders else firstLexicalValue
            if (coreOnly.isEmpty() && type.maxLooseBVarIndex < virtualScope - stablePrefix) return type
            return type.instantiateArguments(sourceArguments(originScope, coreOnly))
        }
        var body = candidate
        var scope = incomingScope
        var replyType: LymTerm? = null
        var replyOrigin = scope.size
        val reachedFieldValues = if (needsEntryFields) mutableMapOf<Int, ReachedFieldValue>() else null
        fun fieldsBefore(index: Int): ReachedFieldLookup {
            val observations = reachedFieldValues ?: return bindings.reachedFields
            return { receiver, field -> reachingFieldValue(index, receiver, field, { blocks[it].end },
                observations::get, bindings.reachedFields) }
        }
        val hiddenSlots = bindings.hidden.toMutableSet()
        val boundCallableSlots = bindings.callables.toMutableMap()
        val initializedCallbacks = bindings.initializedCallbacks.toMutableMap()
        var initialFields = bindings.initialFields
        val writtenEntryFields = bindings.writtenEntryFields.toMutableSet()
        // A fresh object can hold a protected reference while it remains
        // unreachable from the incoming heap. Only carry this information
        // through checked requests and pure evaluations in this region.
        val localAllocations = publication?.let { hashSetOf<Int>() }
        val evaluatedLocals = bindings.evaluated.toMutableMap()
        val observationLocals = bindings.observations.toMutableMap()
        val frozenHeapTypes = bindings.frozenHeapTypes.toMutableMap()
        var observedCall = pendingObservations
        fun bindingsAt(
            at: CoreContext, hidden: Set<Int> = hiddenSlots, coreOnly: List<Int> = coreOnlySlots,
            evaluated: Map<Int, ProgramLocalDefinition> = evaluatedLocals,
            exceptionOrigins: List<HandlerExceptionOrigin> = bindings.exceptionOrigins,
            fields: ReachedFieldLookup = { _, _ -> null },
        ) = RegionBindings(at, hidden, boundCallableSlots, coreOnly, evaluated, observationLocals, frozenHeapTypes,
            exceptionOrigins, fields, initializedCallbacks, initialFields, writtenEntryFields)
        fun signedExceptionOwner(at: CoreContext, value: LymTerm.BVar): LName? {
            val binder = at.lookup(value.index)
            return bindings.exceptionOrigins.firstOrNull { it.binding === binder }?.owner
        }
        fun checkHeapObservation(at: CoreContext, observation: SirProofHeapObservation): Pair<CheckedProofHeapObservation, LymTerm> {
            val slot = observation.receiver.index
            if (slot !in firstLexicalValue until lexicalSize(at.size) || coreSlot(slot) in hiddenSlots) {
                reject("heap proof uses a receiver outside its lexical scope")
            }
            val receiver = bound(at.size - 1 - coreSlot(slot))
            val observed = observationLayouts.type(at, observation.projection, kernel.infer(at, receiver))
            return CheckedProofHeapObservation(receiver, observation.projection) to observed
        }
        fun imageType(at: CoreContext, field: LymTerm, projections: List<LName>): LymTerm {
            val value = selectedLayouts.select(kernel, at, SirHeapReceiver.Parameter(0, projections), field)
            return selectedLayouts.type(at, SirHeapProjection.IndexedContents, kernel.infer(at, value))
        }
        fun checkHeapPredicate(
            at: CoreContext, predicate: SirHeapPredicate, proof: SirHeapAssertionProof = SirHeapAssertionProof.Search,
            separation: LymTerm? = null,
        ): CheckedEffectProofDirective.Assert {
            val domains = mutableListOf<LymTerm>()
            var observed = at
            val inputs = predicate.inputs.mapIndexed { index, source ->
                val (input, domain) = when (source) {
                    is SirProofHeapInput.Frozen -> {
                        val (depth, type) = frozenHeapTypes[source.id] ?: reject("heap proof refers to an unavailable frozen observation")
                        CheckedProofHeapInput.Frozen(source.id) to type.weaken(observed.size - depth)
                    }
                    is SirProofHeapInput.Reached -> {
                        val (selected, type) = checkHeapObservation(at, source.observation)
                        CheckedProofHeapInput.Reached(selected) to type.weaken(index)
                    }
                    is SirProofHeapInput.Selected -> {
                        val slot = predicate.inputs.indexOf(source.field)
                        if (slot !in 0 until index) reject("heap proof needs its earlier selection field")
                        val allowed = when (val field = source.field) {
                            is SirProofHeapInput.Frozen -> source.projections in frozenHeapTypes.getValue(field.id).images
                            is SirProofHeapInput.Reached -> field.observation.projection is SirHeapProjection.Field
                        }
                        if (!allowed) reject("heap proof changes its selected image")
                        CheckedProofHeapInput.Selected(slot, source.projections) to
                            imageType(observed, bound(index - 1 - slot), source.projections)
                    }
                }
                domains.add(domain)
                observed = observed.extend(null, domain)
                input
            }
            val added = domains.size
            val source = sourceArguments(at.size).map { it.weaken(added) } + domains.indices.reversed().map(::bound)
            fun translate(term: LymTerm): LymTerm {
                if (term.maxLooseBVarIndex >= source.size) reject("heap proof uses a binding outside its observation scope")
                return term.instantiateArguments(source)
            }
            fun abstract(term: LymTerm): LymTerm = domains.foldRight(term) { domain, tail -> LymTerm.Lam(domain, tail) }
            val restored = translate(predicate.proposition)
            val proposition = if (separation == null) restored else eitherExitFact(restored, separation.weaken(added))
            kernel.checkTerm(observed, proposition, prop())
            val checked = if (proof is SirHeapAssertionProof.Explicit) {
                val required = proof.premises.map(::translate)
                required.forEach { kernel.checkTerm(observed, it, prop()) }
                val term = translate(proof.term)
                val type = required.mapIndexed { index, premise -> premise.weaken(index) }
                    .foldRight(proposition.weaken(required.size)) { premise, goal -> LymTerm.Pi(premise, goal) }
                kernel.checkTerm(observed, term, type)
                SirHeapAssertionProof.Explicit(abstract(term), required.map(::abstract))
            } else proof
            val claim = CheckedProofHeapPredicate(inputs, abstract(proposition))
            return CheckedEffectProofDirective.Assert(claim, checked)
        }
        fun checkStaticFact(at: CoreContext, fact: SirEffectProofDirective.StaticFact): CheckedEffectStaticFact {
            val checkReferences = checkStaticFactReferences ?: reject("static proof needs its checked source scope")
            if (fact.proposition.firstUniverseParameterOutside(sir.universeParameters) != null ||
                fact.proof.firstUniverseParameterOutside(sir.universeParameters) != null) {
                reject("static proof uses a universe outside its worker's scope")
            }
            checkReferences(fact.proposition, fact.proof)
            val proposition = specializeReply(fact.proposition, at.size)
            val proof = specializeReply(fact.proof, at.size)
            kernel.checkTerm(at, proposition, prop())
            kernel.checkTerm(at, proof, proposition)
            return CheckedEffectStaticFact(proposition, proof)
        }
        for ((index, block) in blocks.withIndex()) {
            val programPoint = body
            if (block.end !is SirEffectTerminator.Request && block.end !is SirEffectTerminator.Evaluate) {
                // In particular a callee might publish an empty holder before
                // a later store. Do not retain local ownership over that call.
                localAllocations?.clear()
            }
            val scopeSize = scope.size
            val guardEntrance = runtimeEntrance?.takeIf { it.matchedCall == null }
            val observationEntrance = observedCall?.takeUnless { it.consumed }
            if (guardEntrance != null || observationEntrance != null) {
                when (val end = block.end) {
                    is SirEffectTerminator.Evaluate, is SirEffectTerminator.Invocation, is SirEffectTerminator.InvokeCallback -> Unit
                    // A lexical handler may isolate the body's exception from guard failures.
                    // It may not evaluate anything between the evidence and its invocation.
                    is SirEffectTerminator.Handle -> if (guardEntrance == null || end.state != null ||
                        end.caughtType == null || end.protected.blocks.firstOrNull()?.end !is SirEffectTerminator.Invoke) {
                        reject("runtime guard needs its checked call at the handler entry")
                    }
                    is SirEffectTerminator.Decide -> if (end.runtimeGuard == null) {
                        reject("runtime guard cannot branch before its checked call")
                    }
                    is SirEffectTerminator.ReadField -> if (end.observation == null) {
                        reject("runtime guard has an unmarked read before its checked call")
                    }
                    else -> reject("runtime guard has an intervening operation before its checked call")
                }
            }
            val added = scopeSize - incomingScope.size
            fun returnPacketAtBlock() = returnPacket.weaken(added)
            val completionAtBlock = completion.weaken(scopeSize - incomingScope.size)
            val output = completionAtBlock.output
            val carriedResult = completionAtBlock.carried
            val result = output.type
            if (block.replyType?.let { specializeReply(it, replyOrigin) } != replyType) {
                reject("block $index changes the incoming reply type")
            }
            replyOrigin = scopeSize
            val restore = invariantReentry?.obligations(block.end, lexicalSize(scopeSize)).orEmpty()
            val facts = if (block.proofDirectives.isEmpty() && restore.isEmpty()) emptyList() else buildList {
                val heap = block.proofDirectives.mapNotNull { directive -> when (directive) {
                    is SirEffectProofDirective.Freeze -> {
                        if (directive.id < 0 || !freezeIds.add(directive.id)) reject("heap proof changes a frozen observation's identity")
                        val (observation, type) = checkHeapObservation(scope, directive.observation)
                        if (directive.images.isNotEmpty()) {
                            if (observation.projection !is SirHeapProjection.Field || directive.images.distinct().size != directive.images.size) {
                                reject("a frozen array selection needs a direct field and distinct paths")
                            }
                            val inner = scope.extend(null, type)
                            directive.images.forEach { imageType(inner, bound(0), it) }
                        }
                        frozenHeapTypes[directive.id] = FrozenHeapType(scope.size, type, directive.images)
                        CheckedEffectProofDirective.Freeze(directive.id, observation, directive.images)
                    }
                    is SirEffectProofDirective.Assert -> checkHeapPredicate(scope, directive.predicate, directive.proof)
                    is SirEffectProofDirective.StaticFact -> {
                        add(checkStaticFact(scope, directive))
                        null
                    }
                } }
                val required = restore.map { (condition, predicate) ->
                    val separation = checkNotNull(invariantReentry).separate(
                        condition, block.end, callees, checkedArguments, kernel, scope, nominalAt, referenceIdentity,
                    ) { local ->
                        if (local.index !in firstLexicalValue until lexicalSize(scopeSize) || coreSlot(local.index) in hiddenSlots) null
                        else bound(scopeSize - 1 - coreSlot(local.index))
                    }
                    checkHeapPredicate(scope, predicate, separation = separation)
                        .copy(invariant = condition)
                }
                if (heap.isNotEmpty() || required.isNotEmpty()) {
                    val previous = proofDirectives.put(programPoint, heap + required)
                    if (invariantReentry != null && previous != null && previous != heap + required) {
                        reject("a shared program point changes its class invariant obligations")
                    }
                }
            }
            val previousFacts = staticFacts.putIfAbsent(programPoint, facts)
            if (previousFacts != null && previousFacts != facts) {
                // A shared Core node only carries facts checked at every corresponding source point.
                staticFacts[programPoint] = previousFacts.filter { it in facts }
            }
            fun lexicalOperand(local: SirValue.Local): LymTerm.BVar? {
                if (local.index !in firstLexicalValue until lexicalSize(scopeSize)) return null
                return LymTerm.BVar(scopeSize - 1 - coreSlot(local.index))
            }
            fun availableOperand(local: SirValue.Local): LymTerm.BVar? =
                lexicalOperand(local)?.takeUnless { scopeSize - 1 - it.index in hiddenSlots }
            fun recordObservationUse(slot: Int) {
                observationLocals[coreSlot(slot)]?.let { observationUses.use(block.end, it) }
            }
            fun localOperand(local: SirValue.Local): LymTerm.BVar? =
                availableOperand(local)?.also { recordObservationUse(local.index) }
            fun sourceSlot(receiver: LymTerm.BVar): Int {
                // A checked pure alias preserves the identity of its source operand.
                var slot = scopeSize - 1 - receiver.index
                while (slot >= firstErasedValueSlot) {
                    val alias = evaluatedLocals[slot]?.initializer as? LymTerm.BVar ?: break
                    slot -= alias.index + 1
                }
                return slot
            }
            fun authoredParameter(receiver: LymTerm.BVar): Int? {
                val parameter = sourceSlot(receiver) - firstAuthoredValueSlot
                return parameter.takeIf { it in checkedArguments.parameterTypes.indices }
            }
            fun nominalParameter(receiver: LymTerm.BVar): Int? {
                val parameter = authoredParameter(receiver) ?: return null
                val type = checkedArguments.parameterTypes[parameter]
                if (type.maxLooseBVarIndex >= 0 || type.maxUniverseParameterId >= 0) return null
                return parameter
            }
            fun nominalAdmission(call: VirtualEffectCall, receiver: LymTerm.BVar): CheckedNominalAdmission? =
                nominalParameter(receiver)?.let { CheckedNominalAdmission(it, call) }
            fun nominalParameterOrigins(target: LName, arguments: List<LymTerm>): Map<Int, Int> = buildMap {
                for (admission in admittedCallees[target].orEmpty()) {
                    val actual = arguments[admission.parameter] as? LymTerm.BVar ?: continue
                    nominalParameter(actual)?.let { put(admission.parameter, it) }
                }
            }

            fun callableAt(slot: Int): CapturedEffectCallable? {
                var current = slot
                while (true) {
                    boundCallableSlots[current]?.let { return it }
                    val alias = evaluatedLocals[current]?.initializer as? LymTerm.BVar ?: return null
                    current -= alias.index + 1
                }
            }
            fun callbackOrigin(local: SirValue.Local): CheckedCallbackSource? =
                (callableAt(coreSlot(local.index)) as? CapturedCallback)?.source
            fun carriedCallback(binding: CapturedEffectCallable?): CheckedCallbackSource? = when (binding) {
                is CapturedCallback -> binding.source
                is ReadCallback -> binding.source
                else -> null
            }
            fun callbackInField(
                receiver: SirValue.Local, field: NominalFieldName,
                reached: ReachedFieldValue? = fieldsBefore(index)(receiver, field),
            ): CheckedCallbackSource? {
                if (reached == null) return initializedCallbacks[coreSlot(receiver.index)]?.get(field.spelling)
                val value = reached.value as? LymTerm.BVar ?: return null
                return carriedCallback(callableAt(reached.depth - value.index - 1))
            }
            fun admittedCallback(origin: CheckedCallbackSource?): EffectCallInstance? =
                ((origin as? CheckedCallbackSource.Binding)?.site as? SirEffectTerminator.BindFunction)
                    ?.instance?.takeIf { it.target in admittedCallees }
            fun localDataOperand(local: SirValue.Local): LymTerm.BVar? {
                localOperand(local)?.let { return it }
                val origin = admittedCallback(callbackOrigin(local))
                if (origin != null) reject("callback to '${origin.target}' with checked nominal arguments may only be invoked locally")
                return null
            }

            fun callbackParameter(local: SirValue.Local): Int? =
                (local.index - firstLexicalValue).takeIf { it in callbackParameters }
                    ?: (callableAt(coreSlot(local.index)) as? ViewedParameter)?.parameter

            fun checkLocal(local: SirValue.Local, operand: LymTerm) {
                if (operand != localDataOperand(local)) {
                    reject("block $index changes the SIR lexical operand")
                }
            }
            fun checkPreserved(values: List<LymTerm>, preserved: Map<Int, Int>, depth: Int = scopeSize) {
                for ((slot, original) in preserved) {
                    if (values.getOrNull(slot) != bound(depth - 1 - original)) reject("cleanup changes a preserved local value")
                }
            }
            fun checkValue(value: SirValue, term: LymTerm, message: String) {
                val matches = when (value) {
                    is SirValue.Local -> term == localDataOperand(value)
                    is SirValue.Natural -> value.matchesLiteral(term)
                    is SirValue.Text -> value.matchesLiteral(term)
                    else -> false
                }
                if (!matches) reject(message)
            }
            fun checkErasedOperand(value: SirValue, term: LymTerm, message: String): Boolean = when (value) {
                is SirValue.Proof -> {
                    if (specializeReply(value.term, scopeSize) != term ||
                        !kernel.isProposition(scope, kernel.infer(scope, term))) reject(message)
                    true
                }
                is SirValue.TypeValue -> {
                    if (value.term.maxLooseBVarIndex >= 0 || value.term.maxUniverseParameterId >= 0 ||
                        value.term != term || !kernel.isTypeBinding(scope, kernel.infer(scope, term))) reject(message)
                    true
                }
                else -> false
            }
            fun checkEvaluatedLocal(operand: SirValue.Local, actual: LymTerm, message: String) {
                val local = localDataOperand(operand) ?: reject(message)
                val definition = evaluatedLocals[coreSlot(operand.index)]
                if (actual != local && (actual !is LymTerm.Let || definition?.use(local.index) != actual)) reject(message)
            }
            fun checkReturnValue(value: SirValue, term: LymTerm, message: String) {
                if (checkErasedOperand(value, term, message)) return
                if (value is SirValue.Local) {
                    checkEvaluatedLocal(value, term, message)
                    return
                }
                if (value !is SirValue.Constructor) {
                    checkValue(value, term, message)
                    return
                }
                // This checks the Core application. The installed runtime layout determines retained fields.
                checkConstructorOperands(value, term, kernel, ghostParametersOf, ::reject,
                    rebaseParameter = { specializeReply(it, scopeSize) }) { field, checkedField, ghost ->
                    if (ghost) {
                        if (field !is SirValue.Ghost || specializeReply(field.term, scopeSize) != checkedField) {
                            reject("SIR constructor changes its checked ghost operand")
                        }
                    } else checkReturnValue(field, checkedField, message)
                }
                val site = EffectConstructionSite(block.end, value)
                constructions.getOrPut(site, ::mutableListOf).add(CheckedEffectValueType(scope, kernel.infer(scope, term)))
            }
            fun observationArguments(target: RuntimeGuardCallee): EffectArgumentTelescope? {
                if (target !is RuntimeGuardCallee.Callback) return authoredObservationArguments(target)
                val handle = localOperand(target.handle) ?: reject("entry observation needs the actual callback handle")
                val shape = EffectCallbackType.shape(kernel.whnf(scope, kernel.infer(scope, handle)))
                    ?: reject("entry observation needs a checked callback signature")
                return shape.takeIf { it.entryObservations.isNotEmpty() }?.callArguments()
            }
            fun checkEntry(
                target: RuntimeGuardCallee, declaredObservations: List<EffectEntryObservation>,
                observations: List<LymTerm>, operands: List<SirValue>, receiverOperand: SirValue.Local? = null,
                receiver: LymTerm.BVar? = null,
            ): Map<Int, CheckedEntryRead> {
                val entryReads = observationEntrance?.reads.orEmpty()
                if (declaredObservations.isNotEmpty() || observations.isNotEmpty() || observationEntrance != null) {
                    if (observations.size != declaredObservations.size ||
                        observationEntrance != null && (observationEntrance.target != target || entryReads.size != declaredObservations.size)) {
                        reject("call to '${target.name}' needs its own checked entry heap observations")
                    }
                    for ((position, observation) in declaredObservations.withIndex()) {
                        val receiverLocal = if (receiver != null && observation.parameter == 0) receiverOperand else {
                            val argument = if (receiver == null) observation.parameter else observation.parameter - 1
                            operands.getOrNull(argument) as? SirValue.Local
                        }
                        val received = observations[position]
                        val read = entryReads[position]
                        if (read == null) {
                            val field = (observation.projection as? SirHeapProjection.Field)?.field
                            val latest = if (receiverLocal == null || field == null) null else fieldsBefore(index)(receiverLocal, field)
                            if (latest == null) reject("call to '${target.name}' needs a current field observation")
                            if (!kernel.isDefEq(scope, kernel.infer(scope, received), latest.at(scopeSize), received)) {
                                reject("call changes the current entry heap observation")
                            }
                        } else {
                            val actualReceiver = if (receiver != null && observation.parameter == 0) receiver
                                else receiverLocal?.let(::availableOperand)
                            if (actualReceiver != read.receiverAt(scopeSize)) {
                                reject("entry heap observation changes the actual call receiver")
                            }
                            if (!read.isReply(received, scopeSize)) reject("call changes the actual entry heap observation reply")
                        }
                    }
                }
                return entryReads
            }
            fun consumeEntry(end: SirEffectTerminator, entryReads: Map<Int, CheckedEntryRead>) {
                if (observationEntrance != null) {
                    val matched = generateSequence(guardEntrance, ActiveRuntimeGuard::preceding)
                        .filter { it.matchedCall?.site === end }.map { it.requirementIndex }.toSet()
                    if (entryReads.values.any { it.requirement !in matched }) {
                        reject("entry heap observation does not reach its signed runtime guard")
                    }
                    observationEntrance.consumed = true
                }
            }
            fun noteGuardedCall(
                site: SirEffectTerminator, callee: RuntimeGuardCallee, actuals: List<LymTerm>, operands: List<SirValue>,
                universes: List<CoreLevel> = emptyList(),
                entryReads: Map<Int, CheckedEntryRead> = emptyMap(),
            ) {
                for (guard in generateSequence(guardEntrance, ActiveRuntimeGuard::preceding)) {
                    if (callee != guard.target.callee || guard.matchedCall != null || actuals.size != guard.target.argumentCount) continue
                    val added = scopeSize - guard.scopeSize
                    if (added <= 0 || actuals.getOrNull(guard.proofPosition) != bound(added - 1)) continue
                    val parameters = guard.target.universeParameters
                    if (parameters.size != universes.size) continue
                    val runtime = guard.runtime.atUniverses(parameters.zip(universes).toMap())
                    if (runtime.decisionUniverses.size != guard.head.levels.size ||
                        runtime.decisionUniverses.zip(guard.head.levels).any { (expected, actual) -> !expected.equivalentTo(actual) }) {
                        continue
                    }
                    fun matches(expected: LymTerm, observed: LymTerm, type: LymTerm = kernel.infer(scope, expected)): Boolean =
                        kernel.isDefEq(scope, type, expected, observed.weaken(added))
                    val static = runtime.staticArgumentsAt(actuals.subList(0, guard.proofPosition))
                    var projections: IdentityHashMap<LymTerm, LName>? = null
                    fun matchesProjections(
                        root: LymTerm, observed: LymTerm, path: List<LName>, read: CheckedEntryRead? = null,
                    ): Boolean {
                        if (path.isEmpty()) return if (read == null) matches(root, observed) else observed.weaken(added) == root
                        var expected = root
                        var expectedType: LymTerm? = null
                        for (accessor in path) {
                            val projection = kernel.runtimeDecisionProjection(scope, accessor, expected, recordAccessor) ?: return false
                            expected = projection.term
                            expectedType = projection.type
                        }
                        val checkedRoot = read?.let { checked ->
                            { operand: LymTerm, depth: Int -> checked.isReply(operand, depth) }
                        }
                        val occurrences = projections ?: IdentityHashMap<LymTerm, LName>().also { projections = it }
                        return matches(expected, observed, checkNotNull(expectedType)) &&
                            recordRuntimeDecisionProjections(observed, guard.scopeSize, path, evaluatedLocals, occurrences, checkedRoot)
                    }
                    if (static.zip(guard.staticArguments).all { (expected, observed) -> matches(expected, observed) } &&
                        runtime.decisionArguments.zip(guard.ordinaryArguments).all { (operand, observed) ->
                            when (operand) {
                                is RuntimeDecisionArgument.Literal -> observed == operand.term
                                is RuntimeDecisionArgument.Observation -> {
                                    val read = entryReads[operand.position] ?: return@all false
                                    matchesProjections(read.replyAt(scopeSize), observed, operand.projections, read)
                                }
                                is RuntimeDecisionArgument.Parameter -> {
                                    val expected = actuals.getOrNull(operand.position) ?: return@all false
                                    matchesProjections(expected, observed, operand.projections)
                                }
                            }
                        }) {
                        guard.matchedCall = GuardedCall(site, operands, projections.orEmpty())
                    }
                }
            }
            fun checkPureCall(site: SirEffectTerminator, call: SirValue.Call, term: LymTerm, reply: LymTerm? = null) {
                val target = purePrograms[call.name] ?: reject("no checked pure program '${call.name}'")
                val staticArguments = call.genericArguments.map { specializeReply(it, scopeSize) }
                val arguments = checkedCallOperands(call, target, term, ::reject, staticArguments) { specializeReply(it, scopeSize) }
                val signature = target.signature
                val authoredValues = signature.authoredParameterCount - signature.genericParameterCount
                for ((slot, path) in signature.observedFields.withIndex()) {
                    val receiver = call.arguments[path.parameter] as? SirValue.Local ?: reject("static field premise needs its actual receiver")
                    val field = path.field
                    val latest = fieldsBefore(index)(receiver, field)
                        ?: reject("static field premise has no current observation of '${field.spelling}'")
                    val actual = arguments[authoredValues + slot]
                    if (!kernel.isDefEq(scope, kernel.infer(scope, actual), latest.at(scopeSize), actual)) {
                        reject("static field premise changes the current value of '${field.spelling}'")
                    }
                }
                for ((position, operand) in call.arguments.withIndex()) {
                    if (operand is SirValue.Ghost) continue
                    val actual = arguments[position]
                    val kind = when (operand) {
                        is SirValue.Proof -> "proof operand"
                        is SirValue.TypeValue -> "type operand"
                        else -> "authored argument"
                    }
                    checkReturnValue(operand, actual, "pure call changes $kind ${position + 1}")
                }
                if (site is SirEffectTerminator.Evaluate && guardEntrance != null) {
                    noteGuardedCall(site, RuntimeGuardCallee.Pure(call.name), staticArguments + arguments, call.arguments, call.universes)
                }
                if (reply != null && target.postcondition != null && EffectCallbackType.shape(kernel.whnf(scope, reply)) != null) {
                    target.callbackViewParameter(kernel)?.let { position ->
                        val actual = call.arguments[position - staticArguments.size] as? SirValue.Local ?: return@let
                        val source = callbackOrigin(actual)?.let(::CapturedCallback)
                            ?: callbackParameter(actual)?.let(::ViewedParameter) ?: return@let
                        callbackViews[target.name] = position
                        boundCallableSlots[scopeSize] = source
                    }
                }
                val importedApplication = (target as? ImportedPureCall)?.let {
                    CheckedImportedPureApplication(it, scope, staticArguments + arguments)
                }
                val indexAliases = (target as? ProgramBinding)?.let {
                    checkedOrdinaryIndexAliases(it, staticArguments, arguments) { index ->
                        !kernel.isErasedRuntimeBinding(scope, kernel.infer(scope, staticArguments[index]))
                    }
                }.orEmpty()
                checkedPureCalls[site] = CheckedCallSite(call, target, scopeSize, emptyList(),
                    List(call.genericArguments.size) { null }, indexAliases,
                    ScopedRuntimeArguments.ifOpen(scope, staticArguments, runtimeTypeSlots),
                    (target as? KernelQuotientCall)?.checkedApplication(scope, call.universes, arguments),
                    importedApplication)
            }
            fun checkPureApplication(site: SirEffectTerminator.Evaluate, value: SirValue.Apply, term: LymTerm, reply: LymTerm) {
                val local = value.function as? SirValue.Local ?: reject("function application needs a checked local function")
                val (function, arguments) = applicationOperands(term, value.arguments.size, "function application", ::reject)
                checkEvaluatedLocal(local, function, "function application changes the checked local function")
                for ((position, operand) in value.arguments.withIndex()) {
                    checkReturnValue(operand, arguments[position], "function application changes argument ${position + 1}")
                }
                val functionType = kernel.infer(scope, function)
                applications.getOrPut(site, ::mutableListOf).add(CheckedEffectApplication(scope, functionType, reply))
            }
            fun lexicalPayload(target: EffectRegionResult, tagged: LymTerm, transfer: Boolean): LymTerm {
                val returned = target.outward ?: return tagged
                val payload = operands(tagged, target.constructor(transfer), 3)
                if (payload.take(2) != listOf(target.normal, returned)) reject("exit changes the lexical result types")
                return payload.last()
            }
            fun withoutBackPayload(target: EffectRegionResult, value: LymTerm): LymTerm =
                target.loopBack?.let {
                    lexicalPayload(target.split(target.withoutLoopBack.type, it), value, transfer = false)
                } ?: value

            fun successPayload(target: EffectRegionResult, value: LymTerm): LymTerm {
                val withoutBack = withoutBackPayload(target, value)
                val ordinary = target.withoutLoop
                val unlooped = target.loopExit?.let {
                    lexicalPayload(target.split(ordinary.type, it), withoutBack, transfer = false)
                } ?: withoutBack
                return ordinary.exceptional?.let {
                    lexicalPayload(target.split(ordinary.successful.type, it), unlooped, transfer = false)
                } ?: unlooped
            }

            fun doneValue(term: LymTerm, target: EffectRegionOutput, types: List<LymTerm>, transfer: Boolean): LymTerm {
                val args = operands(term, coreHead(EffectCore.done), 4)
                if (args.take(3) != types + target.type) reject("exit changes the computation type in block $index")
                val value = args[3]
                return when (target) {
                    is EffectRegionResult -> lexicalPayload(target.withoutLoop.successful, successPayload(target, value), transfer)
                    is EffectIterationResult -> if (!transfer) value else {
                        if (target.outward == null) reject("iteration has no checked function destination")
                        val loopExit = target.exit.split(target.decreasingState, target.exit.type)
                        val payload = lexicalPayload(loopExit, value, transfer = true)
                        lexicalPayload(target.exit.withoutLoop.successful, successPayload(target.exit, payload), transfer = true)
                    }
                }
            }
            fun failureCarrier(depth: Int): LymTerm = lexicalFailure ?: error(depth)
            val packetsFailure = lexicalFailure != null || failedState != null
            fun failurePacket(depth: Int): EffectValuePacket =
                EffectValuePacket(listOf(failureCarrier(depth)) + failedStateAt(depth))
            fun carriedFailureType(mayFail: Boolean): LymTerm? =
                if (mayFail && packetsFailure) failurePacket(scopeSize).type else null
            fun checkFailure(
                term: LymTerm, target: EffectRegionOutput, depth: Int, payload: LymTerm, payloadType: LymTerm,
                locals: List<LymTerm>, signedOwner: LName? = null,
            ): EffectProofStep.Exit {
                if (locals.size != (failedState?.size ?: 0)) reject("failure changes the number of carried local slots")
                val types = staticTypes(depth) + target.type
                val destination = failureCarrier(depth)
                val view = if (payloadType == destination) null else {
                    failureUpcast(payloadType, destination, signedOwner)
                        ?: reject("failure needs its checked exception carrier")
                }
                val converted = view?.apply(payload) ?: payload
                if (!packetsFailure) {
                    if (operands(term, coreHead(EffectCore.raise), 4) != types + converted) reject("failure changes the actual exception")
                    if (view != null) failureViewReferences.addAll(view.references)
                    return EffectProofStep.Exit(converted, raised = true,
                        cleanupTransfer = savedCleanup(CleanupRoute.RAISE, locals, converted))
                }
                val exceptional = when (target) {
                    is EffectRegionResult -> target.exceptional
                    is EffectIterationResult -> target.exit.exceptional
                }
                val layout = failurePacket(depth)
                if (exceptional != layout.type) reject("failure changes its actual exception packet type")
                val packet = layout.pack(listOf(converted) + locals)
                val done = operands(term, coreHead(EffectCore.done), 4)
                if (done != types + target.failure(packet)) {
                    reject("failure changes the actual exception or carried local state")
                }
                if (view != null) failureViewReferences.addAll(view.references)
                return EffectProofStep.Exit(done.last(), raised = false,
                    cleanupTransfer = savedCleanup(CleanupRoute.FAILURE, locals, converted))
            }
            fun backType(depth: Int): LymTerm {
                pendingBackState?.let { return EffectCallOperands.argumentType(it.at(depth)) }
                val loop = resumingIteration ?: reject("loop back edge has no checked lexical destination")
                return loop.backAt(depth).type
            }
            fun resultFor(type: LymTerm, end: SirEffectTerminator): EffectRegionResult {
                val exits = effectRegionExitsAtCalls(end, ::callMayFail)
                return EffectRegionResult(type, returnPacketAtBlock().takeIf { exits.returns }, carriedFailureType(exits.mayEscape),
                    leavingPacketAt(scopeSize).takeIf { exits.breaks }, if (exits.continues) backType(scopeSize) else null, workUniverse)
            }

            // The SIR types name lexical slots at the control site. Hidden Core binders must
            // not change those indices, and later block scopes must keep the same instances.
            fun checkedLocalType(type: LymTerm): LymTerm {
                if (type.maxLooseBVarIndex < 0) {
                    requireClosedDataType(type, level(0))
                    return type
                }
                val depth = lexicalSize(scopeSize)
                if (type.maxLooseBVarIndex >= depth - EffectCore.ambientBinders || type.maxUniverseParameterId >= 0) {
                    reject("local state type depends on an unavailable index")
                }
                val checked = specializeReply(type, scopeSize)
                if (!isDataType(scope, checked, level(0))) reject("local state requires a data type")
                return checked
            }
            fun checkedState(site: SirEffectTerminator, types: List<LymTerm>): List<LymTerm> {
                val checked = types.map(::checkedLocalType)
                if (types.any { it.maxLooseBVarIndex >= 0 }) {
                    openStates.getOrPut(site, ::mutableListOf).add(checked.map { CheckedEffectValueType(scope, it) })
                }
                return checked
            }
            fun selectionCompletion(
                type: LymTerm, state: List<LymTerm>?, end: SirEffectTerminator,
            ): RegionCompletion.Ordinary {
                val sort = payloadSort(scope, type) ?: reject("branch join needs a checked result in the payload universe")
                val carried = state?.let { listOf(type) + it }
                val sorts = state?.let { listOf(sort) + List(it.size) { level(1) } }
                val packet = if (carried == null) type else EffectCallOperands.argumentType(carried, checkNotNull(sorts))
                val flow = resultFor(packet, end)
                return RegionCompletion.Ordinary(flow, carried.orEmpty(), carriedSorts = sorts, joinTarget = CheckedJoinTarget())
            }

            fun loopBackValue(term: LymTerm, target: EffectRegionOutput, depth: Int, packet: LymTerm): LymTerm {
                if (target.loopBack != backType(depth)) reject("loop back edge changes its checked lexical destination")
                val value = target.continueLoop(packet)
                if (operands(term, coreHead(EffectCore.done), 4) != staticTypes(depth) + target.type + value) {
                    reject("loop back edge changes the actual destination or decreasing state")
                }
                return value
            }

            fun loopExitValue(term: LymTerm, target: EffectRegionOutput, depth: Int, packet: LymTerm): LymTerm {
                val leavingPacket = leavingPacketAt(depth)
                if (leavingPacket == null || target.loopExit != leavingPacket) reject("loop exit lacks its checked lexical destination")
                val value = target.leaveLoop(packet)
                if (operands(term, coreHead(EffectCore.done), 4) != staticTypes(depth) + target.type + value) {
                    reject("loop exit changes the actual destination or carried state")
                }
                return value
            }
            val lexicalRecursor = EffectRegionResult.recursor(workUniverse)
            val exitRecursor = EffectCleanupOperands.exitRecursor(workUniverse)
            fun lexicalArms(term: LymTerm, source: EffectRegionResult, target: EffectRegionOutput, depth: Int):
                Pair<LymTerm.Lam, LymTerm.Lam> {
                val args = operands(term, lexicalRecursor, 6)
                val types = staticTypes(depth) + target.type
                val motive = LymTerm.Lam(source.type, apply(coreHead(EffectCore.computation), types.map { it.weaken(1) }))
                val normal = args[3] as? LymTerm.Lam ?: reject("normal region exit has no lexical continuation")
                val outward = args[4] as? LymTerm.Lam ?: reject("function exit has no lexical continuation")
                if (args.take(3) != listOf(source.normal, checkNotNull(source.outward), motive) || args.last() != bound(0) ||
                    normal.domain != source.normal || outward.domain != source.outward) {
                    reject("control operation changes the lexical result dispatch")
                }
                return normal to outward
            }
            fun exitArms(term: LymTerm, depth: Int, payload: LymTerm, target: LymTerm, saved: LymTerm,
                         sourceError: LymTerm = error(depth)):
                Pair<LymTerm.Lam, LymTerm.Lam> {
                val types = staticTypes(depth)
                val exit = EffectCleanupOperands.exitType(sourceError, payload, workUniverse)
                val motive = LymTerm.Lam(exit, apply(coreHead(EffectCore.computation), (types + target).map { it.weaken(1) }))
                val arms = operands(term, exitRecursor, 6)
                val ok = arms[3] as? LymTerm.Lam ?: reject("exit lacks an actual success continuation")
                val failed = arms[4] as? LymTerm.Lam ?: reject("exit lacks an actual exception continuation")
                if (arms.take(3) != listOf(sourceError, payload, motive) || arms.last() != saved ||
                    ok.domain != payload || failed.domain != sourceError) {
                    reject("control operation changes the actual exit dispatch")
                }
                return ok to failed
            }
            fun recordExitDispatch(term: LymTerm, saved: LymTerm, ok: LymTerm.Lam, failed: LymTerm.Lam,
                                   packet: CheckedArmPacket? = null) {
                proofPoints[term] = EffectProofStep.Selection(
                    exitRecursor to operands(term, exitRecursor, 6), saved,
                    mapOf(CapturedCallExit.Returned.constructor to EffectProofArm.Core(ok, 1),
                        CapturedCallExit.Raised.constructor to EffectProofArm.Core(failed, 1)), packet)
            }
            fun enterJoin(join: LymTerm.Lam, prefix: EffectRegionResult, carried: List<LymTerm>? = null,
                          packedReply: LymTerm? = null, refinement: EffectValueRefinement? = null,
                          carriedSorts: List<CoreLevel>? = null, normalTarget: CheckedJoinTarget? = null): EnteredJoin {
                if (join.domain != prefix.type) reject("control operation changes the join parameter type")
                var next = join
                var local = scope
                val selections = mutableListOf<Pair<LymTerm, EffectProofStep.Selection>>()
                val outerDomains = normalTarget?.let { ArrayList<LymTerm>() }
                fun unwrap(flow: EffectRegionResult, forward: (EffectRegionOutput, LymTerm) -> LymTerm) {
                    val depth = local.size - scopeSize + 1
                    val packet = flow.weaken(depth)
                    val target = output.weaken(depth)
                    val dispatch = next.body
                    val (normal, transfer) = lexicalArms(dispatch, packet, target, local.size + 1)
                    val destination = target.weaken(1)
                    val types = staticTypes(local.size + 2) + destination.type
                    val forwarded = forward(destination, checkNotNull(packet.outward).weaken(1))
                    if (operands(transfer.body, coreHead(EffectCore.done), 4) != types + forwarded) {
                        reject("control operation changes the lexical result dispatch")
                    }
                    proofPoints[transfer.body] = EffectProofStep.Exit(forwarded, raised = false)
                    selections += dispatch to EffectProofStep.Selection(
                        lexicalRecursor to operands(dispatch, lexicalRecursor, 6), bound(0),
                        mapOf(EffectRegionResult.family.child("next") to EffectProofArm.Core(normal, 1),
                            EffectRegionResult.family.child("exit") to EffectProofArm.Core(transfer, 1)))
                    outerDomains?.add(next.domain)
                    coreOnlySlots += local.size
                    local = local.extend(next.nameHint, next.domain)
                    next = normal
                }
                val ordinary = prefix.withoutLoop
                prefix.loopBack?.let { restricted ->
                    unwrap(prefix.split(prefix.withoutLoopBack.type, restricted)) { target, payloadType ->
                        if (target.loopBack != payloadType) reject("control operation changes the checked decreasing state")
                        target.continueLoop(bound(0))
                    }
                }
                prefix.loopExit?.let { loopPacket ->
                    unwrap(prefix.split(ordinary.type, loopPacket)) { target, payloadType ->
                        if (target.loopExit != payloadType) reject("control operation changes the lexical loop destination type")
                        target.leaveLoop(bound(0))
                    }
                }
                ordinary.exceptional?.let { failurePacket ->
                    unwrap(prefix.split(ordinary.successful.type, failurePacket)) { target, payloadType ->
                        if (target.exceptional != payloadType) reject("control operation changes the lexical exception destination type")
                        target.failure(bound(0))
                    }
                }
                if (ordinary.outward != null) unwrap(ordinary.successful) { target, _ -> target.transfer(bound(0)) }
                val unpacked = carried?.let { types ->
                    if (refinement == null) packets.unpackLambda(local, next, types.map { it.weaken(local.size - scopeSize) },
                        next.domain, sorts = carriedSorts ?: List(types.size) { level(1) }) else {
                        val reached = refinement.weaken(local.size - scopeSize)
                        val atJoin = types.map { it.weaken(local.size - scopeSize) }
                        val actual = EffectCallOperands.pack(atJoin.map { it.weaken(types.size) }, types.indices.reversed().map(::bound))
                        val domain = reached.weaken(types.size).goal(actual)
                        val binders = atJoin.mapIndexed { i, type -> type.weaken(i) }
                        packets.unpackLambda(local, next, binders + domain, reached.type, reached.projections(atJoin, argumentAccessor))
                            .also { hiddenSlots.add(it.context.size - 1) }
                    }
                }
                for ((position, pair) in selections.withIndex()) {
                    val (dispatch, selection) = pair
                    val packet = unpacked?.takeIf { position == selections.lastIndex }?.let {
                        CheckedArmPacket.Direct(EffectRegionResult.family.child("next"), it)
                    }
                    proofPoints[dispatch] = selection.copy(packet = packet)
                }
                body = unpacked?.body ?: next.body
                scope = unpacked?.context ?: local.extend(next.nameHint, next.domain)
                replyType = if (unpacked == null) {
                    next.domain.withoutInnerBinders(local.size - scopeSize)
                        ?: reject("control reply uses its hidden transfer binder")
                } else packedReply
                fun successfulEntry(): CheckedEffectJoin = if (unpacked == null) CheckedEffectJoin.Direct(next.domain, next.body)
                    else CheckedEffectJoin.Packed(next.domain, unpacked)
                val checked = if (selections.isEmpty()) successfulEntry() else CheckedEffectJoin.Direct(join.domain, join.body)
                val normal = normalTarget?.let {
                    CheckedNormalJoin(it, checkNotNull(outerDomains), if (selections.isEmpty()) checked else successfulEntry())
                }
                return EnteredJoin(checked, normal)
            }
            fun enterInvocation(
                candidate: List<LymTerm>, invocation: LymTerm, reply: LymTerm, capturesFailure: Boolean,
                retained: List<SirValue.Local>, site: EffectProofInvocation?, virtualSite: EffectProofVirtualCall? = null,
                outcomeCarrier: LymTerm.Const? = null,
            ): EffectProofStep.Bind {
                if (!capturesFailure && retained.isNotEmpty()) reject("call supplies local state with no checked failure edge")
                if (!capturesFailure && outcomeCarrier == null) {
                    if (candidate.take(4) != staticTypes(scopeSize) + reply + result) reject("call changes the checked result type")
                    val next = candidate[5] as? LymTerm.Lam ?: reject("call has no checked reply continuation")
                    if (next.domain != reply) reject("call continuation changes the checked result binder")
                    body = next.body
                    replyType = reply
                    scope = scope.extend(next.nameHint, next.domain)
                    return EffectProofStep.Bind(reply, invocation, next, invocation = site, virtualCall = virtualSite)
                }
                val checkedSite = checkNotNull(site)
                val locals = retained.map { localOperand(it) ?: reject("call uses an unknown local state operand") }
                val first = candidate[4]
                val types = staticTypes(scopeSize)
                val sourceError = outcomeCarrier ?: types[1]
                val outcome = EffectCleanupOperands.exitType(sourceError, reply, workUniverse)
                if (candidate.take(4) != types + outcome + result) reject("call changes the checked invocation exit type")
                val next = candidate[5] as? LymTerm.Lam ?: reject("call needs its actual exit continuation")
                if (next.domain != outcome) reject("call changes its actual exit type")
                val (success, failure) = exitArms(next.body, scopeSize + 1, reply.weaken(1), result.weaken(1), bound(0),
                    sourceError.weaken(1))
                val target = output.weaken(2)
                val updated = locals.map { it.weaken(2) }
                proofPoints[failure.body] = checkFailure(
                    failure.body, target, scopeSize + 2, bound(0), failure.domain.weaken(1), updated)
                recordExitDispatch(next.body, bound(0), success, failure)

                val step = if (outcomeCarrier != null) {
                    // This registration already returns the callee's exit as a normal reply.
                    EffectProofStep.Bind(outcome, invocation, next, invocation = checkedSite)
                } else {
                    if (operands(first, coreHead(EffectCleanupOperands.captureCall), 4) != types + reply + invocation) {
                        reject("call changes the captured invocation type")
                    }
                    // Expose the checked call inside the transparent capture to the existing bind/handle proof rules.
                    val capture = operands(kernel.whnf(scope, first), coreHead(EffectCore.handle), 5)
                    val prefix = operands(kernel.whnf(scope, capture[3]), coreHead(EffectCore.bind), 6)
                    if (capture.take(3) != types + outcome || prefix.take(4) != types + reply + outcome || prefix[4] != invocation) {
                        reject("capture changes the checked call or its exceptional continuation")
                    }
                    proofPoints[capture[3]] = EffectProofStep.Bind(reply, invocation, prefix[5], invocation = checkedSite)
                    proofPoints[first] = EffectProofStep.Handle(capture[3], capture[4])
                    EffectProofStep.Bind(outcome, first, next,
                        capturedInvocation = EffectCapturedInvocation(reply, invocation, checkedSite))
                }
                coreOnlySlots += scopeSize
                body = success.body
                // The next SIR edge describes the reply in the invocation scope, before the Core-only exit binder.
                replyType = reply
                scope = scope.extend(next.nameHint, next.domain).extend(success.nameHint, success.domain)
                return step
            }
            fun checkInvocation(end: SirEffectTerminator.Invocation): EffectProofStep.Bind {
                val role = when (end) {
                    is SirEffectTerminator.Invoke -> "call"
                    is SirEffectTerminator.InvokeBound -> "bound call"
                    is SirEffectTerminator.InvokeVirtual -> "virtual call"
                }
                if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid $role continuation in block $index")
                val boundCapture = (end as? SirEffectTerminator.InvokeBound)?.let { invoke ->
                    if (invoke.handle.index !in EffectCore.ambientBinders until lexicalSize(scopeSize)) {
                        reject("bound call uses an out-of-scope handle operand")
                    }
                    (boundCallableSlots[coreSlot(invoke.handle.index)] as? CapturedBoundMethod)?.takeIf { it.origin.target == invoke.target }
                        ?: reject("bound call must use the actual locally bound handle for '${invoke.target}'")
                }
                val virtual = (end as? SirEffectTerminator.InvokeVirtual)?.let {
                    virtualCalls[it] ?: reject("no checked virtual slot for '${it.target}'")
                } ?: boundCapture?.virtual
                val peer = if (end is SirEffectTerminator.Invoke) peers[end.target] else null
                val staticWorker = (end as? SirEffectTerminator.Invoke)?.let { staticWorkers[it.target] }
                val registered = (end as? SirEffectTerminator.Invoke)?.takeIf { peer == null && staticWorker == null }
                    ?.let { registeredCalls.getValue(it.instance) }
                val callee = if (virtual != null || peer != null) null
                    else registered?.signatureAt(scopeSize) ?: callees.getValue(end.target)
                val declaredReply = virtual?.returnType ?: peer?.returnType ?: checkNotNull(callee).returnType
                val mayFail = mayRaise(peer, callee)
                if (mayFail) transfers.failureOrigins?.include(null)
                val capturesFailure = mayFail && packetsFailure
                if (end.capturesFailure != capturesFailure) reject("call changes whether it captures the actual exception")
                val candidate = operands(body, coreHead(EffectCore.bind), 6)
                val boundMethod = boundCapture?.takeIf { virtual == null }?.let { boundSignatures.getValue(it.origin.target) }
                val outcomeCarrier = registered?.outcomeCarrier ?: boundMethod?.outcomeCarrier
                val actual = if (capturesFailure && outcomeCarrier == null) {
                    operands(candidate[4], coreHead(EffectCleanupOperands.captureCall), 4).last()
                } else candidate[4]
                val receiverOperand = boundCapture?.origin?.receiver ?: (end as? SirEffectTerminator.InvokeVirtual)?.receiver
                val receiver = boundCapture?.let { LymTerm.BVar(scopeSize - 1 - it.receiverSlot) }
                    ?: receiverOperand?.let(::localOperand)
                val boundOperands = boundCapture?.let { operands(actual, coreHead(EffectCore.invoke), 6) }
                var virtualSite: EffectProofVirtualCall? = null
                var staticCall: CheckedStaticEffectCall? = null
                val (telescope, packed, site) = when (end) {
                    is SirEffectTerminator.Invoke -> {
                        val arguments = if (peer != null) peerTelescope(end.target) else checkNotNull(callee).arguments
                        if (staticWorker != null) {
                            if (end.instance.typeArguments.isNotEmpty() || end.instance.universeArguments.isNotEmpty() ||
                                end.instance.packsValueIndices || end.decrease != null || mayFail) {
                                reject("static call to '${end.target}' changes the checked leaf signature")
                            }
                            val operands = operands(actual, LymTerm.Const(end.target), 2 + arguments.workerDomains.size)
                            if (operands.take(2) != staticTypes(scopeSize)) {
                                reject("static call to '${end.target}' changes the actual system or exception carrier")
                            }
                            staticCall = CheckedStaticEffectCall(staticWorker.points, operands)
                            // Scope checking walks the original worker, including the surrounding packed binders.
                            var original = actual
                            while (true) original = staticCallOrigins[original] ?: break
                            staticCallApplications[original] = if (original === actual) operands
                                else operands(original, LymTerm.Const(end.target), operands.size)
                        }
                        val family = if (staticCall == null) registered?.familyAt(scopeSize)
                            ?: arguments.resultFamily(declaredReply, argumentAccessor) else null
                        val types = family?.let { staticTypes(scopeSize) + it.domain + it }
                        val invocation = if (types == null) null else if (peer != null) {
                            val operands = operands(actual, coreHead(EffectCore.invoke), 6)
                            val handle = bound(scopeSize - 1 - recursiveSlots.getValue(end.target))
                            if (operands.take(5) != types + handle) {
                                reject("call in block $index changes the registered recursive handle for '${end.target}'")
                            }
                            EffectProofInvocation.Recursive(end.target, handle, operands.last())
                        } else {
                            val operands = operands(actual, coreHead(EffectCore.callRegistered), 7)
                            val codeSlot = checkNotNull(registered).codeSlot
                            val code = bound(scopeSize - 1 - codeSlot)
                            val ready = bound(scopeSize - codeSlot - EffectCore.callCapabilityBinders)
                            if (operands.take(6) != types + code + ready) {
                                reject("call in block $index changes the canonical target or registered capability for '${end.target}'")
                            }
                            EffectProofInvocation.Named(end.instance, code, ready, operands.last())
                        }
                        Triple(arguments, invocation?.argument, invocation)
                    }
                    is SirEffectTerminator.InvokeBound -> {
                        val capturedReceiver = checkNotNull(receiver)
                        val invocation = checkNotNull(boundOperands)
                        val actualPacket = invocation.last()
                        val handle = bound(scopeSize - 1 - coreSlot(end.handle.index))
                        if (virtual == null) {
                            val method = checkNotNull(boundMethod)
                            if (actual != method.invoke(system(scopeSize), error(scopeSize), handle, capturedReceiver,
                                    actualPacket, argumentAccessor)) {
                                reject("bound call changes the actual created handle or captured receiver for '${end.target}'")
                            }
                            Triple(method.arguments(capturedReceiver), actualPacket, null)
                        } else {
                            val pair = LymTerm.Const(EffectCallOperands.pair.child("intro"), EffectCallOperands.pairLevels)
                            val contents = operands(actualPacket, pair, 4)
                            val packet = contents.last()
                            if (actual != virtual.invokeBound(system(scopeSize), error(scopeSize), handle, capturedReceiver,
                                    packet, argumentAccessor)) {
                                reject("bound virtual call changes the selected handle or captured receiver for '${end.target}'")
                            }
                            virtualSite = EffectProofVirtualCall(virtual, contents[2], packet, selectedHandle = invocation[4])
                            Triple(virtual.arguments, packet, null)
                        }
                    }
                    is SirEffectTerminator.InvokeVirtual -> {
                        val slot = checkNotNull(virtual)
                        val actualReceiver = receiver ?: reject("virtual call needs a checked local receiver")
                        if (!kernel.isTypeDefEq(scope, kernel.infer(scope, actualReceiver), slot.receiverType)) {
                            reject("virtual call changes the installed receiver type for '${end.target}'")
                        }
                        val invocation = operands(actual, coreHead(VirtualEffectCall.operation), 7)
                        val packet = invocation.last()
                        if (actual != slot.invoke(system(scopeSize), error(scopeSize), actualReceiver, packet, argumentAccessor)) {
                            reject("virtual call changes the checked slot or receiver for '${end.target}'")
                        }
                        virtualSite = EffectProofVirtualCall(slot, invocation[4], packet)
                        Triple(slot.arguments, packet, null)
                    }
                }
                val arguments = staticCall?.operands?.drop(2)
                    ?: telescope.checkedConstructorArguments(checkNotNull(packed), argumentAccessor, ::operands, ::reject)
                val decoded = telescope.decodeOperands(arguments)
                if (end.arguments.size != decoded.values.size) reject("$role changes the authored argument count")
                val valueIndices = (end as? SirEffectTerminator.Invoke)?.valueIndices.orEmpty()
                if (valueIndices.size != decoded.valueIndices.size || valueIndices.map { specializeReply(it, scopeSize) } != decoded.valueIndices) {
                    reject("$role changes an actual logical value index")
                }
                for ((position, operand) in end.arguments.withIndex()) {
                    val detail = "$role changes authored argument ${position + 1}"
                    if (telescope.isGhostArgument(decoded.valueIndices.size + position)) {
                        if (operand !is SirValue.Ghost || specializeReply(operand.term, scopeSize) != decoded.values[position]) {
                            reject("$role changes ghost argument ${position + 1}")
                        }
                    } else checkReturnValue(operand, decoded.values[position], detail)
                }
                if (publication != null) {
                    val operands = if (receiver == null) decoded.values else listOf(receiver) + decoded.values
                    val protection = if (peer == null) callee?.contract?.access?.noEscape else peerProtection[end.target]
                    publication.invoke(scope, end.target, operands, protection.orEmpty(), ::authoredParameter)
                }
                if (end is SirEffectTerminator.Invoke && end.target in superTargets) {
                    // Only the lexical parent method was admitted. Recheck the operand independently of the
                    // frontend: a same-typed alias of some other object cannot bypass its virtual dispatch.
                    val local = end.arguments.firstOrNull() as? SirValue.Local
                        ?: reject("super call to '${end.target}' needs the current receiver")
                    val slot = coreSlot(local.index)
                    val initializer = evaluatedLocals[slot]?.initializer?.weaken(scopeSize - slot)
                    val self = bound(scopeSize - 1 - firstAuthoredValueSlot)
                    val targetType = kernel.infer(scope, decoded.values.first())
                    val view = nominalUpcast(scope, kernel.infer(scope, self), targetType)
                    if (view == null || initializer != view.apply(self)) {
                        reject("super call to '${end.target}' must use the parent view of this")
                    }
                }
                val callInstance = (end as? SirEffectTerminator.Invoke)?.instance ?: EffectCallInstance(virtual?.slot ?: end.target)
                val target = RuntimeGuardCallee.Effect(callInstance)
                val authoredArguments = when {
                    virtual != null -> virtual.sourceArguments
                    peer != null -> telescope
                    registered != null || staticCall != null -> callees.getValue(end.target).arguments
                    boundMethod != null && boundMethod.allocationSlot == null -> boundMethod.signature.arguments
                    else -> null
                }
                val declaredObservations = authoredArguments?.entryObservations.orEmpty()
                fun checkEntryPremises(entry: EffectArgumentTelescope, values: List<LymTerm>) {
                    val actual = values.toMutableList()
                    for (premise in entry.requirements) {
                        val proposition = premise.proposition.instantiateArguments(actual)
                        val proof = facts.firstOrNull { kernel.isTypeDefEq(scope, it.proposition, proposition) }?.proof
                            ?: reject("cannot prove requires ${end.target} for its actual receiver and arguments")
                        kernel.checkTerm(scope, proof, proposition)
                        actual.add(proof)
                    }
                }
                if (virtual?.checksEntryRequirements == true) {
                    checkEntryPremises(virtual.sourceArguments, listOf(virtual.entryReceiver(checkNotNull(receiver))) + decoded.values)
                } else if (end is SirEffectTerminator.Invoke && superTargets[end.target] == true) {
                    val signed = callees.getValue(end.target).instantiate(end.instance.typeArguments, end.instance.universeArguments)
                    checkEntryPremises(signed.weakenAmbient(scopeSize - typeScope).arguments, decoded.values)
                }
                val entryReads = checkEntry(target, declaredObservations, decoded.observations, end.arguments,
                    receiverOperand, receiver)
                val reply = when {
                    virtual != null -> virtual.resultFor(decoded.values)
                    peer != null -> declaredReply.instantiateArguments(decoded.values)
                    registered != null || staticCall != null -> checkNotNull(callee).resultFor(decoded.workerValues)
                    else -> declaredReply
                }
                if (guardEntrance != null) {
                    if (receiverOperand == null) {
                        noteGuardedCall(end, target, decoded.all, end.arguments,
                            callInstance.universeArguments, entryReads)
                    } else {
                        noteGuardedCall(end, target, listOf(checkNotNull(receiver)) + decoded.declarationOperands,
                            listOf(receiverOperand) + end.arguments, entryReads = entryReads)
                    }
                    if (guardEntrance.matchedCall?.site !== end) {
                        reject("runtime guard success does not supply evidence to its checked call")
                    }
                }
                consumeEntry(end, entryReads)
                val escapingType = if (peer != null) {
                    if (end.target !in escapingPeers) null else peer.coreErrorType as? LymTerm.Const
                        ?: reject("escaping recursive call needs a checked exception carrier")
                } else callee?.takeIf { it.mayEscape }?.errorBound
                if (virtual == null) {
                    val instance = (end as? SirEffectTerminator.Invoke)?.takeIf { registered != null }?.instance
                    val typeArguments = if (instance == null) emptyMap() else {
                        val declaration = callees.getValue(end.target)
                        val parameters = declaration.arguments.typeParameters
                        val moved = if (instance.packsValueIndices) declaration.valueIndexPositions else emptyList()
                        // Only type arguments supply classifiers. Other fixed slots can hold
                        // contracts and proofs, interleaved with types in the registered prefix.
                        buildMap {
                            var fixed = 0
                            for (position in parameters.indices) {
                                if (position in moved) continue
                                val actual = instance.typeArguments[fixed++]
                                if (isEffectTypeParameter(parameters[position].type)) put(position, actual)
                            }
                        }
                    }
                    val instantiated = instance != null && (instance.typeArguments.isNotEmpty() || instance.packsValueIndices)
                    // An open receiver can also occur under a record, a variant or a function.
                    // Retain the checked packet's actual types, including caller-local indices.
                    val instantiatedArguments = if (!instantiated) emptyList() else decoded.values.indices.map { position ->
                        val slot = decoded.valueIndices.size + position
                        val type = telescope.parameterTypes[slot].instantiateArguments(decoded.workerValues.take(slot))
                        CheckedEffectValueType(scope, type)
                    }
                    val instantiatedResult = if (instantiated) CheckedEffectValueType(scope, reply) else null
                    val callbackArguments = if (site !is EffectProofInvocation.Named && site !is EffectProofInvocation.Recursive) emptyMap()
                    else buildMap {
                        val authored = peerArguments[end.target] ?: callees.getValue(end.target).arguments
                        for (position in normalCallbackParameters(authored)) {
                            val local = end.arguments[position] as? SirValue.Local
                                ?: reject("call to '${end.target}' needs a registered callback at argument ${position + 1}")
                            val origin = callbackOrigin(local)
                            if (origin != null) {
                                put(position, origin)
                            } else if (callbackParameter(local) == null) {
                                reject("call to '${end.target}' needs a registered callback or an authored callback parameter at argument ${position + 1}")
                            }
                        }
                    }
                    val nominalParameterOrigins = if (site !is EffectProofInvocation.Named) emptyMap()
                        else nominalParameterOrigins(end.target, decoded.values)
                    val fieldCallbacks = if (site !is EffectProofInvocation.Named) emptySet() else {
                        calledFieldAdmissions(end.target).mapNotNullTo(linkedSetOf()) { admission ->
                            (end.arguments[admission.parameter] as? SirValue.Local)?.let { callbackInField(it, admission.field) }
                        }
                    }
                    val invocation = CheckedEffectInvocationSite(boundCapture?.origin, escapingType, typeArguments,
                        instantiatedArguments, instantiatedResult, callbackArguments, nominalParameterOrigins, fieldCallbacks)
                    calls.record(end, invocation)
                } else {
                    val admission = if (boundCapture == null) nominalAdmission(virtual, checkNotNull(receiver))
                        else boundCapture.nominalAdmission
                    val invocation = CheckedVirtualInvocationSite(virtual, boundCapture?.origin, admission)
                    calls.record(end, invocation)
                }
                val invocation = when (site) {
                    is EffectProofInvocation.Named -> {
                        if ((end as? SirEffectTerminator.Invoke)?.decrease != null) {
                            reject("a nonrecursive call cannot carry recursive descent evidence")
                        }
                        site.copy(checked = CheckedCallOperands(decoded, reply, outcomeCarrier))
                    }
                    is EffectProofInvocation.Recursive -> {
                        val evidence = (end as SirEffectTerminator.Invoke).decrease
                        val parentMeasure = sir.measure
                        val childMeasure = checkNotNull(peer).measure
                        val descent = if (parentMeasure != null && childMeasure != null) {
                            val supplied = evidence ?: reject("recursive call to '${end.target}' needs evidence that its actual arguments decrease")
                            if (supplied.firstUniverseParameterOutside(sir.universeParameters) != null) {
                                reject("recursive descent evidence uses a universe outside the worker's scope")
                            }
                            checkStaticFactReferences?.invoke(supplied, supplied)
                            val parent = parentMeasure.at(entryArguments(scope.size))
                            val proof = specializeReply(supplied, scope.size)
                            when (parentMeasure) {
                                is EffectMeasure.Relational -> {
                                    if (childMeasure !is EffectMeasure.Relational ||
                                        childMeasure.parameter !in peer.parameterTypes.indices) {
                                        reject("recursive relation needs a fixed value parameter on '${end.target}'")
                                    }
                                    val child = childMeasure.at(decoded.all)
                                    kernel.checkTerm(scope, proof, parentMeasure.goal(child, parent))
                                    CheckedRecursiveDescent(child, parent, proof)
                                }
                                is EffectMeasure.Natural -> {
                                    if (childMeasure !is EffectMeasure.Natural) reject("recursive call changes the measure type")
                                    val child = childMeasure.at(decoded.all)
                                    val order = checkNotNull(recursionOrder).relation(sir.name, end.target)
                                    try {
                                        kernel.checkTerm(scope, proof, order.goal(child, parent))
                                    } catch (failure: CoreKernelException) {
                                        val required = when (order) {
                                            EffectRecursionOrder.Relation.SMALLER -> "strict decrease"
                                            EffectRecursionOrder.Relation.AT_MOST -> "non-increase"
                                        }
                                        reject("actual recursive call to '${end.target}' needs $required in registration order: ${failure.message}")
                                    }
                                    CheckedRecursiveDescent(child, parent, proof)
                                }
                            }
                        } else {
                            if (evidence != null || parentMeasure != childMeasure) {
                                reject("recursive call to '${end.target}' changes its group's termination discipline")
                            }
                            null
                        }
                        site.copy(actualArguments = decoded.values, descent = descent)
                    }
                    null -> if (virtual == null && boundCapture != null) {
                        val operands = checkNotNull(boundOperands)
                        EffectProofInvocation.Bound(boundCapture.origin, operands[4], checkNotNull(packed), checkNotNull(receiver),
                            operands[2], operands[3], CheckedCallOperands(decoded, reply, outcomeCarrier))
                    } else null
                    else -> site
                }
                if (end is SirEffectTerminator.Invoke && registered != null && end.target in returnedCallbackDepths &&
                    !capturesFailure && outcomeCarrier == null) {
                    val shape = EffectCallbackType.shape(kernel.whnf(scope, reply))
                    if (shape?.hasSupportedBound != true) reject("returned callback changes its checked signature")
                    boundCallableSlots[scopeSize] = CapturedCallback(CheckedCallbackSource.Returned(end, returnedCallbackDepths.getValue(end.target)))
                    openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, reply))
                }
                return enterInvocation(candidate, actual, reply, capturesFailure, end.failureState, invocation, virtualSite,
                    outcomeCarrier).copy(staticCall = staticCall)
            }
            val checkedStep = when (val end = block.end) {
                is SirEffectTerminator.Return, is SirEffectTerminator.FunctionReturn -> {
                    if (index != blocks.lastIndex) reject("return in block $index leaves unreachable blocks")
                    val transferred = end is SirEffectTerminator.FunctionReturn
                    if (output is EffectIterationResult && !transferred) reject("loop iteration must select its back edge or an explicit exit")
                    val ordinary = end as? SirEffectTerminator.Return
                    val operand = ordinary?.value ?: (end as SirEffectTerminator.FunctionReturn).value
                    if (transferred && (output.outward ?: output.normal) != returnPacketAtBlock()) {
                        reject("function exit changes its lexical destination type")
                    }
                    val encoded = doneValue(body, output, staticTypes(scopeSize), transferred)
                    val cleanupProof = (completionAtBlock as? RegionCompletion.Cleanup)?.proof.takeUnless { transferred }
                    val witness = ordinary?.cleanupProof
                    if ((cleanupProof != null) != (witness != null)) reject("cleanup completion changes its control transfer evidence")
                    val value = when (cleanupProof) {
                        is CleanupCompletionProof.Back -> {
                            val refinement = cleanupProof.certificate.refinement(argumentAccessor)
                            val proof = specializeReply(checkNotNull(witness).term, scopeSize)
                            val payload = packets.certifiedValue(encoded, refinement, proof, "cleanup completion changes its back-edge evidence")
                            kernel.checkTerm(scope, proof, refinement.goal(payload))
                            payload
                        }
                        is CleanupCompletionProof.Exit -> {
                            val effect = cleanupProof.effect
                            val proof = specializeReply(checkNotNull(witness).term, scopeSize)
                            val completion = operands(encoded, EffectValueRefinement.intro, 4)[2]
                            val payload = if (effect.hasBackProof) operands(completion, EffectValueRefinement.intro, 4)[2] else completion
                            if (encoded != effect.intro(cleanupProof.guard, payload, proof, argumentAccessor)) {
                                reject("cleanup completion changes the actual state or its conditional exit evidence")
                            }
                            kernel.checkTerm(scope, proof, effect.witnessGoal(payload, argumentAccessor))
                            payload
                        }
                        null -> encoded
                    }
                    val actualState = ordinary?.state ?: (end as SirEffectTerminator.FunctionReturn).state
                    val layout = if (transferred && returnedState != null) listOf(functionResult.weaken(added)) + returnedState.at(scopeSize) else
                        carriedResult.takeUnless { transferred }.orEmpty()
                    val fields = if (layout.isNotEmpty()) {
                        if (actualState.size != layout.size - 1) reject("region exit changes the number of carried local slots")
                        val sorts = if (transferred) listOf(functionResultSort) + List(layout.size - 1) { level(1) }
                            else completionAtBlock.carriedSorts ?: List(layout.size) { level(1) }
                        val payload = packets.packetValues(value, layout, sorts = sorts)
                        if (!transferred) checkPreserved(payload.drop(1), completionAtBlock.preserved)
                        actualState.zip(payload.drop(1)).forEachIndexed { slot, (operand, term) ->
                            if (term != localOperand(operand)) reject("region exit changes carried local " + (slot + 1))
                        }
                        payload
                    } else {
                        if (actualState.isNotEmpty()) reject("region exit carries state with no checked join")
                        null
                    }
                    val resultValue = fields?.first() ?: value
                    checkReturnValue(operand, resultValue, if (operand is SirValue.Local) {
                        "block $index changes the SIR lexical operand"
                    } else {
                        "block $index changes the SIR return operand"
                    })
                    val join = completionAtBlock.joinTarget?.takeUnless { transferred }?.let {
                        CheckedJoinTransfer(it, fields ?: listOf(resultValue))
                    }
                    val cleanup = if (transferred) savedCleanup(CleanupRoute.RETURN, fields?.drop(1).orEmpty(), resultValue)
                        else completionAtBlock.cleanupTransfer?.invoke(resultValue, fields?.drop(1).orEmpty())
                    EffectProofStep.Exit(if (transferred) output.transfer(encoded) else output.normal(encoded), raised = false,
                        sourceJoinTransfer = join, cleanupTransfer = cleanup)
                }
                SirEffectTerminator.ReturnUnit -> {
                    if (output is EffectIterationResult) reject("loop iteration must select its back edge or normal exit")
                    if (completionAtBlock is RegionCompletion.Cleanup) reject("cleanup completion omits its control transfer evidence")
                    if (carriedResult.isNotEmpty()) reject("region exit omits its carried local slots")
                    if (index != blocks.lastIndex) reject("Unit exit in block $index leaves unreachable blocks")
                    val value = LymTerm.Const(CorePrelude.UNIT.child("unit"))
                    if (!kernel.isTypeDefEq(closed, output.normal, unit) ||
                        doneValue(body, output, staticTypes(scopeSize), transfer = false) != value) {
                        reject("discarded region does not return the checked Unit value")
                    }
                    EffectProofStep.Exit(output.normal(value), raised = false,
                        sourceJoinTransfer = completionAtBlock.joinTarget?.let { CheckedJoinTransfer(it, listOf(value)) },
                        cleanupTransfer = completionAtBlock.cleanupTransfer?.invoke(value, emptyList()))
                }
                is SirEffectTerminator.Raise -> {
                    if (index != blocks.lastIndex) reject("throw in block $index leaves unreachable blocks")
                    val payload = localOperand(end.value) ?: reject("throw needs the actual exception operand")
                    if (lexicalFailure == null && coreCarrier == null) {
                        reject("throw needs its checked exception carrier")
                    }
                    val locals = end.failureState.map { localOperand(it) ?: reject("throw uses an unknown local state operand") }
                    val actualType = kernel.infer(scope, payload)
                    val destination = failureCarrier(scopeSize)
                    val payloadType = if (kernel.isTypeDefEq(scope, actualType, destination)) destination else actualType
                    val raised = nominalTypeHead(kernel.whnf(scope, payloadType))?.name
                        ?: reject("throw needs its checked nominal payload type")
                    val signedOwner = guardFailure?.takeIf { it.site === end }?.owner ?: signedExceptionOwner(scope, payload)
                    if (signedOwner != null && signedOwner != raised) reject("runtime guard changes its raised exception type")
                    publication?.expose(scope, actualType, "a raised exception")
                    val checked = checkFailure(body, output, scopeSize, payload, payloadType, locals, signedOwner)
                    transfers.failureOrigins?.include(signedOwner.takeIf { nominalTypeHead(destination)?.name == it })
                    raisedTypes.getOrPut(end) { linkedSetOf() }.add(raised)
                    checked
                }
                is SirEffectTerminator.Loop -> {
                    if (end.normal.target != index + 1 || index == blocks.lastIndex) reject("invalid loop exit edge in block $index")
                    val types = checkedState(end, end.carriedTypes)
                    if (types.size != end.initial.size) reject("loop needs its complete carried initial state")
                    val state = EffectCallOperands.argumentType(types)
                    val control = end.control
                    if (end.heapInvariant != null && control !is SirLoopControl.Measured) {
                        reject("heap invariant needs a checked measured loop")
                    }
                    val refinedExit = end.exitRefinement()?.let { authored ->
                        val predicate = specializeReply(authored.predicate, scopeSize)
                        kernel.checkTerm(scope, predicate, LymTerm.Pi(state, prop()))
                        EffectValueRefinement(state, predicate)
                    }
                    val exitTarget = refinedExit?.let { ScopedLoopExit(it, scopeSize) }
                    val exits = effectRegionExitsAtCalls(end.iteration.blocks, ::callMayFail)
                    val loopExit = EffectRegionResult(refinedExit?.type ?: state,
                        returnPacketAtBlock().takeIf { exits.returns }, carriedFailureType(exits.mayEscape), workUniverse = workUniverse)
                    val bind = operands(body, coreHead(EffectCore.bind), 6)
                    if (bind.take(4) != staticTypes(scopeSize) + loopExit.type + result) {
                        reject("loop changes its result or normal continuation type")
                    }
                    val first = bind[4]
                    val next = bind[5] as? LymTerm.Lam ?: reject("loop needs its checked continuation")
                    if (control is SirLoopControl.Partial) {
                        val auxiliary = partialLoops[control.ordinal]
                        val worker = auxiliary.worker
                        val format = worker.operands { position -> bound(scopeSize - 1 - position) }
                        val invoke = operands(first, coreHead(EffectCore.invoke), 6)
                        if (invoke.take(5) != staticTypes(scopeSize) + listOf(format.argumentType, format.resultFamily,
                                bound(scopeSize - 1 - worker.slot))) {
                            reject("partial loop changes its registered worker or invocation signature")
                        }
                        val packed = invoke.last()
                        val (fixed, initialState) = packets.loopValues(packed, format.argumentLayout)
                        val captures = packets.loopValues(fixed, format.captureLayout)
                        val captureSlots = worker.signature.captures.map { (it as SirValue.Local).index }
                        for ((source, actual) in worker.signature.captures.zip(captures)) {
                            val local = source as SirValue.Local
                            val expected = availableOperand(local) ?: lexicalOperand(local)?.takeIf {
                                scopeSize - 1 - it.index in boundCallableSlots
                            }
                            if (actual != expected) reject("partial loop changes a fixed captured argument")
                        }
                        if (format.carriedAt(captures) != types) reject("partial loop changes its captured state types")
                        if (!kernel.isTypeDefEq(scope, format.resultAt(packed), loopExit.type)) {
                            reject("partial loop changes the actual exit packet")
                        }
                        val refinement = format.stateRefinement(captures)
                        val raw = if (refinement == null) initialState else {
                            val authored = checkNotNull(control.refinement).initial.term
                            val proof = specializeReply(authored, scopeSize)
                            val value = packets.certifiedValue(initialState, refinement, proof,
                                "partial loop changes its initial invariant or proof")
                            kernel.checkTerm(scope, proof, refinement.goal(value))
                            value
                        }
                        val data = packets.packetValues(raw, types)
                        end.initial.zip(data).forEach { (source, actual) ->
                            checkReturnValue(source, actual, "partial loop changes a carried argument")
                        }
                        val rawScope = types.foldIndexed(scope) { slot, inner, type -> inner.extend(null, type.weaken(slot)) }
                        val iterationScope = if (refinement == null) rawScope else {
                            val rawState = EffectCallOperands.pack(types.map { it.weaken(types.size) }, types.indices.reversed().map(::bound))
                            rawScope.extend(null, refinement.weaken(types.size).goal(rawState))
                        }
                        val added = iterationScope.size - scope.size
                        val boundPrefix = List(worker.slot) { bound(iterationScope.size - 1 - it) }
                        val initial = List(added) { bound(added - 1 - it) }
                        val iteration = auxiliary.iteration.instantiateArguments(boundPrefix + captures.map { it.weaken(added) } + initial)
                        val packetType = format.stateType(captures)
                        val projections = worker.unpackState(captures.map { it.weaken(1) }, bound(0), format.weaken(1))
                        val progress = control.accessibility?.let { authored ->
                            val slot = authored.carriedSlot
                            val cursorType = if (slot == null) state else
                                types.getOrNull(slot) ?: reject("loop accessibility needs an actual carried slot")
                            val relation = specializeReply(authored.relation, scopeSize)
                            kernel.checkTerm(scope, relation, LymTerm.Pi(cursorType, LymTerm.Pi(cursorType, prop())))
                            val access = specializeReply(authored.initial, scopeSize)
                            val origin = if (slot == null) raw else data[slot]
                            val expected = applyConstant(accessibilityTree, listOf(level(0)), listOf(cursorType, relation, origin))
                            kernel.checkTerm(scope, access, expected)
                            val selectedState = if (slot == null) refinement?.weaken(1)?.value(bound(0), argumentAccessor) ?: bound(0)
                                else projections[slot]
                            val cursor = LymTerm.Lam(packetType, selectedState)
                            val cursors = (1 downTo 0).map { LymTerm.App(cursor.weaken(2), bound(it)) }
                            val edge = cursors.fold(relation.weaken(2), LymTerm::App)
                            fun overPackets(body: LymTerm) = LymTerm.Lam(packetType, LymTerm.Lam(packetType.weaken(1), body))
                            val mapped = overPackets(edge)
                            val preserves = overPackets(LymTerm.Lam(edge, bound(0)))
                            val lifted = applyConstant(accessibilityPullback, listOf(workUniverse, level(0)),
                                listOf(packetType, cursorType, relation, mapped, cursor, preserves, initialState, access))
                            val current = if (slot == null) EffectCallOperands.pack(types.map { it.weaken(added) },
                                initial.take(types.size)) else initial[slot]
                            LoopProgress(CheckedLoopAccessibility(mapped, lifted), LoopBackProgress(slot, relation.weaken(added), current))
                        }
                        recordStaticCallOrigins(auxiliary.iteration, iteration)
                        val origins = runtimeGuardOrigins
                        runtimeGuardOrigins = if (!hasRuntimeChecks) emptyMap()
                            else specializedOrigins(auxiliary.iteration, iteration)
                        try {
                            val loop = LoopIteration(iterationScope.size, types.map { it.weaken(added) },
                                EffectLoopBack(state.weaken(added), invariant = refinement?.predicate?.weaken(added)), progress?.back)
                            val capturedDefinitions = captureSlots.mapNotNull { slot ->
                                val index = coreSlot(slot)
                                evaluatedLocals[index]?.let { index to it }
                            }.toMap()
                            val hidden = if (refinement == null) hiddenSlots else hiddenSlots + (iterationScope.size - 1)
                            checkRegion(end.iteration.blocks, iteration, bindingsAt(iterationScope, hidden, evaluated = capturedDefinitions),
                                RegionCompletion.Ordinary(EffectIterationResult(packetType.weaken(added), loopExit.weaken(added))),
                                transfers.enterLoop(loop, exitTarget))
                        } finally {
                            runtimeGuardOrigins = origins
                        }
                        val after = enterJoin(next, loopExit, types, refinement = refinedExit).checked
                        val checkedIteration = CheckedPacketLambda(iterationScope, iteration, projections)
                        val loop = EffectProofLoop.Recursive(packetType, initialState, checkedIteration, control.ordinal, captures,
                            hasBackEdge = exits.continues, accessibility = progress?.accessibility, universe = workUniverse)
                        recursiveIterations[control.ordinal] = loop
                        EffectProofStep.Bind(loopExit.type, first, next, checkedJoin = after,
                            loop = loop, replyFlow = loopExit)
                    } else {
                        val measured = control as SirLoopControl.Measured
                        val invariant = measured.refinement?.let { authored ->
                            val slots = authored.frozen.map { it.local.index }
                            if (slots != slots.distinct().sorted()) reject("measured loop needs distinct ordered invariant captures")
                            val captured = mutableListOf<LymTerm>()
                            for (frozen in authored.frozen) {
                                val slot = frozen.local.index
                                if (slot !in EffectCore.ambientBinders until lexicalSize(scopeSize)) {
                                    reject("measured loop invariant captures an unknown local")
                                }
                                val value = bound(scopeSize - 1 - coreSlot(slot))
                                if (frozen.type.maxLooseBVarIndex >= captured.size) reject("loop capture depends on a later binder")
                                val type = frozen.type.instantiateArguments(captured)
                                kernel.checkTerm(scope, value, type)
                                if (slot >= firstLexicalValue && coreSlot(slot) in hiddenSlots && !kernel.isProposition(scope, type)) {
                                    reject("measured loop invariant captures a hidden data value")
                                }
                                captured.add(value)
                            }
                            val fixed = authored.frozen.map { it.local.index }.toSet()
                            val at = lexicalSize(scopeSize)
                            if ((0 until at).any { slot ->
                                    slot !in fixed && end.carriedTypes.any { it.usesOuterBinder(at - 1 - slot) }
                                }) reject("measured loop omits a fixed state type index")
                            // Check the predicate over arbitrary fixed inputs, then specialize
                            // them to the actual lexical slots. Only carried data is packed.
                            var telescope = closed
                            for (domain in authored.domains(end.carriedTypes, at)) {
                                if (kernel.whnf(telescope, kernel.infer(telescope, domain)) !is LymTerm.Sort) {
                                    reject("invariant captures a non-type domain")
                                }
                                telescope = telescope.extend(null, domain)
                            }
                            kernel.checkTerm(telescope, authored.proposition, prop())
                            authored.lexicalState(types, captured, argumentAccessor)
                        }
                        val measuredState = invariant?.type ?: state
                        val parts = operands(first, coreHead(EffectLoopOperands.measuredComputation), 7)
                        if (parts.take(4) != staticTypes(scopeSize) + measuredState + loopExit.type) {
                            reject("loop changes the checked state or result packet")
                        }
                        val initial = if (invariant == null) parts[6] else {
                            val proof = specializeReply(checkNotNull(measured.refinement).initial.term, scopeSize)
                            val raw = packets.certifiedValue(parts[6], invariant, proof,
                                "measured loop changes its initial invariant or proof")
                            kernel.checkTerm(scope, proof, invariant.goal(raw))
                            raw
                        }
                        packets.packetValues(initial, types).zip(end.initial).forEachIndexed { slot, (actual, source) ->
                            checkReturnValue(source, actual, "loop changes carried initial value ${slot + 1}")
                        }
                        val measure = parts[4]
                        val binders = types.mapIndexed { slot, type -> type.weaken(slot) }
                        val rawHeader = EffectCallOperands.pack(types.map { it.weaken(types.size) }, types.indices.reversed().map(::bound))
                        val property = invariant?.weaken(types.size)?.goal(rawHeader)
                        val projections = invariant?.projections(types, argumentAccessor)
                        fun unpackHeader(term: LymTerm): CheckedPacketLambda = if (property == null) {
                            packets.unpackLambda(scope, term, types, measuredState)
                        } else {
                            packets.unpackLambda(scope, term, binders + property, measuredState, checkNotNull(projections))
                        }
                        val unpackedMeasure = unpackHeader(measure)
                        val authored = specializeReply(measured.measure, unpackedMeasure.context.size)
                        if (unpackedMeasure.body != authored) reject("loop changes the authored measure")
                        kernel.checkTerm(unpackedMeasure.context, authored, LymTerm.Const(CorePrelude.NAT))

                        val step = unpackHeader(parts[5])
                        val heapInvariant = end.heapInvariant?.let { authored ->
                            val carriedScope = binders.fold(scope) { at, type -> at.extend(null, type) }
                            val predicate = checkHeapPredicate(carriedScope, authored).predicate
                            val values = step.projections.take(types.size)
                            val prefix = List(scope.size) { bound(scope.size - it) }
                            predicate.map { term -> LymTerm.Lam(measuredState, term.instantiateArguments(prefix + values)) }
                        }
                        val depth = step.context.size - scope.size
                        val currentInvariant = invariant?.weaken(depth)
                        val current = currentInvariant?.pack(rawHeader.weaken(1), bound(0)) ?: rawHeader
                        val restriction = EffectLoopOperands.decreasing(measuredState.weaken(depth), measure.weaken(depth), current)
                        val back = EffectLoopBack(state.weaken(depth), currentInvariant?.predicate, restriction, workUniverse)
                        val loop = LoopIteration(step.context.size, types.map { it.weaken(depth) }, back)
                        val action = EffectIterationResult(back.type, loopExit.weaken(depth))
                        val hidden = if (invariant == null) hiddenSlots else hiddenSlots + (step.context.size - 1)
                        // The measured step extends this lexical scope with fresh state binders.
                        // Outer values keep their definitions, carried versions have none.
                        checkRegion(end.iteration.blocks, step.body, bindingsAt(step.context, hidden),
                            RegionCompletion.Ordinary(action), transfers.enterLoop(loop, exitTarget))
                        val after = enterJoin(next, loopExit, types, refinement = refinedExit).checked
                        EffectProofStep.Bind(loopExit.type, first, next, checkedJoin = after,
                            loop = EffectProofLoop.Measured(measuredState, parts[6], step, measure, parts[5], workUniverse, heapInvariant),
                            replyFlow = loopExit)
                    }
                }
                is SirEffectTerminator.LoopExit -> {
                    if (index != blocks.lastIndex) reject("loop transfer in block $index leaves unreachable blocks")
                    val state = leavingStateAt(scopeSize) ?: reject("loop exit appears outside an iteration")
                    if (end.values.size != state.size) reject("loop transfer changes the carried arity")
                    val conclusion = conclusionAt(scopeSize)
                    val leavingPacket = conclusion?.type ?: EffectCallOperands.argumentType(state)
                    if (output.loopExit != leavingPacket) reject("loop exit lacks its checked lexical destination")
                    val done = operands(body, coreHead(EffectCore.done), 4)
                    if (done.take(2) != staticTypes(scopeSize) || !kernel.isTypeDefEq(scope, done[2], result)) {
                        reject("loop transfer changes the computation type")
                    }
                    val action = done[3]
                    val exited = when (output) {
                        is EffectRegionResult -> lexicalPayload(output.split(output.withoutLoop.type, leavingPacket),
                            withoutBackPayload(output, action), transfer = true)
                        is EffectIterationResult -> {
                            val exit = operands(action, output.exit.constructor(transfer = true), 3)
                            if (!kernel.isTypeDefEq(scope, exit[0], output.decreasingState) || exit[1] != output.exit.type) {
                                reject("loop transfer changes its decreasing state or result")
                            }
                            lexicalPayload(output.exit.successful, successPayload(output.exit, exit[2]), transfer = false)
                        }
                    }
                    val packet = if (conclusion == null) {
                        if (end.proof != null) reject("uncertified loop exit has an unexpected proof")
                        exited
                    } else {
                        val proof = specializeReply(end.proof?.term ?: reject("loop exit lacks the proof of its checked state"), scopeSize)
                        val value = packets.certifiedValue(exited, conclusion, proof, "loop exit changes its state predicate or proof")
                        kernel.checkTerm(scope, proof, conclusion.goal(value))
                        value
                    }
                    val components = packets.packetValues(packet, state)
                    components.zip(end.values).forEachIndexed { slot, (actual, source) ->
                        checkReturnValue(source, actual, "loop transfer changes carried value ${slot + 1}")
                    }
                    val edge = if (resumingIteration == null) null else CheckedLoopEdge.Leave(components)
                    EffectProofStep.Exit(action, raised = false, loopEdge = edge,
                        cleanupTransfer = savedCleanup(CleanupRoute.BREAK, components))
                }
                is SirEffectTerminator.LoopBack -> {
                    val loop = resumingIteration ?: reject("loop back edge has no checked lexical destination")
                    if (index != blocks.lastIndex) reject("loop transfer in block $index leaves unreachable blocks")
                    val values = end.values
                    if (values.size != loop.carried.size) reject("loop transfer changes the carried arity")
                    val done = operands(body, coreHead(EffectCore.done), 4)
                    if (done.take(2) != staticTypes(scopeSize) || !kernel.isTypeDefEq(scope, done[2], result)) {
                        reject("loop transfer changes the checked iteration type")
                    }
                    val action = done[3]
                    val back = loop.backAt(scopeSize)
                    val invariant = back.invariantState
                    val decrease = back.decreasingState
                    val restricted = back.type
                    val certified = when (output) {
                        is EffectRegionResult -> {
                            if (output.loopBack != restricted) reject("loop back edge changes the checked state type")
                            lexicalPayload(output.split(output.withoutLoopBack.type, restricted), action, transfer = true)
                        }
                        is EffectIterationResult -> {
                            val next = operands(action, output.exit.constructor(transfer = false), 3)
                            if (!kernel.isTypeDefEq(scope, next[0], restricted) || next[1] != output.exit.type) {
                                reject("loop transfer changes its decreasing state or result")
                            }
                            next[2]
                        }
                    }
                    val refined = decrease?.let { operands(certified, it.constructor, 4)[2] } ?: certified
                    val packet = if (!back.requiresProof) {
                        if (end.proof != null) reject("unrefined loop back edge has an unexpected state proof")
                        certified
                    } else {
                        val proof = specializeReply(end.proof?.term ?: reject("loop back edge lacks its required state proof"), scopeSize)
                        val message = "loop back edge changes its checked state predicate or proof"
                        val payload = if (invariant == null) refined else operands(refined, invariant.constructor, 4)[2]
                        if (invariant != null) {
                            packets.certifiedValue(refined, invariant, back.invariantProof(payload, proof), message) {
                                kernel.isDefEq(scope, LymTerm.Pi(invariant.data, prop()), it, invariant.predicate)
                            }
                        }
                        if (decrease != null) {
                            packets.certifiedValue(certified, decrease, back.decreaseProof(payload, proof), message) {
                                kernel.isDefEq(scope, LymTerm.Pi(decrease.data, prop()), it, decrease.predicate)
                            }
                        }
                        kernel.checkTerm(scope, proof, back.goal(payload))
                        payload
                    }
                    val components = packets.packetValues(packet, loop.carriedAt(scopeSize))
                    components.zip(values).forEachIndexed { slot, (actual, source) ->
                        checkReturnValue(source, actual, "loop transfer changes carried value ${slot + 1}")
                    }
                    val accessibility = loop.backProgress
                    val progress = if (accessibility == null) {
                        if (end.progress != null) reject("loop back edge has unexpected accessibility evidence")
                        null
                    } else {
                        val authored = end.progress?.term ?: reject("loop back edge lacks its accessibility evidence")
                        val proof = specializeReply(authored, scopeSize)
                        val next = accessibility.carriedSlot?.let(components::get) ?: packet
                        val required = accessibility.goal(next, scopeSize - loop.scopeDepth)
                        kernel.checkTerm(scope, proof, required)
                        proof
                    }
                    EffectProofStep.Exit(action, raised = false, progress = progress,
                        loopEdge = CheckedLoopEdge.Back(components, refined.takeIf { output is EffectIterationResult }))
                }
                is SirEffectTerminator.PendingLoopBack -> {
                    if (index != blocks.lastIndex) reject("pending loop transfer in block $index leaves unreachable blocks")
                    val state = pendingBackState?.at(scopeSize) ?: reject("pending continue requires its enclosing cleanup capture")
                    if (end.values.size != state.size) reject("pending continue changes the carried arity")
                    val locals = end.values.map { value ->
                        (value as? SirValue.Local)?.let(::localOperand) ?: reject("pending continue needs its actual local state")
                    }
                    checkPreserved(locals, transfers.preservedBack)
                    val packet = EffectCallOperands.pack(state, locals)
                    EffectProofStep.Exit(loopBackValue(body, output, scopeSize, packet), raised = false,
                        cleanupTransfer = savedCleanup(CleanupRoute.CONTINUE, locals))
                }
                is SirEffectTerminator.Selection -> {
                    val joined = end as? SirEffectTerminator.Conditional
                    val joinedType = joined?.joinedType?.let { specializeReply(it, scopeSize) }
                    val joinedCompletion = joinedType?.let { type ->
                        selectionCompletion(type, joined.state?.let { checkedState(end, it.types) }, end)
                    }
                    val armCompletion = joinedCompletion ?: completionAtBlock
                    val armResult = armCompletion.output
                    val bind = if (joined != null) {
                        if (joined.next.target != index + 1 || index == blocks.lastIndex) reject("invalid branch join in block $index")
                        operands(body, coreHead(EffectCore.bind), 6).also {
                            if (it.take(4) != staticTypes(scopeSize) + armResult.type + result) {
                                reject("branch changes the computation's system, error, join or result type")
                            }
                        }
                    } else {
                        if (index != blocks.lastIndex) reject("terminal branch in block $index leaves unreachable blocks")
                        null
                    }
                    val proposition = end.proposition?.let { specializeReply(it, scopeSize) }
                    val family = if (proposition == null) CorePrelude.BOOL else decisionFamily
                    val recursor = kernel.environment.lookupInductive(family)?.recursor
                        ?: reject("missing checked '${family}' elimination")
                    val cases = recursor.constructorCases.map { it.constructorName }
                    val hasEvidence = proposition != null
                    val parameterCount = if (hasEvidence) 1 else 0
                    val trueCase = cases.indexOf(family.child(if (hasEvidence) "isTrue" else "true"))
                    val falseCase = cases.indexOf(family.child(if (hasEvidence) "isFalse" else "false"))
                    if (cases.size != 2 || trueCase < 0 || falseCase < 0 || recursor.parameterCount != parameterCount ||
                        recursor.indexCount != 0 || recursor.blockInductiveNames != listOf(family) ||
                        recursor.constructorCases.any { it.fieldCount != parameterCount || it.recursiveFields.isNotEmpty() }) {
                        reject("invalid checked '$family' branches")
                    }
                    val selectionHead = LymTerm.Const(recursor.recursorName, listOf(workUniverse.succ().succ()))
                    val selectionTerm = bind?.get(4) ?: body
                    val selection = operands(selectionTerm, selectionHead, recursor.fixedArgumentCount)
                    val target = apply(coreHead(EffectCore.computation), staticTypes(scopeSize) + armResult.type)
                    val major = selection[recursor.targetArgumentOffset]
                    val positive = selection[recursor.caseArgumentOffset + trueCase]
                    val negative = selection[recursor.caseArgumentOffset + falseCase]
                    val motive = selection[recursor.motiveArgumentOffset]
                    val arms = linkedMapOf<LName, EffectProofArm>()
                    when (proposition) {
                        null -> {
                            if (motive != LymTerm.Lam(CorePrelude.boolType(), target.weaken(1))) reject("branch changes the checked Bool motive")
                            when (val guard = end.subject) {
                                is SirValue.Local -> checkLocal(guard, major)
                                is SirValue.Constructor -> {
                                    if (guard.family != CorePrelude.BOOL || guard.name !in cases || guard.universes.isNotEmpty() ||
                                        guard.genericArguments.isNotEmpty() || guard.fields.isNotEmpty() || major != LymTerm.Const(guard.name)) {
                                        reject("branch guard changes its SIR operand")
                                    }
                                    checkReturnValue(guard, major, "branch guard changes its SIR operand")
                                }
                                else -> reject("branch guard changes its SIR operand")
                            }
                            val fields = fieldsBefore(index)
                            checkRegion(end.whenTrue.blocks, positive, bindingsAt(scope, fields = fields), armCompletion, transfers)
                            checkRegion(end.whenFalse.blocks, negative, bindingsAt(scope, fields = fields), armCompletion, transfers)
                            arms[cases[trueCase]] = EffectProofArm.Checked(scope, positive, emptyList())
                            arms[cases[falseCase]] = EffectProofArm.Checked(scope, negative, emptyList())
                        }
                        else -> {
                            if (selection.first() != proposition || !kernel.isProposition(scope, proposition)) {
                                reject("decision branch changes the checked proposition")
                            }
                            val decision = LymTerm.App(LymTerm.Const(decisionFamily), proposition)
                            if (motive != LymTerm.Lam(decision, target.weaken(1)) ||
                                !kernel.isTypeDefEq(scope, kernel.infer(scope, major), decision)) {
                                reject("decision branch changes the motive or decision type")
                            }
                            when (val selected = end.subject) {
                                is SirValue.Local -> checkLocal(selected, major)
                                is SirValue.Call -> checkPureCall(end, selected, major)
                                else -> reject("decision branch needs a checked decision operand")
                            }
                            fun checkArm(
                                case: LName, region: SirEffectRegion, arm: LymTerm, evidence: LymTerm,
                                entrance: ActiveRuntimeGuard? = null,
                                failure: GuardFailureRaise? = null,
                                observations: ObservedCallEntrance? = null,
                            ) {
                                val binding = arm as? LymTerm.Lam ?: reject("decision arm needs a checked evidence binder")
                                if (!kernel.isTypeDefEq(scope, binding.domain, evidence)) reject("decision arm changes the evidence type")
                                val context = scope.extend(binding.nameHint, binding.domain)
                                val armBindings = bindingsAt(context, hidden = hiddenSlots + scopeSize, fields = fieldsBefore(index))
                                checkRegion(region.blocks, binding.body, armBindings, armCompletion.weaken(1), transfers,
                                    entrance, failure, observations)
                                arms[case] = EffectProofArm.Checked(context, binding.body, listOf(EffectProofArm.Binder.Field))
                            }
                            val marked = end as? SirEffectTerminator.Decide
                            val guard = marked?.runtimeGuard
                            if (guard == null) {
                                checkArm(cases[trueCase], end.whenTrue, positive, proposition)
                                checkArm(cases[falseCase], end.whenFalse, negative, LymTerm.Pi(proposition, CorePrelude.falseType()))
                            } else {
                                val callee = guard.target
                                val target = if (callee is RuntimeGuardCallee.Callback) {
                                    val handle = localOperand(callee.handle)
                                        ?: reject("runtime guard needs its actual callback handle")
                                    val view = EffectCallbackType.shape(kernel.whnf(scope, kernel.infer(scope, handle)))
                                        ?: reject("runtime guard needs a checked callback signature")
                                    val requirement = view.requirements.getOrNull(guard.requirementIndex)
                                        ?: reject("runtime guard has no matching callback premise")
                                    val runtime = requirement.runtime
                                        ?: reject("runtime guard needs a signed callback decision")
                                    val dataCount = view.parameterTypes.size + view.entryObservations.size
                                    RuntimeGuardTarget(callee, dataCount + guard.requirementIndex, 0,
                                        dataCount + view.requirements.size, requirement.proposition, runtime)
                                } else runtimeGuardTargets[checkNotNull(marked)] ?: reject("runtime guard has no visible checked callee")
                                if (guardEntrance != null && (guardEntrance.target.callee != target.callee ||
                                        target.proofPosition <= guardEntrance.proofPosition)) {
                                    reject("runtime guards must check the same call's preconditions in declaration order")
                                }
                                if (observationEntrance != null && observationEntrance.target != target.callee) {
                                    reject("entry heap observations must belong to the same checked call as its guard")
                                }
                                observationArguments(target.callee)?.let { arguments ->
                                    val reads = observationEntrance?.reads.orEmpty()
                                    val required = arguments.observationPositionsForRequirement(guard.requirementIndex)
                                    if (!reads.keys.containsAll(required) || reads.values.any { it.requirement > guard.requirementIndex }) {
                                        reject("entry heap observations must be read in precondition order")
                                    }
                                }
                                val runtime = target.runtime
                                if (end.subject !is SirValue.Call) reject("runtime guard needs its signed direct decision")
                                val (head, arguments) = major.constantApplication()
                                    ?: reject("runtime guard needs its actual decision arguments")
                                if (head.name.value != runtime.decision) reject("runtime guard changes its signed decision")
                                val staticCount = runtime.decisionStaticArguments.size
                                if (arguments.size != staticCount + runtime.decisionArguments.size) {
                                    reject("runtime guard changes the signed decision arity")
                                }
                                val active = ActiveRuntimeGuard(target, guard.requirementIndex, head,
                                    arguments.take(staticCount), arguments.drop(staticCount), scopeSize, guardEntrance)
                                checkArm(cases[trueCase], end.whenTrue, positive, proposition, active, observations = observationEntrance)
                                val guardedCall = active.matchedCall
                                    ?: reject("runtime guard success does not supply evidence to its checked call")
                                if (guardEntrance != null && guardEntrance.matchedCall?.site !== guardedCall.site) {
                                    reject("runtime guards must supply evidence at the same checked call")
                                }
                                val failure = end.whenFalse.blocks
                                val allocation = failure.getOrNull(failure.size - 2)?.end as? SirEffectTerminator.AllocateObject
                                    ?: reject("runtime guard failure needs its signed allocation")
                                val raise = failure.last().end as? SirEffectTerminator.Raise
                                    ?: reject("runtime guard failure needs to raise its allocated exception")
                                val temporaries = failure.dropLast(2).map { block ->
                                    (block.end as? SirEffectTerminator.Evaluate)?.value
                                        ?: reject("runtime guard may only stage its signed failure text before allocation")
                                }
                                val firstTemporary = lexicalSize(scopeSize) + 1
                                val used = mutableSetOf<Int>()
                                val matches = allocation.arguments.zip(runtime.failure.arguments).all { (actual, signed) ->
                                    when (signed) {
                                        is RuntimeRequirementArgument.Parameter -> guardedCall.operands.getOrNull(
                                            signed.position - target.genericCount) == actual
                                        is RuntimeRequirementArgument.SourceText ->
                                            matchesSignedText(signed.value, actual, firstTemporary, temporaries, used)
                                        is RuntimeRequirementArgument.Literal -> when (actual) {
                                            is SirValue.Natural -> actual.matchesLiteral(signed.term)
                                            is SirValue.Text -> actual.matchesLiteral(signed.term)
                                            is SirValue.Constructor -> actual.fields.isEmpty() && actual.genericArguments.isEmpty() &&
                                                LymTerm.Const(actual.name, actual.universes) == signed.term
                                            else -> false
                                        }
                                    }
                                }
                                // The negative arm binds its evidence, text temporaries, the raw allocation reply, then its nominal view.
                                if (allocation.owner.value != runtime.failure.owner || allocation.arguments.size != runtime.failure.arguments.size ||
                                    !matches || used.size != temporaries.size || raise.value.index != firstTemporary + temporaries.size + 1) {
                                    reject("runtime guard failure changes its signed allocation or raised object")
                                }
                                checkArm(cases[falseCase], end.whenFalse, negative, LymTerm.Pi(proposition, CorePrelude.falseType()),
                                    failure = GuardFailureRaise(raise, allocation.owner))
                                val source = runtimeGuardOrigins[selectionTerm] ?: selectionTerm
                                runtimeGuardEliminations[source] = CheckedRuntimeGuardReferences(
                                    termDependencies(target.proposition, null),
                                    runtime.decisionStaticArguments.map { termDependencies(it, null) },
                                    guardedCall.projections)
                            }
                            decisions[end] = CheckedEffectDecision(scope, decision)
                        }
                    }
                    val checkedSelection = EffectProofStep.Selection(selectionHead to selection, major, arms,
                        runtimeGuard = (end as? SirEffectTerminator.Decide)?.runtimeGuard)
                    if (bind == null) {
                        checkedSelection
                    } else {
                        proofPoints[bind[4]] = checkedSelection
                        val join = bind[5] as? LymTerm.Lam ?: reject("branch has no checked join continuation")
                        val type = checkNotNull(joinedType)
                        if (type.maxLooseBVarIndex >= 0) {
                            openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, type))
                        }
                        val checked = checkNotNull(joinedCompletion)
                        val entered = enterJoin(join, checked.output as EffectRegionResult, checked.carried.takeIf { it.isNotEmpty() },
                            type, carriedSorts = checked.carriedSorts, normalTarget = checked.joinTarget)
                        EffectProofStep.Bind(armResult.type, bind[4], join, checkedJoin = entered.checked, replyFlow = armResult,
                            normalJoin = entered.normal)
                    }
                }
                is SirEffectTerminator.Match -> {
                    val joined = end.join
                    val joinedType = joined?.joinedType?.let { specializeReply(it, scopeSize) }
                    val joinedCompletion = joinedType?.let { type ->
                        selectionCompletion(type, joined.state?.let { checkedState(end, it.types) }, end)
                    }
                    val armCompletion = joinedCompletion ?: completionAtBlock
                    val armResult = armCompletion.output
                    val bind = if (joined != null) {
                        if (joined.next.target != index + 1 || index == blocks.lastIndex) reject("invalid match join in block $index")
                        operands(body, coreHead(EffectCore.bind), 6).also {
                            if (it.take(4) != staticTypes(scopeSize) + armResult.type + result) {
                                reject("match changes the computation's system, error, join or result type")
                            }
                        }
                    } else {
                        if (index != blocks.lastIndex) reject("terminal match in block $index leaves unreachable blocks")
                        null
                    }
                    val subjectType = specializeReply(end.subjectType, scopeSize)
                    if (!isDataType(scope, subjectType)) {
                        reject("match needs a scoped data subject")
                    }
                    val subjectSort = checkNotNull(sortOf(scope, subjectType)).normalize()
                    val (head, arguments) = kernel.whnf(scope, subjectType).constantApplication()
                        ?: reject("match needs a checked inductive subject")
                    val family = kernel.environment.lookupInductive(head.name) ?: reject("missing checked '${head.name}' elimination")
                    val recursor = family.recursor
                    val layouts = recursor.matchCases
                    val retained = end.cases.map { it.constructor }
                    val selectedNames = retained.toSet()
                    val restricted = retained.size < layouts.size
                    if (recursor.motiveLevelParameter == null ||
                        family.familyArity != arguments.size || retained.isEmpty() || restricted && recursor.indexCount == 0 ||
                        layouts.any { case -> case.recursiveFields.any { it.higherOrderBinders.isNotEmpty() } } ||
                        retained != layouts.map { it.constructorName }.filter { it in selectedNames }) {
                        reject("match must follow the checked constructor cases")
                    }
                    val parameters = arguments.take(recursor.parameterCount)
                    val indices = arguments.drop(recursor.parameterCount)
                    if (indices.isNotEmpty() && (end.observesSubject || end.dependentResult)) {
                        reject("indexed match needs an independent computation result without a subject observation")
                    }
                    val levels = family.universeParameters.zip(head.levels).toMap()
                    val elimination = LymTerm.Const(recursor.recursorName, recursor.universeParameters.map {
                        if (it == recursor.motiveLevelParameter) workUniverse.succ().succ() else levels.getValue(it)
                    })
                    val selectionTerm = bind?.get(4) ?: body
                    val observation = if (end.observesSubject) selectionTerm as? LymTerm.App
                        ?: reject("match lacks its checked subject observation") else null
                    val selection = if (restricted) {
                        val applied = selectionTerm.constantApplication() ?: reject("missing indexed match application")
                        if (applied.first != elimination) reject("indexed match changes its recursor")
                        applied.second
                    } else operands(observation?.function ?: selectionTerm, elimination, recursor.fixedArgumentCount)
                    val conditions = if (restricted) recursor.indexConditions(selection)
                        ?: reject("missing index coverage for omitted constructor cases") else emptyList()
                    val subject = selection[recursor.targetArgumentOffset]
                    checkLocal(end.subject, subject)
                    val target = apply(coreHead(EffectCore.computation), staticTypes(scopeSize) + armResult.type)
                    val telescope = FieldMatchTelescope(family, head, parameters)
                    val domain = telescope.domain
                    val dependent = if (!end.dependentResult) null else {
                        if (joined != null || armCompletion !is RegionCompletion.Ordinary ||
                            armResult !is EffectRegionResult || armResult.type != armResult.normal || armCompletion.carried.isNotEmpty()) {
                            reject("dependent match needs an ordinary terminal result")
                        }
                        armResult.type.abstractOccurrences(subject) ?: reject("match result does not depend on its actual subject")
                    }
                    val atSubject = if (dependent == null) target.weaken(recursor.indexCount + 1) else
                        apply(coreHead(EffectCore.computation), staticTypes(scopeSize).map { it.weaken(1) } + dependent)
                    val result = if (observation != null) {
                        if (observation.argument != CorePrelude.eqRefl(domain, subject, subjectSort)) {
                            reject("match changes its observation of the evaluated subject")
                        }
                        val equality = CorePrelude.eqType(domain.weaken(1), subject.weaken(1), bound(0), subjectSort)
                        LymTerm.Pi(equality, atSubject.weaken(1))
                    } else atSubject
                    val motive = telescope.motive(if (restricted)
                        recursor.checkedIndexMotive(kernel, scope, selection, result, conditions, ::reject) else result)
                    if (selection.take(parameters.size) != parameters) reject("match changes constructor parameters")
                    if (selection.subList(recursor.indexArgumentOffset, recursor.targetArgumentOffset) != indices) {
                        reject("match changes the indices of its evaluated subject")
                    }
                    val selected = recursor.checkedMatchArguments(selection.subList(parameters.size, recursor.fixedArgumentCount),
                        motive, kernel, ::reject)
                    val arms = linkedMapOf<LName, EffectProofArm>()
                    val exclusions = linkedMapOf<LName, LymTerm>()
                    val live = end.cases.iterator()
                    for ((caseIndex, constructor) in layouts.withIndex()) {
                        val arm = selected[caseIndex]
                        if (constructor.constructorName !in selectedNames) {
                            exclusions[constructor.constructorName] = recursor.excludedFieldCase(kernel, scope, constructor,
                                arm, head.levels, parameters, conditions, target, workUniverse.succ().succ(), ::reject)
                            continue
                        }
                        val case = live.next()
                        if (case.binders.size != constructor.fieldCount) {
                            reject("match changes the constructor field count")
                        }
                        val ghostParameters = ghostParametersOf(case.constructor)
                        var armScope = scope
                        var armBody = arm
                        val ignoredSlots = linkedSetOf<Int>()
                        val erasedFields = linkedSetOf<Int>()
                        val binders = mutableListOf<EffectProofArm.Binder>()
                        val fieldPositions = if (observation == null && dependent == null) null else ArrayList<Int>(case.binders.size)
                        val recursiveFields = constructor.recursiveFields.mapTo(hashSetOf()) { it.fieldOffset }
                        for ((fieldIndex, type) in case.binders.withIndex()) {
                            val lambda = armBody as? LymTerm.Lam ?: reject("match case lacks its constructor field binder")
                            val actual = specializeReply(type, armScope.size, coreOnlySlots + ignoredSlots)
                            if (!kernel.isTypeDefEq(armScope, lambda.domain, actual)) reject("match changes the constructor field type")
                            if (kernel.isProposition(armScope, lambda.domain)) erasedFields += armScope.size
                            else if (recursor.parameterCount + fieldIndex in ghostParameters || !isDataType(armScope, lambda.domain)) {
                                reject("effectful match needs data or proof constructor fields")
                            }
                            fieldPositions?.add(armScope.size)
                            armScope = armScope.extend(lambda.nameHint, lambda.domain)
                            armBody = lambda.body
                            binders += EffectProofArm.Binder.Field
                            if (fieldIndex in recursiveFields) {
                                val recursive = armBody as? LymTerm.Lam ?: reject("match case lacks its recursive result binder")
                                // The checked recursor application supplies the domain of this Core-only binder.
                                if (recursive.body.usesOuterBinder(0)) {
                                    reject("match case uses an implicit recursive result")
                                }
                                ignoredSlots += armScope.size
                                armScope = armScope.extend(recursive.nameHint, recursive.domain)
                                armBody = recursive.body
                                binders += EffectProofArm.Binder.UnusedCoreBinder
                            }
                        }
                        repeat(conditions.size) {
                            val proof = armBody as? LymTerm.Lam ?: reject("missing index premise binder")
                            ignoredSlots += armScope.size
                            armScope = armScope.extend(proof.nameHint, proof.domain)
                            armBody = proof.body
                            binders += EffectProofArm.Binder.UnusedCoreBinder
                        }
                        // Later premises can use earlier transports. Only the live
                        // computation must be independent of the entire telescope.
                        if (conditions.indices.any { armBody.usesOuterBinder(it) }) {
                            reject("live match arm consumes an index coverage premise")
                        }
                        val instance = fieldPositions?.let { slots ->
                            val depth = armScope.size - scopeSize
                            val fields = slots.map { bound(armScope.size - 1 - it) }
                            apply(LymTerm.Const(case.constructor, head.levels), parameters.map { it.weaken(depth) } + fields)
                        }
                        val armHiddenSlots = if (observation == null) hiddenSlots + erasedFields else {
                            val depth = armScope.size - scopeSize
                            val constructorValue = checkNotNull(instance)
                            val equality = CorePrelude.eqType(subjectType.weaken(depth), subject.weaken(depth), constructorValue, subjectSort)
                            val lambda = armBody as? LymTerm.Lam ?: reject("match case lacks its observation proof binder")
                            if (lambda.domain != equality) reject("match case changes the observed constructor or its fields")
                            val position = armScope.size
                            armScope = armScope.extend(lambda.nameHint, lambda.domain)
                            armBody = lambda.body
                            val witness = CorePrelude.eqRefl(subjectType.weaken(depth), constructorValue, subjectSort)
                            binders += EffectProofArm.Binder.ObservedSubject(witness)
                            hiddenSlots + erasedFields + position
                        }
                        val depth = armScope.size - scopeSize
                        val completion = if (dependent == null) armCompletion.weaken(depth) else {
                            val branch = dependent.weaken(depth, under = 1).instantiateArguments(
                                listOf(checkNotNull(instance).weaken(if (observation == null) 0 else 1)))
                            RegionCompletion.Ordinary(EffectRegionResult(branch, workUniverse = workUniverse))
                        }
                        checkRegion(case.region.blocks, armBody,
                            bindingsAt(armScope, hidden = armHiddenSlots, coreOnly = coreOnlySlots + ignoredSlots, fields = fieldsBefore(index)),
                            completion, transfers)
                        arms[case.constructor] = EffectProofArm.Checked(armScope, armBody, binders)
                    }
                    matches.getOrPut(end, ::mutableListOf).add(CheckedMatchOccurrence(CheckedEffectValueType(scope, subjectType),
                        exclusions.keys.toList()))
                    val application = if (observation == null) selection else selection + observation.argument
                    val checkedSelection = EffectProofStep.Selection(elimination to application, subject, arms,
                        indexExclusions = exclusions,
                        observedSubjectSort = subjectSort.takeIf { observation != null },
                        observedResultType = armResult.type.takeIf { observation != null && dependent != null })
                    if (bind == null) checkedSelection else {
                        proofPoints[selectionTerm] = checkedSelection
                        val join = bind[5] as? LymTerm.Lam ?: reject("match has no checked join continuation")
                        val checked = checkNotNull(joinedCompletion)
                        val flow = checked.output as EffectRegionResult
                        val type = checkNotNull(joinedType)
                        if (type.maxLooseBVarIndex >= 0) {
                            openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, type))
                        }
                        val entered = enterJoin(join, flow, checked.carried.takeIf { it.isNotEmpty() },
                            type, carriedSorts = checked.carriedSorts, normalTarget = checked.joinTarget)
                        EffectProofStep.Bind(flow.type, selectionTerm, join, checkedJoin = entered.checked, replyFlow = flow,
                            normalJoin = entered.normal)
                    }
                }
                is SirEffectTerminator.Invocation -> checkInvocation(end)
                is SirEffectTerminator.BindFunction -> {
                    if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid callback binding continuation")
                    val callback = checkedCallbacks[end.instance]?.weakenAmbient(scopeSize - typeScope)
                        ?: reject("no checked callback signature for '${end.target}'")
                    val codeSlot = registeredCalls.getValue(end.instance).codeSlot
                    val code = bound(scopeSize - 1 - codeSlot)
                    val ready = bound(scopeSize - codeSlot - EffectCore.callCapabilityBinders)
                    val factory = bound(scopeSize - 1 - callbackSlots.getValue(end.instance))
                    val candidate = operands(body, coreHead(EffectCore.bind), 6)
                    val creation = candidate[4]
                    val world = system(scopeSize)
                    val failure = error(scopeSize)
                    val captures = end.captures.mapIndexed { position, local ->
                        localOperand(local) ?: lexicalOperand(local)?.takeIf {
                            callback.signature.arguments.isGhostArgument(position) && scopeSize - 1 - it.index in ghostEntrySlots
                        } ?: reject("callback captures a value outside its scope")
                    }
                    // The factory is checked independently of its public exception bound. Validate the
                    // complete reply and the binding against the very same bound at this creation site.
                    val view = EffectCallbackType.shape(candidate[2])?.takeIf { it.hasSupportedBound }
                        ?: reject("callback binding needs a supported public exception bound")
                    val boundType = view.errorType
                    if (EffectCallbackType.hasContract(boundType) || callback.signature.arguments.entryObservations.isNotEmpty()) {
                        ReferencePublication.checkCallback(kernel, scope, view, nominalAt)
                        checkCallbackContract(kernel, scope, view, callees.getValue(end.target), end.instance,
                            scopeSize - typeScope, captures)
                    }
                    if (creation != callback.bind(world, failure, code, ready, factory, argumentAccessor, captures, boundType)) {
                        if (captures.isEmpty()) reject("callback binding changes the registered function or its factory")
                        reject("callback binding changes the registered function, factory or actual captures")
                    }
                    if (captures.isNotEmpty() && end.target in admittedCallees) {
                        reject("captured callback needs a worker without conditional nominal admission")
                    }
                    val capture = callback.capture(world, failure, code, ready, captures, argumentAccessor)
                    calls.bind(end)
                    boundCallableSlots[scopeSize] = CapturedCallback(CheckedCallbackSource.Binding(end))
                    if (end.target in admittedCallees) hiddenSlots.add(scopeSize)
                    val adapter = CheckedCallbackAdapter(callback.factoryOperands(world, failure, code, argumentAccessor),
                        callback.worker(world, failure, code, argumentAccessor),
                        callback.unpackCapture(world, failure, code, capture, argumentAccessor), callback.invocationShape(argumentAccessor, boundType))
                    enterInvocation(candidate, creation, callback.handleType(argumentAccessor, boundType), false, emptyList(), null)
                        .copy(callbackCreation = EffectProofCallbackCreation(end, adapter, factory, capture, captures))
                }
                is SirEffectTerminator.AdaptCallback -> {
                    if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid callback adapter continuation")
                    val actual = localDataOperand(end.source) ?: reject("callback adapter needs its actual local handle")
                    val origin = callbackOrigin(end.source)
                    if (origin == null && callbackParameter(end.source) == null) {
                        reject("callback adapter needs a checked binding or an authored callback parameter")
                    }
                    if (origin != null) {
                        val existing = callbackAdapterOrigins.putIfAbsent(end.ordinal, origin)
                        if (existing != null && existing != origin) reject("reused callback adapter changes its actual binding")
                    }
                    val offset = scopeSize - typeScope
                    val sourceType = end.sourceType.weaken(offset)
                    val reply = end.targetType.weaken(offset)
                    EffectCallbackType.shape(kernel.whnf(scope, reply))?.let {
                        ReferencePublication.checkCallback(kernel, scope, it, nominalAt)
                    }
                    val inferred = kernel.infer(scope, actual)
                    if (!kernel.isTypeDefEq(scope, inferred, sourceType)) reject("callback adapter changes its actual input signature")
                    val adapter = callbackAdapters.getValue(end.ordinal).weaken(offset)
                    val ticket = bound(scopeSize - 1 - callbackAdapterSlots.getValue(end.ordinal))
                    val candidate = operands(body, coreHead(EffectCore.bind), 6)
                    val creation = candidate[4]
                    if (creation != adapter.bind(workUniverse, system(scopeSize), error(scopeSize), ticket, actual)) {
                        reject("callback adapter changes its factory or captured handle")
                    }
                    boundCallableSlots[scopeSize] = CapturedCallback(CheckedCallbackSource.Binding(end))
                    openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, reply))
                    enterInvocation(candidate, creation, reply, false, emptyList(), null)
                        .copy(callbackAdaptation = EffectProofCallbackAdaptation(end, adapter, ticket, actual))
                }
                is SirEffectTerminator.InvokeCallback -> {
                    if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid callback continuation")
                    val origin = callbackOrigin(end.handle)
                    val parameter = callbackParameter(end.handle)
                    val field = callableAt(coreSlot(end.handle.index)) as? ReadCallback
                    if (origin == null && parameter == null && field == null) {
                        reject("callback invocation needs an authored parameter, binding, checked return or field reply")
                    }
                    val admitted = admittedCallback(origin)
                    val handle = (if (admitted == null) localOperand(end.handle) else lexicalOperand(end.handle))
                        ?: reject("callback invocation needs its actual local handle")
                    val parameterView = callableAt(coreSlot(end.handle.index)) is ViewedParameter
                    val shape = (if (parameter == null || parameterView) {
                        EffectCallbackType.shape(kernel.whnf(scope, kernel.infer(scope, handle)))?.takeIf { it.hasSupportedBound }
                    } else {
                        val erased = typeSlots.map { bound(scopeSize - 1 - it) }
                        val preceding = (0 until parameter).map { bound(scopeSize - 1 - coreSlot(firstLexicalValue + it)) }
                        checkedArguments.callbackShapeAt(parameter, preceding, erased)
                    }) ?: reject("callback invocation needs its checked #nothrow callable type")
                    if (!shape.payloadUniverse.leq(workUniverse)) {
                        reject("callback payload exceeds the ambient computation's checked universe")
                    }
                    val candidate = operands(body, coreHead(EffectCore.bind), 6)
                    val call = candidate[4]
                    val invocation = operands(call, shape.invocationHead(workUniverse), 7)
                    val packet = invocation.last()
                    val packetArguments = shape.checkedInvocationArguments(invocation, system(scopeSize), error(scopeSize), handle,
                        ::operands, ::reject)
                    val arguments = packetArguments.take(shape.parameterTypes.size)
                    ReferencePublication.checkCallback(kernel, scope, shape, nominalAt)
                    if (publication != null) publication.invokeCallback(shape.bounds?.protectedAt(arguments).orEmpty(), ::authoredParameter)
                    val target = RuntimeGuardCallee.Callback(end.handle)
                    val entryReads = checkEntry(target, shape.entryObservations, packetArguments.subList(arguments.size,
                        arguments.size + shape.entryObservations.size), end.arguments)
                    if (guardEntrance != null) {
                        noteGuardedCall(end, target, packetArguments, end.arguments, entryReads = entryReads)
                        if (guardEntrance.matchedCall?.site !== end) reject("runtime guard needs its checked callback invocation")
                    }
                    consumeEntry(end, entryReads)
                    if (end.arguments.size != arguments.size) reject("callback invocation changes the authored argument count")
                    for ((source, actual) in end.arguments.zip(arguments)) checkReturnValue(source, actual, "callback invocation changes an argument")
                    val domains = shape.parameterTypes.mapIndexed { slot, type ->
                        CheckedEffectValueType(scope, type.instantiateArguments(arguments.take(slot)))
                    }
                    val reply = shape.resultAt(packet)
                    val nominalOrigins = admitted?.let { nominalParameterOrigins(it.target, arguments) }.orEmpty()
                    val checked = CheckedCallbackInvocation(origin, parameter, domains,
                        CheckedEffectValueType(scope, reply), nominalOrigins, field?.field, field?.source, field?.admission)
                    calls.record(end, checked)
                    // A callable result type alone cannot authorize another invocation.
                    // Consume one factory return from the installed chain at each step.
                    val remaining = when (origin) {
                        is CheckedCallbackSource.Returned -> origin.depth - 1
                        is CheckedCallbackSource.Binding -> (origin.site as? SirEffectTerminator.BindFunction)
                            ?.let { returnedCallbackDepths[it.target] } ?: 0
                        null -> 0
                    }
                    if (remaining > 0) {
                        if (EffectCallbackType.shape(kernel.whnf(scope, reply))?.hasSupportedBound != true) {
                            reject("nested returned callback changes its checked signature")
                        }
                        boundCallableSlots[scopeSize] = CapturedCallback(CheckedCallbackSource.Returned(end, remaining))
                        openReplies.getOrPut(end, ::mutableListOf).add(checked.result)
                    }
                    enterInvocation(candidate, call, reply, false, emptyList(),
                        EffectProofInvocation.Callback(handle, packet, parameter.takeUnless { parameterView }, admitted, arguments))
                }
                is SirEffectTerminator.BindMethod -> {
                    if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid method binding continuation in block $index")
                    val receiver = localOperand(end.receiver) ?: reject("method binding needs a checked local receiver")
                    val virtual = if (end.virtual == null) null else {
                        virtualBindings[end] ?: reject("no checked virtual binding for '${end.target}'")
                    }
                    val (step, next) = if (virtual == null) {
                        val method = boundSignatures.getValue(end.target)
                        checkFactoryBind(body, method, receiver, result, scope, origin = end)
                    } else {
                        if (!kernel.isTypeDefEq(scope, kernel.infer(scope, receiver), virtual.receiverType)) {
                            reject("virtual binding changes the installed receiver type for '${end.target}'")
                        }
                        val candidate = operands(body, coreHead(EffectCore.perform), 6)
                        val system = system(scopeSize)
                        val handle = virtual.handleType(system, argumentAccessor)
                        val request = candidate[4]
                        if (candidate.take(4) != staticTypes(scopeSize) + handle + result ||
                            request != virtual.select(system, receiver, argumentAccessor)) {
                            reject("virtual binding changes the checked slot or receiver for '${end.target}'")
                        }
                        val next = candidate[5] as? LymTerm.Lam ?: reject("virtual binding needs a selected handle continuation")
                        if (next.domain != handle) reject("virtual binding changes its selected handle type")
                        val address = operands(request, coreHead(VirtualEffectCall.selection), 4)[2]
                        EffectProofStep.Request(handle, request, next, field = null,
                            virtualBinding = EffectProofVirtualBinding(virtual, address), destination = CheckedRequestDestination(next.body)) to next
                    }
                    calls.bind(end, virtual)
                    val admission = virtual?.let { nominalAdmission(it, receiver) }
                    boundCallableSlots[scopeSize] = CapturedBoundMethod(end, coreSlot(end.receiver.index), virtual, admission)
                    hiddenSlots.add(scopeSize)
                    body = next.body
                    replyType = next.domain
                    scope = scope.extend(next.nameHint, next.domain)
                    step
                }
                is SirEffectTerminator.Evaluate -> {
                    if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid evaluation continuation in block $index")
                    val reply = specializeReply(end.result, scopeSize)
                    val sort = payloadSort(scope, reply) ?: reject("evaluation result does not fit the computation universe")
                    val proofReply = sort == level(0)
                    observationUses.register(end, proofReply, ::reject)
                    val candidate = operands(body, coreHead(EffectCore.bind), 6)
                    val done = operands(candidate[4], coreHead(EffectCore.done), 4)
                    val observedPacket = if (end.observesResult) {
                        if (!isDataType(scope, reply, level(0))) reject("observed initializer needs a Type 0 value in its checked scope")
                        operands(done.last(), EffectValueRefinement.intro, 4)
                    } else null
                    val observation = observedPacket?.let { packet ->
                        EffectEvaluationObservation(reply, packet[2]).also {
                            if (packet[0] != reply || packet[1] != it.predicate || packet[3] != it.witness) {
                                reject("evaluation changes its initializer observation or reflexive witness")
                            }
                        }
                    }
                    val resultPacket = observation?.reply ?: reply
                    if (candidate.take(4) != staticTypes(scopeSize) + resultPacket + result) reject("evaluation changes the computation type")
                    if (done.take(3) != staticTypes(scopeSize) + resultPacket) reject("evaluation changes its completed result type")
                    val initializer = observation?.initializer ?: done.last()
                    val value = end.value
                    when (value) {
                        is SirValue.Call -> checkPureCall(end, value, initializer, reply)
                        is SirValue.Apply -> checkPureApplication(end, value, initializer, reply)
                        is SirValue.Lambda -> {
                            if (!isDataType(scope, reply, level(0))) reject("lambda needs a Type 0 callable in its checked scope")
                            val slots = List(lexicalSize(scopeSize)) { slot ->
                                availableOperand(SirValue.Local(slot))?.let { scopeSize - 1 - it.index }
                            }
                            val expressionScope = PureExpressionScope(scope, slots, sourceArguments(scopeSize))
                            val checked = checkPureExpression(sir.name, value, initializer, expressionScope, kernel,
                                recordAccessor, lambdaPureCall, stableFieldAt, nominalUpcast, referenceIdentity,
                                ghostParametersOf, reply, evaluatedLocals)
                            checked.captures.forEach(::recordObservationUse)
                            val occurrences = lambdas.getOrPut(end, ::mutableListOf)
                            if (occurrences.any { it.captures != checked.captures }) reject("lambda changes its checked capture slots")
                            occurrences.add(checked)
                        }
                        is SirValue.Projection -> {
                            val arguments = value.genericArguments.map { specializeReply(it, scopeSize) }
                            val receiver = checkedRecordProjectionReceiver(value, initializer, kernel, recordAccessor, ::reject, arguments)
                            val type = kernel.whnf(scope, kernel.infer(scope, receiver))
                            if (!isDataType(scope, type)) reject("record projection needs a data receiver")
                            val local = value.receiver as? SirValue.Local ?: reject("record projection needs an evaluated receiver")
                            checkEvaluatedLocal(local, receiver, "record projection changes its checked local receiver")
                            projections.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, type))
                        }
                        is SirValue.StableField -> {
                            val read = checkStableFieldRead(value, initializer, scope, kernel, stableFieldAt, ::reject) { operand, actual ->
                                checkValue(operand, actual, "stable field read changes its receiver in block $index")
                            }
                            if (!isDataType(scope, read.receiverType) || !isDataType(scope, reply)) {
                                reject("stable field read needs data in its checked scope")
                            }
                            val reached = CheckedEffectStableFieldRead(CheckedEffectValueType(scope, read.receiverType), read.slot)
                            val previous = stableFields.putIfAbsent(end, reached)
                            if (previous != null && (previous.slot != read.slot || previous.receiver.type != read.receiverType ||
                                    read.receiverType.maxLooseBVarIndex >= 0 && previous.receiver.context != scope)) {
                                reject("stable field read changes its checked layout")
                            }
                        }
                        is SirValue.NominalUpcast -> {
                            val view = checkNominalUpcast(value, initializer, scope, kernel, nominalUpcast, ::reject) { operand, actual ->
                                checkValue(operand, actual, "upcast changes its receiver in block $index")
                            }
                            if (!kernel.isTypeDefEq(scope, view.targetType, reply)) reject("upcast changes its result binder type")
                            val previous = nominalUpcasts.putIfAbsent(end, view)
                            if (previous != null && (previous.sourceType != view.sourceType || previous.targetType != view.targetType)) {
                                reject("upcast changes its checked source or target type")
                            }
                        }
                        is SirValue.SameRef -> checkReferenceIdentity(value, initializer, scope, kernel, referenceIdentity, ::reject) { operand, actual ->
                            checkReturnValue(operand, actual, "identity comparison changes an actual operand in block $index")
                        }
                        else -> {
                            if (value is SirValue.Constructor && (reply.maxLooseBVarIndex >= 0 || reply.maxUniverseParameterId >= 0)) {
                                openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, reply))
                            }
                            checkReturnValue(value, initializer, "evaluation changes its checked value in block $index")
                        }
                    }
                    val next = candidate[5] as? LymTerm.Lam ?: reject("evaluation has no checked reply continuation")
                    if (next.domain != resultPacket) reject("evaluation continuation changes the checked result binder")
                    if (value is SirValue.Local || value is SirValue.NominalUpcast && value.receiver is SirValue.Local) {
                        exceptionAliases.getOrPut(end) { linkedSetOf() }.add(lexicalSize(scopeSize))
                    }
                    evaluatedLocals[scopeSize] = ProgramLocalDefinition(reply, initializer)
                    if (end.logicObservation) observationLocals[scopeSize] = end
                    replyType = reply
                    val join = if (observation == null) {
                        body = next.body
                        scope = scope.extend(next.nameHint, next.domain)
                        null
                    } else {
                        val entered = packets.unpackLambda(scope, next, listOf(reply, observation.equality), resultPacket,
                            observation.projections(argumentAccessor))
                        hiddenSlots.add(scopeSize + 1)
                        body = entered.body
                        scope = entered.context
                        CheckedEffectJoin.Packed(resultPacket, entered)
                    }
                    val observedDone = observedPacket?.let { packet ->
                        val continuation = checkNotNull(checkNotNull(join).lambda.curried)
                        CheckedObservedDone(packet[0], packet[1], packet[2], packet[3], continuation)
                    }
                    EffectProofStep.Bind(resultPacket, candidate[4], next, returned = done.last(), checkedJoin = join,
                        observedDone = observedDone)
                }
                is SirEffectTerminator.MatchException -> {
                    if (index != blocks.lastIndex) reject("exception match leaves unreachable blocks")
                    val view = exceptionViews[end] ?: reject("exception match lacks a checked class view")
                    val subject = localOperand(end.subject) ?: reject("exception match needs the actual exception operand")
                    if (!kernel.isTypeDefEq(scope, kernel.infer(scope, subject), end.sourceType)) {
                        reject("exception match changes the operand's source type")
                    }
                    if (!end.unmatchedIsHandler) {
                        when (val miss = end.unmatched.blocks.singleOrNull()?.end) {
                            is SirEffectTerminator.MatchException -> {
                                if (miss.subject != end.subject || miss.sourceType != end.sourceType) {
                                    reject("the next handler must test the original exception and source type")
                                }
                            }
                            is SirEffectTerminator.Raise -> {
                                if (miss.value != end.subject) reject("exception match must propagate the original exception on a miss")
                            }
                            else -> reject("exception match miss needs the next handler or the original rethrow")
                        }
                    }
                    val replyType = view.replyType(workUniverse)
                    val request = operands(body, coreHead(EffectCore.perform), 6)
                    if (request.take(4) != staticTypes(scopeSize) + listOf(replyType, result) ||
                        request[4] != view.operation(system(scopeSize), subject, workUniverse)) {
                        reject("exception match changes the checked class view operation")
                    }
                    val next = request[5] as? LymTerm.Lam ?: reject("exception match needs a view continuation")
                    if (next.domain != replyType) reject("exception match changes the view reply binder")
                    val replyScope = scope.extend(next.nameHint, next.domain)
                    val recursor = LymTerm.Const(CheckedNominalView.option.child("rec"), listOf(workUniverse, workUniverse.succ().succ()))
                    val selection = operands(next.body, recursor, 5)
                    val expected = apply(coreHead(EffectCore.computation), (staticTypes(scopeSize) + result).map { it.weaken(2) })
                    if (selection.take(2) != listOf(view.metadataType, LymTerm.Lam(replyType, expected)) ||
                        selection.last() != bound(0)) {
                        reject("exception match changes the view reply dispatch")
                    }
                    val absent = selection[2]
                    val present = selection[3] as? LymTerm.Lam ?: reject("exception match needs a metadata binder")
                    if (present.domain != view.metadataType) reject("exception match changes the checked metadata type")
                    val narrowed = present.body as? LymTerm.Let ?: reject("exception match needs a narrowed reference binding")
                    if (narrowed.type != end.targetType || narrowed.value != view.narrow(subject.weaken(2), bound(0))) {
                        reject("exception match changes the actual address or recovered metadata")
                    }
                    recordExceptionBinder(end, scopeSize, narrowed.type)
                    val matchedScope = replyScope.extend(present.nameHint, present.domain).extend(narrowed.nameHint, narrowed.type)
                    checkRegion(end.matched.blocks, narrowed.body,
                        bindingsAt(matchedScope, coreOnly = coreOnlySlots + listOf(scopeSize, scopeSize + 1)),
                        completionAtBlock.weaken(3), transfers)
                    checkRegion(end.unmatched.blocks, absent, bindingsAt(replyScope, coreOnly = coreOnlySlots + scopeSize),
                        completionAtBlock.weaken(1), transfers)
                    proofPoints[next.body] = EffectProofStep.Selection(recursor to selection, bound(0),
                        mapOf(CheckedNominalView.option.child("none") to EffectProofArm.Core(absent, 0),
                            CheckedNominalView.option.child("some") to EffectProofArm.Core(present, 1)))
                    EffectProofStep.Request(replyType, request[4], next, field = null, destination = CheckedRequestDestination(next.body))
                }
                is SirEffectTerminator.UpcastException -> {
                    if (index != blocks.lastIndex) reject("exception upcast leaves unreachable blocks")
                    val subject = localOperand(end.subject) ?: reject("exception upcast needs the actual exception operand")
                    val signedOwner = signedExceptionOwner(scope, subject)
                    val view = exceptionUpcasts[end] ?: failureUpcast(end.sourceType, end.targetType, signedOwner)
                        ?: reject("exception upcast lacks a checked ancestor view")
                    val alias = body as? LymTerm.Let ?: reject("exception upcast needs a checked reference binding")
                    if (alias.type != end.targetType) reject("exception upcast changes its reference binding type")
                    val cast = SirValue.NominalUpcast(end.subject, end.sourceType, end.targetType)
                    checkNominalUpcast(cast, alias.value, scope, kernel, { _, _, _ -> view }, ::reject) { _, receiver ->
                        if (receiver != subject) reject("exception upcast changes the actual object")
                    }
                    failureViewReferences.addAll(view.references)
                    recordExceptionBinder(end, scopeSize, alias.type)
                    checkRegion(end.body.blocks, alias.body, bindingsAt(scope.extend(alias.nameHint, alias.type)),
                        completionAtBlock.weaken(1), transfers)
                    continue
                }
                is SirEffectTerminator.Handling -> {
                    val caught = end.caughtType
                    val handlerCarrier = caught ?: carrier ?: reject("try needs a concrete exception carrier")
                    if (caught == null && handlerCarrier != error(scopeSize)) reject("handler changes the ambient exception carrier")
                    recordExceptionBinder(end, scopeSize, handlerCarrier)
                    val state = checkedState(end, end.state?.types.orEmpty())
                    val joined = end as? SirEffectTerminator.Handle
                    val joinedType = joined?.let { specializeReply(it.joinedType, scopeSize) }
                    val joinedCompletion = joinedType?.let { selectionCompletion(it, state.takeIf { it.isNotEmpty() }, end) }
                    val armCompletion = joinedCompletion ?: completionAtBlock
                    val handledType = armCompletion.output
                    val bind = if (joined != null) {
                        if (joined.next.target != index + 1 || index == blocks.lastIndex) reject("invalid handler join in block $index")
                        operands(body, coreHead(EffectCore.bind), 6).also {
                            if (it.take(4) != staticTypes(scopeSize) + handledType.type + result) {
                                reject("handler changes the computation's system, error, join or result type")
                            }
                        }
                    } else {
                        if (index != blocks.lastIndex) reject("terminal handler in block $index leaves unreachable blocks")
                        null
                    }
                    val computation = bind?.get(4) ?: body
                    val protectedExits = effectRegionExitsAtCalls(end.protected.blocks, ::callMayFail)
                    val protectedOrigins = ReachedExceptionOrigins()
                    fun handlerOrigins(at: CoreContext, index: Int): List<HandlerExceptionOrigin> {
                        val owner = protectedOrigins.signedOwner ?: return bindings.exceptionOrigins
                        val binding = checkNotNull(at.lookup(index))
                        if (nominalTypeHead(binding.type)?.name != owner) reject("handler changes its signed exception carrier")
                        return bindings.exceptionOrigins + HandlerExceptionOrigin(binding, owner)
                    }
                    val recovered = transfers.copy(failedState = failedState.takeIf { protectedExits.mayEscape },
                        failureOrigins = transfers.failureOrigins.takeIf { protectedExits.mayEscape })
                    val checkedHandle = if (state.isEmpty() && caught == null) {
                        val handle = operands(computation, coreHead(EffectCore.handle), 5)
                        if (handle.take(3) != staticTypes(scopeSize) + handledType.type) {
                            reject("protected computation changes the computation type")
                        }
                        val handler = handle[4] as? LymTerm.Lam ?: reject("try has no checked exception binder")
                        if (handler.domain != handlerCarrier) reject("handler changes the checked exception binder type")
                        checkRegion(end.protected.blocks, handle[3], bindingsAt(scope), armCompletion,
                            transfers.copy(failedState = null, lexicalFailure = null, cleanupFailure = null,
                                failureOrigins = protectedOrigins))
                        val entered = scope.extend(handler.nameHint, handler.domain)
                        checkRegion(end.handler.blocks, handler.body,
                            bindingsAt(entered, exceptionOrigins = handlerOrigins(entered, 0)),
                            armCompletion.weaken(1), recovered)
                        EffectProofStep.Handle(handle[3], handler)
                    } else {
                        val failureTypes = listOf(handlerCarrier) + state
                        val packet = EffectCallOperands.argumentType(failureTypes)
                        val protected = EffectRegionResult(handledType.normal,
                            returnPacketAtBlock().takeIf { protectedExits.returns }, packet,
                            leavingPacketAt(scopeSize).takeIf { protectedExits.breaks },
                            if (protectedExits.continues) backType(scopeSize) else null, workUniverse)
                        val captured = operands(computation, coreHead(EffectCore.bind), 6)
                        if (captured.take(4) != staticTypes(scopeSize) + protected.type + handledType.type) {
                            reject("handler changes the type of the protected exit packet")
                        }
                        val next = captured[5] as? LymTerm.Lam ?: reject("handler needs its checked protected exit continuation")
                        if (next.domain != protected.type) reject("handler changes the protected exit binder type")
                        val normalCase = EffectRegionResult.family.child("next")
                        val transferCase = EffectRegionResult.family.child("exit")
                        var dispatch = next.body
                        var dispatchScope = scope.extend(next.nameHint, next.domain)
                        fun forwardLoopTransfer(flow: EffectRegionResult, check: (LymTerm, EffectRegionOutput, Int, LymTerm) -> LymTerm) {
                            val depth = dispatchScope.size - scopeSize
                            val (rest, leaves) = lexicalArms(dispatch, flow.weaken(depth), handledType.weaken(depth), dispatchScope.size)
                            val value = check(leaves.body, handledType.weaken(depth + 1), dispatchScope.size + 1, bound(0))
                            proofPoints[leaves.body] = EffectProofStep.Exit(value, raised = false)
                            proofPoints[dispatch] = EffectProofStep.Selection(
                                lexicalRecursor to operands(dispatch, lexicalRecursor, 6), bound(0),
                                mapOf(normalCase to EffectProofArm.Core(rest, 1), transferCase to EffectProofArm.Core(leaves, 1)))
                            dispatch = rest.body
                            dispatchScope = dispatchScope.extend(rest.nameHint, rest.domain)
                        }
                        protected.loopBack?.let { forwardLoopTransfer(protected.split(protected.withoutLoopBack.type, it), ::loopBackValue) }
                        protected.loopExit?.let { forwardLoopTransfer(protected.split(protected.withoutLoop.type, it), ::loopExitValue) }
                        val depth = dispatchScope.size - scopeSize
                        val successful = protected.withoutLoop.successful
                        val (success, recovery) = lexicalArms(dispatch, protected.split(successful.type, packet).weaken(depth),
                            handledType.weaken(depth), dispatchScope.size)
                        fun forwarded(term: LymTerm, at: Int, returned: Boolean) {
                            val destination = handledType.weaken(at)
                            val types = staticTypes(scopeSize + at) + destination.type
                            val value = if (returned) destination.transfer(bound(0)) else destination.normal(bound(0))
                            if (operands(term, coreHead(EffectCore.done), 4) != types + value) {
                                reject("handler changes the saved normal or returned value")
                            }
                            proofPoints[term] = EffectProofStep.Exit(value, raised = false)
                        }
                        if (protected.outward == null) forwarded(success.body, depth + 1, returned = false)
                        else {
                            val (normal, transfer) = lexicalArms(success.body, successful.weaken(depth + 1),
                                handledType.weaken(depth + 1), dispatchScope.size + 1)
                            forwarded(normal.body, depth + 2, returned = false)
                            forwarded(transfer.body, depth + 2, returned = true)
                            proofPoints[success.body] = EffectProofStep.Selection(
                                lexicalRecursor to operands(success.body, lexicalRecursor, 6), bound(0),
                                mapOf(normalCase to EffectProofArm.Core(normal, 1), transferCase to EffectProofArm.Core(transfer, 1)))
                        }
                        val entered = packets.unpackLambda(dispatchScope, recovery, failureTypes.map { it.weaken(depth) }, packet.weaken(depth))
                        proofPoints[dispatch] = EffectProofStep.Selection(
                            lexicalRecursor to operands(dispatch, lexicalRecursor, 6), bound(0),
                            mapOf(normalCase to EffectProofArm.Core(success, 1), transferCase to EffectProofArm.Core(recovery, 1)),
                            CheckedArmPacket.Direct(transferCase, entered))
                        val protectedCompletion = when (armCompletion) {
                            is RegionCompletion.Ordinary -> armCompletion.copy(output = protected)
                            is RegionCompletion.Cleanup -> armCompletion.copy(output = protected)
                        }
                        // Outer value slots still dominate both arms. Recovered mutable versions
                        // are new binders and cannot use an initializer from an earlier slot.
                        checkRegion(end.protected.blocks, captured[4], bindingsAt(scope), protectedCompletion,
                            transfers.copy(failedState = state.takeIf { it.isNotEmpty() }?.let { TransferState(it, scopeSize) },
                                lexicalFailure = caught, cleanupFailure = null,
                                failureOrigins = protectedOrigins),
                            runtimeEntrance = guardEntrance, pendingObservations = observationEntrance)
                        checkRegion(end.handler.blocks, entered.body,
                            bindingsAt(entered.context, coreOnly = coreOnlySlots + (scopeSize until dispatchScope.size),
                                exceptionOrigins = handlerOrigins(entered.context, failureTypes.lastIndex)),
                            armCompletion.weaken(depth + failureTypes.size), recovered)
                        EffectProofStep.Bind(protected.type, captured[4], next, replyFlow = protected,
                            unreachableHandler = end.takeUnless { protectedExits.mayEscape })
                    }
                    if (bind == null) {
                        checkedHandle
                    } else {
                        proofPoints[bind[4]] = checkedHandle
                        val join = bind[5] as? LymTerm.Lam ?: reject("try has no checked join continuation")
                        val checked = checkNotNull(joinedCompletion)
                        val reply = checkNotNull(joinedType)
                        if (reply.maxLooseBVarIndex >= 0) {
                            openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, reply))
                        }
                        val entered = enterJoin(join, checked.output as EffectRegionResult, checked.carried.takeIf { it.isNotEmpty() },
                            reply, carriedSorts = checked.carriedSorts, normalTarget = checked.joinTarget)
                        EffectProofStep.Bind(handledType.type, bind[4], join, checkedJoin = entered.checked, replyFlow = handledType,
                            normalJoin = entered.normal)
                    }
                }
                is SirEffectTerminator.Cleanup -> {
                    val protectedResult = end.protectedResult?.let { specializeReply(it, scopeSize) }
                    val cleanupResult = end.cleanupResult?.let { specializeReply(it, scopeSize) }
                    val protectedSort = protectedResult?.let { payloadSort(scope, it)
                        ?: reject("protected result does not fit the computation universe") }
                    val cleanupSort = cleanupResult?.let { payloadSort(scope, it)
                        ?: reject("cleanup result does not fit the computation universe") }
                    // The pending value and the finalizer's own result have independent types.
                    // Both are needed even when the finalizer supersedes the pending exit.
                    if (protectedResult != null && protectedResult.maxLooseBVarIndex >= 0) {
                        openReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, protectedResult))
                    }
                    if (cleanupResult != null && cleanupResult.maxLooseBVarIndex >= 0) {
                        openFinalizerReplies.getOrPut(end, ::mutableListOf).add(CheckedEffectValueType(scope, cleanupResult))
                    }
                    val state = checkedState(end, end.state?.types.orEmpty())
                    val statePacket = EffectValuePacket(state)
                    val captures = end.transfers
                    val preserved = linkedMapOf<Int, Int>()
                    for (entry in captures.preserved) {
                        val type = state.getOrNull(entry.slot) ?: reject("cleanup preserves an unknown local state slot")
                        val value = availableOperand(entry.value) ?: reject("cleanup needs a dominating preserved value")
                        if (preserved.putIfAbsent(entry.slot, coreSlot(entry.value.index)) != null ||
                            !kernel.isTypeDefEq(scope, kernel.infer(scope, value), type)) {
                            reject("cleanup changes a preserved local's type or slot")
                        }
                    }
                    val protectedExits = effectRegionExitsAtCalls(end.protected.blocks, ::callMayFail)
                    val cleanupExits = effectRegionExitsAtCalls(end.cleanup.blocks, ::callMayFail)
                    val restores = cleanupResult != null
                    fun checkProjection(slots: List<Int>, target: List<LymTerm>?, role: String) {
                        if (target == null) {
                            if (slots.isNotEmpty()) reject("cleanup projects state with no restored $role")
                        } else if (slots.distinct().size != slots.size || slots.map { state.getOrNull(it) } != target) {
                            reject("cleanup changes the outer $role state layout")
                        }
                    }
                    val capturesFailure = captures.failure
                    if ((capturesFailure != null) != ((lexicalFailure != null || state.isNotEmpty()) && protectedExits.mayEscape)) {
                        reject("cleanup changes whether it captures reached locals on an exceptional edge")
                    }
                    val failureSlots = capturesFailure?.outerState.orEmpty()
                    checkProjection(failureSlots, failedStateAt(scopeSize).takeIf { restores && protectedExits.mayEscape }, "exception")
                    val restoreSlots = captures.outerReturn
                    checkProjection(restoreSlots, returnedStateAt(scopeSize).takeIf { restores && protectedExits.returns }, "return")
                    val capturedLoop = captures.loopExit
                    if ((capturedLoop != null) != protectedExits.breaks || (protectedExits.breaks && leavingStateAt(scopeSize) == null)) {
                        reject("cleanup changes its lexical loop exit capture")
                    }
                    val loopSlots = capturedLoop?.outerState.orEmpty()
                    checkProjection(loopSlots, leavingStateAt(scopeSize).takeIf { restores && protectedExits.breaks }, "loop exit")
                    val capturedBack = captures.loopBack
                    val backState = backStateAt(scopeSize)
                    if ((capturedBack != null) != protectedExits.continues || (protectedExits.continues && backState == null)) {
                        reject("cleanup changes its lexical loop back capture")
                    }
                    val backSlots = capturedBack?.outerState.orEmpty()
                    checkProjection(backSlots, backState.takeIf { restores && protectedExits.continues }, "loop back")
                    val finiteDestination = resumingIteration.takeIf {
                        restores && protectedExits.continues && pendingBackState == null
                    }?.takeIf { it.backProgress != null }
                    if ((finiteDestination != null) != (captures.loopBackProgress != null)) {
                        reject("cleanup changes the accessibility evidence of its restored loop back edge")
                    }
                    val restoredProgress = finiteDestination?.let { loop ->
                        val progress = checkNotNull(loop.backProgress)
                        val cursor = progress.cursor(loop.carriedAt(scopeSize)) { slot ->
                            val cursorSlot = preserved[backSlots[slot]]
                                ?: reject("cleanup must preserve the actual cursor of a finite loop")
                            bound(scopeSize - 1 - cursorSlot)
                        }
                        val claim = progress.goal(cursor, scopeSize - loop.scopeDepth)
                        val proof = specializeReply(checkNotNull(captures.loopBackProgress).term, scopeSize)
                        kernel.checkTerm(scope, proof, claim)
                        RestoredLoopProgress(loop, cursor, proof)
                    }
                    val backCertificate = if (protectedExits.continues && cleanupResult != null && pendingBackState == null) {
                        val loop = resumingIteration ?: reject("cleanup restores a back edge outside its loop")
                        val back = loop.backAt(scopeSize)
                        if (!back.requiresProof) null else {
                            val fixed = if (restoredProgress == null) emptyMap() else
                                preserved.mapValues { (_, slot) -> bound(scopeSize - 1 - slot) }
                            EffectCleanupBack(cleanupResult, state, loop.carriedAt(scopeSize), backSlots, back, preserved = fixed)
                        }
                    } else null
                    val conclusion = conclusionAt(scopeSize)
                    val breakCertificate = if (capturedLoop != null && cleanupResult != null && conclusion != null) {
                        EffectCleanupExit(cleanupResult, state, conclusion, loopSlots, backCertificate,
                            preserved.mapValues { (_, slot) -> bound(scopeSize - 1 - slot) })
                    } else null
                    val edge = end.next
                    if ((edge != null) != (protectedResult != null && cleanupResult != null)) {
                        reject("cleanup has a normal successor exactly when both regions can complete")
                    }
                    val returnValueType = functionResult.weaken(added)
                    val protectedPacket = protectedResult?.let { statePacket.prepend(it, checkNotNull(protectedSort)) }
                    val cleanupPacket = cleanupResult?.let { statePacket.prepend(it, checkNotNull(cleanupSort)) }
                    val joinResult = protectedPacket.takeIf { edge != null }?.let { resultFor(it.type, end) }
                    val joinTarget = joinResult?.let { CheckedJoinTarget() }
                    val cleanupTarget = CheckedCleanupTarget()
                    var forwarded: CheckedCleanupForwarding? = null
                    val resumed = joinResult ?: output
                    val ordinary = protectedPacket ?: statePacket.prepend(resumed.normal, workUniverse.succ())
                    val returned = statePacket.prepend(returnValueType, functionResultSort)
                    val failedPacket = statePacket.prepend(failureCarrier(scopeSize), level(1))
                    val protectedFlow = EffectRegionResult(ordinary.type,
                        returned.type.takeIf { protectedExits.returns }, failedPacket.type.takeIf { capturesFailure != null },
                        statePacket.type.takeIf { capturedLoop != null }, statePacket.type.takeIf { capturedBack != null }, workUniverse)
                    val cleanupFlow = EffectRegionResult(backCertificate?.type(argumentAccessor) ?: cleanupPacket?.type ?: resumed.normal,
                        returnPacketAtBlock().takeIf { cleanupExits.returns }, carriedFailureType(cleanupExits.mayEscape),
                        leavingPacketAt(scopeSize).takeIf { cleanupExits.breaks },
                        if (cleanupExits.continues) backType(scopeSize) else null, workUniverse)
                    val protectedType = protectedFlow.type
                    val cleanupType = cleanupFlow.type
                    val exitType = EffectCleanupOperands.exitType(error(scopeSize), protectedType, workUniverse)
                    fun breakGuard(depth: Int, pending: LymTerm): LymTerm =
                        EffectCleanupOperands.isBreak(error(scopeSize + depth), protectedFlow.weaken(depth), pending)
                    fun cleanupAt(depth: Int, pending: LymTerm): EffectRegionResult {
                        val flow = cleanupFlow.weaken(depth)
                        val certificate = breakCertificate?.weaken(depth) ?: return flow
                        return flow.copy(normal = certificate.refinement(breakGuard(depth, pending), argumentAccessor).type)
                    }
                    val pendingCleanup = cleanupAt(1, bound(0))
                    val cleanupFamily = LymTerm.Lam(exitType, pendingCleanup.type)
                    val bind = if (edge != null) {
                        if (edge.target != index + 1 || index == blocks.lastIndex) reject("invalid cleanup continuation in block $index")
                        operands(body, coreHead(EffectCore.bind), 6).also {
                            if (it.take(4) != staticTypes(scopeSize) + resumed.type + result) reject("cleanup changes its normal result type")
                        }
                    } else {
                        if (index != blocks.lastIndex) reject("terminal cleanup in block $index leaves unreachable blocks")
                        null
                    }
                    val computation = bind?.get(4) ?: body
                    val head = if (breakCertificate == null) EffectCore.continueAfterCleanupWith else EffectCore.continueAfterCleanupIndexed
                    val args = operands(computation, coreHead(head), 8)
                    val cleanupArgument = if (breakCertificate == null) cleanupType else cleanupFamily
                    if (args.take(5) != staticTypes(scopeSize) + protectedType + cleanupArgument + resumed.type) {
                        reject("cleanup changes the computation's system, error or region result types")
                    }
                    val pending = args[7] as? LymTerm.Lam ?: reject("cleanup has no checked pending exit binder")
                    if (pending.domain != exitType) reject("cleanup changes the pending exit binder type")
                    val cleanup = args[6] as? LymTerm.Lam ?: reject("cleanup has no checked entry binder")
                    if (cleanup.domain != exitType) reject("cleanup entry changes the pending exit type")
                    val completed = pending.body as? LymTerm.Lam ?: reject("cleanup has no checked reply binder")
                    if (completed.domain != pendingCleanup.type) reject("cleanup changes the reply binder type")
                    fun savedValue(term: LymTerm, depth: Int, transfer: Boolean, expected: LymTerm = bound(0)): LymTerm {
                        if (doneValue(term, resumed.weaken(depth), staticTypes(scopeSize + depth), transfer) != expected) {
                            reject("cleanup changes the saved payload")
                        }
                        // Keep the checked Core reply, including its lexical transfer tags.
                        return (term as LymTerm.App).argument
                    }
                    fun recordDone(term: LymTerm, value: LymTerm) {
                        proofPoints[term] = EffectProofStep.Exit(value, raised = false)
                    }
                    fun pendingArms(term: LymTerm, depth: Int, payload: LymTerm, target: LymTerm, saved: LymTerm):
                        Pair<LymTerm.Lam, LymTerm.Lam> {
                        val (ok, failed) = exitArms(term, scopeSize + depth, payload, target, saved)
                        if (operands(failed.body, coreHead(EffectCore.raise), 4) != staticTypes(scopeSize + depth + 1) + target.weaken(1) + bound(0)) {
                            reject("cleanup changes the kind or object of the actual pending exit")
                        }
                        proofPoints[failed.body] = EffectProofStep.Exit(bound(0), raised = true)
                        return ok to failed
                    }
                    fun cleanupArms(term: LymTerm, flow: EffectRegionResult, depth: Int): Pair<LymTerm.Lam, LymTerm.Lam> {
                        val (normal, outward) = lexicalArms(term, flow, resumed.weaken(depth), scopeSize + depth)
                        proofPoints[term] = EffectProofStep.Selection(
                            lexicalRecursor to operands(term, lexicalRecursor, 6), bound(0),
                            mapOf(EffectRegionResult.family.child("next") to EffectProofArm.Core(normal, 1),
                                EffectRegionResult.family.child("exit") to EffectProofArm.Core(outward, 1)))
                        return normal to outward
                    }
                    fun dispatch(
                        term: LymTerm, source: EffectRegionResult, depth: Int,
                        normal: (LymTerm, Int) -> Unit, returned: (LymTerm, Int) -> Unit,
                        leavesLoop: (LymTerm, Int) -> Unit, restoresBack: ((LymTerm, Int) -> Unit)? = null,
                        exceptional: (LymTerm, Int) -> Unit,
                    ) {
                        var input = term
                        var at = depth
                        fun transfer(flow: EffectRegionResult, check: (LymTerm, Int) -> Unit) {
                            val (rest, leaves) = cleanupArms(input, flow.weaken(at - depth), at)
                            at++
                            check(leaves.body, at)
                            input = rest.body
                        }
                        source.loopBack?.let { restricted ->
                            transfer(source.split(source.withoutLoopBack.type, restricted)) { back, depth ->
                                if (restoresBack != null) restoresBack(back, depth)
                                else recordDone(back, loopBackValue(back, resumed.weaken(depth), scopeSize + depth, bound(0)))
                            }
                        }
                        val loopless = source.withoutLoop
                        source.loopExit?.let { transfer(source.split(loopless.type, it), leavesLoop) }
                        loopless.exceptional?.let { transfer(source.split(loopless.successful.type, it), exceptional) }
                        if (loopless.outward == null) normal(input, at)
                        else {
                            val (success, transfer) = cleanupArms(input, loopless.successful.weaken(at - depth), at)
                            normal(success.body, at + 1)
                            returned(transfer.body, at + 1)
                        }
                    }
                    fun restoredFailure(value: LymTerm): EffectProofStep.Exit = EffectProofStep.Exit(value, raised = true,
                        cleanupTransfer = if (!packetsFailure)
                            savedCleanup(CleanupRoute.RAISE, emptyList(), value) else null,
                        cleanupRestoration = CheckedCleanupRestoration(cleanupTarget, CleanupRoute.RAISE, emptyMap(), null))
                    fun restoredRoute(
                        term: LymTerm, depth: Int, route: CleanupRoute, payload: LymTerm, cleaned: LymTerm,
                        pending: LymTerm? = null,
                    ) {
                        val target = resumed.weaken(depth)
                        val guard = pending?.let { breakGuard(depth, it) }
                        val indexed = breakCertificate?.weaken(depth)
                        val restoredBack = backCertificate?.weaken(depth)
                        fun innerCompletion(): LymTerm =
                            indexed?.completed(checkNotNull(guard), cleaned, argumentAccessor) ?: cleaned
                        fun updatedLocals(): List<LymTerm> {
                            val inner = innerCompletion()
                            val completed = restoredBack?.completed(inner, argumentAccessor) ?: inner
                            return checkNotNull(cleanupPacket).unpack(completed, argumentAccessor, depth)
                                .drop(1).mapIndexed { slot, value -> preserved[slot]?.let { bound(scopeSize + depth - 1 - it) } ?: value }
                        }
                        fun restoration(values: List<LymTerm>, slots: List<Int>, saved: LymTerm? = null): CheckedCleanupRestoration {
                            check(values.size == slots.size)
                            val actual = buildMap {
                                for ((index, value) in values.withIndex()) {
                                    val slot = slots[index]
                                    val original = preserved[slot]?.let { bound(scopeSize + depth - 1 - it) }
                                    if (value != original) put(value, slot)
                                }
                            }
                            return CheckedCleanupRestoration(cleanupTarget, route, actual, saved)
                        }
                        proofPoints[term] = when (route) {
                            CleanupRoute.NORMAL, CleanupRoute.RETURN -> {
                                val transferred = route == CleanupRoute.RETURN
                                val value = (if (transferred) returned else ordinary).unpack(payload, argumentAccessor, depth).first()
                                val updates = updatedLocals()
                                val slots = if (transferred) restoreSlots else state.indices.toList()
                                val locals = if (transferred) slots.map(updates::get) else updates
                                val fields = listOf(value) + locals
                                val packet = when {
                                    transferred -> EffectValuePacket(returnedStateAt(scopeSize)).prepend(returnValueType, functionResultSort)
                                        .pack(fields, depth)
                                    protectedResult != null -> ordinary.pack(fields, depth)
                                    else -> value
                                }
                                EffectProofStep.Exit(savedValue(term, depth, transferred, packet), raised = false,
                                    sourceJoinTransfer = joinTarget?.takeUnless { transferred }?.let { CheckedJoinTransfer(it, fields) },
                                    cleanupTransfer = if (transferred) savedCleanup(route, locals, value)
                                        else completionAtBlock.cleanupTransfer?.takeIf { joinTarget == null }?.invoke(value, locals),
                                    cleanupRestoration = restoration(locals, slots, value))
                            }
                            CleanupRoute.CONTINUE -> {
                                val types = backStateAt(scopeSize + depth) ?: reject("cleanup restores an unchecked loop back edge")
                                val packet = restoredBack?.resume(innerCompletion(), argumentAccessor, workUniverse) ?: run {
                                    val slots = backSlots.map(updatedLocals()::get)
                                    checkPreserved(slots, transfers.preservedBack, scopeSize + depth)
                                    EffectCallOperands.pack(types, slots)
                                }
                                val value = loopBackValue(term, target, scopeSize + depth, packet)
                                val back = restoredBack?.back?.atUniverse(workUniverse)
                                val refined = back?.decreasingState?.let { operands(packet, it.constructor, 4)[2] } ?: packet
                                val carried = back?.invariantState?.let { operands(refined, it.constructor, 4)[2] } ?: refined
                                val locals = packets.packetValues(carried, types)
                                val restoredEdge = if (resumingIteration != null && pendingBackState == null)
                                    CheckedLoopEdge.Back(locals, refined.takeIf { target is EffectIterationResult }) else null
                                val progress = restoredProgress?.let { checked ->
                                    val back = checkNotNull(checked.loop.backProgress)
                                    if (back.cursor(types, locals::get) != checked.cursor.weaken(depth)) {
                                        reject("cleanup changes the actual restored cursor")
                                    }
                                    checked.proof.weaken(depth)
                                }
                                EffectProofStep.Exit(value, raised = false, progress = progress, loopEdge = restoredEdge,
                                    cleanupTransfer = savedCleanup(route, locals), cleanupRestoration = restoration(locals, backSlots))
                            }
                            CleanupRoute.BREAK -> {
                                val types = leavingStateAt(scopeSize + depth) ?: reject("cleanup restores a loop exit outside its loop")
                                val packet = if (indexed == null) EffectCallOperands.pack(types, loopSlots.map(updatedLocals()::get))
                                else indexed.resumeBreak(checkNotNull(guard), cleaned, argumentAccessor)
                                val value = loopExitValue(term, target, scopeSize + depth, packet)
                                val carried = conclusionAt(scopeSize + depth)?.let { operands(packet, it.constructor, 4)[2] } ?: packet
                                val locals = packets.packetValues(carried, types)
                                val restoredEdge = resumingIteration?.let { CheckedLoopEdge.Leave(locals) }
                                EffectProofStep.Exit(value, raised = false, loopEdge = restoredEdge,
                                    cleanupTransfer = savedCleanup(route, locals), cleanupRestoration = restoration(locals, loopSlots))
                            }
                            CleanupRoute.FAILURE -> {
                                val type = failureCarrier(scopeSize + depth)
                                val error = failedPacket.unpack(payload, argumentAccessor, depth).first()
                                val locals = failureSlots.map(updatedLocals()::get)
                                checkFailure(term, target, scopeSize + depth, error, type, locals)
                                    .copy(cleanupRestoration = restoration(locals, failureSlots))
                            }
                            CleanupRoute.RAISE -> error("a raw exception has no saved state packet")
                        }
                    }
                    fun indexedRestore(term: LymTerm, depth: Int, saved: LymTerm, cleaned: LymTerm) {
                        fun computation(at: Int): LymTerm =
                            apply(coreHead(EffectCore.computation), staticTypes(scopeSize + at) + resumed.type.weaken(at))
                        fun completion(at: Int, pending: LymTerm): LymTerm = cleanupAt(at, pending).normal
                        fun constructor(at: Int, case: CapturedCallExit, value: LymTerm): LymTerm =
                            apply(coreHead(case.constructor), listOf(error(scopeSize + at), protectedType.weaken(at), value))
                        fun selection(
                            term: LymTerm, at: Int, head: LymTerm.Const, parameters: List<LymTerm>, subjectType: LymTerm,
                            subject: LymTerm, actualCleaned: LymTerm, cases: List<Pair<LName, LymTerm>>,
                            wrap: (Int, LymTerm) -> LymTerm,
                            construct: (Int, Int, LymTerm) -> LymTerm,
                            branch: (Int, LymTerm, Int, LymTerm) -> Unit,
                        ) {
                            val applied = term as? LymTerm.App ?: reject("restoring cleanup does not consume its actual completed reply")
                            if (applied.argument != actualCleaned) reject("restoring cleanup changes its actual completed reply")
                            val args = operands(applied.function, head, parameters.size + cases.size + 2)
                            val cleanedDomain = LymTerm.Lam(subjectType, completion(at + 1, wrap(at + 1, bound(0))))
                            val motive = LymTerm.Lam(subjectType, LymTerm.Pi(cleanedDomain.body, computation(at + 2)))
                            if (args.take(parameters.size + 1) != parameters + motive || args.last() != subject) {
                                reject("restoring cleanup changes its actual pending exit or completion family")
                            }
                            val arms = cases.mapIndexed { index, (case, domain) ->
                                val field = args[parameters.size + 1 + index] as? LymTerm.Lam
                                    ?: reject("restoring cleanup omits a pending exit payload binder")
                                if (field.domain != domain) reject("restoring cleanup changes a pending exit payload type")
                                val reply = field.body as? LymTerm.Lam ?: reject("restoring cleanup omits a completed reply binder")
                                val pendingAtReply = construct(index, at + 1, bound(0))
                                if (reply.domain != completion(at + 1, pendingAtReply)) {
                                    reject("restoring cleanup changes which pending exit indexes the completed reply")
                                }
                                branch(index, reply.body, at + 2, pendingAtReply.weaken(1))
                                case to EffectProofArm.Core(field, 1)
                            }.toMap()
                            proofPoints[term] = EffectProofStep.Selection(head to (args + actualCleaned), subject, arms,
                                appliedArgument = EffectSelectionArgument(actualCleaned, cleanedDomain))
                        }
                        fun walk(
                            term: LymTerm, at: Int, flow: EffectRegionResult, value: LymTerm,
                            wrap: (Int, LymTerm) -> LymTerm,
                        ) {
                            val route: CleanupRoute
                            val rest: EffectRegionResult?
                            val binary: EffectRegionResult
                            when {
                                flow.loopBack != null -> {
                                    route = CleanupRoute.CONTINUE
                                    rest = flow.withoutLoopBack
                                    binary = flow.split(rest.type, flow.loopBack)
                                }
                                flow.loopExit != null -> {
                                    route = CleanupRoute.BREAK
                                    rest = flow.withoutLoop
                                    binary = flow.split(rest.type, flow.loopExit)
                                }
                                flow.exceptional != null -> {
                                    route = CleanupRoute.FAILURE
                                    rest = flow.successful
                                    binary = flow.split(rest.type, flow.exceptional)
                                }
                                flow.outward != null -> {
                                    route = CleanupRoute.RETURN
                                    rest = null
                                    binary = flow
                                }
                                else -> {
                                    restoredRoute(term, at, CleanupRoute.NORMAL, value, bound(0), wrap(at, value))
                                    return
                                }
                            }
                            val family = EffectRegionResult.family
                            selection(term, at, lexicalRecursor, listOf(binary.normal, checkNotNull(binary.outward)), binary.type,
                                value, bound(0), listOf(family.child("next") to binary.normal, family.child("exit") to checkNotNull(binary.outward)),
                                wrap,
                                construct = { case, inner, payload ->
                                    val choice = binary.weaken(inner - at)
                                    wrap(inner, if (case == 0) choice.normal(payload) else choice.transfer(payload))
                                }) { case, arm, inner, actualPending ->
                                if (case == 0 && rest != null) {
                                    walk(arm, inner, rest.weaken(inner - at), bound(1)) { deeper, next ->
                                        wrap(deeper, binary.weaken(deeper - at).normal(next))
                                    }
                                } else restoredRoute(arm, inner, if (case == 0) CleanupRoute.NORMAL else route,
                                    bound(1), bound(0), actualPending)
                            }
                        }
                        val error = error(scopeSize + depth)
                        val success = protectedType.weaken(depth)
                        selection(term, depth, exitRecursor, listOf(error, success), exitType.weaken(depth), saved,
                            cleaned, listOf(CapturedCallExit.Returned.constructor to success, CapturedCallExit.Raised.constructor to error),
                            wrap = { _, value -> value },
                            construct = { case, at, value ->
                                constructor(at, if (case == 0) CapturedCallExit.Returned else CapturedCallExit.Raised, value)
                            }) { case, arm, at, _ ->
                            if (case == 0) {
                                walk(arm, at, protectedFlow.weaken(at), bound(1)) { deeper, value ->
                                    constructor(deeper, CapturedCallExit.Returned, value)
                                }
                            } else {
                                if (operands(arm, coreHead(EffectCore.raise), 4) != staticTypes(scopeSize + at) + resumed.type.weaken(at) + bound(1)) {
                                    reject("cleanup changes the actual pending exception")
                                }
                                proofPoints[arm] = restoredFailure(bound(1))
                            }
                        }
                    }
                    fun restore(term: LymTerm, depth: Int, saved: LymTerm, cleaned: LymTerm) {
                        if (!restores) {
                            recordDone(term, savedValue(term, depth, transfer = false))
                            return
                        }
                        if (breakCertificate != null) {
                            indexedRestore(term, depth, saved, cleaned)
                            return
                        }
                        val target = resumed.weaken(depth)
                        val source = protectedFlow.weaken(depth)
                        val types = staticTypes(scopeSize + depth)
                        if (state.isEmpty() && source == target) {
                            if (operands(term, coreHead(EffectCore.restoreCallValue), 4) != types + target.type + saved) {
                                reject("cleanup changes the actual resumed exit")
                            }
                            val outer = CleanupRoute.entries.mapNotNull { route -> cleanupCapture(route)?.let { route to it } }.toMap()
                            forwarded = CheckedCleanupForwarding(joinTarget, outer)
                            return
                        }
                        val (ok, failed) = pendingArms(term, depth, source.type, target.type, saved)
                        proofPoints[failed.body] = restoredFailure(bound(0))
                        recordExitDispatch(term, saved, ok, failed)
                        fun route(kind: CleanupRoute): (LymTerm, Int) -> Unit = { arm, at ->
                            restoredRoute(arm, at, kind, bound(0), cleaned.weaken(at - depth))
                        }
                        dispatch(ok.body, protectedFlow.weaken(depth + 1), depth + 1, route(CleanupRoute.NORMAL),
                            route(CleanupRoute.RETURN), route(CleanupRoute.BREAK), route(CleanupRoute.CONTINUE), route(CleanupRoute.FAILURE))
                    }
                    dispatch(completed.body, pendingCleanup.weaken(1), 2,
                        { normal, at -> restore(normal, at, bound(at - 1), bound(0)) },
                        { replaces, at -> recordDone(replaces, savedValue(replaces, at, transfer = true)) },
                        { leaves, at -> recordDone(leaves, loopExitValue(leaves, resumed.weaken(at), scopeSize + at, bound(0))) }) { failed, at ->
                        val target = resumed.weaken(at)
                        if (target.exceptional != pendingCleanup.exceptional?.weaken(at - 1)) {
                            reject("cleanup changes the replacement exception or carried state")
                        }
                        val value = target.failure(bound(0))
                        if (operands(failed, coreHead(EffectCore.done), 4) != staticTypes(scopeSize + at) + target.type + value) {
                            reject("cleanup changes the replacement exception or carried state")
                        }
                        recordDone(failed, value)
                    }
                    // This body captures non-local transfers. Its normal exit does not complete the finalizer.
                    val protectedOrigins = transfers.failureOrigins?.takeIf { restores && protectedExits.mayEscape }
                        ?.let { ReachedExceptionOrigins() }
                    val destination = TransferState(state, scopeSize)
                    val locals = destination.takeIf { state.isNotEmpty() }
                    val capturedTransfers = RegionTransfers(
                        returnedState = locals, failedState = locals.takeIf { capturesFailure != null },
                        lexicalFailure = lexicalFailure.takeIf { capturesFailure != null },
                        leavingState = destination.takeIf { capturedLoop != null }, pendingBackState = destination.takeIf { capturedBack != null },
                        preservedBack = preserved.takeIf { capturedBack != null }.orEmpty(),
                        cleanupCapture = cleanupTarget, cleanupFailure = cleanupTarget, failureOrigins = protectedOrigins)
                    val protectedValues = protectedResult?.let { listOf(it) + state }.takeIf { state.isNotEmpty() }.orEmpty()
                    val protectedSorts = protectedSort?.let { listOf(it) + List(state.size) { level(1) } }
                    val protectedCompletion = RegionCompletion.Ordinary(protectedFlow, protectedValues, carriedSorts = protectedSorts,
                        cleanupTransfer = { value, locals -> CheckedCleanupTransfer.Saved(cleanupTarget, CleanupRoute.NORMAL, locals, value) })
                    checkRegion(end.protected.blocks, args[5], bindingsAt(scope),
                        protectedCompletion, capturedTransfers)
                    if (protectedOrigins != null) transfers.failureOrigins.include(protectedOrigins.signedOwner)
                    val completedValues = cleanupResult?.let { listOf(it.weaken(1)) + destination.at(scopeSize + 1) }
                        .takeIf { state.isNotEmpty() }.orEmpty()
                    val completedSorts = cleanupSort?.let { listOf(it) + List(state.size) { level(1) } }
                    val completionProof = breakCertificate?.weaken(1)?.let { CleanupCompletionProof.Exit(it, breakGuard(1, bound(0))) }
                        ?: backCertificate?.weaken(1)?.let { CleanupCompletionProof.Back(it) }
                    val completedCleanup: (LymTerm, List<LymTerm>) -> CheckedCleanupTransfer =
                        { _, locals -> CheckedCleanupTransfer.Completed(cleanupTarget, locals) }
                    val cleanupCompletion = completionProof?.let {
                        RegionCompletion.Cleanup(pendingCleanup, completedValues, it, preserved, completedCleanup)
                    } ?: RegionCompletion.Ordinary(pendingCleanup, completedValues, preserved, completedSorts, cleanupTransfer = completedCleanup)
                    val atPending = scope.extend(cleanup.nameHint, exitType)
                    val cleanupEntry = if (state.isEmpty()) {
                        if (breakCertificate == null && cleanup.body.usesOuterBinder(0)) {
                            reject("cleanup uses a pending exit with no SIR operand")
                        }
                        checkRegion(end.cleanup.blocks, cleanup.body,
                            bindingsAt(atPending, coreOnly = coreOnlySlots + scopeSize),
                            cleanupCompletion, transfers)
                        null
                    } else {
                        val (ok, failed) = pendingArms(cleanup.body, 1, protectedType.weaken(1), pendingCleanup.type, bound(0))
                        val call = ok.body as? LymTerm.App ?: reject("cleanup does not consume its actual local state")
                        val supplied = EffectCleanupOperands.savedState(protectedFlow.weaken(2), ordinary,
                            returned, statePacket, bound(0), argumentAccessor, failedPacket, addedBinders = 2)
                        if (call.argument != supplied) reject("cleanup entry changes the saved local state")
                        val atSaved = atPending.extend(ok.nameHint, ok.domain)
                        val stateType = statePacket.type.weaken(atSaved.size - scopeSize)
                        val unpacked = packets.unpackLambda(atSaved, call.function, destination.at(atSaved.size), stateType)
                        val packet = CheckedArmPacket.Projected(CapturedCallExit.Returned.constructor, unpacked, supplied, stateType)
                        recordExitDispatch(cleanup.body, bound(0), ok, failed, packet)
                        checkRegion(end.cleanup.blocks, unpacked.body,
                            bindingsAt(unpacked.context, coreOnly = coreOnlySlots + listOf(scopeSize, scopeSize + 1)),
                            cleanupCompletion.weaken(1 + state.size), transfers)
                        packet
                    }
                    if (checkedRegionCanReturn(end.protected.blocks) != (protectedResult != null) ||
                        checkedRegionCanReturn(end.cleanup.blocks) != (cleanupResult != null)) {
                        reject("cleanup changes whether a checked region can complete normally")
                    }
                    val step = EffectProofStep.Cleanup(protectedFlow, pendingCleanup, resumed, args[5], cleanup, pending,
                        discardsRawExit = state.isEmpty() && cleanupResult == null, cleanupFamily = cleanupFamily,
                        transition = CheckedCleanupTransition(cleanupTarget, cleanupEntry, forwarded))
                    if (bind == null) {
                        step
                    } else {
                        proofPoints[computation] = step
                        val next = bind[5] as? LymTerm.Lam ?: reject("cleanup has no checked normal continuation")
                        val reply = checkNotNull(protectedResult)
                        val entered = enterJoin(next, checkNotNull(joinResult), protectedValues.takeIf { it.isNotEmpty() },
                            reply, carriedSorts = protectedSorts, normalTarget = joinTarget)
                        EffectProofStep.Bind(resumed.type, computation, next, checkedJoin = entered.checked, replyFlow = resumed,
                            normalJoin = entered.normal)
                    }
                }
                is SirEffectTerminator.Request -> {
                    if (end.next.target != index + 1 || index == blocks.lastIndex) reject("invalid normal edge in block $index")
                    val requestScope = scope
                    val allocated = (end as? SirEffectTerminator.AllocateObject)?.let {
                        val type = specializeReply(it.nominalType, scopeSize)
                        val allocation = allocations[it] ?: allocationAt(scope, type)
                            ?: reject("no checked layout for '${it.owner}'")
                        if (allocation.nominalType != type || it.virtualFactories != allocation.virtualSlots.map { slot -> slot.factory.signature.name }) {
                            reject("allocation changes the checked instance or virtual slots of '${it.owner}'")
                        }
                        allocation
                    }
                    val constructorValues = (end as? SirEffectTerminator.AllocateObject)?.let { request ->
                        val layout = checkNotNull(allocated)
                        if (request.arguments.size != layout.argumentTypes.size) reject("allocation changes the constructor arity")
                        request.arguments.mapIndexed { position, operand ->
                            when (operand) {
                                is SirValue.Local -> localOperand(operand)
                                    ?: reject("invalid constructor argument ${position + 1} for '${request.owner}'")
                                is SirValue.Natural -> CorePrelude.natLiteral(operand.value)
                                is SirValue.Text -> CorePrelude.textLiteral(operand.value)
                                is SirValue.Constructor -> {
                                    val term = LymTerm.Const(operand.name, operand.universes)
                                    val message = "invalid constructor argument ${position + 1} for '${request.owner}'"
                                    if (operand.genericArguments.isNotEmpty() || operand.fields.isNotEmpty() ||
                                        term.maxUniverseParameterId >= 0) reject(message)
                                    checkReturnValue(operand, term, message)
                                    term
                                }
                                else -> reject("invalid constructor argument ${position + 1} for '${request.owner}'")
                            }
                        }
                    }
                    val virtualSlots = allocated?.virtualSlots.orEmpty()
                    if (virtualSlots.isNotEmpty() && workUniverse != level(0)) {
                        reject("allocation with virtual slots needs the registered layout at its work universe")
                    }
                    val originalInstance = allocated?.instantiate(checkNotNull(constructorValues), workUniverse)
                    var firstCreation: EffectProofStep.Bind? = null
                    val registrations = virtualSlots.mapIndexed { extra, slot ->
                        val capture = slot.capture(checkNotNull(originalInstance).metadata?.weaken(extra))
                        val (step, next) = checkFactoryBind(body, slot.factory, capture, result.weaken(extra), scope)
                        if (firstCreation == null) firstCreation = step else proofPoints[body] = step
                        coreOnlySlots.add(scope.size)
                        scope = scope.extend(next.nameHint, next.domain)
                        body = next.body
                        checkNotNull(step.methodCreation)
                    }
                    val requestScopeSize = scope.size
                    val instance = if (virtualSlots.isEmpty()) originalInstance else checkNotNull(allocated)
                        .instantiate(checkNotNull(constructorValues).map { it.weaken(virtualSlots.size) }, workUniverse)
                    val handles = virtualSlots.indices.reversed().map(::bound)
                    val descriptor = if (virtualSlots.isEmpty()) instance?.descriptor else {
                        checkNotNull(instance).withVirtualSlots(system(requestScopeSize), handles, argumentAccessor)
                    }
                    val requestPoint = body
                    val perform = operands(body, coreHead(EffectCore.perform), 6)
                    val request = perform[4]
                    var requestedField: EffectProofField? = null
                    var requestedProjection: EffectProofProjection? = null
                    var allocatedContents: Pair<LymTerm, LymTerm>? = null
                    val checkedRequest: CheckedHeapRequest
                    val nextReply = when (end) {
                        is SirEffectTerminator.IndexedRequest -> {
                            val receiver = localOperand(end.receiver) ?: reject("invalid indexed receiver")
                            val receiverType = kernel.whnf(scope, kernel.infer(scope, receiver))
                            val indexed = indexedAt(scope, receiverType) ?: reject("receiver needs a checked indexed layout")
                            if (!indexed.storageUniverse.leq(workUniverse)) reject("indexed request changes the receiver's heap universe")
                            val write = end as? SirEffectTerminator.WriteIndexedSlot
                            val args = operands(request, coreHead(if (write == null) EffectCore.inspect else EffectCore.update),
                                if (write == null) 5 else 6)
                            val checkedReceiver = CheckedEffectValueType(scope, receiverType)
                            val projected = if (end is SirEffectTerminator.IndexedSlotRequest) {
                                val index = localOperand(end.index) ?: reject("invalid indexed slot operand")
                                val slot = indexedSlotAt(scope, receiverType) ?: reject("receiver needs a checked indexed slot")
                                checkedRequest = CheckedHeapRequest.IndexedSlot(checkedReceiver, CheckedEffectValueType(scope, slot.indexType))
                                slot.project(scope, workUniverse, system(scopeSize), receiver, index)
                            } else {
                                checkedRequest = CheckedHeapRequest.IndexedStorage(checkedReceiver, CheckedEffectValueType(scope, indexed.arrayType))
                                indexed.project(scope, workUniverse, system(scopeSize), receiver)
                            }
                            if (args.take(5) != projected.operands) reject("request changes the checked indexed receiver or slot")
                            if (write != null) checkValue(write.value, args[5], "indexed write changes its SIR operand")
                            requestedProjection = EffectProofProjection(args[1], args[2], projected.receiverAddress,
                                args[3], projected.path, args.getOrNull(5), projected.backing)
                            if (write == null) args[2] else unit
                        }
                        is SirEffectTerminator.FieldRequest -> {
                            val receiver = localOperand(end.receiver) ?: reject("invalid receiver for '${end.field.spelling}'")
                            val receiverType = kernel.whnf(scope, kernel.infer(scope, receiver))
                            val checkedReceiver = CheckedEffectValueType(scope, receiverType)
                            if (end is SirEffectTerminator.ArraySlotRequest) {
                                val slot = slotAt(scope, end.field, receiverType)
                                    ?: reject("array slot needs a checked array field")
                                if (!slot.storageUniverse.leq(workUniverse)) {
                                    reject("array slot changes the receiver's heap universe")
                                }
                                val index = localOperand(end.index) ?: reject("invalid array slot index operand")
                                val writing = end as? SirEffectTerminator.WriteArraySlot
                                val head = coreHead(if (writing == null) EffectCore.inspect else EffectCore.update)
                                val arguments = operands(request, head, if (writing == null) 5 else 6)
                                val expected = slot.project(scope, workUniverse, system(scopeSize), receiver, index)
                                if (arguments.take(5) != expected.operands) {
                                    reject("request changes the checked array receiver, field or slot")
                                }
                                if (writing != null) checkValue(writing.value, arguments[5], "slot write changes its SIR operand")
                                requestedProjection = EffectProofProjection(arguments[1], arguments[2], expected.receiverAddress,
                                    arguments[3], expected.path, arguments.getOrNull(5), expected.backing)
                                checkedRequest = CheckedHeapRequest.ArraySlot(checkedReceiver, CheckedEffectValueType(scope, slot.indexType))
                                if (writing == null) slot.elementType else unit
                            } else {
                                checkedRequest = CheckedHeapRequest.Field(checkedReceiver)
                                val markedRead = (end as? SirEffectTerminator.ReadField)?.observation
                                val field = fieldAt(scope, end.field, receiverType)
                                    ?: markedRead?.let { guardProjectionAt(scope, end.field, receiverType) }
                                    ?: reject("field '${end.field.spelling}' has no checked owner for this receiver type")
                                if (!field.storageUniverse.leq(workUniverse)) {
                                    reject("field '${end.field.spelling}' changes the receiver's heap universe")
                                }
                                val write = end as? SirEffectTerminator.WriteField
                                val operation = if (write != null) EffectCore.writeField else EffectCore.readField
                                val args = operands(request, coreHead(operation), if (write != null) 5 else 4)
                                if (args[0] != system(scopeSize) || args[1] != field.type || args[3] != field.key) {
                                    reject("request changes the checked system, field type or key of '${end.field.spelling}'")
                                }
                                if (args[2] != LymTerm.App(field.addressAccessor, receiver)) {
                                    reject("request changes the checked receiver or its nominal instance at '${end.field.spelling}'")
                                }
                                if (write != null) {
                                    val source = write.value
                                    if (source is SirValue.Local) checkEvaluatedLocal(source, args[4], "field write changes its SIR operand")
                                    else checkValue(source, args[4], "field write changes its SIR operand")
                                }
                                markedRead?.let { marked ->
                                    val target = marked.guard.target
                                    val layout = observationArguments(target)
                                        ?: reject("entry heap observation needs a signed observation path")
                                    val entrance = observationEntrance ?: ObservedCallEntrance(target, layout).also { observedCall = it }
                                    val requirement = marked.guard.requirementIndex
                                    if (entrance.target != target ||
                                        guardEntrance != null && (guardEntrance.target.callee != target ||
                                            requirement <= guardEntrance.requirementIndex)) {
                                        reject("entry heap observation belongs to a different call or an earlier precondition")
                                    }
                                    val path = layout.entryObservations.getOrNull(marked.position)?.projection
                                    if (path != SirHeapProjection.Field(end.field)) {
                                        reject("entry heap observation changes its signed field path")
                                    }
                                    if (entrance.readOrder.getOrNull(entrance.reads.size) != (marked.position to requirement)) {
                                        reject("entry heap observation repeats or changes its signed read order")
                                    }
                                    entrance.reads[marked.position] = CheckedEntryRead(requirement, receiver, scopeSize)
                                }
                                if (end is SirEffectTerminator.ReadField &&
                                    EffectCallbackType.shape(kernel.whnf(scope, field.type))?.errorType == noError) {
                                    val reached = fieldsBefore(index)(end.receiver, end.field)
                                    val binding = callbackInField(end.receiver, end.field, reached)
                                    val admission = if (initialFields && field.key !in writtenEntryFields && reached == null && binding == null) {
                                        val parameter = authoredParameter(receiver)
                                        val owner = callbackFieldOwnerAt(end.field.owner)
                                        if (parameter == null || owner == null) null
                                        else CheckedFieldCallbackAdmission(parameter, end.field, owner)
                                    } else null
                                    boundCallableSlots[scopeSize] = ReadCallback(end, binding, admission)
                                }
                                if (write != null) writtenEntryFields.add(field.key)
                                requestedField = EffectProofField(args[1], args[2], args[3], args.getOrNull(4))
                                if (reachedFieldValues != null) {
                                    reachedFieldValues[index] = if (write == null) ReachedFieldValue(bound(0), scopeSize + 1)
                                        else ReachedFieldValue(args[4], scopeSize)
                                }
                                if (write != null) unit else field.type
                            }
                        }
                        is SirEffectTerminator.AllocateObject -> {
                            val allocation = checkNotNull(allocated)
                            val actual = checkNotNull(instance)
                            val actualDescriptor = checkNotNull(descriptor)
                            val cellType = LymTerm.App(coreHead(EffectCore.objectValue), actualDescriptor)
                            val args = operands(request, coreHead(EffectCore.allocate), 4)
                            if (args.take(2) != listOf(system(requestScopeSize), cellType) ||
                                operands(args[2], coreHead(EffectCore.nominalOrigin), 1).single() != actualDescriptor) {
                                reject("allocation changes the checked system or descriptor for '${end.owner}'")
                            }
                            val contents = operands(args[3], coreHead(EffectCore.objectValue.child("intro")), 2)
                            allocatedContents = args[2] to args[3]
                            // The source instance precedes any hidden factory handles inserted for the allocation.
                            val instanceType = CheckedEffectValueType(requestScope, allocation.nominalType)
                            val indexed = indexedAt(scope, allocation.nominalType)
                            checkedRequest = if (indexed == null) CheckedHeapRequest.Allocation(instanceType)
                                else CheckedHeapRequest.IndexedStorage(instanceType, CheckedEffectValueType(scope, indexed.arrayType))
                            if (contents[0] != actualDescriptor) reject("allocation changes the descriptor of its object body")
                            if (allocation.stableInitializer == null && virtualSlots.isEmpty()) {
                                val values = operands(contents[1], allocation.bodyConstructor, end.arguments.size)
                                for ((position, operand) in end.arguments.withIndex()) {
                                    val message = "allocation changes constructor argument ${position + 1} for '${end.owner}'"
                                    if (operand is SirValue.Constructor) {
                                        if (values[position] != checkNotNull(constructorValues)[position]) reject(message)
                                    } else checkValue(operand, values[position], message)
                                }
                            } else if (contents[1] != actual.body) {
                                reject("allocation changes the body computed from constructor arguments for '${end.owner}'")
                            }
                            LymTerm.App(LymTerm.App(reference, system(requestScopeSize)), cellType)
                        }
                    }
                    if (perform.take(4) != staticTypes(requestScopeSize) + nextReply + result.weaken(virtualSlots.size)) {
                        reject("request changes the computation's system, error, reply or result type")
                    }
                    val next = perform[5] as? LymTerm.Lam ?: reject("request has no checked reply continuation")
                    if (publication != null) {
                        val written = requestedField?.written ?: requestedProjection?.written
                        if (written != null) {
                            val target = when (end) {
                                is SirEffectTerminator.FieldRequest -> end.receiver
                                is SirEffectTerminator.IndexedRequest -> end.receiver
                                is SirEffectTerminator.AllocateObject -> reject("allocation cannot write an existing location")
                            }
                            val receiver = availableOperand(target) ?: reject("missing write receiver")
                            if (sourceSlot(receiver) !in checkNotNull(localAllocations)) {
                                val channel = if (requestedProjection == null) "a field write" else "an indexed write"
                                publication.expose(scope, kernel.infer(scope, written), channel)
                            }
                        }
                    }
                    if (next.domain != nextReply) reject("request continuation changes the reply type")
                    body = next.body
                    // The SIR exposes the source reference, while the actual Core reply stays local to the allocation.
                    replyType = allocated?.nominalType ?: nextReply
                    scope = scope.extend(next.nameHint, next.domain)
                    var allocation: EffectProofAllocation? = null
                    var sourceReference: LymTerm.Let? = null
                    if (allocated != null) {
                        val actual = checkNotNull(instance)
                        val binding = body as? LymTerm.Let ?: reject("allocation reply needs its source reference binding")
                        val actualDescriptor = checkNotNull(descriptor)
                        val cellType = LymTerm.App(coreHead(EffectCore.objectValue), actualDescriptor)
                        val receiver = listOf(system(scope.size), cellType.weaken(1), bound(0))
                            .fold(allocated.replyAddressAt(workUniverse) as LymTerm, LymTerm::App)
                        if (binding.type != allocated.nominalType.weaken(virtualSlots.size + 1) ||
                            binding.value != actual.referenceAt(receiver, addedBinders = 1)) {
                            reject("source reference does not use this allocation reply")
                        }
                        val slots = registrations.mapIndexed { index, creation ->
                            EffectProofVirtualSlot(virtualSlots[index].key, creation.target, handles[index])
                        }
                        val (origin, value) = checkNotNull(allocatedContents)
                        allocation = EffectProofAllocation(actualDescriptor, cellType, origin, value,
                            actual.separatedLayout.takeIf { slots.isEmpty() }, LymTerm.Lam(nextReply, receiver), slots)
                        if (needsEntryFields) {
                            val authored = (end as SirEffectTerminator.AllocateObject).arguments
                            val callbacks = buildMap {
                                for ((parameter, operand) in allocated.parameters.zip(authored)) {
                                    if (parameter.storage != NominalStorage.MUTABLE || operand !is SirValue.Local) continue
                                    carriedCallback(callableAt(coreSlot(operand.index)))?.let { put(parameter.spelling, it) }
                                }
                            }
                            if (callbacks.isNotEmpty()) initializedCallbacks[scope.size] = callbacks
                        }
                        hiddenSlots.add(scope.size - 1)
                        sourceReference = binding
                        localAllocations?.add(scope.size)
                        body = binding.body
                        scope = scope.extend(binding.nameHint, binding.type)
                    }
                    recordRequest(end, checkedRequest)
                    val step = EffectProofStep.Request(nextReply, request, next, requestedField, allocation,
                        projection = requestedProjection, destination = CheckedRequestDestination(body, sourceReference))
                    if (firstCreation != null) proofPoints[requestPoint] = step
                    firstCreation ?: step
                }
            }
            proofPoints[programPoint] = checkedStep
            if (block.end !is SirEffectTerminator.Evaluate && block.end !is SirEffectTerminator.ReadField &&
                block.end !is SirEffectTerminator.WriteField) initialFields = false
        }
        if (observedCall?.consumed == false) reject("entry heap observations do not reach their checked call")
    }
    val entryFields = sir.arguments.entryFields(firstLexicalValue, firstAuthoredValueSlot, context.size)
    checkRegion(sir.blocks, body, RegionBindings(context, erasedEntrySlots, reachedFields = entryFields),
        RegionCompletion.Ordinary(EffectRegionResult(workerResult, workUniverse = workUniverse)))
    val checkedValues = CheckedEffectValues(java.util.Map.copyOf(checkedPureCalls), java.util.Map.copyOf(callbackViews),
        applications.mapValues { java.util.List.copyOf(it.value) },
        java.util.Map.copyOf(decisions), openReplies.freezeOccurrences(), openFinalizerReplies.freezeOccurrences(),
        openStates.freezeOccurrences(), matches.freezeOccurrences(),
        constructions.mapValues { java.util.List.copyOf(it.value) }, projections.freezeOccurrences(),
        Collections.unmodifiableMap(stableFields), Collections.unmodifiableMap(nominalUpcasts),
        lambdas.freezeOccurrences(), observationUses.erased())
    return CheckedEffectBody(context, body, checkedArguments, workerResult, workUniverse, java.util.List.copyOf(typeSlots),
        Collections.unmodifiableMap(registeredCalls), Collections.unmodifiableMap(recursiveSlots),
        Collections.unmodifiableMap(factorySlots), calls.finish(boundSignatures, checkedCallbacks, callbackAdapters), checkedValues,
        Collections.unmodifiableMap(requests),
        CheckedEffectPoints(proofPoints, body, context.size, recursiveIterations, proofDirectives,
            staticFacts.apply { values.removeIf { it.isEmpty() } }),
        partialLoops.map { it.worker to it.definition }, Collections.unmodifiableMap(runtimeGuardEliminations),
        Collections.unmodifiableMap(staticCallApplications), Collections.unmodifiableSet(failureViewReferences),
        Collections.unmodifiableMap(callbackSlots),
        Collections.unmodifiableMap(callbackAdapterSlots), Collections.unmodifiableMap(callbackAdapterOrigins),
        CheckedExceptionSites(raisedTypes, exceptionBinders, exceptionAliases))
}

private fun <K : Any, V : Any> IdentityHashMap<K, MutableList<V>>.freezeOccurrences(): Map<K, List<V>> =
    Collections.unmodifiableMap(IdentityHashMap<K, List<V>>(size).also { checked ->
        forEach { (site, occurrences) -> checked[site] = java.util.List.copyOf(occurrences) }
    })

/** Use only after the region checker has matched all of these exits to Core. */
private fun checkedRegionCanReturn(blocks: List<SirEffectBlock>): Boolean = when (val end = blocks.last().end) {
    is SirEffectTerminator.Return, SirEffectTerminator.ReturnUnit -> true
    is SirEffectTerminator.Selection -> checkedRegionCanReturn(end.whenTrue.blocks) || checkedRegionCanReturn(end.whenFalse.blocks)
    is SirEffectTerminator.Match -> end.cases.any { checkedRegionCanReturn(it.region.blocks) }
    is SirEffectTerminator.MatchException -> checkedRegionCanReturn(end.matched.blocks) || checkedRegionCanReturn(end.unmatched.blocks)
    is SirEffectTerminator.UpcastException -> checkedRegionCanReturn(end.body.blocks)
    is SirEffectTerminator.Handling -> checkedRegionCanReturn(end.protected.blocks) || checkedRegionCanReturn(end.handler.blocks)
    else -> false
}
