package lymc.installation

import java.util.Collections
import java.util.IdentityHashMap
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.usesOuterBinder
import lymc.core.sameStructure
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.AdaptedEffectCallback
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCore
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectIterationResult
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectRegionOutput
import lymc.sir.EffectRegionResult
import lymc.sir.EffectValueRefinement
import lymc.sir.NominalAllocationTerms
import lymc.sir.RuntimeGuardSite
import lymc.sir.SirEffectTerminator
import lymc.sir.VirtualEffectCall

/** Operands of the existing Core step, retained when source correspondence checks it. */
internal sealed interface EffectProofStep {
    data class Exit(
        val value: LymTerm, val raised: Boolean, val progress: LymTerm? = null,
        val loopEdge: CheckedLoopEdge? = null,
        val sourceJoinTransfer: CheckedJoinTransfer? = null,
        val cleanupTransfer: CheckedCleanupTransfer? = null,
        val cleanupRestoration: CheckedCleanupRestoration? = null,
    ) : EffectProofStep

    data class Request(
        val reply: LymTerm, val operation: LymTerm, val next: LymTerm, val field: EffectProofField?,
        val allocation: EffectProofAllocation? = null,
        val virtualBinding: EffectProofVirtualBinding? = null,
        val projection: EffectProofProjection? = null,
        val destination: CheckedRequestDestination? = null,
    ) : EffectProofStep

    data class Bind(
        val reply: LymTerm, val first: LymTerm, val next: LymTerm,
        val returned: LymTerm? = null, val invocation: EffectProofInvocation? = null,
        val loop: EffectProofLoop? = null, val methodCreation: EffectProofMethodCreation? = null,
        val checkedJoin: CheckedEffectJoin? = null,
        val capturedInvocation: EffectCapturedInvocation? = null, val replyFlow: EffectRegionOutput? = null,
        val virtualCall: EffectProofVirtualCall? = null,
        val callbackCreation: EffectProofCallbackCreation? = null,
        val callbackAdaptation: EffectProofCallbackAdaptation? = null,
        val unreachableHandler: SirEffectTerminator.Handling? = null,
        val observedDone: CheckedObservedDone? = null,
        val normalJoin: CheckedNormalJoin? = null,
        val staticCall: CheckedStaticEffectCall? = null,
    ) : EffectProofStep

    data class Handle(val first: LymTerm, val handler: LymTerm) : EffectProofStep

    data class Cleanup(
        // The cleanup flow is scoped under the pending exit of cleanupFamily.
        val protectedFlow: EffectRegionResult, val cleanupFlow: EffectRegionResult, val resumedFlow: EffectRegionOutput,
        val first: LymTerm, val cleanup: LymTerm.Lam, val resume: LymTerm.Lam,
        val discardsRawExit: Boolean,
        val cleanupFamily: LymTerm.Lam,
        val transition: CheckedCleanupTransition,
    ) : EffectProofStep {
        val protectedType: LymTerm get() = protectedFlow.type

        fun cleanupTypeAt(pending: LymTerm, addedBinders: Int = 0): LymTerm =
            instantiateCleanupFamily(cleanupFamily, pending, addedBinders)

    }

    sealed interface Elimination : EffectProofStep {
        val application: Pair<LymTerm.Const, List<LymTerm>>
    }

    data class Selection(
        override val application: Pair<LymTerm.Const, List<LymTerm>>,
        val subject: LymTerm,
        val arms: Map<LName, EffectProofArm>,
        val packet: CheckedArmPacket? = null,
        val observedSubjectSort: CoreLevel? = null,
        /** The result indexed by the selected constructor, while the evaluated subject remains in scope. */
        val observedResultType: LymTerm? = null,
        val appliedArgument: EffectSelectionArgument? = null,
        val runtimeGuard: RuntimeGuardSite? = null,
        /** Rechecked functions from the omitted constructors' fields and index premises to False. */
        val indexExclusions: Map<LName, LymTerm> = emptyMap(),
    ) : Elimination {
        val observesSubject: Boolean get() = observedSubjectSort != null
    }

    data class Other(override val application: Pair<LymTerm.Const, List<LymTerm>>) : Elimination
}

internal fun instantiateCleanupFamily(family: LymTerm.Lam, pending: LymTerm, addedBinders: Int = 0): LymTerm =
    (family.weaken(addedBinders) as LymTerm.Lam).body.instantiateArguments(listOf(pending))

/** A checked function-valued elimination applied to an argument indexed by its subject. */
internal data class EffectSelectionArgument(val value: LymTerm, val family: LymTerm.Lam)

internal sealed interface EffectProofArm {
    val fieldCount: Int

    class Checked(val context: CoreContext, val body: LymTerm, val binders: List<Binder>) : EffectProofArm {
        override val fieldCount = binders.count { it == Binder.Field }
    }

    /** A Core dispatch introduced by packet encoding, with no authored branch. */
    class Core(val lambda: LymTerm, override val fieldCount: Int) : EffectProofArm

    sealed interface Binder {
        data object Field : Binder
        data object UnusedCoreBinder : Binder
        data class ObservedSubject(val witness: LymTerm) : Binder
    }
}

internal sealed interface CheckedEffectJoin {
    class Direct(val domain: LymTerm, val body: LymTerm) : CheckedEffectJoin
    class Packed(val domain: LymTerm, val lambda: CheckedPacketLambda) : CheckedEffectJoin
}

/** The next source point reached by the actual Core reply. Allocations introduce one source reference. */
internal class CheckedRequestDestination(val point: LymTerm, val sourceReference: LymTerm.Let? = null)

/** Exact constructor operands and curried continuation of an observed evaluation. */
internal data class CheckedObservedDone(
    val data: LymTerm, val predicate: LymTerm, val value: LymTerm, val witness: LymTerm, val continuation: LymTerm,
) {
    val fields: List<LymTerm> get() = listOf(value, witness)

    fun matches(packet: LymTerm): Boolean = packet.constantApplication()?.let { (head, operands) ->
        head == EffectValueRefinement.intro && operands == listOf(data, predicate, value, witness)
    } == true

    fun map(transform: (LymTerm) -> LymTerm): CheckedObservedDone = CheckedObservedDone(
        transform(data), transform(predicate), transform(value), transform(witness), transform(continuation),
    )
}

/** The actual joined receiver and the checked virtual slots used on it in the continuation. */
internal data class CheckedVirtualJoin(val receiver: LymTerm.Lam, val slots: List<VirtualEffectCall>) {
    fun map(transform: (LymTerm) -> LymTerm): CheckedVirtualJoin = copy(receiver = transform(receiver) as LymTerm.Lam)
}

/** Projections of the actual loop header and normal reply that need virtual-slot receipts. */
internal data class CheckedLoopVirtualReceivers(val header: List<CheckedVirtualJoin>, val exit: List<CheckedVirtualJoin>)

private class VirtualReceiverField(val index: Int, val type: LymTerm, val projection: LymTerm.Lam)

private class VirtualReceiverOperands {
    val value = linkedSetOf<VirtualReceiverField>()
    private val locals = mutableMapOf<Int, MutableSet<VirtualReceiverField>>()

    fun local(index: Int): Set<VirtualReceiverField> = locals[index].orEmpty()

    fun add(result: LymTerm?, carried: List<LymTerm>, origins: (LymTerm) -> Set<VirtualReceiverField>) {
        result?.let { value.addAll(origins(it)) }
        for ((index, operand) in carried.withIndex()) {
            val fields = origins(operand)
            if (fields.isNotEmpty()) locals.getOrPut(index, ::linkedSetOf).addAll(fields)
        }
    }
}

private class CleanupReceiverFlow(val carriesState: Boolean, val outerEntries: Set<VirtualReceiverField>) {
    val saved = mutableMapOf<CleanupRoute, VirtualReceiverOperands>()
    var completed: VirtualReceiverOperands? = null
    var entry = emptyList<VirtualReceiverField>()

    fun restored(transfer: CheckedCleanupRestoration): Map<LymTerm, Set<VirtualReceiverField>>? {
        val saved = saved[transfer.route] ?: return null
        val completed = completed ?: return null
        return buildMap {
            transfer.saved?.let { put(it, saved.value) }
            for ((operand, index) in transfer.updated) {
                put(operand, completed.local(index).flatMapTo(linkedSetOf()) { field ->
                    if (entry.getOrNull(field.index) === field) saved.local(field.index) else setOf(field)
                })
            }
        }
    }
}

private class JoinReceiverFlow(val visibleEntries: Set<VirtualReceiverField>) {
    val fields = mutableMapOf<Int, MutableSet<VirtualReceiverField>>()
}

/** A continuation name can denote several incoming receivers without identifying those receivers. */
private class VirtualReceiverOrigins(
    private val depth: Int, private val values: Map<LymTerm, Set<VirtualReceiverField>>,
    private val outer: VirtualReceiverOrigins? = null,
) {
    fun of(operand: LymTerm, atDepth: Int): Set<VirtualReceiverField> {
        var term = operand
        var scopeDepth = atDepth
        var current: VirtualReceiverOrigins? = this
        while (current != null) {
            term = term.withoutInnerBinders(scopeDepth - current.depth) ?: return emptySet()
            current.values[term]?.let { return it }
            scopeDepth = current.depth
            current = current.outer
        }
        return emptySet()
    }

    fun withFields(depth: Int, fields: Map<LymTerm, Set<VirtualReceiverField>>): VirtualReceiverOrigins =
        if (fields.isEmpty()) this else VirtualReceiverOrigins(depth, fields, this)
}

internal sealed interface CheckedArmPacket {
    val case: LName
    val lambda: CheckedPacketLambda

    data class Direct(override val case: LName, override val lambda: CheckedPacketLambda) : CheckedArmPacket

    data class Projected(
        override val case: LName, override val lambda: CheckedPacketLambda, val input: LymTerm, val type: LymTerm,
    ) : CheckedArmPacket
}

internal sealed interface EffectProofLoop {
    val state: LymTerm
    val initial: LymTerm
    val iteration: CheckedPacketLambda

    data class Measured(
        override val state: LymTerm, override val initial: LymTerm, override val iteration: CheckedPacketLambda,
        val measure: LymTerm, val step: LymTerm, val universe: CoreLevel,
        /** Each term is an abstraction over the actual checked loop-state packet. */
        val heapInvariant: CheckedProofHeapPredicate? = null,
    ) : EffectProofLoop

    data class Recursive(
        override val state: LymTerm, override val initial: LymTerm, override val iteration: CheckedPacketLambda,
        val ordinal: Int, val captures: List<LymTerm>, val hasBackEdge: Boolean,
        val accessibility: CheckedLoopAccessibility? = null,
        val universe: CoreLevel,
    ) : EffectProofLoop
}

internal data class CheckedLoopAccessibility(val relation: LymTerm, val initial: LymTerm)

/** Actual ordered fields on a checked transfer to the active lexical loop. */
internal sealed interface CheckedLoopEdge {
    val fields: List<LymTerm>

    data class Back(override val fields: List<LymTerm>, val iterationPacket: LymTerm?) : CheckedLoopEdge
    data class Leave(override val fields: List<LymTerm>) : CheckedLoopEdge

    fun map(transform: (LymTerm) -> LymTerm): CheckedLoopEdge = when (this) {
        is Back -> Back(fields.map(transform), iterationPacket?.let(transform))
        is Leave -> Leave(fields.map(transform))
    }
}

internal data class IterationMeasure(val state: LymTerm, val measure: LymTerm, val current: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm) = IterationMeasure(transform(state), transform(measure), transform(current))
}

internal sealed interface LoopIterationTransfer {
    data class Back(val next: LymTerm) : LoopIterationTransfer
    data class Normal(val reply: LymTerm) : LoopIterationTransfer
    data class Raised(val error: LymTerm) : LoopIterationTransfer
}

/** Use the checked packet at a direct back edge, or the actual result of a composed iteration. */
internal fun iterationTransfer(
    kernel: LymKernel, scope: CoreContext, step: EffectProofStep.Exit, measured: IterationMeasure? = null,
    accessor: (LName) -> LName = { it },
): LoopIterationTransfer {
    if (step.raised) return LoopIterationTransfer.Raised(step.value)
    (step.loopEdge as? CheckedLoopEdge.Back)?.iterationPacket?.let { return LoopIterationTransfer.Back(it) }
    val (constructor, operands) = kernel.whnf(scope, step.value).constantApplication()
        ?: throw CoreKernelException("an iteration needs a checked loop transfer")
    return when (constructor.name) {
        EffectRegionResult.family.child("next") -> {
            val payload = operands.last()
            val next = if (measured == null) payload else {
                val restriction = EffectLoopOperands.decreasing(measured.state, measured.measure, measured.current)
                EffectValueRefinement(measured.state, restriction, constructor.levels.first()).value(payload, accessor)
            }
            LoopIterationTransfer.Back(next)
        }
        EffectRegionResult.family.child("exit") -> LoopIterationTransfer.Normal(operands.last())
        else -> throw CoreKernelException("an iteration changes its checked loop transfer")
    }
}

internal data class EffectProofField(
    val type: LymTerm, val receiver: LymTerm, val key: LymTerm,
    /** A null value means a read. */
    val written: LymTerm?,
)

/** A checked typed projection whose raw path is the actual heap request's operand. */
internal data class EffectProofProjection(
    val cellType: LymTerm, val partType: LymTerm, val receiverAddress: LymTerm, val reference: LymTerm,
    val path: LymTerm, val written: LymTerm?,
    val backing: lymc.sir.IndexedBackingProjection? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm): EffectProofProjection = EffectProofProjection(
        transform(cellType), transform(partType), transform(receiverAddress), transform(reference), transform(path),
        written?.let(transform), backing?.map(transform))
}

/** Values from the actual checked packet and the type received on its source success edge. */
internal data class CheckedCallOperands(
    val arguments: EffectCallPacketArguments, val normalType: LymTerm, val outcomeCarrier: LymTerm.Const?,
) {
    fun map(transform: (LymTerm) -> LymTerm): CheckedCallOperands =
        copy(arguments = arguments.map(transform), normalType = transform(normalType))
}

/** Actual operand and target evidence at an invocation point. */
internal sealed interface EffectProofInvocation {
    val argument: LymTerm

    data class Named(
        /** The declared target is available at source points before any local Core reduction. */
        val instance: EffectCallInstance?, val code: LymTerm, val registeredName: LymTerm, override val argument: LymTerm,
        /** The authored values, indices and evidence from the independently checked packet. */
        val checked: CheckedCallOperands? = null,
    ) : EffectProofInvocation {
        val actualArguments: List<LymTerm> get() = checked?.arguments?.values.orEmpty()
    }

    data class Bound(
        val origin: SirEffectTerminator.BindMethod, val handle: LymTerm, override val argument: LymTerm,
        val receiver: LymTerm, val argumentType: LymTerm, val resultFamily: LymTerm, val checked: CheckedCallOperands,
    ) : EffectProofInvocation {
        val sourceArguments: List<LymTerm> get() = listOf(receiver) + checked.arguments.workerOperands
        val dataArguments: List<LymTerm> get() = listOf(receiver) + checked.arguments.values
    }

    data class Recursive(
        val target: LName, val handle: LymTerm, override val argument: LymTerm,
        val actualArguments: List<LymTerm> = emptyList(),
        val descent: CheckedRecursiveDescent? = null,
    ) : EffectProofInvocation

    data class Callback(
        val handle: LymTerm, override val argument: LymTerm, val parameter: Int? = null,
        val admittedTarget: EffectCallInstance? = null, val actualArguments: List<LymTerm> = emptyList(),
    ) : EffectProofInvocation
}

/** A recursive edge consumes a proof about this packet and the current invocation. */
internal data class CheckedRecursiveDescent(val child: LymTerm, val parent: LymTerm, val proof: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm) = CheckedRecursiveDescent(transform(child), transform(parent), transform(proof))
}

/** The original call under a capture, with its checked continuation on the enclosing bind. */
internal data class EffectCapturedInvocation(
    val reply: LymTerm, val call: LymTerm, val site: EffectProofInvocation,
)

internal enum class CapturedCallExit(val constructor: LName) {
    Returned(EffectCore.exit.child("ok")),
    Raised(EffectCore.exit.child("failed")),
}

/** A checked factory creates a handle from this ticket and capture. */
internal data class EffectProofMethodCreation(
    val target: LName, val ticket: LymTerm, val capture: LymTerm, val origin: SirEffectTerminator.BindMethod? = null,
)

/** A checked named callback factory captures the actual registered name. */
internal data class EffectProofCallbackCreation(
    val origin: SirEffectTerminator.BindFunction, val adapter: CheckedCallbackAdapter,
    val ticket: LymTerm, val capture: LymTerm, val capturedArguments: List<LymTerm>,
) {
    fun map(transform: (LymTerm) -> LymTerm): EffectProofCallbackCreation =
        copy(adapter = adapter.map(transform), ticket = transform(ticket), capture = transform(capture),
            capturedArguments = capturedArguments.map(transform))
}

/** A checked packet adapter captures the actual previously issued callback. */
internal data class EffectProofCallbackAdaptation(
    val origin: SirEffectTerminator.AdaptCallback, val adapter: AdaptedEffectCallback,
    val ticket: LymTerm, val actualHandle: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm): EffectProofCallbackAdaptation =
        copy(adapter = adapter.map(transform), ticket = transform(ticket), actualHandle = transform(actualHandle))
}

/** Actual Core operands of the checked adapter, in the same scope as its captured name. */
internal class CheckedCallbackAdapter(
    val factoryOperands: List<LymTerm>, val worker: LymTerm, val unpack: LymTerm, val shape: EffectCallbackType.Shape,
) {
    val signature: List<LymTerm> get() = listOf(shape.argumentType, shape.resultFamily)
    fun map(transform: (LymTerm) -> LymTerm): CheckedCallbackAdapter =
        CheckedCallbackAdapter(factoryOperands.map(transform), transform(worker), transform(unpack),
            checkNotNull(EffectCallbackType.shape(transform(shape.handleType()))))
}

/** Slot rows in the actual allocated descriptor, scoped at the allocation request. */
internal data class EffectProofVirtualSlot(val slot: LName, val target: LName, val handle: LymTerm) {
    fun declaredAt(
        world: LymTerm, heap: LymTerm, address: LymTerm, descriptor: LymTerm, allocation: LymTerm, handleType: LymTerm,
    ): LymTerm {
        val rank = listOf(level(0))
        val optionLevel = listOf(level(1))
        val rowType = LymTerm.Const(virtualClassView, rank)
        val key = CorePrelude.textLiteral(slot.value)
        val row = applyConstant(NominalAllocationTerms.virtualSlotView, rank, listOf(handleType, key, handle))
        val present = applyConstant(virtualSlotOption.child("some"), optionLevel, listOf(rowType, row))
        val option = applyConstant(virtualSlotOption, optionLevel, listOf(rowType))
        val equality = CorePrelude.eqRefl(option, present, sortLevel = level(2))
        return applyConstant(registeredVirtualSlotReply, rank,
            listOf(world, handleType, heap, address, descriptor, key, handle, allocation, equality))
    }
}

private val registeredVirtualSlotReply = LName("lym.program.semantics.registeredVirtualSlotReply")
private val virtualClassView = LName("lym.program.heap.ObjectClassView")
private val virtualSlotOption = LName("lym.core.Option")
internal val declaredVirtualSlotReferences = setOf(registeredVirtualSlotReply, virtualClassView, virtualSlotOption,
    virtualSlotOption.child("some"), NominalAllocationTerms.virtualSlotView, CorePrelude.EQ.child("refl"))

/** The actual allocation request, layout witness and projection from its raw reply to the source address. */
internal data class EffectProofAllocation(
    val descriptor: LymTerm, val cellType: LymTerm, val origin: LymTerm, val value: LymTerm, val layout: LymTerm?,
    val replyAddress: LymTerm.Lam, val slots: List<EffectProofVirtualSlot>,
)

/** A checked selection request for the actual receiver of a locally bound virtual method. */
internal data class EffectProofVirtualBinding(val call: VirtualEffectCall, val address: LymTerm)

/** The checked dispatch site and its actual address, authored argument packet and optional bound handle. */
internal data class EffectProofVirtualCall(
    val call: VirtualEffectCall, val address: LymTerm, val packet: LymTerm,
    val selectedHandle: LymTerm? = null,
)

/** Local Core views also cover terms obtained by proof-only beta reduction and case specialization. */
private fun effectProofStep(
    computation: LymTerm,
    reduceRequest: (LymTerm) -> LymTerm = { it },
): EffectProofStep? {
    val application = computation.constantApplication() ?: return null
    val (head, operands) = application
    val rank = head.levels.takeIf { it.size == 1 } ?: return EffectProofStep.Other(application)
    return when (head.name) {
        EffectCore.done, EffectCore.raise -> if (operands.size == 4) {
            EffectProofStep.Exit(operands[3], head.name == EffectCore.raise)
        } else null
        EffectCore.perform -> if (operands.size == 6) {
            val reply = operands[2]
            val operation = operands[4]
            val next = operands[5]
            val request = reduceRequest(operation).constantApplication()
            val field = request?.let { (kind, args) ->
                when {
                    kind == LymTerm.Const(EffectCore.readField, rank) && args.size == 4 ->
                        EffectProofField(args[1], args[2], args[3], null)
                    kind == LymTerm.Const(EffectCore.writeField, rank) && args.size == 5 ->
                        EffectProofField(args[1], args[2], args[3], args[4])
                    else -> null
                }
            }
            EffectProofStep.Request(reply, operation, next, field)
        } else null
        EffectCore.bind -> if (operands.size == 6) {
            val first = operands[4]
            val prefix = first.constantApplication()
            val returned = prefix?.takeIf { (op, args) ->
                op == LymTerm.Const(EffectCore.done, rank) && args.size == 4 && args.take(3) == operands.take(3)
            }?.second?.last()
            val call = prefix?.takeIf { (op, args) ->
                op == LymTerm.Const(EffectCore.callRegistered, rank) && args.size == 7
            }?.second?.let { EffectProofInvocation.Named(null, it[4], it[5], it[6]) }
            EffectProofStep.Bind(operands[2], first, operands[5], returned, call)
        } else null
        EffectCore.handle -> if (operands.size == 5) EffectProofStep.Handle(operands[3], operands[4]) else null
        else -> EffectProofStep.Other(application)
    }
}

internal data class CheckedStaticEffectCall(val worker: CheckedEffectPoints, val operands: List<LymTerm>)

/** Index only terms already paired with an accepted SIR point. No additional program representation is emitted. */
internal class CheckedEffectPoints(
    points: IdentityHashMap<LymTerm, EffectProofStep>,
    private val computation: LymTerm,
    private val sourceDepth: Int,
    recursiveIterations: Map<Int, EffectProofLoop.Recursive>,
    proofDirectives: IdentityHashMap<LymTerm, List<CheckedEffectProofDirective>> = IdentityHashMap(),
    staticFacts: IdentityHashMap<LymTerm, List<CheckedEffectStaticFact>> = IdentityHashMap(),
) {
    private val points = IdentityHashMap(points)
    private val recursiveIterations = recursiveIterations.toMap()
    private val proofDirectives = IdentityHashMap(proofDirectives)
    private val staticFacts = IdentityHashMap(staticFacts)

    val hasHeapProof: Boolean get() = proofDirectives.isNotEmpty() || hasHeapInvariant
    val hasFrozenReads: Boolean get() = proofDirectives.values.any { group ->
        group.any { it is CheckedEffectProofDirective.Freeze }
    }

    val onlyValueAssertions: Boolean get() = !hasHeapInvariant && proofDirectives.isNotEmpty() &&
        proofDirectives.values.all { group -> group.all {
            it is CheckedEffectProofDirective.Assert && it.invariant == null && it.predicate.inputs.isEmpty()
        } }

    val hasHeapInvariant: Boolean get() = points.values.any { step ->
        ((step as? EffectProofStep.Bind)?.loop as? EffectProofLoop.Measured)?.heapInvariant != null
    }

    val hasPackedFailureReply: Boolean
        get() = points.values.any { it is EffectProofStep.Bind && it.replyFlow?.exceptional != null }

    val hasProjectedRead: Boolean
        get() = points.values.any { step ->
            when (step) {
                is EffectProofStep.Request -> step.projection?.let { it.written == null } == true
                is EffectProofStep.Bind -> step.staticCall?.worker?.hasProjectedRead == true
                else -> false
            }
        }

    val hasNominalHeapRequests: Boolean
        get() = points.values.any { step ->
            when (step) {
                is EffectProofStep.Request -> step.allocation != null || step.field != null || step.projection != null
                is EffectProofStep.Bind -> step.staticCall?.worker?.hasNominalHeapRequests == true
                else -> false
            }
        }

    /** The caller traverses the actual operations. Local heap directives were already certified in the leaf. */
    fun forStaticCall(): CheckedEffectPoints = CheckedEffectPoints(points, computation, sourceDepth, recursiveIterations,
        staticFacts = staticFacts)

    private fun callEntry(arguments: List<LymTerm>): Focus {
        check(arguments.size == sourceDepth)
        return checkedFocus(computation, EffectPointScope.Values(arguments))
    }

    val accessibleLoops: List<Int> = recursiveIterations.values.filter { it.accessibility != null || !it.hasBackEdge }
        .map { it.ordinal }.sorted()

    val unreachableHandlers: Set<SirEffectTerminator.Handling>
        get() = Collections.newSetFromMap(IdentityHashMap<SirEffectTerminator.Handling, Boolean>()).apply {
            for (step in points.values) (step as? EffectProofStep.Bind)?.unreachableHandler?.let(::add)
        }

    fun entry(addedBinders: Int): EffectProofCode {
        val arguments = List(sourceDepth) { bound(sourceDepth - 1 - it + addedBinders) }
        return EffectProofCode(computation.weaken(addedBinders), checkedFocus(computation, EffectPointScope.Values(arguments)))
    }

    fun auxiliary(
        ordinal: Int, runner: LymTerm, first: LymTerm, prefix: List<LymTerm>, unpacked: List<LymTerm>,
    ): EffectProofCode {
        val loop = recursiveIterations[ordinal] ?: throw CoreKernelException("recursive loop lacks its checked iteration body")
        val iteration = loop.iteration
        val carried = iteration.projections.size
        val callDepth = iteration.context.size - carried
        val captures = loop.captures.size
        check(unpacked.size == captures + carried)
        val arguments = MutableList<LymTerm?>(iteration.context.size) { null }
        prefix.forEachIndexed { slot, value -> arguments[slot] = value }
        // The correspondence checked each capture against its original local slot.
        loop.captures.forEachIndexed { position, capture ->
            val slot = callDepth - 1 - (capture as LymTerm.BVar).index
            arguments[slot] = unpacked[position]
        }
        unpacked.drop(captures).forEachIndexed { position, value -> arguments[callDepth + position] = value }
        val omitted = arguments.indices.filter { arguments[it] == null }
        val unit = LymTerm.Const(CorePrelude.UNIT.child("unit"))
        val iterationFocus = checkedFocus(iteration.body, EffectPointScope.Values(arguments.map { it ?: unit }, omitted))
        return EffectProofCode(runner, checkedFirst = EffectProofCode(first, iterationFocus))
    }

    private fun checkedFocus(body: LymTerm, scope: EffectPointScope): Focus =
        focus(body, scope) ?: throw CoreKernelException("source region lacks its checked proof entry")

    private fun focus(body: LymTerm, scope: EffectPointScope): Focus? {
        if (body in points) return Focus(body, scope)
        if (body !is LymTerm.Let) return null
        val bindings = mutableListOf<LymTerm.Let>()
        var term: LymTerm = body
        while (term is LymTerm.Let && term !in points) {
            bindings.add(term)
            term = term.body
        }
        if (term !in points) return null
        val entered = bindings.fold(scope) { at, binding -> at.append(binding.type, at.term(binding.value)) }
        return Focus(term, entered)
    }

    private fun checkedPoint(term: LymTerm?): LymTerm? {
        var current = term
        while (current != null) {
            if (current in points) return current
            current = (current as? LymTerm.Let)?.body
        }
        return null
    }

    private fun EffectProofStep.Bind.continuationEntry(): LymTerm? = when (val join = checkedJoin) {
        is CheckedEffectJoin.Direct -> join.body
        is CheckedEffectJoin.Packed -> join.lambda.body
        null -> (next as? LymTerm.Lam)?.body
    }

    /** Visit computation entries already identified by correspondence, without descending into operands. */
    private fun checkedSuccessors(step: EffectProofStep): List<LymTerm> = buildList {
        fun enter(term: LymTerm?) {
            checkedPoint(term)?.let { add(it) }
        }
        when (step) {
            is EffectProofStep.Exit, is EffectProofStep.Other -> Unit
            is EffectProofStep.Request -> enter(step.destination?.point)
            is EffectProofStep.Bind -> {
                enter(step.first)
                // A recursive iteration belongs to a separately checked worker.
                enter((step.loop as? EffectProofLoop.Measured)?.iteration?.body)
                enter(step.continuationEntry())
            }
            is EffectProofStep.Handle -> {
                enter(step.first)
                enter((step.handler as? LymTerm.Lam)?.body)
            }
            is EffectProofStep.Cleanup -> {
                enter(step.first)
                enter(step.cleanup.body)
                enter((step.resume.body as? LymTerm.Lam)?.body)
            }
            is EffectProofStep.Selection -> for ((case, arm) in step.arms) {
                when (arm) {
                    is EffectProofArm.Checked -> enter(arm.body)
                    is EffectProofArm.Core -> {
                        val packet = step.packet?.takeIf { it.case == case }
                        if (packet != null) {
                            enter(packet.lambda.body)
                        } else {
                            var body: LymTerm? = arm.lambda
                            val binders = arm.fieldCount + if (step.appliedArgument != null) 1 else 0
                            repeat(binders) { body = (body as? LymTerm.Lam)?.body }
                            enter(body)
                        }
                    }
                }
            }
        }
    }

    private class BranchJoinSearch(val point: LymTerm, val remaining: Iterator<LymTerm>)

    private val joinedBranches = IdentityHashMap<LymTerm, Boolean>()
    private fun containsBranchJoin(entry: LymTerm?): Boolean {
        val root = checkedPoint(entry) ?: return false
        val pending = ArrayDeque<BranchJoinSearch>()
        fun visit(point: LymTerm): Boolean {
            joinedBranches[point]?.let { return it }
            val step = points.getValue(point)
            if (step is EffectProofStep.Bind && step.checkedJoin != null &&
                checkedPoint(step.first)?.let { points[it] } is EffectProofStep.Selection) {
                joinedBranches[point] = true
                return true
            }
            pending.addLast(BranchJoinSearch(point, checkedSuccessors(step).iterator()))
            return false
        }
        if (visit(root)) return true
        while (pending.isNotEmpty()) {
            val search = pending.last()
            if (!search.remaining.hasNext()) {
                joinedBranches[search.point] = false
                pending.removeLast()
            } else if (visit(search.remaining.next())) {
                for (active in pending) joinedBranches[active.point] = true
                return true
            }
        }
        return false
    }

    internal inner class Focus(private val original: LymTerm, private val scope: EffectPointScope) {
        private fun operand(source: LymTerm): LymTerm = scope.term(source)
        val step: EffectProofStep by lazy(LazyThreadSafetyMode.NONE) { points.getValue(original).map(::operand) }
        fun directives(): List<CheckedEffectProofDirective> = proofDirectives[original].orEmpty().map { it.map(::operand) }
        fun staticFacts(): List<CheckedEffectStaticFact> = staticFacts[original].orEmpty().map { it.map(::operand) }

        fun hasLaterBranchJoin(): Boolean =
            containsBranchJoin((points[original] as? EffectProofStep.Bind)?.continuationEntry())

        fun weaken(count: Int): Focus = if (count == 0) this else Focus(original, scope.weaken(count))

        fun specialize(transform: (LymTerm) -> LymTerm): Focus = Focus(original, scope.map(transform))

        fun select(
            case: LName, fields: List<LymTerm>, observation: LymTerm? = null,
            enterScope: (EffectPointScope) -> EffectPointScope,
        ): EffectProofCode {
            fun reject(): Nothing = throw CoreKernelException("selection lacks its checked proof branch '$case'")
            val selection = points[original] as? EffectProofStep.Selection ?: reject()
            val arm = selection.arms[case] ?: reject()
            if (fields.size != arm.fieldCount) reject()
            val specialized = enterScope(scope)
            if (arm is EffectProofArm.Checked) {
                check(selection.appliedArgument == null)
                var field = 0
                val entered = arm.binders.foldIndexed(specialized) { position, inner, binder ->
                    when (binder) {
                        EffectProofArm.Binder.Field -> {
                            val domain = checkNotNull(arm.context.lookup(arm.binders.lastIndex - position)).type
                            inner.append(domain, fields[field++])
                        }
                        EffectProofArm.Binder.UnusedCoreBinder -> inner.omit()
                        is EffectProofArm.Binder.ObservedSubject -> {
                            val domain = checkNotNull(arm.context.lookup(arm.binders.lastIndex - position)).type
                            inner.append(domain, observation ?: inner.term(binder.witness))
                        }
                    }
                }
                return EffectProofCode(entered.term(arm.body), checkedFocus(arm.body, entered))
            }
            check(arm is EffectProofArm.Core)
            val packet = selection.packet?.takeIf { it.case == case }
            if (packet != null && fields.size != 1) reject()
            if (packet is CheckedArmPacket.Direct) {
                val binder = arm.lambda as? LymTerm.Lam ?: reject()
                val field = fields.single()
                val entered = enterPacket(packet.lambda, binder.domain, field, specialized)
                return EffectProofCode(LymTerm.App(specialized.term(arm.lambda), field), entered)
            }
            var body = arm.lambda
            var entered = specialized
            for (field in fields) {
                val binder = body as? LymTerm.Lam ?: reject()
                entered = entered.append(binder.domain, field)
                body = binder.body
            }
            selection.appliedArgument?.let { applied ->
                val binder = body as? LymTerm.Lam ?: reject()
                entered = entered.append(binder.domain, specialized.term(applied.value))
                body = binder.body
            }
            if (packet is CheckedArmPacket.Projected) {
                val focus = enterPacket(packet.lambda, packet.type, entered.term(packet.input), entered)
                return EffectProofCode(entered.term(body), focus)
            }
            return EffectProofCode(entered.term(body), focus(body, entered))
        }

        fun first(actual: LymTerm): Focus? {
            val step = points[original]
            val prefix = when (step) {
                is EffectProofStep.Bind -> step.first
                is EffectProofStep.Handle -> step.first
                is EffectProofStep.Cleanup -> step.first
                else -> return null
            }
            if (operand(prefix) != actual) return null
            val direct = (step as? EffectProofStep.Bind)?.staticCall
            return direct?.worker?.callEntry(direct.operands.map(::operand)) ?: focus(prefix, scope)
        }

        private fun receiverFields(
            packet: CheckedPacketLambda, domain: LymTerm, origin: EffectPointScope,
        ): List<VirtualReceiverField> {
            val captured = origin.weaken(1)
            val unpacking = captured.append(domain, bound(0))
            val actualDomain = origin.term(domain)
            var entered = captured
            return packet.projections.mapIndexed { index, projection ->
                val authored = checkNotNull(packet.context.lookup(packet.projections.lastIndex - index)).type
                val type = entered.term(authored)
                val value = unpacking.term(projection)
                entered = entered.append(authored, value)
                VirtualReceiverField(index, type, LymTerm.Lam(actualDomain, value))
            }
        }

        private fun receiverFields(join: CheckedEffectJoin, origin: EffectPointScope): List<VirtualReceiverField> =
            when (join) {
                is CheckedEffectJoin.Direct -> {
                    val type = origin.term(join.domain)
                    listOf(VirtualReceiverField(0, type, LymTerm.Lam(type, bound(0))))
                }
                is CheckedEffectJoin.Packed -> receiverFields(join.lambda, join.domain, origin)
            }

        private fun CheckedNormalJoin.beforePayload(at: EffectPointScope): EffectPointScope =
            outerDomains.fold(at) { inner, domain -> inner.weaken(1).append(domain, bound(0)) }

        private fun virtualCallsOnFields(
            body: LymTerm, at: EffectPointScope, fields: List<VirtualReceiverField>,
            nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>,
            needsBindingReceipt: (VirtualEffectCall) -> Boolean,
            onTransfer: ((EffectProofStep.Exit, (LymTerm) -> Set<VirtualReceiverField>) -> Unit)? = null,
        ): Map<VirtualReceiverField, List<VirtualEffectCall>> {
            val nominalCalls = fields.map { it.type }.distinct().associateWith(nominalCallsOn)
            if (nominalCalls.none { (type, calls) -> type in virtualReceiverTypes || calls.isNotEmpty() }) return emptyMap()
            val sites = linkedMapOf<VirtualReceiverField, LinkedHashMap<LName, VirtualEffectCall>>()
            val joinInputs = IdentityHashMap<CheckedJoinTarget, JoinReceiverFlow>()
            val cleanupInputs = IdentityHashMap<CheckedCleanupTarget, CleanupReceiverFlow>()
            val entryOrigins = mutableMapOf<VirtualReceiverField, Set<VirtualReceiverField>>()

            fun reaching(fields: Set<VirtualReceiverField>, keep: Set<VirtualReceiverField> = emptySet()): Set<VirtualReceiverField> {
                if (fields.isEmpty() || entryOrigins.isEmpty()) return fields
                val visited = mutableSetOf<VirtualReceiverField>()
                val reached = linkedSetOf<VirtualReceiverField>()
                fun add(field: VirtualReceiverField) {
                    if (!visited.add(field)) return
                    val parents = entryOrigins[field]
                    if (parents == null || field in keep) reached += field else parents.forEach(::add)
                }
                fields.forEach(::add)
                return reached
            }

            fun recordJoin(target: CheckedJoinTarget, position: Int, reached: Set<VirtualReceiverField>) {
                val join = joinInputs[target] ?: return
                val fields = reaching(reached, join.visibleEntries)
                if (fields.isNotEmpty()) join.fields.getOrPut(position, ::linkedSetOf).addAll(fields)
            }

            fun walk(term: LymTerm, scope: EffectPointScope, depth: Int, origins: VirtualReceiverOrigins, recordsTransfer: Boolean) {
                fun sources(operand: LymTerm): Set<VirtualReceiverField> = origins.of(scope.term(operand), depth)
                fun observe(call: VirtualEffectCall, address: LymTerm) {
                    val receiver = (scope.term(address) as? LymTerm.App)?.takeIf { it.function == call.receiverAddress }?.argument
                        ?: return
                    for (field in reaching(origins.of(receiver, depth))) {
                        if (field.type == call.receiverType) sites.getOrPut(field, ::linkedMapOf).putIfAbsent(call.slot, call)
                    }
                }
                val checked = points[term]
                if (checked is EffectProofStep.Exit) {
                    val restoration = checked.cleanupRestoration
                    val flow = restoration?.let { cleanupInputs[it.target] }
                    val aliases = if (restoration != null && flow != null) flow.restored(restoration) ?: return else emptyMap()
                    fun outgoing(operand: LymTerm): Set<VirtualReceiverField> = aliases[operand] ?: sources(operand)
                    when (val transfer = checked.cleanupTransfer) {
                        is CheckedCleanupTransfer.Saved -> cleanupInputs[transfer.target]
                            ?.takeUnless { transfer.route == CleanupRoute.RAISE && it.carriesState }?.let { route ->
                                route.saved.getOrPut(transfer.route, ::VirtualReceiverOperands).add(transfer.value, transfer.locals) {
                                    reaching(outgoing(it), route.outerEntries)
                                }
                            }
                        is CheckedCleanupTransfer.Completed -> {
                            cleanupInputs[transfer.target]?.let { route ->
                                val completed = route.completed ?: VirtualReceiverOperands().also { route.completed = it }
                                val keep = route.outerEntries + route.entry
                                completed.add(null, transfer.locals) { reaching(outgoing(it), keep) }
                            }
                        }
                        null -> Unit
                    }
                    checked.sourceJoinTransfer?.let { transfer ->
                        for ((position, operand) in transfer.fields.withIndex()) {
                            recordJoin(transfer.target, position, outgoing(operand))
                        }
                    }
                    if (recordsTransfer) onTransfer?.invoke(checked) { reaching(outgoing(it)) }
                    return
                }
                if (checked is EffectProofStep.Cleanup) {
                    val transition = checked.transition
                    val entry = transition.entry
                    val flow = CleanupReceiverFlow(entry != null, entryOrigins.keys.toSet())
                    check(cleanupInputs.put(transition.target, flow) == null)
                    try {
                        walk(checked.first, scope, depth, origins, recordsTransfer)
                        val finalizer = checked.cleanup
                        if (entry == null) {
                            walk(finalizer, scope, depth, origins, recordsTransfer)
                        } else {
                            val atPending = scope.weaken(1).append(finalizer.domain, bound(0))
                            val atSaved = atPending.weaken(1).append(checked.protectedType.weaken(1), bound(0))
                            flow.entry = receiverFields(entry.lambda, entry.type, atSaved)
                            for (field in flow.entry) {
                                val incoming = flow.saved.values.flatMapTo(linkedSetOf()) { it.local(field.index) }
                                entryOrigins[field] = incoming
                            }
                            // Keep local identities symbolic until the saved transfer kind is selected.
                            val aliases = flow.entry.associate { it.projection.body to setOf(it) }
                            val finalizerDepth = depth + 3
                            val entered = packetScope(entry.lambda, entry.type, bound(0), atSaved.weaken(1))
                            walk(entry.lambda.body, entered, finalizerDepth, origins.withFields(finalizerDepth, aliases), recordsTransfer)
                        }
                        walk(checked.resume, scope, depth, origins, recordsTransfer)
                        if (flow.completed != null) transition.forwarded?.let { forwarding ->
                            forwarding.normalTarget?.let { recordJoin(it, 0, flow.saved[CleanupRoute.NORMAL]?.value.orEmpty()) }
                            for ((route, target) in forwarding.outerTargets) {
                                val value = flow.saved[route]?.value ?: continue
                                cleanupInputs[target]?.let { destination ->
                                    destination.saved.getOrPut(route, ::VirtualReceiverOperands).value
                                        .addAll(reaching(value, destination.outerEntries))
                                }
                            }
                        }
                    } finally {
                        cleanupInputs.remove(transition.target)
                        flow.entry.forEach(entryOrigins::remove)
                    }
                    return
                }
                (checked as? EffectProofStep.Request)?.virtualBinding
                    ?.takeIf { needsBindingReceipt(it.call) }?.let { observe(it.call, it.address) }
                val bind = checked as? EffectProofStep.Bind
                bind?.virtualCall?.let { observe(it.call, it.address) }
                val offer = when (val invocation = bind?.invocation) {
                    is EffectProofInvocation.Named -> invocation.instance?.let { it to invocation.actualArguments }
                    is EffectProofInvocation.Callback -> invocation.admittedTarget?.let { it to invocation.actualArguments }
                    else -> null
                }
                if (offer != null) for (calls in nominalCalls.values) {
                    for (admission in calls[offer.first].orEmpty()) {
                        observe(admission.call, admission.address(offer.second[admission.parameter]))
                    }
                }
                val normal = bind?.normalJoin
                if (normal != null) {
                    val incoming = JoinReceiverFlow(entryOrigins.keys.toSet())
                    check(joinInputs.put(normal.target, incoming) == null)
                    try {
                        walk(bind.first, scope, depth, origins, recordsTransfer)
                    } finally {
                        joinInputs.remove(normal.target)
                    }
                    // Other arms of the encoded reply dispatch only forward a checked transfer.
                    val base = normal.beforePayload(scope)
                    val enteredDepth = depth + normal.outerDomains.size + 1
                    val aliases = mutableMapOf<LymTerm, MutableSet<VirtualReceiverField>>()
                    for (field in receiverFields(normal.entry, base)) {
                        val reached = incoming.fields[field.index].orEmpty()
                        if (reached.isNotEmpty()) aliases.getOrPut(field.projection.body, ::linkedSetOf).addAll(reached)
                    }
                    val reached = origins.withFields(enteredDepth, aliases)
                    val captured = base.weaken(1)
                    when (val entry = normal.entry) {
                        is CheckedEffectJoin.Direct -> walk(entry.body, captured.append(entry.domain, bound(0)),
                            enteredDepth, reached, recordsTransfer)
                        is CheckedEffectJoin.Packed -> walk(entry.lambda.body,
                            packetScope(entry.lambda, entry.domain, bound(0), captured), enteredDepth, reached, recordsTransfer)
                    }
                    return
                }
                val packed = bind?.checkedJoin as? CheckedEffectJoin.Packed
                if (packed != null) {
                    walk(bind.first, scope, depth, origins, recordsTransfer && bind.loop == null)
                    walk(packed.lambda.body, packetScope(packed.lambda, packed.domain, bound(0), scope.weaken(1)),
                        depth + 1, origins, recordsTransfer)
                    return
                }
                when (term) {
                    is LymTerm.Let -> walk(term.body, scope.append(term.type, scope.term(term.value)), depth, origins, recordsTransfer)
                    is LymTerm.Lam -> walk(term.body, scope.weaken(1).append(term.domain, bound(0)), depth + 1, origins, recordsTransfer)
                    is LymTerm.App -> {
                        walk(term.function, scope, depth, origins, recordsTransfer && bind?.loop == null)
                        walk(term.argument, scope, depth, origins, recordsTransfer)
                    }
                    else -> Unit
                }
            }
            val roots = fields.groupBy { it.projection.body }.mapValues { it.value.toSet() }
            walk(body, at, 0, VirtualReceiverOrigins(0, roots), onTransfer != null)
            return sites.mapValues { it.value.values.toList() }
        }

        fun virtualJoins(nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>): List<CheckedVirtualJoin> {
            val bind = points[original] as? EffectProofStep.Bind ?: return emptyList()
            val flow = bind.replyFlow ?: return emptyList()
            if (flow.type != flow.normal) return emptyList()
            val join = bind.checkedJoin ?: return emptyList()
            return virtualReceiversInJoin(join, scope, nominalCallsOn)
        }

        fun needsActualJoinedReply(nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>): Boolean {
            val join = (points[original] as? EffectProofStep.Bind)?.normalJoin ?: return false
            if (join.outerDomains.isEmpty()) return false
            return virtualReceiversInJoin(join.entry, join.beforePayload(scope), nominalCallsOn).isNotEmpty()
        }

        private fun virtualReceiversInJoin(
            join: CheckedEffectJoin, origin: EffectPointScope,
            nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>,
        ): List<CheckedVirtualJoin> {
            val fields = receiverFields(join, origin)
            val captured = origin.weaken(1)
            val (body, at) = when (join) {
                is CheckedEffectJoin.Direct -> join.body to captured.append(join.domain, bound(0))
                is CheckedEffectJoin.Packed -> join.lambda.body to packetScope(join.lambda, join.domain, bound(0), captured)
            }
            val called = virtualCallsOnFields(body, at, fields, nominalCallsOn, needsBindingReceipt = { it.contract.guarantees.noThrow })
            return fields.mapNotNull { field -> called[field]?.let { CheckedVirtualJoin(field.projection, it) } }
        }

        fun virtualLoopReceivers(
            needsBindingReceipt: (VirtualEffectCall) -> Boolean,
            nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>,
        ): CheckedLoopVirtualReceivers? {
            val bind = points[original] as? EffectProofStep.Bind ?: return null
            val loop = bind.loop ?: return null
            val captured = scope.weaken(1)
            val header = receiverFields(loop.iteration, loop.state, scope)
            val packed = (bind.checkedJoin as? CheckedEffectJoin.Packed)?.takeIf { bind.replyFlow?.let { it.type == it.normal } == true }
            val exit = packed?.let { receiverFields(it, scope) }.orEmpty()
            val backSources = linkedMapOf<VirtualReceiverField, MutableSet<VirtualReceiverField>>()
            val exitSources = linkedMapOf<VirtualReceiverField, MutableSet<VirtualReceiverField>>()
            val calledInRound = virtualCallsOnFields(loop.iteration.body,
                packetScope(loop.iteration, loop.state, bound(0), captured), header, nominalCallsOn, needsBindingReceipt) { transfer, sourcesOf ->
                val edge = transfer.loopEdge ?: return@virtualCallsOnFields
                val (targets, sources) = when (edge) {
                    is CheckedLoopEdge.Back -> header to backSources
                    is CheckedLoopEdge.Leave -> exit to exitSources
                }
                for (field in targets) {
                    val actual = edge.fields.getOrNull(field.index) ?: continue
                    val incoming = sourcesOf(actual).filter { it.type == field.type }
                    if (incoming.isNotEmpty()) sources.getOrPut(field, ::linkedSetOf).addAll(incoming)
                }
            }
            val calledAfter = packed?.let {
                virtualCallsOnFields(it.lambda.body, packetScope(it.lambda, it.domain, bound(0), captured),
                    exit, nominalCallsOn, needsBindingReceipt)
            }.orEmpty()
            if (calledInRound.isEmpty() && calledAfter.isEmpty()) return null
            val required = linkedMapOf<VirtualReceiverField, LinkedHashMap<LName, VirtualEffectCall>>()
            val pending = ArrayDeque<Pair<VirtualReceiverField, VirtualEffectCall>>()
            fun require(field: VirtualReceiverField, call: VirtualEffectCall) {
                if (required.getOrPut(field, ::linkedMapOf).putIfAbsent(call.slot, call) == null) pending.add(field to call)
            }
            for ((field, calls) in calledInRound) calls.forEach { require(field, it) }
            for ((field, calls) in calledAfter) {
                for (source in exitSources[field].orEmpty()) calls.forEach { require(source, it) }
            }
            while (pending.isNotEmpty()) {
                val (field, call) = pending.removeFirst()
                backSources[field].orEmpty().forEach { require(it, call) }
            }
            val retained = header.mapNotNull { field -> required[field]?.let { CheckedVirtualJoin(field.projection, it.values.toList()) } }
            val returned = exit.mapNotNull { field -> calledAfter[field]?.let { CheckedVirtualJoin(field.projection, it) } }
            return CheckedLoopVirtualReceivers(retained, returned)
        }

        fun cleanup(actual: LymTerm, pending: LymTerm, addedBinders: Int): Focus? {
            val cleanup = (points[original] as? EffectProofStep.Cleanup)?.cleanup ?: return null
            if (operand(cleanup) != actual) return null
            return focus(cleanup.body, scope.weaken(addedBinders).append(cleanup.domain, pending))
        }

        fun resumeCleanup(actual: LymTerm, pending: LymTerm, cleaned: LymTerm, addedBinders: Int): Focus? {
            val saved = (points[original] as? EffectProofStep.Cleanup)?.resume ?: return null
            if (operand(saved) != actual) return null
            val completion = saved.body as? LymTerm.Lam ?: return null
            val resumed = scope.weaken(addedBinders).append(saved.domain, pending).append(completion.domain, cleaned)
            return focus(completion.body, resumed)
        }

        fun iterate(packet: LymTerm, measuredStep: LymTerm? = null): Focus? {
            val loop = (points[original] as? EffectProofStep.Bind)?.loop ?: return null
            if (measuredStep != (loop as? EffectProofLoop.Measured)?.step?.let(::operand)) return null
            return enterPacket(loop.iteration, loop.state, packet, scope.weaken(1))
        }

        private fun enterPacket(
            entry: CheckedPacketLambda, state: LymTerm, packet: LymTerm, captured: EffectPointScope,
            returnedFields: List<LymTerm>? = null,
        ): Focus {
            return checkedFocus(entry.body, packetScope(entry, state, packet, captured, returnedFields))
        }

        private fun packetScope(
            entry: CheckedPacketLambda, state: LymTerm, packet: LymTerm, captured: EffectPointScope,
            returnedFields: List<LymTerm>? = null,
        ): EffectPointScope {
            val unpacking = if (returnedFields == null) captured.append(state, packet) else null
            return entry.projections.foldIndexed(captured) { index, entered, projection ->
                val type = checkNotNull(entry.context.lookup(entry.projections.lastIndex - index)).type
                val argument = returnedFields?.get(index) ?: checkNotNull(unpacking).term(projection)
                entered.append(type, argument)
            }
        }

        private fun returnedFields(
            fields: List<LymTerm>?, returned: LymTerm?, reply: LymTerm, captured: EffectPointScope,
        ): List<LymTerm>? {
            if (fields == null || returned == null || captured.term(returned) != reply) return null
            val source = returned.constantApplication() ?: return null
            val actual = reply.constantApplication() ?: return null
            if (source.first != actual.first || source.second.size != actual.second.size) return null
            // An expression specialization may replace the whole packet as well as a local.
            val operands = fields.map(captured::term)
            return operands.takeIf { actual.second.takeLast(operands.size) == operands }
        }

        fun afterRequest(reply: LymTerm, addedBinders: Int): Focus {
            val request = points.getValue(original) as EffectProofStep.Request
            val destination = checkNotNull(request.destination) { "checked request has no outgoing source edge" }
            val entered = scope.weaken(addedBinders).append(request.reply, reply)
            val actual = destination.sourceReference?.let { entered.append(it.type, entered.term(it.value)) } ?: entered
            return Focus(destination.point, actual)
        }

        fun resume(next: LymTerm, reply: LymTerm, addedBinders: Int, exceptional: Boolean): Focus? {
            val step = points[original]
            if (step is EffectProofStep.Request) {
                if (exceptional || operand(step.next) != next) return null
                return afterRequest(reply, addedBinders)
            }
            val captured = scope.weaken(addedBinders)
            if (!exceptional && step is EffectProofStep.Bind) {
                val entry = step.checkedJoin
                if (entry != null) {
                    if (operand(step.next) != next) throw CoreKernelException("join proof changes its checked continuation")
                    return when (entry) {
                        is CheckedEffectJoin.Direct -> checkedFocus(entry.body, captured.append(entry.domain, reply))
                        is CheckedEffectJoin.Packed -> {
                            val fields = returnedFields(step.observedDone?.fields, step.returned, reply, captured)
                            enterPacket(entry.lambda, entry.domain, reply, captured, fields)
                        }
                    }
                }
            }
            val continuation = when (step) {
                is EffectProofStep.Bind -> step.next.takeUnless { exceptional }
                is EffectProofStep.Handle -> step.handler.takeIf { exceptional }
                else -> null
            } as? LymTerm.Lam ?: return null
            if (operand(continuation) != next) return null
            val resumed = captured.append(continuation.domain, reply)
            return focus(continuation.body, resumed)
        }
    }

    private val virtualReceiverTypes by lazy(LazyThreadSafetyMode.NONE) {
        points.values.mapNotNullTo(mutableSetOf()) { step ->
            when (step) {
                is EffectProofStep.Bind -> step.virtualCall?.call?.receiverType
                is EffectProofStep.Request -> step.virtualBinding?.call?.receiverType
                else -> null
            }
        }
    }
}

/** A case proof may substitute the entire guard expression, as well as a local value. */
internal sealed class EffectPointScope {
    // All focuses sharing this immutable substitution can reuse its operands. The cache
    // stores only syntax. Evidence and its applicability stay with the checked point.
    private var operands: IdentityHashMap<LymTerm, LymTerm>? = null

    fun term(source: LymTerm): LymTerm {
        val known = operands ?: IdentityHashMap<LymTerm, LymTerm>().also { operands = it }
        return known.getOrPut(source) { instantiate(source) }
    }

    protected abstract fun instantiate(source: LymTerm): LymTerm
    open fun weaken(count: Int): EffectPointScope =
        if (count == 0) this else Extended(this, emptyList(), emptyList(), count)

    fun map(transform: (LymTerm) -> LymTerm): EffectPointScope = Mapped { transform(term(it)) }

    open fun append(domain: LymTerm, argument: LymTerm): EffectPointScope =
        Extended(this, listOf(domain), listOf(argument), 0)

    fun omit(): EffectPointScope = Mapped { source ->
        term(source.withoutInnerBinders(1)
            ?: throw CoreKernelException("checked match proof uses an ignored recursive hypothesis"))
    }

    class Values(private val arguments: List<LymTerm>, private val omitted: List<Int> = emptyList()) : EffectPointScope() {
        private var weakened: Pair<Int, Values>? = null
        private var appended: Values? = null

        override fun instantiate(source: LymTerm): LymTerm {
            if (omitted.any { source.usesOuterBinder(arguments.lastIndex - it) }) {
                throw CoreKernelException("recursive loop proof references a local outside its checked captures")
            }
            return source.instantiateArguments(arguments)
        }

        override fun weaken(count: Int): EffectPointScope {
            if (count == 0) return this
            weakened?.let { (prior, result) -> if (prior == count) return result }
            return Values(arguments.map { it.weaken(count) }, omitted).also { weakened = count to it }
        }

        override fun append(domain: LymTerm, argument: LymTerm): EffectPointScope {
            // In an explicit substitution only the actual contributes to the resulting syntax.
            appended?.let { if (it.arguments.last().sameStructure(argument)) return it }
            return Values(arguments + argument, omitted).also { appended = it }
        }
    }

    /** A run of weakenings and binder instantiations following a whole-expression rewrite.
     * Domains stay in their source telescope. Actuals always live in the current target scope. */
    private class Extended(
        private val parent: EffectPointScope, private val domains: List<LymTerm>, private val arguments: List<LymTerm>, private val added: Int,
    ) : EffectPointScope() {
        override fun instantiate(source: LymTerm): LymTerm {
            val telescope = domains.foldRight(source, LymTerm::Lam)
            var body = parent.term(telescope)
            for (index in domains.indices) {
                val binder = body as? LymTerm.Lam
                if (binder == null) {
                    // A whole-expression rewrite can select an earlier actual as the remaining function.
                    var rest = body.instantiateArguments(arguments.subList(0, index), added)
                    for (argument in arguments.subList(index, arguments.size)) {
                        val function = rest as? LymTerm.Lam ?: throw CoreKernelException("checked scope no longer exposes its binder")
                        rest = function.body.instantiateArguments(listOf(argument))
                    }
                    return rest
                }
                body = binder.body
            }
            return body.instantiateArguments(arguments, added)
        }

        override fun weaken(count: Int): EffectPointScope = if (count == 0) this else
            Extended(parent, domains, arguments.map { it.weaken(count) }, added + count)

        override fun append(domain: LymTerm, argument: LymTerm): EffectPointScope =
            Extended(parent, domains + domain, arguments + argument, added)
    }

    private class Mapped(private val apply: (LymTerm) -> LymTerm) : EffectPointScope() {
        override fun instantiate(source: LymTerm): LymTerm = apply(source)
    }
}

internal class EffectProofCode(
    val computation: LymTerm,
    private val focus: CheckedEffectPoints.Focus? = null,
    private val checkedFirst: EffectProofCode? = null,
) {
    /** A continuation is entered with its own Core term and the checked scope of its source point. */
    class Continuations(private val focus: CheckedEffectPoints.Focus?) {
        fun specialize(transform: (LymTerm) -> LymTerm): Continuations = Continuations(focus?.specialize(transform))

        fun cleanup(function: LymTerm, pending: LymTerm, addedBinders: Int = 0): EffectProofCode =
            EffectProofCode(LymTerm.App(function.weaken(addedBinders), pending), focus?.cleanup(function, pending, addedBinders))

        fun resumeCleanup(function: LymTerm, pending: LymTerm, cleaned: LymTerm, addedBinders: Int = 0): EffectProofCode =
            EffectProofCode(LymTerm.App(LymTerm.App(function.weaken(addedBinders), pending), cleaned),
                focus?.resumeCleanup(function, pending, cleaned, addedBinders))

        fun resume(next: LymTerm, reply: LymTerm, addedBinders: Int = 0, exceptional: Boolean = false): EffectProofCode =
            EffectProofCode(LymTerm.App(next.weaken(addedBinders), reply), focus?.resume(next, reply, addedBinders, exceptional))
    }

    val continuations: Continuations get() = Continuations(focus)

    fun step(kernel: LymKernel, scope: CoreContext): EffectProofStep? =
        focus?.step ?: effectProofStep(kernel.whnf(scope, computation), reduceRequest = { kernel.whnf(scope, it) })

    fun hasLaterBranchJoin(): Boolean = focus?.hasLaterBranchJoin() == true

    fun checkedStep(): EffectProofStep? = focus?.step

    fun afterRequest(request: EffectProofStep.Request, reply: LymTerm, addedBinders: Int = 0): EffectProofCode =
        EffectProofCode(LymTerm.App(request.next.weaken(addedBinders), reply), focus?.afterRequest(reply, addedBinders))

    fun proofDirectives(): List<CheckedEffectProofDirective> = focus?.directives().orEmpty()

    fun staticFacts(): List<CheckedEffectStaticFact> = focus?.staticFacts().orEmpty()

    fun virtualJoins(nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>): List<CheckedVirtualJoin> =
        focus?.virtualJoins(nominalCallsOn).orEmpty()

    fun needsActualJoinedReply(nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>): Boolean =
        focus?.needsActualJoinedReply(nominalCallsOn) == true

    fun virtualLoopReceivers(
        needsBindingReceipt: (VirtualEffectCall) -> Boolean,
        nominalCallsOn: (LymTerm) -> Map<EffectCallInstance, List<CheckedNominalAdmission>>,
    ): CheckedLoopVirtualReceivers? = focus?.virtualLoopReceivers(needsBindingReceipt, nominalCallsOn)

    fun checkedSelection(): EffectProofStep.Selection? = checkedStep() as? EffectProofStep.Selection

    fun checkedReturnValue(): LymTerm? = (focus?.step as? EffectProofStep.Exit)?.takeUnless { it.raised }?.value

    fun structuralApplication(kernel: LymKernel, scope: CoreContext): Pair<LymTerm.Const, List<LymTerm>>? =
        if (focus == null) kernel.whnf(scope, computation).constantApplication() else null

    fun specialize(transform: (LymTerm) -> LymTerm): EffectProofCode =
        EffectProofCode(transform(computation), focus?.specialize(transform), checkedFirst?.specialize(transform))

    fun withSelectedPrefix(prefix: EffectProofCode, specialize: (LymTerm) -> LymTerm): EffectProofCode =
        EffectProofCode(specialize(computation), focus?.specialize(specialize), prefix)

    fun weaken(count: Int): EffectProofCode = if (count == 0) this else
        EffectProofCode(computation.weaken(count), focus?.weaken(count), checkedFirst?.weaken(count))

    fun first(term: LymTerm): EffectProofCode =
        checkedFirst?.takeIf { it.computation == term } ?: EffectProofCode(term, focus?.first(term))

    fun cleanup(function: LymTerm, pending: LymTerm, addedBinders: Int = 0): EffectProofCode =
        continuations.cleanup(function, pending, addedBinders)

    fun resumeCleanup(function: LymTerm, pending: LymTerm, cleaned: LymTerm, addedBinders: Int = 0): EffectProofCode =
        continuations.resumeCleanup(function, pending, cleaned, addedBinders)

    fun select(case: LName, transform: (LymTerm) -> LymTerm, fields: List<LymTerm>): EffectProofCode =
        selectInScope(case, fields) { it.map(transform) }

    fun selectUnder(case: LName, addedBinders: Int, fields: List<LymTerm>, observation: LymTerm? = null): EffectProofCode =
        selectInScope(case, fields, observation) { it.weaken(addedBinders) }

    private fun selectInScope(
        case: LName, fields: List<LymTerm>, observation: LymTerm? = null,
        enterScope: (EffectPointScope) -> EffectPointScope,
    ): EffectProofCode = focus?.select(case, fields, observation, enterScope)
        ?: throw CoreKernelException("selection lacks its checked proof branch '$case'")

    fun proveIteration(
        scope: CoreContext, loop: EffectProofLoop.Measured, exitType: LymTerm,
        prove: (CoreContext, LymTerm, EffectProofCode) -> LymTerm,
    ): LymTerm {
        val current = bound(0)
        val iteration = focus?.iterate(current, loop.step)
            ?: throw CoreKernelException("measured loop lacks its checked iteration body")
        val state = loop.state.weaken(1)
        val restriction = EffectLoopOperands.decreasing(state, loop.measure.weaken(1), current)
        val action = EffectLoopOperands.stepType(state, restriction, exitType.weaken(1), loop.universe)
        val body = EffectProofCode(LymTerm.App(loop.step.weaken(1), current), iteration)
        return LymTerm.Lam(loop.state, prove(scope.extend("current", loop.state), action, body))
    }

    fun proveRecursiveIteration(
        scope: CoreContext, loop: EffectProofLoop.Recursive, exitType: LymTerm, step: LymTerm.Lam,
        prove: (CoreContext, LymTerm, EffectProofCode) -> LymTerm,
    ): LymTerm {
        val current = bound(0)
        val iteration = focus?.iterate(current)
            ?: throw CoreKernelException("recursive loop lacks its checked iteration body")
        val action = EffectRegionResult(step.domain, exitType, workUniverse = loop.universe).type
        val body = EffectProofCode(step.body, iteration)
        return LymTerm.Lam(step.domain, prove(scope.extend("current", step.domain), action.weaken(1), body))
    }

    fun resume(next: LymTerm, reply: LymTerm, addedBinders: Int = 0, exceptional: Boolean = false): EffectProofCode =
        continuations.resume(next, reply, addedBinders, exceptional)

    fun resumeObserved(next: LymTerm, reply: LymTerm, observed: CheckedObservedDone): EffectProofCode =
        EffectProofCode(observed.continuation.applyKnownLambdas(observed.fields), focus?.resume(next, reply, 0, exceptional = false))

    companion object {
        fun structural(computation: LymTerm): EffectProofCode = EffectProofCode(computation)
    }
}

private fun EffectProofInvocation.map(transform: (LymTerm) -> LymTerm): EffectProofInvocation = when (this) {
    is EffectProofInvocation.Named -> copy(code = transform(code), registeredName = transform(registeredName), argument = transform(argument),
        checked = checked?.map(transform))
    is EffectProofInvocation.Bound -> copy(handle = transform(handle), argument = transform(argument), receiver = transform(receiver),
        argumentType = transform(argumentType), resultFamily = transform(resultFamily), checked = checked.map(transform))
    is EffectProofInvocation.Recursive -> copy(handle = transform(handle), argument = transform(argument),
        actualArguments = actualArguments.map(transform), descent = descent?.map(transform))
    is EffectProofInvocation.Callback -> copy(handle = transform(handle), argument = transform(argument),
        actualArguments = actualArguments.map(transform))
}

private fun EffectRegionResult.map(transform: (LymTerm) -> LymTerm): EffectRegionResult = copy(
    normal = transform(normal), outward = outward?.let(transform), exceptional = exceptional?.let(transform),
    loopExit = loopExit?.let(transform), loopBack = loopBack?.let(transform))

private fun EffectRegionOutput.map(transform: (LymTerm) -> LymTerm): EffectRegionOutput = when (this) {
    is EffectRegionResult -> map(transform)
    is EffectIterationResult -> EffectIterationResult(transform(decreasingState), exit.map(transform))
}

private fun EffectProofStep.map(transform: (LymTerm) -> LymTerm): EffectProofStep = when (this) {
    is EffectProofStep.Exit -> copy(value = transform(value), progress = progress?.let(transform),
        loopEdge = loopEdge?.map(transform))
    is EffectProofStep.Request -> copy(reply = transform(reply), operation = transform(operation), next = transform(next),
        field = field?.let { EffectProofField(transform(it.type), transform(it.receiver), transform(it.key), it.written?.let(transform)) },
        allocation = allocation?.let { site ->
            site.copy(descriptor = transform(site.descriptor), cellType = transform(site.cellType),
                origin = transform(site.origin), value = transform(site.value), layout = site.layout?.let(transform),
                replyAddress = transform(site.replyAddress) as LymTerm.Lam,
                slots = site.slots.map { it.copy(handle = transform(it.handle)) })
        }, virtualBinding = virtualBinding?.let { it.copy(address = transform(it.address)) },
        projection = projection?.map(transform))
    is EffectProofStep.Bind -> copy(reply = transform(reply), first = transform(first), next = transform(next),
        returned = returned?.let(transform), invocation = invocation?.map(transform), loop = when (val site = loop) {
            is EffectProofLoop.Measured -> site.copy(state = transform(site.state), initial = transform(site.initial),
                measure = transform(site.measure), step = transform(site.step), heapInvariant = site.heapInvariant?.map(transform))
            is EffectProofLoop.Recursive -> site.copy(state = transform(site.state), initial = transform(site.initial),
                captures = site.captures.map(transform), accessibility = site.accessibility?.let {
                    CheckedLoopAccessibility(transform(it.relation), transform(it.initial))
                })
            null -> null
        }, methodCreation = methodCreation?.let { it.copy(ticket = transform(it.ticket), capture = transform(it.capture)) },
        capturedInvocation = capturedInvocation?.let {
            EffectCapturedInvocation(transform(it.reply), transform(it.call), it.site.map(transform))
        }, replyFlow = replyFlow?.map(transform), virtualCall = virtualCall?.let { site ->
            site.copy(address = transform(site.address), packet = transform(site.packet),
                selectedHandle = site.selectedHandle?.let(transform))
        }, callbackCreation = callbackCreation?.map(transform), callbackAdaptation = callbackAdaptation?.map(transform),
        observedDone = observedDone?.map(transform), staticCall = staticCall?.let { it.copy(operands = it.operands.map(transform)) })
    is EffectProofStep.Handle -> copy(first = transform(first), handler = transform(handler))
    is EffectProofStep.Cleanup -> copy(protectedFlow = protectedFlow.map(transform), cleanupFlow = cleanupFlow.map {
        (transform(LymTerm.Lam(cleanupFamily.domain, it)) as LymTerm.Lam).body
    }, resumedFlow = resumedFlow.map(transform),
        first = transform(first), cleanup = transform(cleanup) as LymTerm.Lam, resume = transform(resume) as LymTerm.Lam,
        cleanupFamily = transform(cleanupFamily) as LymTerm.Lam)
    is EffectProofStep.Selection -> copy(application = application.first to application.second.map(transform), subject = transform(subject),
        indexExclusions = if (indexExclusions.isEmpty()) indexExclusions else indexExclusions.mapValues { transform(it.value) },
        observedResultType = observedResultType?.let(transform),
        appliedArgument = appliedArgument?.let { EffectSelectionArgument(transform(it.value), transform(it.family) as LymTerm.Lam) })
    is EffectProofStep.Other -> copy(application = application.first to application.second.map(transform))
}
