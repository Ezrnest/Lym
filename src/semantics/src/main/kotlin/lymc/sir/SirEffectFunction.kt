package lymc.sir

import lymc.signature.NominalFieldName
import java.math.BigInteger
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.usesOuterBinder
import lymc.core.level
import lymc.core.universeParam
import lymc.core.weaken
import lymc.signature.ParameterField
import lymc.signature.preludeName

/** Find the declaration head of a nominal type, retaining the application in the caller. */
fun nominalTypeHead(type: LymTerm): LymTerm.Const? {
    var head = type
    while (head is LymTerm.App) head = head.function
    return head as? LymTerm.Const
}

sealed interface SirAccessBound {
    data class Constant(val value: BigInteger) : SirAccessBound {
        init { require(value.signum() >= 0) { "a slot bound is nonnegative" } }
    }

    data class Parameter(val position: Int) : SirAccessBound {
        init { require(position >= 0) { "a slot bound needs an authored parameter" } }
    }
}

sealed interface SirAccessSelector {
    data class Index(val parameter: Int) : SirAccessSelector {
        init { require(parameter >= 0) { "a slot access needs an authored index parameter" } }
    }

    data class Range(val lower: SirAccessBound, val upper: SirAccessBound) : SirAccessSelector
}

/** A field or indexed object rooted in an authored parameter and frozen at function entry. */
class SirAccessPath(
    parameter: Int, fields: List<NominalFieldName>, val selector: SirAccessSelector? = null, projections: List<LName> = emptyList(),
    selection: List<LName>? = null,
) {
    val root = SirHeapReceiver.Parameter(parameter, projections)
    val parameter: Int get() = root.index
    val fields: List<NominalFieldName> = java.util.List.copyOf(fields)

    /** Immutable record projections on the value read from the last field.
     * With a selection that field is a qualifier, not a granted location. */
    val selection: List<LName>? = selection?.let { java.util.List.copyOf(it) }
    val recordProjections: List<LName> get() = root.projections + selection.orEmpty()

    init { require(fields.isNotEmpty() || selection == null) { "a frozen record selection needs a field" } }

    override fun equals(other: Any?): Boolean =
        other is SirAccessPath && root == other.root && fields == other.fields && selection == other.selection && selector == other.selector

    override fun hashCode(): Int =
        31 * (31 * (31 * root.hashCode() + fields.hashCode()) + selection.hashCode()) + (selector?.hashCode() ?: 0)
}

class SirDeclaredAccess(reads: List<SirAccessPath>?, modifies: List<SirAccessPath>?, noEscape: List<Int> = emptyList()) {
    /** Object positions in the authored parameter telescope, independent of the read and write bounds. */
    val noEscape: List<Int> = java.util.List.copyOf(noEscape)
    init {
        require(noEscape.all { it >= 0 } && noEscape == noEscape.distinct().sorted()) { "invalid #noescape positions" }
    }
    val reads: List<SirAccessPath>? = reads?.let { java.util.List.copyOf(it) }
    val modifies: List<SirAccessPath>? = modifies?.let { java.util.List.copyOf(it) }
}

enum class SirFieldPostKind { RESULT, OLD }

sealed interface SirEffectPost

data class SirFieldPost(val field: ParameterField, val kind: SirFieldPostKind) : SirEffectPost

/** Proposition in the authored parameter telescope, with the normal result in the final binder. */
data class SirValuePost(val proposition: LymTerm) : SirEffectPost

enum class SirHeapPhase { ENTRY, EXIT }

enum class SirPostExit { RETURNED, RAISED }

sealed interface SirHeapProjection {
    data class Field(val field: NominalFieldName) : SirHeapProjection
    data object IndexedContents : SirHeapProjection
}

sealed interface SirHeapReceiver {
    val projections: List<LName> get() = emptyList()

    /** The receiver is selected from the value of an earlier observation
     * in this postcondition's telescope, at that observation's own heap. */
    data class Observed(val path: Parameter) : SirHeapReceiver {
        override val projections: List<LName> get() = path.projections
    }

    /** Immutable record projections select the reference, not its mutable contents.
     * Each accessor is reconstructed at the actual dependent type of its prefix. */
    class Parameter(val index: Int, projections: List<LName> = emptyList()) : SirHeapReceiver {
        override val projections: List<LName> = java.util.List.copyOf(projections)
        init { require(index >= 0) { "a heap observation needs an authored parameter" } }
        override fun equals(other: Any?) = other is Parameter && index == other.index && projections == other.projections
        override fun hashCode() = 31 * index + projections.hashCode()
        override fun toString() = "Parameter(index=$index, projections=$projections)"
    }

    data object Result : SirHeapReceiver
}

/** A logical projection of an actual reference at a checked program state. */
data class SirHeapObservation(val phase: SirHeapPhase, val receiver: SirHeapReceiver, val projection: SirHeapProjection)

/** A proposition on an actual exit, with that exit's payload followed by the ordered heap observations. */
data class SirHeapPost(
    val observations: List<SirHeapObservation>, val proposition: LymTerm, val exit: SirPostExit = SirPostExit.RETURNED,
) : SirEffectPost {
    val observesResult: Boolean get() = observations.any { it.receiver == SirHeapReceiver.Result }
}

/** A proof observation of the actual object selected by this lexical operand. */
data class SirProofHeapObservation(val receiver: SirValue.Local, val projection: SirHeapProjection)

sealed interface SirProofHeapInput {
    sealed interface Direct : SirProofHeapInput
    data class Frozen(val id: Int) : Direct
    data class Reached(val observation: SirProofHeapObservation) : Direct

    /** The array type and identity are indexed by the preceding field.
     * A frozen field selects an image from that same freeze operation. */
    data class Selected(val field: Direct, val projections: List<LName>) : SirProofHeapInput
}

/** The proposition extends the program point's lexical scope with the ordered observation types. */
data class SirHeapPredicate(val inputs: List<SirProofHeapInput>, val proposition: LymTerm)

sealed interface SirHeapAssertionProof {
    data object Search : SirHeapAssertionProof
    data object Reflexivity : SirHeapAssertionProof
    data class Explicit(val term: LymTerm, val premises: List<LymTerm>) : SirHeapAssertionProof
}

sealed interface SirEffectProofDirective {
    data class Freeze(
        val id: Int, val observation: SirProofHeapObservation, val images: List<List<LName>> = emptyList(),
    ) : SirEffectProofDirective
    data class Assert(val predicate: SirHeapPredicate, val proof: SirHeapAssertionProof = SirHeapAssertionProof.Search) : SirEffectProofDirective

    /** A proposition and proof in the program point's lexical scope. */
    data class StaticFact(val proposition: LymTerm, val proof: LymTerm) : SirEffectProofDirective
}

/** A read-only view of installed metadata for source elaboration. */
data class NominalFieldOperand(
    val field: NominalFieldName,
    val type: LymTerm,
    val addressAccessor: LymTerm,
    val key: LymTerm,
    val storageUniverse: CoreLevel = level(0),
) {
    /** Native fields store the authored payload itself. The slot denotes a place without performing a read. */
    fun logicalSlot(receiver: LymTerm, rank: CoreLevel): LymTerm {
        val identity = LymTerm.Lam(type, bound(0))
        val constructor = LymTerm.Const(slotConstructor, listOf(rank))
        return listOf(type, type, key, LymTerm.App(addressAccessor, receiver), identity, identity)
            .fold(constructor as LymTerm, LymTerm::App)
    }

    companion object {
        val slotFamily = LName("lym.program.semantics.NominalSlot")
        internal val slotConstructor = slotFamily.child("intro")
    }
}

/** A checked field's array element and the constructor of its actual projected request operands. */
class NominalArraySlotOperand internal constructor(
    val elementType: LymTerm,
    val indexType: LymTerm,
    val readBacking: LymTerm,
    val writeBacking: LymTerm,
    val storageUniverse: CoreLevel,
    private val projection: (CoreContext, CoreLevel, LymTerm, LymTerm, LymTerm) -> NominalArraySlotProjection,
) {
    fun requestOperands(scope: CoreContext, universe: CoreLevel, system: LymTerm, receiver: LymTerm, index: LymTerm): List<LymTerm> =
        project(scope, universe, system, receiver, index).operands

    internal fun project(
        scope: CoreContext, universe: CoreLevel, system: LymTerm, receiver: LymTerm, index: LymTerm,
    ): NominalArraySlotProjection = projection(scope, universe, system, receiver, index)
}

internal data class IndexedBackingProjection(
    val type: LymTerm, val length: LymTerm, val path: LymTerm, val operations: LymTerm, val index: LymTerm,
    /** Present exactly when the parent projection is a registered nominal field. */
    val fieldKey: LymTerm? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm): IndexedBackingProjection =
        IndexedBackingProjection(transform(type), transform(length), transform(path), transform(operations), transform(index),
            fieldKey?.let(transform))
}

internal class NominalArraySlotProjection(
    val operands: List<LymTerm>, val receiverAddress: LymTerm, val path: LymTerm, val backing: IndexedBackingProjection? = null,
)

/** Checked root projection of a registered indexed object. */
class IndexedObjectOperand internal constructor(
    val arrayType: LymTerm,
    val storageUniverse: CoreLevel,
    internal val addressAccessor: LymTerm,
    private val projection: (CoreContext, CoreLevel, LymTerm, LymTerm) -> NominalArraySlotProjection,
) {
    fun snapshotOperands(scope: CoreContext, universe: CoreLevel, system: LymTerm, receiver: LymTerm): List<LymTerm> =
        project(scope, universe, system, receiver).operands

    internal fun project(scope: CoreContext, universe: CoreLevel, system: LymTerm, receiver: LymTerm): NominalArraySlotProjection =
        projection(scope, universe, system, receiver)

    companion object {
        val preludeName = LName("lym.collections.array.MutableArray")
    }
}

/** Ordered arguments and generated constructors of an installed nominal layout. */
class NominalAllocationOperand(
    val nominalType: LymTerm,
    parameters: List<NominalParameter>,
    val descriptor: LymTerm,
    val bodyConstructor: LymTerm,
    val sourceReference: LymTerm,
    val replyAddress: LymTerm.Const,
    val stableInitializer: LymTerm? = null,
    mutableArguments: List<Int> = parameters.indices.toList(),
    internal val virtualDescriptor: LymTerm? = null,
    virtualSlots: List<NominalVirtualSlot> = emptyList(),
    private val descriptorAt: (CoreLevel) -> LymTerm = { descriptor },
    internal val separatedLayoutAt: ((CoreLevel) -> LymTerm)? = null,
    val storageUniverse: CoreLevel = level(0),
) {
    val owner: LName = requireNotNull(nominalTypeHead(nominalType)).name
    val parameters: List<NominalParameter> = java.util.List.copyOf(parameters)
    val argumentTypes: List<LymTerm> = java.util.List.copyOf(this.parameters.map { it.type })
    val virtualSlots: List<NominalVirtualSlot> = java.util.List.copyOf(virtualSlots)
    private val mutableArguments: List<Int> = java.util.List.copyOf(mutableArguments)

    /** Rebase the checked allocation operands under newly evaluated values. */
    fun weaken(count: Int): NominalAllocationOperand {
        if (count == 0 || nominalType.maxLooseBVarIndex < 0) return this
        return NominalAllocationOperand(nominalType.weaken(count), parameters.map { it.copy(type = it.type.weaken(count)) },
            descriptor.weaken(count), bodyConstructor.weaken(count), sourceReference.weaken(count), replyAddress,
            stableInitializer?.weaken(count), mutableArguments, virtualDescriptor?.weaken(count), virtualSlots,
            descriptorAt = { rank -> descriptorAt(rank).weaken(count) },
            separatedLayoutAt = separatedLayoutAt?.let { layout -> { rank -> layout(rank).weaken(count) } },
            storageUniverse = storageUniverse)
    }

    fun replyAddressAt(heapUniverse: CoreLevel): LymTerm.Const =
        LymTerm.Const(replyAddress.name, listOf(level(0), heapUniverse))

    fun instantiate(arguments: List<LymTerm>, heapUniverse: CoreLevel = storageUniverse): NominalAllocationTerms {
        require(arguments.size == argumentTypes.size)
        val metadata = stableInitializer?.let { arguments.fold(it, LymTerm::App) }
        fun withMetadata(term: LymTerm) = metadata?.let { LymTerm.App(term, it) } ?: term
        val allocationDescriptor = withMetadata(descriptorAt(heapUniverse))
        val body = mutableArguments.fold(bodyConstructor) { head, index -> LymTerm.App(head, arguments[index]) }
        val extended = virtualDescriptor?.let(::withMetadata)
        val separated = separatedLayoutAt?.invoke(heapUniverse)?.let(::withMetadata)
        return NominalAllocationTerms(allocationDescriptor, body, sourceReference, metadata, extended, virtualSlots, separated)
    }
}

/** A class owns the slot name and the capture to initialize before allocation. */
class NominalVirtualSlot internal constructor(
    val factory: EffectBoundMethod,
    private val captureMetadata: Boolean,
    internal val ancestorMetadata: List<LymTerm>,
) {
    internal val key: LName = checkNotNull(factory.allocationSlot)

    fun capture(metadata: LymTerm?): LymTerm = if (captureMetadata) {
        ancestorMetadata.fold(checkNotNull(metadata)) { value, projection -> LymTerm.App(projection, value) }
    } else LymTerm.Const(CorePrelude.UNIT.child("unit"))
}

class NominalAllocationTerms internal constructor(
    val descriptor: LymTerm,
    val body: LymTerm,
    private val reference: LymTerm,
    val metadata: LymTerm?,
    private val virtualDescriptor: LymTerm?,
    private val virtualSlots: List<NominalVirtualSlot>,
    internal val separatedLayout: LymTerm?,
) {
    fun withVirtualSlots(system: LymTerm, handles: List<LymTerm>, accessor: (LName) -> LName): LymTerm {
        require(handles.size == virtualSlots.size)
        if (handles.isEmpty()) return descriptor
        val rowType = LymTerm.Const(LName("lym.program.heap.ObjectClassView"), listOf(level(0)))
        val list = LName("lym.core.List")
        val nil = LymTerm.App(LymTerm.Const(list.child("nil"), listOf(level(1))), rowType)
        val cons = LymTerm.App(LymTerm.Const(list.child("cons"), listOf(level(1))), rowType)
        val makeRow = LymTerm.Const(virtualSlotView, listOf(level(0)))
        val rows = virtualSlots.zip(handles).foldRight(nil as LymTerm) { (slot, handle), tail ->
            val handleType = slot.factory.handleType(system, slot.capture(metadata), accessor)
            val row = listOf(handleType, CorePrelude.textLiteral(slot.key.value), handle).fold(makeRow as LymTerm, LymTerm::App)
            LymTerm.App(LymTerm.App(cons, row), tail)
        }
        return LymTerm.App(checkNotNull(virtualDescriptor), rows)
    }

    fun referenceAt(address: LymTerm, addedBinders: Int): LymTerm {
        val located = LymTerm.App(reference.weaken(addedBinders), address)
        return metadata?.let { LymTerm.App(located, it.weaken(addedBinders)) } ?: located
    }

    /** The continuation is in the scope of the operation reply followed by the source reference. */
    fun bindReply(
        system: LymTerm, error: LymTerm, sourceType: LymTerm, result: LymTerm, continuation: LymTerm,
        replyAddress: LymTerm.Const, heapUniverse: CoreLevel, descriptor: LymTerm = this.descriptor,
    ): LymTerm {
        fun apply(head: LName, vararg arguments: LymTerm): LymTerm =
            arguments.fold(LymTerm.Const(head, listOf(heapUniverse)) as LymTerm, LymTerm::App)
        val cell = apply(EffectCore.objectValue, descriptor)
        val contents = apply(EffectCore.objectValue.child("intro"), descriptor, body)
        val origin = apply(EffectCore.nominalOrigin, descriptor)
        val operation = apply(EffectCore.allocate, system, cell, origin, contents)
        val referenceType = LymTerm.Const(EffectCore.reference, listOf(level(0), heapUniverse))
        val reply = LymTerm.App(LymTerm.App(referenceType, system), cell)
        val address = listOf(system.weaken(1), cell.weaken(1), bound(0)).fold(replyAddress as LymTerm, LymTerm::App)
        val reference = LymTerm.Let(sourceType.weaken(1), referenceAt(address, addedBinders = 1), continuation)
        return apply(EffectCore.perform, system, error, reply, result, operation, LymTerm.Lam(reply, reference))
    }

    internal companion object {
        val virtualSlotView = LName("lym.program.heap.virtualSlotView")
    }
}

data class SirNormalEdge(val target: Int)

/** The public slot selected when a method value is bound to an evaluated receiver. */
data class SirVirtualBinding(val slot: LName, val receiverType: LymTerm)

/** Ordered source local slots appended after the ordinary result of a control region. */
class SirLocalStateLayout(types: List<LymTerm>) {
    val types: List<LymTerm> = java.util.List.copyOf(types)

    init { require(this.types.isNotEmpty()) { "an empty local state needs no layout" } }

    override fun equals(other: Any?): Boolean = other is SirLocalStateLayout && types == other.types
    override fun hashCode(): Int = types.hashCode()
}

/** Pending transfers and their projections from the completed cleanup's local state. */
class SirCleanupTransfers(
    outerReturn: List<Int> = emptyList(),
    val failure: SirStateProjection? = null,
    val loopExit: SirStateProjection? = null,
    val loopBack: SirStateProjection? = null,
    preserved: List<SirPreservedLocal> = emptyList(),
    val loopBackProgress: SirValue.Proof? = null,
) {
    val outerReturn: List<Int> = java.util.List.copyOf(outerReturn)
    val preserved: List<SirPreservedLocal> = java.util.List.copyOf(preserved)
}

/** A cleanup state slot that keeps its actual dominating value. */
data class SirPreservedLocal(val slot: Int, val value: SirValue.Local)

/** A captured transfer can project zero local values. Absence of the projection means no capture. */
class SirStateProjection(outerState: List<Int>) {
    val outerState: List<Int> = java.util.List.copyOf(outerState)
}

sealed interface SirLoopControl {
    val refinement: SirLoopRefinement?

    data class Measured(val measure: LymTerm, override val refinement: SirLoopRefinement? = null) : SirLoopControl

    data class Partial(
        val ordinal: Int, override val refinement: SirLoopRefinement? = null, val accessibility: SirLoopAccessibility? = null,
    ) : SirLoopControl
}

/** A relation on one carried value, or on the complete unrefined state when
 * carriedSlot is null. The initial tree is checked against that exact input. */
data class SirLoopAccessibility(val carriedSlot: Int?, val relation: LymTerm, val initial: LymTerm)

data class SirLoopCapture(val local: SirValue.Local, val type: LymTerm)

/** The invariant body sees the frozen capture telescope, then the carried values. */
data class SirLoopRefinement(val proposition: LymTerm, val initial: SirValue.Proof, val frozen: List<SirLoopCapture> = emptyList()) {
    /** The lexical telescope of the predicate. Erased types and proofs
     * need no runtime packet. A mutable slot only depends on fixed inputs. */
    fun domains(carried: List<LymTerm>, depth: Int): List<LymTerm> {
        val prefix = frozen.map(SirLoopCapture::type)
        if (carried.all { it.maxLooseBVarIndex < 0 }) return prefix + carried
        val indices = frozen.mapIndexed { i, capture -> capture.local.index to bound(frozen.lastIndex - i) }.toMap()
        val arguments = List(depth) { slot ->
            indices[slot] ?: run {
                require(carried.none { it.usesOuterBinder(depth - 1 - slot) }) { "missing fixed loop type argument" }
                LymTerm.Const(CorePrelude.UNIT.child("unit"))
            }
        }
        return prefix + carried.mapIndexed { index, type -> type.instantiateArguments(arguments).weaken(index) }
    }
}

/** The fixed lexical inputs and result template of the outlined iteration worker. */
class SirPartialLoopSignature(captures: List<SirValue>, captureTypes: List<LymTerm>, val actionType: LymTerm) {
    val captures: List<SirValue> = java.util.List.copyOf(captures)
    /** Each capture domain sees the ambient system, error and source parameters,
     * then the preceding captures. The action sees just source parameters and captures. */
    val captureTypes: List<LymTerm> = java.util.List.copyOf(captureTypes)

    fun captureDomains(ambient: List<LymTerm>): List<LymTerm> = captureTypes.mapIndexed { index, domain ->
        if (domain.maxLooseBVarIndex < index) domain else {
            require(ambient.size >= EffectCore.ambientBinders)
            domain.instantiateArgumentsUnder(ambient, index)
        }
    }

    fun operands(
        carried: List<LymTerm>, refinement: SirLoopRefinement?, accessor: (LName) -> LName,
        ambient: List<LymTerm> = emptyList(),
    ): EffectPartialLoopOperands = EffectPartialLoopOperands(this, carried, refinement, accessor, ambient)
}

sealed interface SirEffectTerminator {
    sealed interface Request : SirEffectTerminator {
        val next: SirNormalEdge
    }

    sealed interface FieldRequest : Request {
        val field: NominalFieldName
        val receiver: SirValue.Local
    }

    data class WriteField(
        override val field: NominalFieldName,
        override val receiver: SirValue.Local,
        val value: SirValue,
        override val next: SirNormalEdge,
    ) : FieldRequest

    data class ReadField(
        override val field: NominalFieldName,
        override val receiver: SirValue.Local,
        override val next: SirNormalEdge,
        val observation: RuntimeGuardObservation? = null,
    ) : FieldRequest

    sealed interface ArraySlotRequest : FieldRequest {
        val index: SirValue.Local
    }

    data class ReadArraySlot(
        override val field: NominalFieldName,
        override val receiver: SirValue.Local,
        override val index: SirValue.Local,
        override val next: SirNormalEdge,
    ) : ArraySlotRequest

    data class WriteArraySlot(
        override val field: NominalFieldName,
        override val receiver: SirValue.Local,
        override val index: SirValue.Local,
        val value: SirValue,
        override val next: SirNormalEdge,
    ) : ArraySlotRequest

    sealed interface IndexedRequest : Request {
        val receiver: SirValue.Local
    }

    sealed interface IndexedSlotRequest : IndexedRequest {
        val index: SirValue.Local
    }

    data class ReadIndexedSlot(
        override val receiver: SirValue.Local,
        override val index: SirValue.Local,
        override val next: SirNormalEdge,
    ) : IndexedSlotRequest

    data class WriteIndexedSlot(
        override val receiver: SirValue.Local,
        override val index: SirValue.Local,
        val value: SirValue,
        override val next: SirNormalEdge,
    ) : IndexedSlotRequest

    data class SnapshotIndexed(
        override val receiver: SirValue.Local,
        override val next: SirNormalEdge,
    ) : IndexedRequest

    /** Its normal edge binds a source reference using the address of the freshly allocated reply. */
    class AllocateObject(
        val nominalType: LymTerm,
        arguments: List<SirValue>,
        override val next: SirNormalEdge,
        virtualFactories: List<LName> = emptyList(),
    ) : Request {
        constructor(owner: LName, arguments: List<SirValue>, next: SirNormalEdge) :
            this(LymTerm.Const(owner), arguments, next)

        val owner: LName = requireNotNull(nominalTypeHead(nominalType)).name
        val arguments: List<SirValue> = java.util.List.copyOf(arguments)
        val virtualFactories: List<LName> = java.util.List.copyOf(virtualFactories)
    }

    sealed interface Selection : SirEffectTerminator {
        val subject: SirValue
        val proposition: LymTerm?
        val whenTrue: SirEffectRegion
        val whenFalse: SirEffectRegion
    }

    sealed interface Conditional : Selection {
        val joinedType: LymTerm
        val next: SirNormalEdge
        val state: SirLocalStateLayout?
    }

    /** Each arm passes its value and reached local state to the normal join. */
    data class Branch(
        val guard: SirValue,
        override val joinedType: LymTerm,
        override val whenTrue: SirEffectRegion,
        override val whenFalse: SirEffectRegion,
        override val next: SirNormalEdge,
        override val state: SirLocalStateLayout? = null,
    ) : Conditional {
        override val subject: SirValue get() = guard
        override val proposition: LymTerm? get() = null
    }

    /** The selected arm receives its own erased evidence for the proposition or its negation. */
    data class Decide(
        val decision: SirValue,
        override val proposition: LymTerm,
        override val joinedType: LymTerm,
        override val whenTrue: SirEffectRegion,
        override val whenFalse: SirEffectRegion,
        override val next: SirNormalEdge,
        override val state: SirLocalStateLayout? = null,
        val runtimeGuard: RuntimeGuardSite? = null,
    ) : Conditional {
        override val subject: SirValue get() = decision
    }

    /** Both selected regions finish in the enclosing tail position. */
    data class TerminalBranch(
        val guard: SirValue, override val whenTrue: SirEffectRegion, override val whenFalse: SirEffectRegion,
    ) : Selection {
        override val subject: SirValue get() = guard
        override val proposition: LymTerm? get() = null
    }

    data class TerminalDecide(
        val decision: SirValue, override val proposition: LymTerm,
        override val whenTrue: SirEffectRegion, override val whenFalse: SirEffectRegion,
    ) : Selection {
        override val subject: SirValue get() = decision
    }

    /** Select one constructor of an already evaluated value. */
    class Match(
        val subject: SirValue.Local, val subjectType: LymTerm, cases: List<SirEffectCase>, val join: SirEffectJoin? = null,
        /** The case scope ends in an erased proof equating the evaluated subject with this case. */
        val observesSubject: Boolean = false,
        /** A terminal result indexed by the value selected by the recursor. */
        val dependentResult: Boolean = false,
    ) : SirEffectTerminator {
        val cases: List<SirEffectCase> = java.util.List.copyOf(cases)
    }

    /** The iteration and normal successor each append the carried slots in declaration order. */
    class Loop(
        carriedTypes: List<LymTerm>, initial: List<SirValue>, val control: SirLoopControl,
        val iteration: SirEffectRegion, val normal: SirNormalEdge,
        /** The exit-state predicate in the loop's lexical entry scope. */
        val conclusion: LymTerm? = null,
        /** The heap invariant extends the carried lexical variables with ordered observations. */
        val heapInvariant: SirHeapPredicate? = null,
    ) : SirEffectTerminator {
        val carriedTypes: List<LymTerm> = java.util.List.copyOf(carriedTypes)
        val initial: List<SirValue> = java.util.List.copyOf(initial)

        fun exitRefinement(): EffectValueRefinement? = conclusion?.let {
            EffectValueRefinement(EffectCallOperands.argumentType(carriedTypes), it)
        }
    }

    class LoopBack(
        values: List<SirValue>, val proof: SirValue.Proof? = null, val progress: SirValue.Proof? = null,
    ) : SirEffectTerminator {
        val values: List<SirValue> = java.util.List.copyOf(values)
    }

    /** A continue crossing cleanup carries the reached state until the real back edge is checked. */
    class PendingLoopBack(values: List<SirValue>) : SirEffectTerminator {
        val values: List<SirValue> = java.util.List.copyOf(values)
    }

    class LoopExit(values: List<SirValue>, val proof: SirValue.Proof? = null) : SirEffectTerminator {
        val values: List<SirValue> = java.util.List.copyOf(values)
    }

    /** A selected effect call and its ordered data operands and continuations. */
    sealed interface Invocation : SirEffectTerminator {
        val target: LName
        val arguments: List<SirValue>
        val next: SirNormalEdge
        val failureState: List<SirValue.Local>
        val capturesFailure: Boolean
    }

    class Invoke(
        override val target: LName,
        arguments: List<SirValue>,
        override val next: SirNormalEdge,
        failureState: List<SirValue.Local> = emptyList(),
        override val capturesFailure: Boolean = failureState.isNotEmpty(),
        typeArguments: List<LymTerm> = emptyList(),
        universeArguments: List<CoreLevel> = emptyList(),
        valueIndices: List<LymTerm> = emptyList(),
        packsValueIndices: Boolean = false,
        /** Static evidence for this invocation's actual operands, in its lexical scope. */
        val decrease: LymTerm? = null,
    ) : Invocation {
        override val arguments: List<SirValue> = java.util.List.copyOf(arguments)
        override val failureState: List<SirValue.Local> = java.util.List.copyOf(failureState)
        val instance = EffectCallInstance(target, java.util.List.copyOf(typeArguments), java.util.List.copyOf(universeArguments), packsValueIndices)
        val typeArguments: List<LymTerm> get() = instance.typeArguments
        val valueIndices: List<LymTerm> = java.util.List.copyOf(valueIndices)
    }

    /** Bind the installed method to the evaluated receiver, selecting its virtual slot where applicable. */
    data class BindMethod(
        val target: LName, val receiver: SirValue.Local, val next: SirNormalEdge, val virtual: SirVirtualBinding? = null,
    ) : SirEffectTerminator

    sealed interface CallbackBinding : SirEffectTerminator {
        val next: SirNormalEdge
    }

    /** Issue a callback for the selected worker and any captured leading arguments. */
    class BindFunction(val instance: EffectCallInstance, override val next: SirNormalEdge, captures: List<SirValue.Local> = emptyList()) : CallbackBinding {
        constructor(target: LName, next: SirNormalEdge) : this(EffectCallInstance(target), next)

        val target: LName get() = instance.target
        val captures: List<SirValue.Local> = java.util.List.copyOf(captures)

        fun copy(instance: EffectCallInstance = this.instance, next: SirNormalEdge = this.next,
                 captures: List<SirValue.Local> = this.captures): BindFunction = BindFunction(instance, next, captures)
    }

    /** Register a view of the actual callback. Both types use the authored static prefix. */
    data class AdaptCallback(
        val ordinal: Int,
        val source: SirValue.Local,
        val sourceType: LymTerm,
        val targetType: LymTerm,
        override val next: SirNormalEdge,
    ) : CallbackBinding

    /** Invoke the callback value itself using its checked nonthrowing signature. */
    class InvokeCallback(val handle: SirValue.Local, arguments: List<SirValue>, val next: SirNormalEdge) : SirEffectTerminator {
        val arguments: List<SirValue> = java.util.List.copyOf(arguments)
    }

    /** Invoke the actual handle bound at an earlier lexical creation site. */
    class InvokeBound(
        override val target: LName, val handle: SirValue.Local, arguments: List<SirValue>, override val next: SirNormalEdge,
        failureState: List<SirValue.Local> = emptyList(),
        override val capturesFailure: Boolean = failureState.isNotEmpty(),
    ) : Invocation {
        override val arguments: List<SirValue> = java.util.List.copyOf(arguments)
        override val failureState: List<SirValue.Local> = java.util.List.copyOf(failureState)
    }

    /** A public slot is dispatched on the actual receiver, using the checked static receiver view. */
    class InvokeVirtual(
        override val target: LName,
        val slot: LName,
        val receiver: SirValue.Local,
        arguments: List<SirValue>,
        override val next: SirNormalEdge,
        val receiverType: LymTerm,
    ) : Invocation {
        override val arguments: List<SirValue> = java.util.List.copyOf(arguments)
        override val failureState: List<SirValue.Local> get() = emptyList()
        override val capturesFailure: Boolean get() = false
    }

    /** Evaluate the checked pure value at this program point and bind its single normal result. */
    data class Evaluate(
        val value: SirValue, val result: LymTerm, val next: SirNormalEdge,
        /** The result slot is followed by an erased equality to the actual evaluated term. */
        val observesResult: Boolean = false,
        /** A pure evaluation introduced for a logical observation, retained if its value is used at runtime. */
        val logicObservation: Boolean = false,
    ) : SirEffectTerminator

    /** The handler binds the thrown value followed by the reached local state. */
    sealed interface Handling : SirEffectTerminator {
        val protected: SirEffectRegion
        val handler: SirEffectRegion
        val state: SirLocalStateLayout?
        val caughtType: LymTerm?
    }

    data class Handle(
        override val protected: SirEffectRegion,
        override val handler: SirEffectRegion,
        val joinedType: LymTerm,
        val next: SirNormalEdge,
        override val state: SirLocalStateLayout? = null,
        override val caughtType: LymTerm? = null,
    ) : Handling

    /** Both regions finish in the enclosing tail position. */
    data class TerminalHandle(
        override val protected: SirEffectRegion,
        override val handler: SirEffectRegion,
        override val state: SirLocalStateLayout? = null,
        override val caughtType: LymTerm? = null,
    ) : Handling

    /** The matched arm binds a narrower view of the same caught object. */
    data class MatchException(
        val subject: SirValue.Local,
        val sourceType: LymTerm,
        val targetType: LymTerm,
        val matched: SirEffectRegion,
        val unmatched: SirEffectRegion,
        val unmatchedIsHandler: Boolean = false,
    ) : SirEffectTerminator

    /** The body binds a checked parent view of the same caught object. */
    data class UpcastException(
        val subject: SirValue.Local,
        val sourceType: LymTerm,
        val targetType: LymTerm,
        val body: SirEffectRegion,
    ) : SirEffectTerminator

    /** Two regions in the same lexical scope. Only completion of both reaches the normal successor. */
    class Cleanup(
        val protected: SirEffectRegion,
        val cleanup: SirEffectRegion,
        val protectedResult: LymTerm?,
        val cleanupResult: LymTerm?,
        val next: SirNormalEdge?,
        val state: SirLocalStateLayout? = null,
        val transfers: SirCleanupTransfers = SirCleanupTransfers(),
    ) : SirEffectTerminator

    class Raise(val value: SirValue.Local, failureState: List<SirValue.Local> = emptyList()) : SirEffectTerminator {
        val failureState: List<SirValue.Local> = java.util.List.copyOf(failureState)

        fun copy(value: SirValue.Local = this.value, failureState: List<SirValue.Local> = this.failureState): Raise =
            Raise(value, failureState)

        override fun equals(other: Any?): Boolean = other is Raise && value == other.value && failureState == other.failureState
        override fun hashCode(): Int = 31 * value.hashCode() + failureState.hashCode()
    }

    class Return(
        val value: SirValue, state: List<SirValue.Local> = emptyList(), val cleanupProof: SirValue.Proof? = null,
    ) : SirEffectTerminator {
        val state: List<SirValue.Local> = java.util.List.copyOf(state)

        override fun equals(other: Any?): Boolean =
            other is Return && value == other.value && state == other.state && cleanupProof == other.cleanupProof

        override fun hashCode(): Int = 31 * (31 * value.hashCode() + state.hashCode()) + cleanupProof.hashCode()
    }

    data object ReturnUnit : SirEffectTerminator

    /** A source return has the enclosing worker as its lexical destination. */
    class FunctionReturn(val value: SirValue, state: List<SirValue.Local> = emptyList()) : SirEffectTerminator {
        val state: List<SirValue.Local> = java.util.List.copyOf(state)

        override fun equals(other: Any?): Boolean = other is FunctionReturn && value == other.value && state == other.state
        override fun hashCode(): Int = 31 * value.hashCode() + state.hashCode()
    }
}

/**
 * The first block enters the region without a reply parameter. A normal edge within the region
 * preserves the earlier lexical slots and appends one typed reply. Allocation also binds a
 * source reference from that reply. A branch join appends its result and any carried local slots. A
 * handler enters with its caught value and carried locals already bound, independently of its first block's reply.
 * Core terms in the graph use the originating lexical scope with virtual S and E binders.
 * The worker's implicit registered-code bindings are outside the SIR calling convention.
 */
data class SirEffectBlock(
    val replyType: LymTerm?, val end: SirEffectTerminator,
    val proofDirectives: List<SirEffectProofDirective> = emptyList(),
)

class SirEffectRegion(blocks: List<SirEffectBlock>) {
    val blocks: List<SirEffectBlock> = java.util.List.copyOf(blocks)
}

class SirEffectCase(val constructor: LName, binders: List<LymTerm>, val region: SirEffectRegion) {
    val binders: List<LymTerm> = java.util.List.copyOf(binders)
}

data class SirEffectJoin(val joinedType: LymTerm, val next: SirNormalEdge, val state: SirLocalStateLayout? = null)

/** Core operands for the installed source and target class views. */
interface NominalExceptionView {
    val metadataType: LymTerm
    fun replyType(universe: CoreLevel): LymTerm
    fun operation(system: LymTerm, receiver: LymTerm, universe: CoreLevel): LymTerm
    fun narrow(receiver: LymTerm, metadata: LymTerm): LymTerm
}

fun interface NominalUpcast {
    fun apply(receiver: LymTerm): LymTerm
}

fun effectTerminators(blocks: List<SirEffectBlock>): Sequence<SirEffectTerminator> = sequence {
    for (block in blocks) {
        val end = block.end
        yield(end)
        when (end) {
            is SirEffectTerminator.Selection -> {
                yieldAll(effectTerminators(end.whenTrue.blocks))
                yieldAll(effectTerminators(end.whenFalse.blocks))
            }
            is SirEffectTerminator.Match -> for (case in end.cases) yieldAll(effectTerminators(case.region.blocks))
            is SirEffectTerminator.Handling -> {
                yieldAll(effectTerminators(end.protected.blocks))
                yieldAll(effectTerminators(end.handler.blocks))
            }
            is SirEffectTerminator.MatchException -> {
                yieldAll(effectTerminators(end.matched.blocks))
                yieldAll(effectTerminators(end.unmatched.blocks))
            }
            is SirEffectTerminator.UpcastException -> yieldAll(effectTerminators(end.body.blocks))
            is SirEffectTerminator.Cleanup -> {
                yieldAll(effectTerminators(end.protected.blocks))
                yieldAll(effectTerminators(end.cleanup.blocks))
            }
            is SirEffectTerminator.Loop -> yieldAll(effectTerminators(end.iteration.blocks))
            else -> Unit
        }
    }
}

fun effectCallInstances(blocks: List<SirEffectBlock>, staticCalls: Set<LName> = emptySet()): List<EffectCallInstance> = effectTerminators(blocks)
    .mapNotNull { end ->
        when (end) {
            is SirEffectTerminator.Invoke -> end.instance.takeUnless { end.target in staticCalls }
            is SirEffectTerminator.BindFunction -> end.instance
            else -> null
        }
    }.distinct().toList()

fun effectTargets(blocks: List<SirEffectBlock>): List<LName> = effectCallInstances(blocks)
    .map(EffectCallInstance::target).distinct()

fun effectCallbackInstances(blocks: List<SirEffectBlock>): List<EffectCallInstance> = effectTerminators(blocks)
    .filterIsInstance<SirEffectTerminator.BindFunction>().map(SirEffectTerminator.BindFunction::instance).distinct().toList()

fun effectPartialLoops(blocks: List<SirEffectBlock>): List<Pair<SirEffectTerminator.Loop, SirLoopControl.Partial>> =
    effectTerminators(blocks).filterIsInstance<SirEffectTerminator.Loop>()
        .mapNotNull { loop -> (loop.control as? SirLoopControl.Partial)?.let { loop to it } }
        .sortedBy { it.second.ordinal }.toList()

/** Lexical destinations reached outside an effect region, independently of any carried values. */
data class SirRegionExits(
    val returns: Boolean = false,
    val breaks: Boolean = false,
    val continues: Boolean = false,
    val mayEscape: Boolean = false,
) {
    internal fun merge(other: SirRegionExits): SirRegionExits = when {
        this == noRegionExits -> other
        other == noRegionExits -> this
        else -> SirRegionExits(returns || other.returns, breaks || other.breaks, continues || other.continues, mayEscape || other.mayEscape)
    }
}

private val noRegionExits = SirRegionExits()
private val functionReturnExit = SirRegionExits(returns = true)
private val loopBreakExit = SirRegionExits(breaks = true)
private val loopContinueExit = SirRegionExits(continues = true)
private val exceptionExit = SirRegionExits(mayEscape = true)

fun effectRegionExits(blocks: List<SirEffectBlock>, callMayEscape: (LName) -> Boolean = { false }): SirRegionExits =
    effectRegionExitsAtCalls(blocks) { callMayEscape(it.target) }

fun effectRegionExits(end: SirEffectTerminator, callMayEscape: (LName) -> Boolean = { false }): SirRegionExits =
    effectRegionExitsAtCalls(end) { callMayEscape(it.target) }

/** Summarize exits using facts about the actual invocation sites. */
fun effectRegionExitsAtCalls(
    blocks: List<SirEffectBlock>, callMayEscape: (SirEffectTerminator.Invocation) -> Boolean,
): SirRegionExits = blocks.fold(noRegionExits) { exits, block -> exits.merge(effectRegionExitsAtCalls(block.end, callMayEscape)) }

fun effectRegionExitsAtCalls(
    end: SirEffectTerminator, callMayEscape: (SirEffectTerminator.Invocation) -> Boolean,
): SirRegionExits {
    fun exits(region: SirEffectRegion) = effectRegionExitsAtCalls(region.blocks, callMayEscape)
    return when (end) {
        is SirEffectTerminator.FunctionReturn -> functionReturnExit
        is SirEffectTerminator.LoopExit -> loopBreakExit
        is SirEffectTerminator.LoopBack, is SirEffectTerminator.PendingLoopBack -> loopContinueExit
        is SirEffectTerminator.Raise -> exceptionExit
        is SirEffectTerminator.InvokeVirtual -> noRegionExits
        is SirEffectTerminator.Invocation -> if (callMayEscape(end)) exceptionExit else noRegionExits
        is SirEffectTerminator.Selection -> exits(end.whenTrue).merge(exits(end.whenFalse))
        is SirEffectTerminator.Match -> end.cases.fold(noRegionExits) { reached, case -> reached.merge(exits(case.region)) }
        is SirEffectTerminator.MatchException -> exits(end.matched).merge(exits(end.unmatched))
        is SirEffectTerminator.UpcastException -> exits(end.body)
        is SirEffectTerminator.Handling -> {
            val protected = exits(end.protected)
            val handler = exits(end.handler)
            protected.merge(handler).copy(mayEscape = protected.mayEscape && handler.mayEscape)
        }
        is SirEffectTerminator.Cleanup -> {
            val cleanup = exits(end.cleanup)
            if (end.cleanupResult == null) cleanup else cleanup.merge(exits(end.protected))
        }
        is SirEffectTerminator.Loop -> exits(end.iteration).copy(breaks = false, continues = false)
        else -> noRegionExits
    }
}

/** Selects the authored telescope for a runtime precondition. */
sealed interface RuntimeGuardCallee {
    val name: LName

    data class Pure(override val name: LName) : RuntimeGuardCallee

    data class Callback(val handle: SirValue.Local) : RuntimeGuardCallee {
        override val name: LName get() = LName("callback")
    }

    data class Effect(val instance: EffectCallInstance) : RuntimeGuardCallee {
        override val name: LName get() = instance.target
    }
}

/** Uses the decision signed with the specified precondition of the actual call. */
data class RuntimeGuardSite(val target: RuntimeGuardCallee, val requirementIndex: Int) {
    val callee: LName get() = target.name
}

/** The entry observation slot supplied to this guard by the actual read reply. */
data class RuntimeGuardObservation(val guard: RuntimeGuardSite, val position: Int)

fun effectBoundTargets(blocks: List<SirEffectBlock>): List<LName> = effectTerminators(blocks)
    .flatMap { end ->
        when (end) {
            is SirEffectTerminator.BindMethod -> if (end.virtual == null) sequenceOf(end.target) else emptySequence()
            is SirEffectTerminator.AllocateObject -> end.virtualFactories.asSequence()
            else -> emptySequence()
        }
    }.distinct().toList()

class SirEffectFunction(
    val name: LName,
    parameterTypes: List<LymTerm>,
    val returnType: LymTerm,
    blocks: List<SirEffectBlock>,
    /** The checked nominal layout used at the worker's own exception sites. */
    val errorType: LymTerm? = null,
    requirements: List<EffectRequirement> = emptyList(),
    val pure: Boolean = false,
    /** A null carrier leaves the Core worker polymorphic outside its local handlers. */
    val coreErrorType: LymTerm? = errorType,
    partialLoopSignatures: Map<Int, SirPartialLoopSignature> = emptyMap(),
    contextParameters: List<Int> = emptyList(),
    typeParameters: List<CoreBinding> = emptyList(),
    universeParameters: List<Int> = emptyList(),
    parameterSorts: List<CoreLevel> = List(parameterTypes.size) { level(1) },
    /** Natural measure open over the authored telescope, including its preconditions. */
    val measure: LymTerm? = null,
    /** Nominal roots named in #throws, in addition to the ordinary implicit bound. */
    declaredExceptions: List<LName> = emptyList(),
    entryObservations: List<EffectEntryObservation> = emptyList(),
    staticCalls: Set<LName> = emptySet(),
    /** Signed premises checked at virtual entries whose worker independently checks without those premises. */
    virtualEntryRequirements: List<EffectRequirement> = emptyList(),
    val certifiedResult: Boolean = false,
    ghostParameters: List<Int> = emptyList(),
) {
    /** Local leaves invoked through their checked worker without a registered capability. */
    val staticCalls: Set<LName> = java.util.Set.copyOf(staticCalls)
    val virtualEntryRequirements: List<EffectRequirement> = java.util.List.copyOf(virtualEntryRequirements)
    val universeParameters: List<Int> = java.util.List.copyOf(universeParameters)
    internal val workerUniverses: List<CoreLevel> = this.universeParameters.map(::universeParam)
    val arguments = EffectArgumentTelescope(parameterTypes, requirements, contextParameters, typeParameters,
        parameterSorts = parameterSorts, entryObservations = entryObservations, ghostParameters = ghostParameters)
    /** Authored value parameters, following S, E and the erased authored type parameters in SIR. */
    val parameterTypes: List<LymTerm> get() = arguments.parameterTypes
    val firstValueSlot: Int get() = EffectCore.ambientBinders + arguments.typeParameters.size
    /** First local that can be introduced by the body, after the complete worker telescope. */
    val firstBodySlot: Int get() = firstValueSlot + arguments.workerDomains.size
    val blocks: List<SirEffectBlock> = java.util.List.copyOf(blocks)
    val partialLoopSignatures: Map<Int, SirPartialLoopSignature> = java.util.Map.copyOf(partialLoopSignatures)
    val declaredExceptions: List<LName> = java.util.List.copyOf(declaredExceptions)
}

/** A checked Prelude request, optionally preceded by packing the raw index and entry proofs. */
class IndexedCall internal constructor(
    val operation: IndexedOperation,
    internal val constructor: SirValue.Constructor?,
    internal val universeParameters: List<Int>,
) {
    val packsIndex: Boolean get() = constructor != null
}

/** Preserve the actual constructor and its generic arguments. No other computations, effects,
 * extra fields or selection of a different proof may be dropped when forwarding a request. */
internal fun checkedIndexedCall(function: SirEffectFunction, direct: Boolean): IndexedCall? {
    val blocks = function.blocks
    val parameters = function.parameterTypes.size
    val proofs = function.arguments.requirements.size
    val first = function.firstValueSlot
    val body = function.firstBodySlot
    if (function.arguments.entryObservations.isNotEmpty() || blocks.any { it.proofDirectives.isNotEmpty() } ||
        blocks.size != (if (direct) 2 else 3)) return null
    val constructor = if (direct) {
        if (proofs != 0) return null
        null
    } else {
        val evaluation = blocks.first().end as? SirEffectTerminator.Evaluate ?: return null
        if (evaluation.next != SirNormalEdge(1) || evaluation.observesResult || evaluation.logicObservation) return null
        val pack = evaluation.value as? SirValue.Constructor ?: return null
        if (proofs == 0 || pack.fields.size != proofs + 1 || pack.fields.first() != SirValue.Local(first + 1) ||
            pack.genericArguments.any { it.maxLooseBVarIndex >= body - EffectCore.ambientBinders }) return null
        for (index in 0 until proofs) {
            val proof = pack.fields[index + 1]
            if (proof != SirValue.Local(first + parameters + index) && proof != SirValue.Proof(bound(proofs - index - 1))) return null
        }
        pack
    }
    val receiver = SirValue.Local(first)
    val index = SirValue.Local(if (direct) first + 1 else body)
    val value = SirValue.Local(first + 2)
    val next = SirNormalEdge(blocks.lastIndex)
    val operation = when (blocks[blocks.lastIndex - 1].end) {
        SirEffectTerminator.ReadIndexedSlot(receiver, index, next) -> IndexedOperation.READ
        SirEffectTerminator.WriteIndexedSlot(receiver, index, value, next) -> IndexedOperation.WRITE
        SirEffectTerminator.SnapshotIndexed(receiver, next) -> if (direct) IndexedOperation.SNAPSHOT else return null
        else -> return null
    }
    val reply = SirValue.Local(body + blocks.lastIndex - 1)
    if (parameters != operation.arity || blocks.last().end != SirEffectTerminator.Return(reply)) return null
    return IndexedCall(operation, constructor, function.universeParameters)
}

fun SirValue.Local.matchesBinder(term: LymTerm?, scopeSize: Int, firstValue: Int): Boolean =
    index in firstValue until scopeSize && term == bound(scopeSize - 1 - index)

fun SirValue.Natural.matchesLiteral(term: LymTerm): Boolean = term == CorePrelude.natLiteral(value)

fun SirValue.Text.matchesLiteral(term: LymTerm): Boolean = term == CorePrelude.textLiteral(value)

/** Canonical Core declaration identities for effect workers used by encoding and independent correspondence checking. */
object EffectCore {
    val computation = LName("lym.program.computation.Computation")
    val perform = computation.child("perform")
    val bind = computation.child("bind")
    val invoke = computation.child("invoke")
    val done = computation.child("done")
    val raise = computation.child("raise")
    val handle = computation.child("handle")
    val exit = LName("lym.program.computation.Exit")
    val continueAfterCleanupWith = preludeName("lym.program.computation.continueAfterCleanupWith")
    val continueAfterCleanupIndexed = preludeName("lym.program.computation.continueAfterCleanupIndexed")
    val restoreCallValue = preludeName("lym.program.computation.restoreCallValue")
    private val heapOperation = LName("lym.program.computation.HeapOp")
    val readField = heapOperation.child("readField")
    val writeField = heapOperation.child("writeField")
    val inspect = heapOperation.child("inspect")
    val update = heapOperation.child("update")
    val allocate = heapOperation.child("allocate")
    val reference = LName("lym.program.identity.Ref")
    val function = LName("lym.program.identity.Fn")
    val objectValue = LName("lym.program.places.ObjectValue")
    val nominalOrigin = LName("lym.program.places.AllocationOrigin.nominal")
    val publishedCode = LName("lym.program.computation.PublishedCode")
    val registeredName = LName("lym.program.linking.RegisteredName")
    val callRegistered = preludeName("lym.program.linking.callRegistered")
    const val ambientBinders = 2
    const val callCapabilityBinders = 3

    fun functionHandle(system: LymTerm, arguments: LymTerm, result: LymTerm): LymTerm =
        functionHandle(system, LymTerm.Lam(arguments, result))

    fun functionHandle(system: LymTerm, family: LymTerm.Lam, universe: CoreLevel = level(0)): LymTerm =
        listOf(system, family.domain, family).fold(
            LymTerm.Const(function, listOf(level(0), universe, universe)) as LymTerm, LymTerm::App)
}
