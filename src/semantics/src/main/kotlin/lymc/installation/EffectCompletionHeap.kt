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
import lymc.core.type
import lymc.core.weaken
import lymc.signature.preludeMember
import lymc.sir.EffectCore
import lymc.sir.NominalFieldOperand

internal data class CompletionObjectShape(
    val descriptor: LymTerm, val address: LymTerm, val separatedLayout: LymTerm? = null, val metadata: LymTerm? = null,
) {
    fun at(value: LymTerm): CompletionObjectPlace {
        val actual = metadata?.let { LymTerm.App(it, value) }
        fun specialize(term: LymTerm): LymTerm = if (actual == null) term else LymTerm.App(term, actual)
        return CompletionObjectPlace(specialize(descriptor), LymTerm.App(address, value), separatedLayout?.let(::specialize))
    }

    fun map(transform: (LymTerm) -> LymTerm): CompletionObjectShape =
        CompletionObjectShape(transform(descriptor), transform(address), separatedLayout?.let(transform), metadata?.let(transform))
}

internal fun CheckedNominalInstance.objectShape(rank: CoreLevel, separateFields: Boolean): CompletionObjectShape {
    val separation = if (separateFields) separatedFieldLayoutAt(rank) else null
    val metadata = layout.stable?.metadataAccessor?.let(::apply)
    return CompletionObjectShape(descriptorAt(rank), apply(layout.addressAccessor), separation, metadata)
}

/** A nominal allocation located in the heap at the current proof point. */
internal data class CompletionObjectPlace(val descriptor: LymTerm, val address: LymTerm, val separatedLayout: LymTerm? = null) {
    fun map(transform: (LymTerm) -> LymTerm): CompletionObjectPlace =
        CompletionObjectPlace(transform(descriptor), transform(address), separatedLayout?.let(transform))
}

/** A position is sufficient for a typed projection. Only a nominal
 * allocation witness also grants a layout and a directory entry. */
internal sealed interface HeapPosition {
    val position: LymTerm
    val address: LymTerm
    fun map(transform: (LymTerm) -> LymTerm): HeapPosition
}

internal data class ProjectedPosition(override val address: LymTerm, override val position: LymTerm) : HeapPosition {
    override fun map(transform: (LymTerm) -> LymTerm) = ProjectedPosition(transform(address), transform(position))
}

internal data class CompletionObject(
    val place: CompletionObjectPlace, override val position: LymTerm, val declaration: LymTerm,
    val slots: List<EffectProofVirtualSlot> = emptyList(),
    val borrowed: CompletionBorrowedField? = null,
) : HeapPosition {
    val descriptor: LymTerm get() = place.descriptor
    override val address: LymTerm get() = place.address

    override fun map(transform: (LymTerm) -> LymTerm): CompletionObject =
        CompletionObject(place.map(transform), transform(position), transform(declaration),
            slots.map { it.copy(handle = transform(it.handle)) }, borrowed?.map(transform))
}

/** A field in an open receiver identifies a member of its actual allocation. */
internal data class CompletionFieldPlace(val type: LymTerm, val address: LymTerm, val key: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm) = CompletionFieldPlace(transform(type), transform(address), transform(key))

    fun witnessType(world: LymTerm, rank: CoreLevel, heap: LymTerm): LymTerm =
        applyConstant(nominalFieldAtType, listOf(rank), arguments(world, rank, heap))

    fun witnessObject(
        world: LymTerm, rank: CoreLevel, heap: LymTerm, proof: LymTerm, accessor: (LName) -> LName,
    ): CompletionObject {
        val operands = arguments(world, rank, heap) + proof
        fun project(name: String): LymTerm = applyConstant(accessor(nominalFieldAtType.child(name)), listOf(rank), operands)
        return CompletionObject(CompletionObjectPlace(project("actual"), address), project("position"), project("declared"),
            borrowed = CompletionBorrowedField(type, key, project("field")))
    }

    fun witness(world: LymTerm, rank: CoreLevel, heap: LymTerm, known: CompletionObject): LymTerm =
        CompletionField(world, rank, type, address, key, known.descriptor, known.borrowed?.member).at(heap, known)

    fun find(kernel: LymKernel, scope: CoreContext, objects: List<CompletionObject>): CompletionObject? = objects.firstOrNull {
        val borrowed = it.borrowed
        kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), address, it.address) &&
            (borrowed == null || borrowed.key == key && kernel.isTypeDefEq(scope, borrowed.type, type))
    }

    private fun arguments(world: LymTerm, rank: CoreLevel, heap: LymTerm): List<LymTerm> =
        listOf(world, heap, address, applyConstant(nominalFieldView, listOf(rank), listOf(type, key)), key)
}

internal data class CompletionBorrowedField(val type: LymTerm, val key: LymTerm, val member: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm) = CompletionBorrowedField(transform(type), transform(key), transform(member))
}

internal fun findCompletionObject(
    kernel: LymKernel, scope: CoreContext, place: CompletionObjectPlace, objects: List<CompletionObject>,
): CompletionObject? {
    objects.firstOrNull { it.address == place.address && it.descriptor == place.descriptor }?.let { return it }
    if (objects.isEmpty()) return null
    val descriptionType = kernel.infer(scope, place.descriptor)
    return objects.firstOrNull {
        kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), place.address, it.address) &&
            kernel.isDefEq(scope, descriptionType, place.descriptor, it.descriptor)
    }
}

internal data class CompletionHeapStep(
    val reply: LymTerm, val heap: LymTerm, val evidence: LymTerm, val objects: List<CompletionObject>,
    val projectionChange: CompletedProjectionChange? = null,
    val read: CompletedHeapRead? = null,
)

internal data class CompletedHeapRead(val projection: HeapReadProjection, val receiver: HeapPosition)

/** Checked heap changes that can be used to carry projection evidence to the next heap. */
internal sealed interface CompletedProjectionChange {
    val before: LymTerm
    val after: LymTerm
    fun map(transform: (LymTerm) -> LymTerm): CompletedProjectionChange

    data class Write(
        override val before: LymTerm, override val after: LymTerm, val target: EffectProofProjection,
        val receiver: HeapPosition, val nominal: CompletedNominalWrite? = null,
    ) : CompletedProjectionChange {
        val at get() = receiver.position
        override fun map(transform: (LymTerm) -> LymTerm): Write = Write(
            transform(before), transform(after), target.map(transform), receiver.map(transform), nominal?.map(transform))
    }

    data class Allocate(
        override val before: LymTerm, override val after: LymTerm, val cell: LymTerm, val origin: LymTerm,
        val value: LymTerm, val previousObjects: List<CompletionObject>,
    ) : CompletedProjectionChange {
        override fun map(transform: (LymTerm) -> LymTerm): Allocate = Allocate(
            transform(before), transform(after), transform(cell), transform(origin), transform(value),
            previousObjects.map { it.map(transform) })
    }

    /** An invocation only preserves projections independently framed by its
     * access law. Every other projection has unknown contents at this exit. */
    data class Framed(
        override val before: LymTerm, override val after: LymTerm, val reads: List<ObservedHeapEquality>,
    ) : CompletedProjectionChange {
        override fun map(transform: (LymTerm) -> LymTerm): Framed =
            Framed(transform(before), transform(after), reads.map { it.map(transform) })
    }

    data class SameHeap(
        override val before: LymTerm, override val after: LymTerm, val equality: LymTerm, val previousObjects: List<CompletionObject>,
    ) : CompletedProjectionChange {
        override fun map(transform: (LymTerm) -> LymTerm): SameHeap = SameHeap(
            transform(before), transform(after), transform(equality), previousObjects.map { it.map(transform) })
    }
}

internal data class CompletedNominalWrite(val field: CompletionField, val witnessed: LymTerm, val layout: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm): CompletedNominalWrite =
        CompletedNominalWrite(field.map(transform), transform(witnessed), transform(layout))
}

private val semantics = LName("lym.program.semantics")
private val objectHeap = LName("lym.program.heap")
private val heapType = semantics.child("Heap")
private val heapStep = semantics.child("HeapStep")
private val newestRef = semantics.preludeMember("newestRef")
private val freshHeapPosition = semantics.child("freshHeapPosition")
private val keepHeapPosition = semantics.child("keepHeapPosition")
private val allocateCellWithOrigin = semantics.child("allocateCellWithOrigin")
private val freshNominalDescription = semantics.child("freshNominalDescription")
private val nominalDescriptionAfterAllocation = semantics.child("nominalDescriptionAfterAllocation")
private val keptAllocationDescription = semantics.child("keptAllocationDescription")
private val allocationPosition = semantics.child("NominalAllocationPosition")
private val allocationDescription = semantics.child("RegisteredDescription")
private val allocationReady = semantics.child("NominalAllocationReady")
private val allocationReadyIntro = semantics.child("nominalAllocationReadyIntro")
private val withAllocationReady = semantics.child("withNominalAllocationReady")
private val objectFieldKey = objectHeap.child("ObjectFieldKey")
private val nominalFieldView = objectHeap.child("nominalFieldView")
private val selectedObjectField = objectHeap.child("registry.selectedObjectField")
private val certifyObjectField = objectHeap.child("certifyObjectField")
private val fieldProjection = LName("lym.program.places.fieldProjection")
private val nominalFieldAtType = semantics.child("NominalFieldAt")
private val nominalFieldAt = nominalFieldAtType.child("intro")
private val readNominalField = semantics.child("readNominalField")
private val putNominalField = semantics.child("putNominalField")
private val readPart = semantics.child("readPart")
private val putPart = semantics.child("putPart")
private val option = LName("lym.core.Option")
private val truth = LName("lym.core.True.intro")
private val readFieldStep = heapStep.child("readField")
private val writeFieldStep = heapStep.child("writeField")
private val inspectStep = heapStep.child("inspect")
private val updateStep = heapStep.child("update")
private val allocationStep = heapStep.child("allocate")
private val reference = EffectCore.reference.child("intro")
private val unit = CorePrelude.UNIT.child("unit")

internal val completionPositionType = semantics.child("PositionTransport")
internal val completionDirectoryType = semantics.child("KeepsDescriptions")
private val completionCellProjection = completionPositionType.child("cell")
internal val completionTransportProjections = setOf(completionCellProjection)

internal val completionHeapReferences: Set<LName> = setOf(
    newestRef, freshHeapPosition, keepHeapPosition, allocateCellWithOrigin, freshNominalDescription,
    nominalDescriptionAfterAllocation, keptAllocationDescription, completionPositionType, completionDirectoryType, objectFieldKey,
    allocationPosition, allocationDescription, allocationReady, allocationReadyIntro, withAllocationReady,
    EffectCore.objectValue, reference, nominalFieldView, selectedObjectField, certifyObjectField,
    nominalFieldAtType, nominalFieldAt, readNominalField, putNominalField, option, option.child("some"), truth,
    readFieldStep, writeFieldStep, allocationStep, CorePrelude.EQ_REFL, unit,
    readPart, putPart, inspectStep, updateStep, fieldProjection,
)

internal val liveHeapProjection = semantics.child("LiveState.heap")
private val heapWorldProjection = heapType.child("world")
internal val completionHeapProjections = setOf(liveHeapProjection, heapWorldProjection)
internal val completionBorrowedFieldProjections = listOf("actual", "position", "declared", "field").map(nominalFieldAtType::child)

internal fun CompletionObjectPlace.positionType(world: LymTerm, rank: CoreLevel, heap: LymTerm): LymTerm =
    applyConstant(allocationPosition, listOf(rank), listOf(world, heap, address, descriptor))

internal fun CompletionObjectPlace.descriptionType(world: LymTerm, rank: CoreLevel, heap: LymTerm): LymTerm =
    applyConstant(allocationDescription, listOf(rank), listOf(world, heap, address, descriptor))

internal fun allocationReadiness(
    world: LymTerm, rank: CoreLevel, heap: LymTerm, objects: List<CompletionObjectPlace>, tail: LymTerm,
): LymTerm = objects.foldRight(tail) { known, rest ->
    applyConstant(allocationReady, listOf(rank), listOf(world, heap, known.address, known.descriptor, rest))
}

internal fun allocationReadinessProof(
    world: LymTerm, rank: CoreLevel, heap: LymTerm, objects: List<CompletionObject>, tail: LymTerm, tailProof: LymTerm,
): LymTerm {
    val levels = listOf(rank)
    var proposition = tail
    var proof = tailProof
    for (known in objects.asReversed()) {
        val arguments = listOf(world, heap, known.address, known.descriptor, proposition)
        proof = applyConstant(allocationReadyIntro, levels, arguments + listOf(known.position, known.declaration, proof))
        proposition = applyConstant(allocationReady, levels, arguments)
    }
    return proof
}

/** Use position witnesses only while constructing the continuation's proposition. */
internal fun useAllocationReadiness(
    scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm, objects: List<CompletionObjectPlace>, tail: LymTerm,
    evidence: LymTerm, goal: LymTerm, continueProof: (CoreContext, List<CompletionObject>, LymTerm) -> LymTerm,
): LymTerm {
    val levels = listOf(rank)
    val suffixes = MutableList(objects.size + 1) { tail }
    for (index in objects.indices.reversed()) {
        val known = objects[index]
        suffixes[index] = applyConstant(allocationReady, levels,
            listOf(world, heap, known.address, known.descriptor, suffixes[index + 1]))
    }
    fun open(current: CoreContext, index: Int, ready: LymTerm): LymTerm {
        val added = current.size - scope.size
        if (index == objects.size) {
            val restored = objects.mapIndexed { slot, known ->
                val later = (objects.lastIndex - slot) * 3
                val place = known.map { it.weaken(added) }
                CompletionObject(place, bound(later + 2), bound(later + 1))
            }
            return continueProof(current, restored, ready)
        }
        val known = objects[index]
        val arguments = listOf(world, heap, known.address, known.descriptor).map { it.weaken(added) }
        val position = applyConstant(allocationPosition, levels, arguments)
        val declared = applyConstant(allocationDescription, levels, arguments).weaken(1)
        val rest = suffixes[index + 1].weaken(added)
        val inner = current.extend("position", position).extend("declared", declared).extend("ready", rest.weaken(2))
        val body = open(inner, index + 1, bound(0))
        val use = LymTerm.Lam(position, LymTerm.Lam(declared, LymTerm.Lam(rest.weaken(2), body)))
        return applyConstant(withAllocationReady, levels, arguments + listOf(rest, goal.weaken(added), ready, use))
    }
    return open(scope, 0, evidence)
}

/** Restore each known allocation at the actual heap reached by a completed run. */
internal fun transportCompletionObjects(
    world: LymTerm, rank: CoreLevel, beforeHeap: LymTerm, afterHeap: LymTerm, positions: LymTerm, directory: LymTerm,
    objects: List<CompletionObject>, accessor: (LName) -> LName,
): List<CompletionObject> {
    if (objects.isEmpty()) return objects
    val levels = listOf(rank)
    val referenceLevels = listOf(level(0), rank)
    val endpoints = listOf(world, beforeHeap, afterHeap)
    val movePosition = accessor(completionCellProjection)
    return objects.map { known ->
        val whole = applyConstant(EffectCore.objectValue, levels, listOf(known.descriptor))
        val ref = applyConstant(reference, referenceLevels, listOf(world, whole, known.address))
        val position = applyConstant(movePosition, levels, endpoints + listOf(positions, whole, ref, known.position))
        val declaration = applyConstant(keptAllocationDescription, levels, listOf(world, whole, beforeHeap, afterHeap,
            directory, ref, known.position, known.descriptor, known.declaration))
        known.copy(position = position, declaration = declaration)
    }
}

internal fun EffectProofProjection.allocation(
    kernel: LymKernel, scope: CoreContext, rank: CoreLevel, objects: List<CompletionObject>,
): CompletionObject? = objects.firstOrNull {
    kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), receiverAddress, it.address) &&
        kernel.isTypeDefEq(scope, cellType, applyConstant(EffectCore.objectValue, listOf(rank), listOf(it.descriptor)))
}

internal fun completeHeapRequest(
    kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm, request: EffectProofStep.Request,
    objects: List<CompletionObject>, trackProjectionChanges: Boolean, accessor: (LName) -> LName,
    projected: HeapPosition?,
): CompletionHeapStep {
    val proof = CompletionHeap(kernel, scope, world, heap, rank, trackProjectionChanges, accessor)
    request.allocation?.let { return proof.allocate(it, objects) }
    request.field?.let { return proof.field(it, objects) }
    request.projection?.let { return proof.project(it, objects, projected) }
    unsupported("the request has no supported heap input evidence")
}

internal fun completionFieldProjection(
    world: LymTerm, rank: CoreLevel, field: NominalFieldOperand, receiver: LymTerm, descriptor: LymTerm,
): HeapReadProjection = CompletionField(world, rank, field.type, LymTerm.App(field.addressAccessor, receiver), field.key,
    descriptor).projection()

/** The same checked member supplies the nominal request witness and the logical projection. */
internal class CompletionField(
    private val world: LymTerm, private val rank: CoreLevel, val fieldType: LymTerm, val address: LymTerm,
    val key: LymTerm, private val descriptor: LymTerm, private val knownMember: LymTerm? = null,
) {
    val view = term(nominalFieldView, fieldType, key)
    val member = knownMember ?: term(certifyObjectField, descriptor, view,
        term(selectedObjectField, descriptor, view, LymTerm.Const(truth)), CorePrelude.eqRefl(type(rank), fieldType, rank.succ().succ()))
    private val keyType = LymTerm.Const(objectFieldKey)
    private val named = CorePrelude.eqRefl(applyConstant(option, listOf(level(0)), listOf(keyType)),
        applyConstant(option.child("some"), listOf(level(0)), listOf(keyType, key)))

    fun at(heap: LymTerm, known: CompletionObject): LymTerm = term(nominalFieldAt, world, heap, address, view, key,
        descriptor, known.declaration, known.position, member, named)

    fun map(transform: (LymTerm) -> LymTerm): CompletionField =
        CompletionField(transform(world), rank, transform(fieldType), transform(address), transform(key), transform(descriptor),
            knownMember?.let(transform))

    fun projection(): HeapReadProjection {
        val cell = term(EffectCore.objectValue, descriptor)
        val ref = applyConstant(reference, listOf(level(0), rank), listOf(world, cell, address))
        return HeapReadProjection(world, cell, fieldType, ref, term(fieldProjection, descriptor, view, member, key, named), this)
    }

    private fun term(name: LName, vararg arguments: LymTerm): LymTerm = applyConstant(name, listOf(rank), arguments.asList())
}

private class CompletionHeap(
    private val kernel: LymKernel, private val scope: CoreContext, private val world: LymTerm,
    private val heap: LymTerm, private val rank: CoreLevel, private val trackProjectionChanges: Boolean,
    private val accessor: (LName) -> LName,
) {
    private val levels = listOf(rank)
    private val refLevels = listOf(level(0), rank)

    fun allocate(operation: EffectProofAllocation, objects: List<CompletionObject>): CompletionHeapStep {
        val (descriptor, cell, origin, value) = operation
        val beforeWorld = term(accessor(heapWorldProjection), world, heap)
        val reply = applyConstant(newestRef, refLevels, listOf(world, cell, beforeWorld))
        val after = term(allocateCellWithOrigin, world, cell, heap, origin, value)
        val evidence = term(allocationStep, world, cell, heap, origin, value)
        val position = term(freshHeapPosition, world, cell, heap)
        val declaration = term(freshNominalDescription, world, heap, descriptor, value)
        val place = CompletionObjectPlace(descriptor, LymTerm.App(operation.replyAddress, reply), operation.layout)
        val allocated = CompletionObject(place, position, declaration, operation.slots)
        val preserved = objects.map { preserve(it, cell, origin, value) }
        val change = if (trackProjectionChanges && objects.isNotEmpty()) {
            CompletedProjectionChange.Allocate(heap, after, cell, origin, value, objects)
        } else null
        return CompletionHeapStep(reply, after, evidence, preserved + allocated, change)
    }

    fun field(operation: EffectProofField, objects: List<CompletionObject>): CompletionHeapStep {
        val (fieldType, receiver, key, written) = operation
        val known = CompletionFieldPlace(fieldType, receiver, key).find(kernel, scope, objects)
            ?: unsupported("the requested receiver has no witnessed allocation in the current heap")
        val selected = CompletionField(world, rank, fieldType, receiver, key, known.descriptor, known.borrowed?.member)
        val at = selected.at(heap, known)
        val inputs = listOf(world, fieldType, heap, receiver, key, at)
        if (written == null) {
            val read = if (trackProjectionChanges) CompletedHeapRead(selected.projection(), known) else null
            // Use the same typed projection as heap assertions. Both forms reduce
            // to the very same field read in the checked atomic step.
            val reply = read?.projection?.read(rank, heap, known.position)
                ?: term(readNominalField, world, heap, receiver, selected.view, key, at)
            return CompletionHeapStep(reply,
                heap, applyConstant(readFieldStep, levels, inputs), objects, read = read)
        }
        val after = term(putNominalField, world, heap, receiver, selected.view, key, at, written)
        val change = if (trackProjectionChanges) {
            val projection = selected.projection()
            val target = EffectProofProjection(projection.whole, projection.type, receiver, projection.reference, projection.path, written)
            val nominal = known.place.separatedLayout?.let { CompletedNominalWrite(selected, at, it) }
            CompletedProjectionChange.Write(heap, after, target, known, nominal)
        } else null
        return CompletionHeapStep(LymTerm.Const(unit), after, applyConstant(writeFieldStep, levels, inputs + written), objects, change)
    }

    fun project(operation: EffectProofProjection, objects: List<CompletionObject>, position: HeapPosition?): CompletionHeapStep {
        val (cell, part, _, ref, path, written) = operation
        val known = position ?: unsupported("the projected receiver has no witnessed allocation of its checked cell type in the current heap")
        val inputs = listOf(world, cell, part, heap, ref, path, known.position)
        if (written == null) {
            val read = if (trackProjectionChanges) CompletedHeapRead(HeapReadProjection(world, cell, part, ref, path), known) else null
            return CompletionHeapStep(applyConstant(readPart, levels, inputs), heap,
                applyConstant(inspectStep, levels, inputs), objects, read = read)
        }
        // A projected update replaces stored data while preserving the heap's world and allocation origins.
        val update = inputs + written
        val after = applyConstant(putPart, levels, update)
        val observed = if (trackProjectionChanges) CompletedProjectionChange.Write(heap, after, operation, known) else null
        return CompletionHeapStep(LymTerm.Const(unit), after, applyConstant(updateStep, levels, update), objects, observed)
    }

    private fun preserve(known: CompletionObject, cell: LymTerm, origin: LymTerm, value: LymTerm): CompletionObject {
        val whole = term(EffectCore.objectValue, known.descriptor)
        val ref = applyConstant(reference, refLevels, listOf(world, whole, known.address))
        val position = term(keepHeapPosition, world, whole, cell, heap, ref, known.position)
        val declaration = term(nominalDescriptionAfterAllocation, world, whole, cell, heap, ref, known.position,
            known.descriptor, known.declaration, origin, value)
        return known.copy(position = position, declaration = declaration)
    }

    private fun term(name: LName, vararg arguments: LymTerm): LymTerm = applyConstant(name, levels, arguments.asList())
}

private fun unsupported(reason: String): Nothing = throw CoreKernelException("cannot establish heap completion: $reason")
