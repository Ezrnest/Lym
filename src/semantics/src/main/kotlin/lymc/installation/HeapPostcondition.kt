package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.succ
import lymc.core.termDependencies
import lymc.core.weaken
import lymc.signature.NominalFieldName
import lymc.signature.preludeName
import lymc.sir.IndexedBackingProjection
import lymc.sir.IndexedObjectOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.RecordFieldBinding
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit

private val heap = LName("lym.program.semantics.Heap")
private val readPart = LName("lym.program.semantics.readPart")
private val exists = LName("lym.logic.Exists")
private val existsElim = LName("lym.logic.existsElim")
private val observedAtNominalPosition = LName("lym.program.semantics.observedAtNominalPosition")
private val advanceProjection = LName("lym.program.semantics.advanceComposedProjection")
private val readUpdatedPart = LName("lym.program.semantics.readUpdatedPart")
private val partHoldsAt = LName("lym.program.semantics.partHoldsAt")
private val partHoldsRead = LName("lym.program.semantics.partHoldsRead")
private val keepReadAcrossUpdate = LName("lym.program.semantics.keepReadAcrossUpdate")
private val distinctClassAllocationNumbers = LName("lym.program.semantics.distinctClassAllocationNumbers")
private val differentAllocationClasses = LName("lym.program.semantics.differentAllocationClasses")
private val differentAllocationNumbers = LName("lym.program.semantics.differentAllocationNumbers")
private val differentAllocationKinds = LName("lym.program.semantics.differentAllocationKinds")
private val readPartAfterAllocation = LName("lym.program.semantics.readPartAfterAllocation")
private val readDistinctFieldAfterWrite = LName("lym.program.semantics.readDistinctFieldAfterWrite")
private val readNominalFieldAcrossAllocations = LName("lym.program.semantics.readNominalFieldAcrossAllocations")
private val nominalFieldKeysApart = LName("lym.program.semantics.nominalFieldKeysApart")
private val slotLens = LName("lym.program.heap.arrayBodySlotLens")
private val lensWrite = LName("lym.program.heap.StoreLens.write.\$accessor")
private val lensReadWritten = LName("lym.program.heap.StoreLens.readWritten.\$accessor")
private val eqSym = preludeName("lym.core.eqSym")
private val eqTrans = preludeName("lym.core.eqTrans")
private val transport = preludeName("lym.core.transport")
internal val readNominalFieldInEqualHeap = LName("lym.program.semantics.readNominalFieldInEqualHeap")

internal val heapPostconditionReferences = setOf(heap, readPart, exists, existsElim, exists.child("intro"), observedAtNominalPosition, advanceProjection,
    keepReadAcrossUpdate, differentAllocationNumbers, differentAllocationKinds, distinctClassAllocationNumbers, differentAllocationClasses,
    readPartAfterAllocation, readDistinctFieldAfterWrite, nominalFieldKeysApart, readUpdatedPart, partHoldsAt, partHoldsRead,
    slotLens, lensWrite, lensReadWritten, eqSym, eqTrans, transport) +
    exitObservationReferences + indexedObjectReferences + readNominalFieldAcrossAllocations + addressSeparationReferences

internal class HeapObservationLayouts(
    private val resolveField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    private val resolveIndexed: (CoreContext, LymTerm) -> IndexedObjectOperand?,
    private val recordReference: ((LName) -> Unit)? = null,
    val recordAccessor: (LName) -> RecordFieldBinding? = { null },
    private val admissions: NominalCompletionAdmissions? = null,
) {
    fun select(kernel: LymKernel, scope: CoreContext, parameter: SirHeapReceiver.Parameter, argument: LymTerm): LymTerm =
        parameter.select(kernel, scope, argument, recordAccessor, recordReference)

    fun place(kernel: LymKernel, scope: CoreContext, rank: CoreLevel, receiver: LymTerm): CompletionObjectPlace {
        val domain = kernel.whnf(scope, kernel.infer(scope, receiver))
        val layout = admissions?.layoutOf(domain) ?: throw CoreKernelException("a selected reference needs a checked allocation layout")
        return admissions.shape(scope, rank, layout, domain).at(receiver)
    }

    fun indexed(scope: CoreContext, receiver: LymTerm): IndexedObjectOperand? =
        resolveIndexed(scope, receiver)?.also { indexed ->
            recordReference?.let { record ->
                termDependencies(indexed.addressAccessor, indexed.arrayType).forEach(record)
            }
        }

    fun field(scope: CoreContext, identity: NominalFieldName, receiver: LymTerm): NominalFieldOperand? =
        resolveField(scope, identity, receiver)?.also { field ->
            recordReference?.let { record ->
                termDependencies(field.addressAccessor, field.key).forEach(record)
                termDependencies(field.type, null).forEach(record)
            }
        }

    fun type(scope: CoreContext, projection: SirHeapProjection, receiverType: LymTerm): LymTerm = when (projection) {
        is SirHeapProjection.Field -> field(scope, projection.field, receiverType)?.type
        SirHeapProjection.IndexedContents -> indexed(scope, receiverType)?.arrayType
    } ?: throw CoreKernelException("heap observation needs a projection of its checked receiver")
}

/** Recover observation domains from the authored signature, including on thin interface import. */
internal fun checkHeapPostcondition(
    kernel: LymKernel, scope: CoreContext, firstValue: Int, valueCount: Int, claim: SirHeapPost, layouts: HeapObservationLayouts,
) {
    if (claim.observations.distinct().size != claim.observations.size) {
        throw CoreKernelException("invalid heap postcondition observation list")
    }
    val domains = mutableMapOf<Pair<SirHeapReceiver, SirHeapProjection>, LymTerm>()
    var current = scope
    for ((slot, observation) in claim.observations.withIndex()) {
        val input = observation.receiver
        val domain = if (input is SirHeapReceiver.Observed) {
            val path = input.path
            if (path.index >= slot || claim.observations[path.index].receiver is SirHeapReceiver.Observed ||
                observation.phase == SirHeapPhase.ENTRY && claim.observations[path.index].phase != SirHeapPhase.ENTRY) {
                throw CoreKernelException("heap selection needs an earlier, direct observation")
            }
            val subject = layouts.select(kernel, current, path, bound(slot - path.index - 1))
            layouts.type(current, observation.projection, kernel.infer(current, subject))
        } else {
            if (input == SirHeapReceiver.Result && (claim.exit != SirPostExit.RETURNED || observation.phase != SirHeapPhase.EXIT)) {
                throw CoreKernelException("result heap observations require the normal exit")
            }
            domains.getOrPut(input to observation.projection) {
                val reference = if (input is SirHeapReceiver.Parameter) {
                    if (input.index !in 0 until valueCount) throw CoreKernelException("invalid heap observation receiver")
                    layouts.select(kernel, scope, input, bound(scope.size - 1 - firstValue - input.index))
                } else bound(0)
                layouts.type(scope, observation.projection, kernel.infer(scope, reference))
            }.weaken(slot)
        }
        current = current.extend(null, domain)
    }
    if (!kernel.isProposition(current, claim.proposition)) throw CoreKernelException("invalid heap postcondition proposition")
}

/** The logical projection takes a heap and the typed position of the same installed object. */
internal class HeapObservationReader(
    val place: CompletionObjectPlace, val root: HeapReadProjection,
) {
    val type get() = root.type
    val nominalField get() = root.nominal

    fun map(transform: (LymTerm) -> LymTerm): HeapObservationReader =
        HeapObservationReader(place.map(transform), root.map(transform))

    fun observe(rank: CoreLevel, state: LymTerm, position: LymTerm): LymTerm = root.read(rank, state, position)

    fun afterWrites(
        kernel: LymKernel, scope: CoreContext, rank: CoreLevel, state: LymTerm, objectAt: CompletionObject,
        changes: List<CompletedProjectionChange>, facts: () -> ExitObservationProofs,
    ): ObservedHeapEquality? = root.afterWrites(kernel, scope, rank, state, objectAt, changes, facts)
}

internal data class ObservedHeapEquality(
    val type: LymTerm, val actual: LymTerm, val value: LymTerm, val proof: LymTerm, val readBack: LymTerm? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm): ObservedHeapEquality =
        ObservedHeapEquality(transform(type), transform(actual), transform(value), transform(proof), readBack?.let(transform))

    /** Move the whole dependent observation, including its position and declaration,
     * to the value established for this read. Keep its type available for the next binder. */
    fun transportProof(rank: CoreLevel, statement: LymTerm, evidence: LymTerm): LymTerm.Let? {
        val body = statement.abstractOccurrences(actual) ?: return null
        val moved = applyConstant(transport, listOf(rank.succ(), level(0)),
            listOf(type, LymTerm.Lam(type, body), actual, value, proof, evidence))
        return LymTerm.Let(body.instantiateArguments(listOf(value)), moved, bound(0))
    }
}

/** Prove the predicate at the checked values once, then transport to the actual observations. */
internal fun proveWithHeapObservations(
    rank: CoreLevel, arguments: List<LymTerm>, equalities: List<IndexedValue<ObservedHeapEquality>>,
    propositionUnderBinder: (List<LymTerm>) -> LymTerm, proveAt: (List<LymTerm>) -> LymTerm,
): LymTerm {
    if (equalities.isEmpty()) return proveAt(arguments)
    val values = arguments.toMutableList()
    for ((slot, equality) in equalities) values[slot] = equality.value
    var proof = proveAt(values)
    val sort = rank.succ()
    for ((slot, equality) in equalities.asReversed()) {
        val formal = values.mapIndexed { index, value -> if (index == slot) bound(0) else value.weaken(1) }
        val predicate = LymTerm.Lam(equality.type, propositionUnderBinder(formal))
        val reverse = applyConstant(eqSym, listOf(sort), listOf(equality.type, equality.actual, equality.value, equality.proof))
        proof = applyConstant(transport, listOf(sort, level(0)), listOf(equality.type, predicate, equality.value,
            equality.actual, reverse, proof))
        values[slot] = arguments[slot]
    }
    return proof
}

private fun IndexedBackingProjection.slot(rank: CoreLevel, element: LymTerm) =
    applyConstant(slotLens, listOf(rank), listOf(type, element, length, operations, index))

/** For a sibling observation, the composed request is definitionally a
 * write of the whole new parent. Take its registered key and read its
 * previous value in the heap immediately before this very request. */
private fun CompletedProjectionChange.Write.parentWrite(
    world: LymTerm, rank: CoreLevel, value: LymTerm,
): Pair<CompletedNominalWrite, LymTerm>? {
    nominal?.let { return it to value }
    val backing = target.backing ?: return null
    val key = backing.fieldKey ?: return null
    val receiver = receiver as? CompletionObject ?: return null
    val layout = receiver.place.separatedLayout ?: return null
    val field = CompletionField(world, rank, backing.type, target.receiverAddress, key, receiver.descriptor)
    val old = field.projection().read(rank, before, at)
    val updated = applyConstant(lensWrite, listOf(rank, rank),
        listOf(backing.type, target.partType, backing.slot(rank, target.partType), old, value))
    return CompletedNominalWrite(field, field.at(before, receiver), layout) to updated
}

internal data class HeapReadProjection(
    val world: LymTerm, val whole: LymTerm, val type: LymTerm, val reference: LymTerm, val path: LymTerm,
    val nominal: CompletionField? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm): HeapReadProjection = HeapReadProjection(
        transform(world), transform(whole), transform(type), transform(reference), transform(path), nominal?.map(transform))

    fun read(rank: CoreLevel, state: LymTerm, position: LymTerm): LymTerm =
        applyConstant(readPart, listOf(rank), listOf(world, whole, type, state, reference, path, position))

    fun holdAt(rank: CoreLevel, state: LymTerm, position: LymTerm, saved: LymTerm, same: LymTerm): LymTerm =
        applyConstant(partHoldsAt, listOf(rank), listOf(world, whole, type, reference, path, saved, state, position, same))

    fun heldRead(rank: CoreLevel, state: LymTerm, position: LymTerm, saved: LymTerm, held: LymTerm): LymTerm =
        applyConstant(partHoldsRead, listOf(rank), listOf(world, whole, type, reference, path, saved, state, held, position))

    fun afterWrites(
        kernel: LymKernel, scope: CoreContext, rank: CoreLevel, state: LymTerm, objectAt: HeapPosition,
        changes: List<CompletedProjectionChange>, facts: () -> ExitObservationProofs,
    ): ObservedHeapEquality? {
        if (changes.isEmpty()) return null
        val levels = listOf(rank)
        val heapType = applyConstant(heap, levels, listOf(world))
        val refType by lazy(LazyThreadSafetyMode.NONE) { kernel.infer(scope, reference) }
        val pathType by lazy(LazyThreadSafetyMode.NONE) { kernel.infer(scope, path) }
        fun preserve(actual: LymTerm, priorRead: LymTerm, frame: LymTerm, prior: ObservedHeapEquality?): ObservedHeapEquality {
            if (prior == null) return ObservedHeapEquality(type, actual, priorRead, frame)
            val proof = applyConstant(eqTrans, listOf(rank.succ()), listOf(type, actual, prior.actual, prior.value, frame, prior.proof))
            return prior.copy(actual = actual, proof = proof)
        }
        fun follow(at: LymTerm, known: HeapPosition, before: Int): ObservedHeapEquality? {
            val position = known.position
            val slot = (before - 1 downTo 0).firstOrNull { kernel.isDefEq(scope, heapType, at, changes[it].after) } ?: return null
            val write = when (val change = changes[slot]) {
                is CompletedProjectionChange.Write -> change
                is CompletedProjectionChange.Framed -> {
                    val actual = read(rank, at, position)
                    return change.reads.firstOrNull { it.actual == actual } ?: change.reads.firstOrNull {
                        kernel.isTypeDefEq(scope, type, it.type) && kernel.isDefEq(scope, type, actual, it.actual)
                    }?.copy(actual = actual)
                }
                is CompletedProjectionChange.Allocate -> {
                    if (known !is CompletionObject) return null
                    val old = findCompletionObject(kernel, scope, known.place, change.previousObjects) ?: return null
                    val frame = applyConstant(readPartAfterAllocation, levels, listOf(world, whole, type, change.cell,
                        change.before, reference, path, old.position, change.origin, change.value, position))
                    return preserve(read(rank, at, position), read(rank, change.before, old.position), frame, follow(change.before, old, slot))
                }
                is CompletedProjectionChange.SameHeap -> {
                    if (known !is CompletionObject) return null
                    val reader = nominal ?: return null
                    val old = findCompletionObject(kernel, scope, known.place, change.previousObjects) ?: return null
                    val frame = applyConstant(readNominalFieldInEqualHeap, levels, listOf(world, type, change.before, at,
                        reader.address, reader.key, reader.at(change.before, old), reader.at(at, known), change.equality))
                    return preserve(read(rank, at, position), read(rank, change.before, old.position), frame, follow(change.before, old, slot))
                }
            }
            val target = write.target
            val value = checkNotNull(target.written)
            val sameReceiver = kernel.isTypeDefEq(scope, whole, target.cellType) &&
                kernel.isDefEq(scope, refType, reference, target.reference)
            val samePart = sameReceiver && kernel.isTypeDefEq(scope, type, target.partType) &&
                kernel.isDefEq(scope, pathType, path, target.path)
            // An indexed update supports a direct read of that exact part
            // as well as a read of the reconstructed parent array.
            val backing = target.backing?.takeIf {
                !samePart && sameReceiver && kernel.isTypeDefEq(scope, type, it.type) && kernel.isDefEq(scope, pathType, path, it.path)
            }
            if (!samePart && backing == null) {
                // Indexed storage and ordinary fields can coexist in the same heap. Use
                // the allocation directory at the write, never a comparison of source types.
                val parent = if (nominal != null) write.parentWrite(world, rank, value) else null
                if (nominal == null || parent == null) {
                    val other = write.receiver
                    val separated = if (known is CompletionObject && other is CompletionObject)
                        distinctAllocationAddresses(kernel, scope, rank, world, write.before, known, other) else null
                    val apart = separated ?: facts().distinctAddresses(known.address, other.address) ?: return null
                    val prior = read(rank, write.before, position)
                    val frame = applyConstant(keepReadAcrossUpdate, levels, listOf(world, whole, type, target.cellType,
                        target.partType, write.before, reference, target.reference, path, position, target.path, write.at,
                        value, prior, CorePrelude.eqRefl(type, prior, rank.succ()), apart))
                    return preserve(read(rank, at, position), prior, frame, follow(write.before, known, slot))
                }
                if (known !is CompletionObject) return null
                val reader = nominal
                val (writer, replacement) = parent
                val field = writer.field
                val keys = if (reader.key == field.key) null else distinctNominalFieldKeys(kernel, scope, reader.key, field.key)
                val frame = if (keys != null) {
                    applyConstant(readDistinctFieldAfterWrite, levels, listOf(world, write.before, reader.address, field.address,
                        reader.view, reader.key, field.view, field.key, reader.at(write.before, known), writer.witnessed, replacement,
                        writer.layout, keys))
                } else {
                    val apart = facts().distinctAddresses(reader.address, field.address) ?: return null
                    applyConstant(readNominalFieldAcrossAllocations, levels, listOf(world, write.before, reader.address, reader.view,
                        reader.key, field.address, field.view, field.key, reader.at(write.before, known), writer.witnessed, replacement, apart))
                }
                return preserve(read(rank, at, position), read(rank, write.before, position), frame, follow(write.before, known, slot))
            }
            if (backing == null) {
                val written = applyConstant(readUpdatedPart, levels, listOf(world, whole, type, write.before, reference, path, write.at, value))
                val proof = if (write.at == position) written else {
                    heldRead(rank, at, position, value, holdAt(rank, at, write.at, value, written))
                }
                return ObservedHeapEquality(type, read(rank, at, position), value, proof)
            }
            val prior = follow(write.before, known, slot)
            val saved = prior?.value ?: read(rank, write.before, position)
            val known = prior?.proof ?: CorePrelude.eqRefl(type, saved, rank.succ())
            val lens = backing.slot(rank, target.partType)
            val lensArguments = listOf(type, target.partType, lens, saved, value)
            val updated = applyConstant(lensWrite, listOf(rank, rank), lensArguments)
            val readBack = applyConstant(lensReadWritten, listOf(rank, rank), lensArguments)
            val proof = applyConstant(advanceProjection, levels, listOf(world, whole, type, target.partType,
                write.before, reference, path, lens, write.at, position, value, saved, known))
            return ObservedHeapEquality(type, read(rank, at, position), updated, proof, readBack)
        }
        return follow(state, objectAt, changes.size)
    }
}

/** Separation follows from the directory in this very heap, not from
 * the spelling of the static views used by the source. */
internal fun distinctAllocationAddresses(
    kernel: LymKernel, scope: CoreContext, rank: CoreLevel, world: LymTerm, heap: LymTerm,
    first: CompletionObject, second: CompletionObject,
): LymTerm? {
    val levels = listOf(rank)
    val descriptors = listOf(first.descriptor, second.descriptor)
    val premises = listOf(world, heap, first.address, second.address) + descriptors + listOf(first.declaration, second.declaration)
    val kinds = applyConstant(differentAllocationKinds, levels, descriptors)
    if (kernel.whnf(scope, kinds) == LymTerm.Const(LName("lym.core.True"))) {
        return applyConstant(differentAllocationNumbers, levels, premises + LymTerm.Const(LName("lym.core.True.intro")))
    }
    val distinct = applyConstant(differentAllocationClasses, levels, descriptors)
    val no = LymTerm.Const(CorePrelude.BOOL.child("false"))
    val bool = CorePrelude.boolType()
    if (!kernel.isTypeDefEq(scope, distinct, CorePrelude.eqType(bool, no, no))) return null
    return applyConstant(distinctClassAllocationNumbers, levels, premises + CorePrelude.eqRefl(bool, no))
}

internal fun distinctNominalFieldKeys(kernel: LymKernel, scope: CoreContext, first: LymTerm, second: LymTerm): LymTerm? {
    val apart = applyConstant(nominalFieldKeysApart, emptyList(), listOf(first, second))
    val signature = kernel.whnf(scope, kernel.infer(scope, apart)) as? LymTerm.Pi ?: return null
    val (head, arguments) = kernel.whnf(scope, signature.domain).constantApplication() ?: return null
    if (head.name != CorePrelude.EQ || arguments.size != 3 || head.levels.size != 1) return null
    val (type, measured, expected) = arguments
    if (!kernel.isDefEq(scope, type, measured, expected)) return null
    return LymTerm.App(apart, CorePrelude.eqRefl(type, expected, head.levels.single()))
}

internal fun heapObservationReader(
    kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, receiver: LymTerm, place: CompletionObjectPlace,
    projection: SirHeapProjection, layouts: HeapObservationLayouts,
): HeapObservationReader {
    val receiverType = kernel.infer(scope, receiver)
    val root = when (projection) {
        is SirHeapProjection.Field -> {
            val field = layouts.field(scope, projection.field, receiverType)
                ?: throw CoreKernelException("heap observation uses an unavailable field")
            completionFieldProjection(world, rank, field, receiver, place.descriptor)
        }
        SirHeapProjection.IndexedContents -> {
            val indexed = layouts.indexed(scope, receiverType)
                ?: throw CoreKernelException("heap observation uses an unavailable indexed object")
            val selected = indexed.project(scope, rank, world, receiver)
            val operands = selected.operands
            HeapReadProjection(world, operands[1], operands[2], operands[3], selected.path)
        }
    }
    return HeapObservationReader(place, root)
}

internal sealed interface HeapObservationValue {
    data class Saved(val value: LymTerm, val origin: HeapObservationReader) : HeapObservationValue
    data class Reached(val reader: HeapObservationReader) : HeapObservationValue
    /** The reader lives under one binder, the observed value from which its receiver is selected. */
    data class Selected(val source: Int, val domain: LymTerm, val reader: HeapObservationReader) : HeapObservationValue

    fun readerAt(values: List<LymTerm>, depth: Int): HeapObservationReader = when (this) {
        is Reached -> if (depth == 0) reader else reader.map { it.weaken(depth) }
        is Selected -> reader.map { it.weaken(depth, under = 1).instantiateArguments(listOf(values[source])) }
        is Saved -> error("a saved observation has no exit reader")
    }

    fun map(transform: (LymTerm) -> LymTerm): HeapObservationValue = when (this) {
        is Saved -> Saved(transform(value), origin.map(transform))
        is Reached -> Reached(reader.map(transform))
        is Selected -> Selected(source, transform(domain), reader.map { term ->
            (transform(LymTerm.Lam(domain, term)) as LymTerm.Lam).body
        })
    }
}

/** The two binders of a heap observation, as generated by [HeapStatePredicate]. */
internal class HeapObservationBinders private constructor(
    private val position: LymTerm.Lam, private val declaration: LymTerm.Lam,
) {
    private val observation = position.copy(body = declaration)

    fun introduce(universe: CoreLevel, actual: CompletionObject, prove: (LymTerm) -> LymTerm): LymTerm {
        val described = observation.applyKnownLambdas(listOf(actual.position)) as LymTerm.Lam
        val proof = prove(described.applyKnownLambdas(listOf(actual.declaration)))
        val inner = applyConstant(exists.child("intro"), listOf(level(0)),
            listOf(described.domain, described, actual.declaration, proof))
        return applyConstant(exists.child("intro"), listOf(universe.succ().succ()),
            listOf(position.domain, position, actual.position, inner))
    }

    fun at(actual: CompletionObject): LymTerm =
        observation.applyKnownLambdas(listOf(actual.position, actual.declaration))

    fun open(world: LymTerm, universe: CoreLevel, heap: LymTerm, actual: CompletionObject, evidence: LymTerm): LymTerm =
        applyConstant(observedAtNominalPosition, listOf(universe), listOf(world, heap, actual.address,
            actual.descriptor, actual.position, actual.declaration, observation, evidence))

    /** Match only the field that selects this allocation. Its frame permits
     * opening the exit fact at the saved address, even when the array itself
     * was written. Its contents are still read in the reached heap. */
    fun alignSelection(
        rank: CoreLevel, statement: LymTerm, evidence: LymTerm, frame: CompletedProjectionChange.Framed,
    ): LymTerm.Let? {
        val selector = frame.reads.firstOrNull { position.domain.abstractOccurrences(it.actual) != null } ?: return null
        return selector.transportProof(rank, statement, evidence)
    }

    fun selectedPlace(world: LymTerm, rank: CoreLevel, heap: LymTerm): CompletionObjectPlace {
        val fields = position.domain.constantApplication()?.second?.takeIf { it.size == 4 }
            ?: throw CoreKernelException("a selected observation needs the signed heap position")
        val place = CompletionObjectPlace(fields[3], fields[2])
        if (place.positionType(world, rank, heap) != position.domain ||
            place.descriptionType(world, rank, heap).weaken(1) != declaration.domain) {
            throw CoreKernelException("a selected observation changes its heap or allocation description")
        }
        return place
    }

    /** A selected receiver may have been replaced during the call. Open the
     * two signed witnesses under a propositional continuation, without
     * requiring a position for that address in the earlier heap. */
    fun useSelected(
        scope: CoreContext, place: CompletionObjectPlace, rank: CoreLevel, evidence: LymTerm, goal: LymTerm,
        resume: (CoreContext, CompletionObject, LymTerm, LymTerm) -> LymTerm,
    ): LymTerm {
        val declared = declaration.domain.weaken(1)
        val fact = declaration.body.weaken(1, under = 1)
        val opened = scope.extend("position", position.domain).extend("selected", position.body)
            .extend("declared", declared).extend("fact", fact)
        val actual = CompletionObject(place.map { it.weaken(4) }, bound(3), bound(1))
        val body = resume(opened, actual, bound(0), fact.weaken(1))
        val inner = applyConstant(existsElim, listOf(level(0)), listOf(declared, declaration.weaken(1), goal.weaken(2),
            bound(0), LymTerm.Lam(declared, LymTerm.Lam(fact, body))))
        return applyConstant(existsElim, listOf(rank.succ().succ()), listOf(position.domain, position, goal, evidence,
            LymTerm.Lam(position.domain, LymTerm.Lam(position.body, inner))))
    }

    companion object {
        fun of(proposition: LymTerm): HeapObservationBinders {
            fun existential(term: LymTerm): LymTerm.Lam? {
                val (head, arguments) = term.constantApplication() ?: return null
                return if (head.name == exists && arguments.size == 2) arguments[1] as? LymTerm.Lam else null
            }
            val position = existential(proposition)
            val declaration = position?.body?.let(::existential)
            if (position == null || declaration == null) {
                throw CoreKernelException("heap observation lacks its checked position and description binders")
            }
            return HeapObservationBinders(position, declaration)
        }
    }
}

/** Facts available to all claims at one reached heap, in one lexical scope and on one exit. */
internal class ReachedHeap(
    val kernel: LymKernel, val scope: CoreContext, val world: LymTerm, val universe: CoreLevel, val state: LymTerm,
    val changes: List<CompletedProjectionChange>, private val inherited: List<LymTerm>,
    val locate: (CompletionObjectPlace) -> CompletionObject,
) {
    private val atPositions by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, inherited, includeLocalProofs = true) }
    private val packages by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, inherited) }

    fun facts(readBack: List<LymTerm>): ExitObservationProofs = if (readBack.isEmpty()) atPositions
        else ExitObservationProofs(kernel, scope, inherited + readBack, includeLocalProofs = true)

    /** A postcondition may itself introduce the evidence separating two
     * receivers. Open those premises only inside the exit predicate, after
     * locating each observation on the real heap. They cannot justify a
     * call, a write permission, or even a different postcondition. */
    fun underPremises(goal: LymTerm, reads: List<CompletedHeapRead>): LymTerm? {
        val domains = mutableListOf<LymTerm>()
        var context = scope
        var body = goal
        while (body is LymTerm.Pi && kernel.isProposition(context, body.domain)) {
            domains.add(body.domain)
            context = context.extend(body.nameHint, body.domain)
            body = body.codomain
        }
        if (domains.isEmpty() || changes.isEmpty() || reads.isEmpty()) return null
        fun lift(term: LymTerm) = term.weaken(domains.size)
        val steps = changes.map { it.map(::lift) }
        val premises = inherited.map(::lift) + domains.indices.map(::bound)
        val facts by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, context, premises, includeLocalProofs = true) }
        val observations = reads.flatMap { read ->
            val known = read.projection.map(::lift).afterWrites(kernel, context, universe, lift(state),
                read.receiver.map(::lift), steps) { facts } ?: return@flatMap emptyList()
            listOfNotNull(known.proof, known.readBack)
        }
        if (observations.isEmpty()) return null
        val proof = ExitObservationProofs(kernel, context, premises + observations, includeLocalProofs = true)
            .findProof(body) ?: return null
        return domains.asReversed().fold(proof) { rest, domain -> LymTerm.Lam(domain, rest) }
    }

    fun inheritedProof(goal: LymTerm): LymTerm? = if (inherited.isEmpty()) null else packages.findProof(goal)
}

/** Both exit claims and loop invariants can need a field and the
 * allocation it selects. Freeze the latter at the actual call site. */
internal fun framedHeapReads(
    fixed: List<HeapObservationValue?>, current: (HeapObservationReader) -> LymTerm?,
): List<HeapObservationReader> {
    // A later store (including one in finally) may select the array or
    // object from an entry observation instead of the current selection.
    // Ask the callee's frame for the actual saved place as well. This does
    // not re-evaluate the entry path or assume the two receivers are equal.
    val selects = fixed.any { it is HeapObservationValue.Selected }
    return fixed.mapNotNull { item ->
        when (item) {
            is HeapObservationValue.Saved -> item.origin.takeIf { selects }
            is HeapObservationValue.Reached -> item.reader
            is HeapObservationValue.Selected -> {
                val value = when (val input = fixed[item.source]) {
                    is HeapObservationValue.Saved -> input.value
                    is HeapObservationValue.Reached -> current(input.reader)
                    else -> null
                } ?: return@mapNotNull null
                item.reader.map { it.instantiateArguments(listOf(value)) }
            }
            null -> null
        }
    }
}

/** A predicate over its bound arguments, saved observations and observations at the supplied heap. */
internal class HeapStatePredicate(
    private val proposition: LymTerm, private val inputs: List<LymTerm>, private val observations: List<HeapObservationValue>,
) {
    fun framedReads(current: (HeapObservationReader) -> LymTerm?): List<HeapObservationReader> =
        framedHeapReads(observations, current)

    private val telescopeSize = inputs.size + observations.size
    /** Saved inputs have no binder. A selected binder supplies the allocation when opened. */
    val observedPlaces: List<CompletionObjectPlace?> get() = observations.filterNot { it is HeapObservationValue.Saved }
        .map { (it as? HeapObservationValue.Reached)?.reader?.place }

    fun atHeap(world: LymTerm, universe: CoreLevel, state: LymTerm): LymTerm =
        bind(world, universe, state, 0, emptyList())

    private fun bind(world: LymTerm, universe: CoreLevel, state: LymTerm, depth: Int, values: List<LymTerm>): LymTerm {
        val observation = observations.getOrNull(values.size)
            ?: return proposition.weaken(depth, under = telescopeSize).instantiateArguments(inputs.map { it.weaken(depth) } + values)
        if (observation is HeapObservationValue.Saved) {
            return bind(world, universe, state, depth, values + observation.value.weaken(depth))
        }
        val read = observation.readerAt(values, depth)
        val at = state.weaken(depth)
        val worldAt = world.weaken(depth)
        val position = read.place.positionType(worldAt, universe, at)
        val declaration = read.place.descriptionType(worldAt, universe, at).weaken(1)
        val selected = read.map { it.weaken(2) }
        val value = selected.observe(universe, at.weaken(2), bound(1))
        val rest = bind(world, universe, state, depth + 2, values.map { it.weaken(2) } + value)
        val named = applyConstant(exists, listOf(level(0)), listOf(declaration, LymTerm.Lam(declaration, rest)))
        return applyConstant(exists, listOf(universe.succ().succ()), listOf(position, LymTerm.Lam(position, named)))
    }

    fun prove(reached: ReachedHeap): Proof {
        val goal = atHeap(reached.world, reached.universe, reached.state)
        // A callee opens its postcondition at the returned positions. If
        // a field selects the next position, first use that same telescope.
        // Rewriting the field through its frame can lose this witness.
        val selected = reached.changes.isNotEmpty() && observations.any { it is HeapObservationValue.Selected }
        val returned = selected && reached.changes.last() is CompletedProjectionChange.Framed
        fun direct(): LymTerm? = try {
            proveAtPositions(reached, goal, rewrite = false)
        } catch (failure: CoreKernelException) {
            if (failure.missingDeclaration != null) throw failure
            null
        }
        if (returned) direct()?.let { return Proof(goal, it) }
        val evidence = try {
            proveAtPositions(reached, goal)
        } catch (failure: CoreKernelException) {
            if (failure.missingDeclaration != null) throw failure
            // A local proof may refer to the unmodified exit image. An
            // implication may also supply the missing separation facts.
            // Try both before comparing whole existential packages.
            if (!returned && (selected || proposition is LymTerm.Pi)) direct()?.let { return Proof(goal, it) }
            reached.inheritedProof(goal) ?: throw failure
        }
        return Proof(goal, evidence)
    }

    data class Proof(val proposition: LymTerm, val evidence: LymTerm)

    private fun proveAtPositions(heap: ReachedHeap, goal: LymTerm, rewrite: Boolean = true): LymTerm {
        val universe = heap.universe
        val selectors = observations.filterIsInstance<HeapObservationValue.Selected>().map { it.source }.toSet()
        val updates = mutableListOf<IndexedValue<ObservedHeapEquality>>()
        val readBack = mutableListOf<LymTerm>()
        val reads = mutableListOf<CompletedHeapRead>()
        fun open(claim: LymTerm, values: List<LymTerm>): LymTerm {
            val index = values.size
            val observation = observations.getOrNull(index)
            if (observation == null) {
                val facts = heap.facts(readBack)
                if (!rewrite && claim is LymTerm.Pi) {
                    return facts.findProof(claim) ?: heap.underPremises(claim, reads) ?: facts.prove(claim)
                }
                val predicate = if (updates.isEmpty()) proposition else proposition.weaken(1, under = telescopeSize)
                return proveWithHeapObservations(universe, inputs + values, updates, predicate::instantiateArguments) { actual ->
                    facts.prove(proposition.instantiateArguments(actual))
                }
            }
            if (observation is HeapObservationValue.Saved) return open(claim, values + observation.value)
            val reader = observation.readerAt(values, 0)
            val actual = heap.locate(reader.place)
            if (!rewrite) reads.add(CompletedHeapRead(reader.root, actual))
            return HeapObservationBinders.of(claim).introduce(universe, actual) { tail ->
                val update = if (rewrite) reader.afterWrites(heap.kernel, heap.scope, universe, heap.state, actual, heap.changes) {
                    heap.facts(emptyList())
                } else null
                if (update == null) return@introduce open(tail, values + reader.observe(universe, heap.state, actual.position))
                update.readBack?.let(readBack::add)
                if (index !in selectors) {
                    updates.add(IndexedValue(inputs.size + index, update))
                    return@introduce open(tail, values + update.actual)
                }
                // Rewrite the *remaining telescope* before looking up a
                // position whose address or description depends on this read.
                proveWithHeapObservations(universe, listOf(update.actual), listOf(IndexedValue(0, update)), { formal ->
                    bind(heap.world, universe, heap.state, 1, values.map { it.weaken(1) } + formal)
                }) { rewritten ->
                    val prefix = values + rewritten
                    open(bind(heap.world, universe, heap.state, 0, prefix), prefix)
                }
            }
        }
        return open(goal, emptyList())
    }
}
