package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.level
import lymc.core.succ
import lymc.core.type
import lymc.signature.preludeName

/** A closed Heap term in the same checked scope as its computation. */
class CheckedHeap internal constructor(internal val scope: ComputationScope, val term: LymTerm) {
    fun state(): CheckedMachineState = CheckedMachineState.Heap(this)
}

/** Evidence for the atomic transition and the continuation selected by its reply. */
class CheckedHeapStep internal constructor(
    val request: HeapRequest,
    val before: CheckedHeap,
    val reply: LymTerm,
    val after: CheckedHeap,
    val witness: LymTerm,
    val continuation: CheckedComputation,
    internal val next: CheckedContinuation,
)

private val heap = LName("lym.program.semantics.Heap")
private val heapStep = LName("lym.program.semantics.HeapStep")
private val projection = LName("lym.program.places.Projection")
private val rawProjection = LName("lym.program.places.rawProjection")
private val allocationDescription = LName("lym.program.semantics.allocationDescription")
private val allocatedVirtualSlot = LName("lym.program.semantics.allocatedVirtualSlot")
private val virtualSlotAt = LName("lym.program.semantics.VirtualSlotAt")
private val objectClassViewEvidence = preludeName("lym.program.heap.objectClassViewEvidence")
private val recoverObjectClassView = preludeName("lym.program.heap.recoverObjectClassView")
private val nominalFieldAt = LName("lym.program.semantics.NominalFieldAt")
private val nominalFieldView = LName("lym.program.heap.nominalFieldView")
private val selectObjectField = LName("lym.program.heap.selectObjectField")
private val certifyObjectField = LName("lym.program.heap.certifyObjectField")
private val objectValue = LName("lym.program.places.ObjectValue")
private val refAt = LName("lym.program.semantics.RefAt")
private val ref = LName("lym.program.identity.Ref")
private val refWorld = LName("lym.program.semantics.RefWorld")
private val lookupLocation = preludeName("lym.program.heap.lookupLocation")
private val sigma = LName("lym.core.Sigma")
private val option = LName("lym.core.Option")
private val truth = LName("lym.core.True")
private val context = CoreContext.empty

internal class HeapOperations(
    private val scope: ComputationScope,
    private val kernel: LymKernel,
    private val entry: LName,
    private val levels: List<CoreLevel>,
    private val system: LymTerm,
    private val visibleNames: Set<LName>,
) {
    private val rank = levels.singleOrNull() ?: reject("canonical heap needs one payload universe")
    private val referenceLevels = listOf(level(0), rank)
    private val projectionOperandScope by lazy {
        kernel.copy().apply { finishModule(listOf(rawProjection), emptyList(), emptySequence()) }
    }
    val heapType = application(heap, levels, system)

    fun open(term: LymTerm): CheckedHeap {
        checkInput(entry, term, visibleNames)
        kernel.checkTerm(context, term, heapType)
        return CheckedHeap(scope, term)
    }

    fun step(request: HeapRequest, before: CheckedHeap, next: CheckedContinuation): CheckedHeapStep {
        require(before.scope === scope && next.scope === scope) { "heap belongs to another checked computation" }
        val witness = when (request) {
            is HeapRequest.Allocate -> rule("allocate", system, request.cellType, before.term, request.origin, request.value)
            is HeapRequest.Read -> rule("read", system, request.cellType, before.term, request.reference,
                position(before, request.reference, request.cellType))
            is HeapRequest.Write -> rule("write", system, request.cellType, before.term, request.reference,
                position(before, request.reference, request.cellType), request.value)
            is HeapRequest.Inspect -> rule("inspect", system, request.cellType, request.replyType, before.term, request.reference,
                checkedProjection(request.projection, request.cellType, request.replyType),
                position(before, request.reference, request.cellType))
            is HeapRequest.Update -> rule("update", system, request.cellType, request.partType, before.term, request.reference,
                checkedProjection(request.projection, request.cellType, request.partType),
                position(before, request.reference, request.cellType), request.value)
            is HeapRequest.ReadField -> rule("readField", system, request.fieldType, before.term, request.receiver, request.key,
                nominalPosition(before, request.receiver, request.key, request.fieldType))
            is HeapRequest.WriteField -> rule("writeField", system, request.fieldType, before.term, request.receiver, request.key,
                nominalPosition(before, request.receiver, request.key, request.fieldType), request.value)
            is HeapRequest.View -> classViewWitness(before, request)
            is HeapRequest.SelectVirtual -> virtualSlotWitness(before, request)
            is HeapRequest.Create, is HeapRequest.InstallGroup -> reject("closure registration needs a linked computation")
        }
        val conclusion = kernel.whnf(context, kernel.infer(context, witness)).constantApplication()
        if (conclusion?.first?.name != heapStep || conclusion.second.size != 6) reject("heap rule has the wrong result")
        val reply = kernel.normalize(context, request.replyType, conclusion.second[4])
        val after = conclusion.second[5]
        val expected = application(heapStep, levels, system, request.replyType, request.term, before.term, reply, after)
        kernel.checkTerm(context, witness, expected)

        return CheckedHeapStep(request, before, reply, CheckedHeap(scope, after), witness,
            next.resume(CheckedComputationValue(scope, reply, request.replyType)), next)
    }

    private fun classViewWitness(before: CheckedHeap, request: HeapRequest.View): LymTerm {
        val view = rule("view", system, request.metadataType, before.term, request.source, request.reference,
            request.sourceName, request.targetName)
        val declared = scope.withReflexiveArgument(view, "the class view source does not match the requested class")
        val present = scope.withReflexiveArgument(declared, "the allocation does not register this source class view")
        val metadata = kernel.whnf(context, kernel.infer(context, present)) as? LymTerm.Pi
            ?: reject("the class view rule has no metadata premise")
        val evidence = metadataEvidence(metadata.domain, "the allocated class view has a different metadata type")
        return LymTerm.App(present, evidence)
    }

    private fun virtualSlotWitness(before: CheckedHeap, request: HeapRequest.SelectVirtual): LymTerm {
        val entries = scope.field(scope.field(before.term, heap, "world"), refWorld, "entries")
        val origins = scope.field(before.term, heap, "origins")
        val slot = kernel.whnf(context, application(allocatedVirtualSlot, levels, entries, origins, request.receiver, request.key))
        val absent = "the allocation does not register this virtual slot"
        val typed = metadataEvidence(application(objectClassViewEvidence, levels, request.replyType, slot),
            "the allocated virtual slot has a different handle type", absent)
        val reply = selected(application(recoverObjectClassView, levels, request.replyType, slot, typed), absent)
        val observed = application(scope.record(virtualSlotAt).constructorName, levels, system, request.replyType,
            before.term, request.receiver, request.key, reply, typed)
        val at = scope.withReflexiveArgument(observed, "the allocated virtual slot does not give the selected handle")
        return rule("selectVirtual", system, request.replyType, before.term, request.receiver, request.key, at)
    }

    private fun metadataEvidence(proposition: LymTerm, mismatch: String, absent: String? = null): LymTerm {
        val type = kernel.whnf(context, proposition)
        if (type != LymTerm.Const(truth)) return scope.reflexiveEvidence(type, mismatch)
        if (absent != null) reject(absent)
        return LymTerm.Const(truth.child("intro"))
    }

    /** Reduce the request to its checked projection before erasing the path witness. */
    private fun checkedProjection(raw: LymTerm, whole: LymTerm, part: LymTerm): LymTerm {
        val operand = projectionOperandScope.whnf(context, raw).constantApplication()
        if (operand?.first?.name != rawProjection || operand.second.size != 3) {
            reject("projected heap request needs a checked Projection operand")
        }
        val checked = operand.second.last()
        kernel.checkTerm(context, checked, application(projection, levels, whole, part))
        return checked
    }

    private fun nominalPosition(before: CheckedHeap, receiver: LymTerm, key: LymTerm, fieldType: LymTerm): LymTerm {
        val entries = scope.field(scope.field(before.term, heap, "world"), refWorld, "entries")
        val origins = scope.field(before.term, heap, "origins")
        val description = application(allocationDescription, levels, entries, origins, receiver)
        val actual = selected(description, "the requested receiver has no nominal allocation in the current heap")
        val contents = application(objectValue, levels, actual)
        val reference = application(scope.record(ref).constructorName, referenceLevels, system, contents, receiver)
        val at = position(before, reference, contents)
        val view = application(nominalFieldView, levels, fieldType, key)
        val candidate = selected(application(selectObjectField, levels, actual, view),
            "the allocated object does not register exactly one field at the requested key")
        val member = scope.withReflexiveArgument(application(certifyObjectField, levels, actual, view, candidate),
            "the allocated field has a different type")
        val witness = application(scope.record(nominalFieldAt).constructorName, levels, system, before.term, receiver, view, key, actual)
        val registered = scope.withReflexiveArgument(witness, "the receiver has a different allocation descriptor")
        return scope.withReflexiveArgument(LymTerm.App(LymTerm.App(registered, at), member), "the allocated field has a different key")
    }

    private fun selected(term: LymTerm, missing: String): LymTerm {
        val choice = kernel.whnf(context, term).constantApplication()
        if (choice?.first?.name != option.child("some") || choice.second.size != 2) reject(missing)
        return choice.second[1]
    }

    private fun position(before: CheckedHeap, reference: LymTerm, cellType: LymTerm): LymTerm {
        val world = scope.field(before.term, heap, "world")
        val entries = scope.field(world, refWorld, "entries")
        val address = scope.field(reference, ref, "id")
        val lookup = application(lookupLocation, listOf(rank.succ()), type(rank), entries, address)
        val location = selected(lookup, "the requested reference has no position in the current heap")
        if (!kernel.isTypeDefEq(context, scope.field(location, sigma, "first"), cellType)) {
            reject("the requested reference has the wrong cell type")
        }
        val expected = application(refAt, referenceLevels, system, cellType, world, reference)
        val witness = application(scope.record(refAt).constructorName, referenceLevels,
            system, cellType, world, reference, scope.field(location, sigma, "second"))
        kernel.checkTerm(context, witness, expected)
        return witness
    }

    private fun application(name: LName, universes: List<CoreLevel>, vararg arguments: LymTerm): LymTerm {
        val constant: LymTerm = LymTerm.Const(name, universes)
        return arguments.fold(constant, LymTerm::App)
    }

    private fun rule(member: String, vararg arguments: LymTerm): LymTerm =
        application(heapStep.child(member), levels, *arguments)

    private fun reject(detail: String): Nothing = throw CoreKernelException("computation '$entry': $detail")
}
