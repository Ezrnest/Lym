package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.EffectCallbackType

private val callable = LName("lym.program.semantics.callable")
private val linkedClosureFieldAt = callable.child("LinkedClosureFieldAt")
internal val linkedClosureFieldAfterRead = callable.child("linkedClosureFieldAfterRead")
internal val linkedClosureFieldAfterSiblingWrite = callable.child("linkedClosureFieldAfterSiblingWrite")
internal val linkedMeasuredClosureBodyNormal = callable.child("LinkedMeasuredClosureBodyNormal")
internal val linkedSmallerClosureNormal = callable.child("LinkedSmallerClosureNormal")
internal val linkedMeasuredClosureNormalAt = callable.child("linkedMeasuredClosureNormalAt")
internal val linkedSelectedClosureReceipt = callable.child("LinkedSelectedClosureReceipt")
internal val carryLinkedSelectedClosure = callable.child("carryLinkedSelectedClosure")
internal val linkedWorkerReturnsSelectedClosure = callable.child("LinkedWorkerReturnsSelectedClosure")
internal val linkedNativeFactoryReturnsSelectedClosure = callable.child("linkedNativeFactoryReturnsSelectedClosure")
internal val returnedClosureSelection = callable.child("returnedClosureSelection")
internal val natPredecessorOrder = LName("lym.math.nat.order.ltSucc")

internal val measuredFieldCallbackReferences = fieldCallbackNormalReferences + setOf(
    linkedClosureFieldAt, linkedClosureFieldAfterRead, linkedClosureFieldAfterSiblingWrite, linkedMeasuredClosureBodyNormal,
    linkedSmallerClosureNormal, linkedMeasuredClosureNormalAt, linkedSelectedClosureReceipt, carryLinkedSelectedClosure, linkedWorkerReturnsSelectedClosure,
    linkedNativeFactoryReturnsSelectedClosure, returnedClosureSelection, natPredecessorOrder, LName("lym.program.heap.ObjectFieldKey.intro"),
)

internal val measuredCallbackArgument = LymTerm.Const(CorePrelude.NAT)

internal fun measuredCallbackMeasure(shape: EffectCallbackType.Shape, accessor: (LName) -> LName): LymTerm =
    LymTerm.Lam("packet", shape.argumentType, shape.weaken(1).unpack(bound(0), accessor).single())

internal fun checkedCallbackDescent(kernel: LymKernel, scope: CoreContext, parent: LymTerm, child: LymTerm): LymTerm {
    val successor = LymTerm.App(LymTerm.Const(CorePrelude.NAT.child("Succ")), child)
    if (!kernel.isDefEq(scope, measuredCallbackArgument, parent, successor)) {
        throw CoreKernelException("the actual recursive callback argument must be a strict predecessor of its parent argument")
    }
    return applyConstant(natPredecessorOrder, emptyList(), listOf(child))
}

internal fun LinkedCallbackField.readinessOperands(handle: LymTerm): List<LymTerm> =
    listOf(place.address, place.key, checkNotNull(place.allocation).descriptor, handle)

internal fun LinkedCallbackField.readiness(handle: LymTerm, state: LymTerm): LymTerm =
    applyConstant(linkedClosureFieldAt, signature.levels, signature.indices + readinessOperands(handle) + state)

internal fun LinkedCallbackField.readinessPredicate(stateType: LymTerm): LymTerm =
    LymTerm.Lam("callback", place.type, LymTerm.Lam("before", stateType.weaken(1), weaken(2).readiness(bound(1), bound(0))))

internal fun LinkedCallbackField.frameReadiness(
    kernel: LymKernel, scope: CoreContext, handle: LymTerm, available: LymTerm,
    request: EffectProofField, before: LymTerm, reply: LymTerm, after: LymTerm, step: LymTerm,
): LymTerm? {
    val parameters = signature.indices + request.type + readinessOperands(handle) + before
    val value = request.written
    if (value == null) {
        return applyConstant(linkedClosureFieldAfterRead, signature.levels,
            parameters + listOf(request.receiver, request.key, reply, after, step, available))
    }
    if (!kernel.isDefEq(scope, measuredCallbackArgument, request.receiver, place.address)) return null
    val apart = distinctNominalFieldKeys(kernel, scope, place.key, request.key) ?: return null
    val separate = checkNotNull(place.allocation?.separatedLayout)
    return applyConstant(linkedClosureFieldAfterSiblingWrite, signature.levels,
        parameters + listOf(request.key, value, reply, after, step, available, separate, apart))
}

internal data class MeasuredFieldNormalPoint(
    val field: CallbackFieldPlace, val handle: LymTerm, val parent: LymTerm, val measure: LymTerm, val available: LymTerm, val prior: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm): MeasuredFieldNormalPoint =
        MeasuredFieldNormalPoint(field.map(transform), transform(handle), transform(parent), transform(measure), transform(available), transform(prior))
}

internal data class MeasuredFieldNormalEntry(val before: LymTerm, val growth: LymTerm, val point: MeasuredFieldNormalPoint)

internal data class CheckedMeasuredFieldNormal(val theorem: LName, val field: CheckedFieldCallbackAdmission)

internal data class LinkedMeasuredFieldGuarantee(
    val field: LinkedCallbackField, val measure: LymTerm, val ready: LymTerm,
) {
    val signature get() = field.signature

    fun property(): LymTerm = applyConstant(linkedMeasuredClosureBodyNormal, signature.levels, signature.indices + listOf(measure, ready))

    fun map(transform: (LymTerm) -> LymTerm): LinkedMeasuredFieldGuarantee = LinkedMeasuredFieldGuarantee(
        LinkedCallbackField(field.place.map(transform), LinkedCallbackReceiptSignature(signature.levels, signature.indices.map(transform))),
        transform(measure), transform(ready))
}

internal fun LinkedCallbackField.measuredGuarantee(kernel: LymKernel, scope: CoreContext, state: LymTerm, accessor: (LName) -> LName): LinkedMeasuredFieldGuarantee {
    val shape = checkNotNull(EffectCallbackType.shape(kernel.whnf(scope, place.type)))
    return LinkedMeasuredFieldGuarantee(this, measuredCallbackMeasure(shape, accessor), readinessPredicate(state))
}

internal data class ReceivedMeasuredClosure(val guard: LinkedMeasuredFieldGuarantee, val handle: LymTerm, val receipt: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm): ReceivedMeasuredClosure =
        ReceivedMeasuredClosure(guard.map(transform), transform(handle), transform(receipt))

    fun carry(prior: LymTerm, reached: LymTerm, growth: LymTerm): ReceivedMeasuredClosure = copy(receipt =
        applyConstant(carryLinkedSelectedClosure, guard.signature.levels,
            guard.signature.indices + listOf(guard.property(), prior, reached, handle, receipt, growth)))
}

/** Premises of the worker body at one actual index and one reached state. */
internal class MeasuredFieldNormalScope(
    kernel: LymKernel, start: CoreContext, private val system: LymTerm, private val error: LymTerm, private val table: LymTerm,
    private val base: LymTerm, private val argument: LymTerm, private val field: LinkedCallbackField,
    private val universe: CoreLevel, accessor: (LName) -> LName,
) {
    private val callback = checkNotNull(EffectCallbackType.shape(kernel.whnf(start, field.place.type)))
    private val measure = measuredCallbackMeasure(callback, accessor)
    private val packet = callback.pack(listOf(argument))
    private val stateType = linkedNormalStateType(system, error, table, universe)
    private val handle = start.extend("reentrantHandle", field.place.type)
    private val before = handle.extend("before", stateType.weaken(1))
    private val registryAt = linkedNormalStateRegistry(system.weaken(2), error.weaken(2), table.weaken(2), bound(0), universe, accessor)
    private val growth = before.extend("growth", linkedNormalRegistryGrowth(system.weaken(2), error.weaken(2), table.weaken(2),
        base.weaken(2), registryAt, universe))
    private val available = growth.extend("fieldReady", field.weaken(3).readiness(bound(2), bound(1)))
    private val prior = applyConstant(linkedSmallerClosureNormal, field.signature.levels, field.signature.indices.map { it.weaken(4) } +
        listOf(base.weaken(4), bound(3), measure.weaken(4), field.readinessPredicate(stateType).weaken(4), packet.weaken(4)))
    val context: CoreContext = available.extend("smallerCall", prior)
    val added = context.size - start.size
    val entry = MeasuredFieldNormalEntry(bound(3), bound(2), MeasuredFieldNormalPoint(field.weaken(added).place,
        bound(4), argument.weaken(added), measure.weaken(added), bound(1), bound(0)))

    fun conclusion(result: LymTerm, program: LymTerm): LymTerm =
        linkedNormalRunAt(system.weaken(added), error.weaken(added), result, table.weaken(added), program, entry.before, universe)
}

internal fun measuredFieldNormalGoal(
    kernel: LymKernel, worker: CheckedLinkedWorkers, field: CheckedFieldCallbackAdmission, accessor: (LName) -> LName,
): NormalExitGoal? {
    val body = worker.body
    val source = body.context
    val universe = body.workUniverse
    val startsAt = source.size - body.arguments.workerDomains.size
    val index = body.arguments.parameterTypes.lastIndex
    if (field.parameter >= index) return null
    val slots = worker.registry(source)
    val context = slots.scope
    val system = worker.systemAt(context)
    val error = worker.errorAt(context)
    val table = context.termAt(slots.tableSlot)
    val base = context.termAt(slots.baseSlot)
    val argument = context.termAt(startsAt + index)
    if (!kernel.isTypeDefEq(context, kernel.infer(context, argument), measuredCallbackArgument)) return null
    val place = field.at(kernel, context, context.termAt(startsAt + field.parameter), universe)
    val signature = place.signature(kernel, context, system, error, table, universe)
    val shape = checkNotNull(EffectCallbackType.shape(kernel.whnf(context, place.type)))
    // Both measured normality and its dependent completion proof rebuild the
    // parent packet from the index alone. They have no invocation evidence.
    if (shape.requirements.isNotEmpty()) return null
    val domain = shape.parameterTypes.singleOrNull() ?: return null
    if (!kernel.isTypeDefEq(context, domain, measuredCallbackArgument) ||
        !kernel.isTypeDefEq(context, body.resultAt(context), shape.resultFor(listOf(argument)))) return null
    val measured = MeasuredFieldNormalScope(kernel, context, system, error, table, base, argument,
        LinkedCallbackField(place, signature), universe, accessor)
    val inner = measured.context
    val code = worker.entry(inner.size - source.size)
    val program = applyConstant(worker.sir.name, worker.sir.workerUniverses, (0 until source.size).map(inner::termAt))
    val result = body.resultAt(inner)
    val terms = listOf(system, error).map { it.weaken(measured.added) }
    val calls = LinkedWorkerCalls.prepare(source, worker, LinkedWorkerRequirements(emptyList(), emptyList()), accessor) { _, _, _ ->
        error("a closed measured field worker has no linked call premises")
    }
    val registry = calls.registry()
    val conclusion = measured.conclusion(result, program)
    return NormalExitGoal(inner, conclusion) {
        NormalExitProof(kernel, conditional = closedCallPolicy(inner, terms[1], registry), accessor = accessor,
            universe = universe, fieldCallbacks = true).proveVirtual(inner, terms[0], terms[1], result, code, registry, measured = measured.entry)
    }
}
