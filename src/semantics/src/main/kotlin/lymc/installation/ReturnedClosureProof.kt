package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallbackType

private val returnedClosureType = LName("lym.program.semantics.callable.LinkedWorkerReturnsNormalClosure")
private val returnedFactoryLaw = LName("lym.program.semantics.callable.linkedNativeFactoryReturnsNormalClosure")
internal val returnedClosureObservation = LName("lym.program.semantics.callable.returnedClosureNormal")

internal val returnedClosureReferences = linkedNormalExitReferences + boundNormalExitReferences +
    callbackNormalExitReferences + setOf(returnedClosureType, returnedFactoryLaw, returnedClosureObservation)

internal data class ReturnedClosureAt(
    val signature: LinkedCallbackReceiptSignature, val post: LymTerm, val measured: LinkedMeasuredFieldGuarantee?,
)

internal fun LinkedCallReference.returnedClosureSignature(packet: LymTerm, accessor: (LName) -> LName): LinkedCallbackReceiptSignature {
    val type = authoredResult(arguments.decode(packet, accessor).workerOperands)
    val shape = EffectCallbackType.shape(type)
        ?: throw CoreKernelException("registered call to '${instance.target}' has no checked callback result family")
    return linkedCallbackNormalSignature(system, error, table, shape, universe)
}

internal fun LinkedCallReference.returnedFieldGuarantee(
    kernel: LymKernel, scope: CoreContext, packet: LymTerm, accessor: (LName) -> LName,
): LinkedMeasuredFieldGuarantee? {
    val admission = returnedMeasuredField ?: return null
    val actuals = arguments.decode(packet, accessor).values
    val field = listOf(admission).at(kernel, scope, actuals, system, error, table, universe).single()
    return field.measuredGuarantee(kernel, scope, linkedNormalStateType(system, error, table, universe), accessor)
}

internal fun linkedInvocationReturnedClosureType(
    kernel: LymKernel?, scope: CoreContext, call: LinkedCallReference, accessor: (LName) -> LName,
): LymTerm {
    val under = call.weaken(1)
    val packet = bound(0)
    val signature = under.returnedClosureSignature(packet, accessor)
    val measured = if (under.returnedMeasuredField == null) null else {
        under.returnedFieldGuarantee(checkNotNull(kernel), scope.extend("argument", call.argumentType), packet, accessor)
    }
    val guarantee = if (measured == null) returnedClosureType else linkedWorkerReturnsSelectedClosure
    return LymTerm.Pi("argument", call.argumentType, applyConstant(guarantee, signature.levels,
        signature.indices + listOfNotNull(measured?.property()) + listOf(under.base, under.invoke(packet))))
}

internal class ReturnedClosureGoal(
    val context: CoreContext, val proposition: LymTerm, val requirements: LinkedWorkerRequirements,
    val depth: Int, val measuredField: CheckedFieldCallbackAdmission? = null, val prove: () -> LymTerm,
)

internal fun CheckedLinkedWorkers.directlyReturnedCallback(): EffectProofCallbackCreation? {
    if (body.calls.callbackSites.isEmpty()) return null
    val entry = entry(0)
    val bind = entry.checkedStep() as? EffectProofStep.Bind ?: return null
    val creation = bind.callbackCreation ?: return null
    return creation.takeIf { entry.resume(bind.next, bound(0), addedBinders = 1).checkedReturnValue() == bound(0) }
}

/** Certify an issued callback only if this worker returns the exact reply from its checked factory. */
internal fun returnedClosureGoal(
    kernel: LymKernel, worker: CheckedLinkedWorkers, accessor: (LName) -> LName,
): ReturnedClosureGoal? {
    val body = worker.body
    val creation = worker.directlyReturnedCallback() ?: return null
    val shape = EffectCallbackType.shape(kernel.whnf(body.context, body.resultType))
        ?.takeIf { it.errorType == EffectCallbackType.publicError } ?: return null
    val target = creation.origin.instance
    val callee = worker.callees[target.target] ?: return null
    if (!callee.hasNormalExitProof || worker.callbackParameters(target.target).isNotEmpty() ||
        worker.nominalAdmissions(target.target).isNotEmpty()) return null
    val measured = (callee as? CheckedEffectProgram)?.measuredFieldNormal
    val captured = if (worker.fieldAdmissions(target.target).isEmpty()) null else {
        if (measured == null) return null
        capturedCallbackField(kernel, worker, target, measured.field, accessor) ?: return null
    }

    val requirements = LinkedWorkerRequirements(calls = listOf(target), factories = emptyList(), callbacks = listOf(target),
        measuredCalls = if (captured == null) emptySet() else setOf(target))
    val calls = LinkedWorkerCalls.prepare(body.context, worker, requirements, accessor) { scope, call, _ ->
        if (captured == null) linkedInvocationNormalType(call, accessor) else {
            LinkedMeasuredFieldInvocation(kernel, scope, call, checkNotNull(measured).field, accessor).type()
        }
    }
    val context = calls.context
    val added = context.size - body.context.size
    val registry = calls.registry()
    val signature = linkedCallbackNormalSignature(worker.systemAt(context), worker.errorAt(context), calls.tableAt(context),
        shape.weaken(added), body.workUniverse)
    val field = captured?.let {
        val firstValue = body.context.size - body.arguments.workerDomains.size
        val receiver = context.termAt(firstValue + it.parameter)
        val system = worker.systemAt(context)
        val error = worker.errorAt(context)
        val table = calls.tableAt(context)
        val place = it.at(kernel, context, receiver, body.workUniverse)
        val concrete = LinkedCallbackField(place, place.signature(kernel, context, system, error, table, body.workUniverse))
        concrete.measuredGuarantee(kernel, context, linkedNormalStateType(system, error, table, body.workUniverse), accessor)
    }
    val parameters = signature.indices + listOfNotNull(field?.property()) + calls.baseAt(context)
    val program = applyConstant(worker.sir.name, worker.sir.workerUniverses, (context.size - 1 downTo added).map(::bound))
    val result = if (field == null) returnedClosureType else linkedWorkerReturnsSelectedClosure
    val nested = (callee as? CheckedEffectProgram)?.returnedClosure
    val depth = if (captured == null && nested != null && nested.measuredField == null) 1 + nested.depth else 1
    return ReturnedClosureGoal(context, applyConstant(result, signature.levels, parameters + program), requirements, depth, captured) {
        val site = checkNotNull((worker.entry(added).checkedStep() as EffectProofStep.Bind).callbackCreation)
        val operands = site.adapter.factoryOperands
        val checked = if (field == null) registry.callbackWorkerNormal(context, site) else {
            returnedMeasuredWorker(kernel, context, calls, site, field)
        }
        val rule = if (field == null) returnedFactoryLaw else linkedNativeFactoryReturnsSelectedClosure
        applyConstant(rule, signature.levels, parameters + listOf(operands[2], operands[4], operands[5],
            site.ticket, site.adapter.worker, calls.callbackSelection(context, target), site.capture, checked))
    }
}

internal fun capturedCallbackField(
    kernel: LymKernel, worker: CheckedLinkedWorkers, target: EffectCallInstance, field: CheckedFieldCallbackAdmission,
    accessor: (LName) -> LName,
): CheckedFieldCallbackAdmission? {
    val body = worker.body
    val initial = body.context
    val site = checkNotNull((worker.entry(0).checkedStep() as EffectProofStep.Bind).callbackCreation)
    val packet = LymTerm.App(site.adapter.unpack.weaken(1), bound(0))
    val scope = initial.extend("callbackArguments", site.adapter.signature.first())
    val arguments = body.registeredCalls.getValue(target).signatureAt(scope.size).arguments.decode(packet, accessor).values
    val receiver = kernel.whnf(scope, arguments[field.parameter]).withoutInnerBinders(1) ?: return null
    val type = kernel.infer(initial, receiver)
    val first = initial.size - body.arguments.workerDomains.size
    val parameter = body.arguments.parameterTypes.indices.firstOrNull { index ->
        val argument = initial.termAt(first + index)
        kernel.isTypeDefEq(initial, type, kernel.infer(initial, argument)) && kernel.isDefEq(initial, type, receiver, argument)
    } ?: return null
    return field.forParameter(parameter)
}

private fun returnedMeasuredWorker(
    kernel: LymKernel, scope: CoreContext, calls: LinkedWorkerCalls, site: EffectProofCallbackCreation,
    field: LinkedMeasuredFieldGuarantee,
): LymTerm {
    val (system, error) = field.signature.indices
    val table = calls.tableAt(scope)
    val universe = calls.universe
    val base = calls.baseAt(scope)
    val worker = LymTerm.App(site.adapter.worker, site.capture)
    val registry = scope.extend("issued", linkedNormalRegistryType(system, error, table, universe))
    var inner = registry.extend("issuedGrowth", linkedNormalRegistryGrowth(system.weaken(1), error.weaken(1), table.weaken(1),
        base.weaken(1), bound(0), universe))
    var type: LymTerm = LymTerm.App(LymTerm.App(field.property().weaken(2), worker.weaken(2)), bound(1))
    repeat(6) {
        val parameter = kernel.whnf(inner, type) as LymTerm.Pi
        inner = inner.extend(parameter.nameHint, parameter.domain)
        type = parameter.codomain
    }
    val (_, law) = calls.registeredLaw(inner, site.origin.instance)
    val argument = LymTerm.App(site.adapter.unpack.weaken(inner.size - scope.size), bound(4))
    val proof = listOf(argument, bound(7), bound(6), bound(5), bound(3), bound(2), bound(1), bound(0)).fold(law, LymTerm::App)
    return (0 until inner.size - scope.size).fold(proof) { rest, index ->
        val parameter = checkNotNull(inner.lookup(index))
        LymTerm.Lam(parameter.nameHint, parameter.type, rest)
    }
}
