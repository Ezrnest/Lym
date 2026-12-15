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
private val returnedClosureObservation = LName("lym.program.semantics.callable.returnedClosureNormal")
private val callable = LName("lym.program.semantics.callable")
private val bindNormalThenExit = callable.child("linkedWorkerBindNormalThenExit")
private val factoryCreationNormal = callable.child("linkedFactoryCreationNormal")
private val nestedClosureType = callable.child("LinkedWorkerReturnsClosureWith")
private val nestedFactoryLaw = callable.child("linkedNativeFactoryReturnsClosureWith")
private val nestedObservation = callable.child("returnedClosureWith")
private val nestedNormal = callable.child("returnedClosureWithNormal")
private val nestedPost = callable.child("returnedClosureWithPost")
internal val selectedClosureExitPostAt = callable.child("selectedClosureExitPostAt")

internal val returnedClosureReferences = linkedNormalExitReferences + boundNormalExitReferences +
    callbackNormalExitReferences + setOf(returnedClosureType, returnedFactoryLaw, returnedClosureObservation,
        nestedClosureType, nestedFactoryLaw, nestedObservation, nestedNormal, nestedPost, bindNormalThenExit, factoryCreationNormal, selectedClosureExitPostAt)

internal data class ReturnedClosureAt(
    val signature: LinkedCallbackReceiptSignature, val post: LymTerm, val measured: LinkedMeasuredFieldGuarantee?,
    val depth: Int,
)

/** Each nested clause describes the invocation of the very handle returned at this point.
 * Only a certified factory chain supplies the depth. The family supplies the packet binders. */
internal class ReturnedClosureContract(
    val signature: LinkedCallbackReceiptSignature, val depth: Int, private val measured: LymTerm? = null,
    private val values: ((LName) -> LName)? = null,
) {
    private val withPost = depth > 1 || values != null
    val indices: List<LymTerm> = if (!withPost) signature.indices + listOfNotNull(measured)
    else if (depth == 1) signature.indices + signature.returnedValuePost(checkNotNull(values))
    else {
        check(measured == null)
        val (system, error) = signature.indices
        val family = signature.indices[4] as LymTerm.Lam
        val shape = EffectCallbackType.shape(family.body)
            ?: throw CoreKernelException("nested callback evidence exceeds its checked return type")
        val next = linkedCallbackNormalSignature(system.weaken(1), error.weaken(1), signature.indices.last().weaken(1),
            shape, signature.levels.first())
        signature.indices + LymTerm.Lam(family.domain, ReturnedClosureContract(next, depth - 1, values = values).observation())
    }

    val guarantee get() = when {
        measured != null -> linkedWorkerReturnsSelectedClosure
        withPost -> nestedClosureType
        else -> returnedClosureType
    }

    val factoryLaw get() = when {
        measured != null -> linkedNativeFactoryReturnsSelectedClosure
        withPost -> nestedFactoryLaw
        else -> returnedFactoryLaw
    }

    val growthLaw get() = callable.child(when {
        measured != null -> "linkedReturnedSelectedClosureAfterGrowth"
        withPost -> "linkedReturnedClosureWithAfterGrowth"
        else -> "linkedReturnedClosureAfterGrowth"
    })

    fun observation(): LymTerm = applyConstant(when {
        measured != null -> returnedClosureSelection
        withPost -> nestedObservation
        else -> returnedClosureObservation
    }, signature.levels, indices)

    fun map(transform: (LymTerm) -> LymTerm) = ReturnedClosureContract(
        LinkedCallbackReceiptSignature(signature.levels, signature.indices.map(transform)), depth, measured?.let(transform), values)

    fun normal(registry: LymTerm, handle: LymTerm, receipt: LymTerm): LymTerm =
        if (!withPost) receipt else applyConstant(nestedNormal, signature.levels, indices + listOf(registry, handle, receipt))

    fun post(registry: LymTerm, handle: LymTerm, receipt: LymTerm): LymTerm {
        check(withPost)
        return applyConstant(nestedPost, signature.levels, indices + listOf(registry, handle, receipt))
    }
}

internal fun LinkedCallReference.returnedClosureSignature(
    kernel: LymKernel, scope: CoreContext, packet: LymTerm, accessor: (LName) -> LName, depth: Int,
): LinkedCallbackReceiptSignature {
    val type = authoredResult(arguments.decode(packet, accessor).workerOperands)
    val shape = checkedCallbackShape(kernel, scope, type, depth)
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
    kernel: LymKernel, scope: CoreContext, call: LinkedCallReference, accessor: (LName) -> LName, depth: Int,
    withValues: Boolean = false,
): LymTerm {
    val under = call.weaken(1)
    val packet = bound(0)
    val context = scope.extend("argument", call.argumentType)
    val signature = under.returnedClosureSignature(kernel, context, packet, accessor, depth)
    val measured = under.returnedFieldGuarantee(kernel, context, packet, accessor)
    val contract = ReturnedClosureContract(signature, depth, measured?.property(), accessor.takeIf { withValues })
    return linkedInvocationWithReceipts(call, accessor) { added, at ->
        applyConstant(contract.guarantee, signature.levels,
            contract.indices.map { it.weaken(added) } + listOf(at, under.invoke(packet).weaken(added)))
    }
}

internal class ReturnedClosureGoal(
    val context: CoreContext, val proposition: LymTerm, val requirements: LinkedWorkerRequirements,
    val depth: Int, val measuredField: CheckedFieldCallbackAdmission? = null, val forwarded: Boolean = false, val prove: () -> LymTerm,
)

private fun EffectProofCode.returnedFactory(): EffectProofCallbackCreation? {
    val bind = checkedStep() as? EffectProofStep.Bind ?: return null
    val creation = bind.callbackCreation ?: return null
    return creation.takeIf { resume(bind.next, bound(0), addedBinders = 1).checkedReturnValue() == bound(0) }
}

// Completion can be inferred for a bare factory. A normal-exit proof for a
// preceding computation does not establish that the computation terminates.
internal fun CheckedLinkedWorkers.directlyReturnedCallback(): EffectProofCallbackCreation? =
    if (body.calls.callbackSites.isEmpty()) null else entry(0).returnedFactory()

private class FactoryPath(
    val creation: EffectProofCallbackCreation, val prefixLength: Int, val calls: Set<EffectCallInstance>,
    val factories: Set<LName>,
)

/** Follow only ordinary straight-line binds. A conditional call needs its own
 * entry receipts, and a branch needs evidence for every returned handle. */
private fun CheckedLinkedWorkers.factoryPath(): FactoryPath? {
    if (body.calls.callbackSites.isEmpty()) return null
    val calls = linkedSetOf<EffectCallInstance>()
    val factories = linkedSetOf<LName>()
    var code = entry(0)
    var length = 0
    while (true) {
        code.returnedFactory()?.let { return FactoryPath(it, length, calls, factories) }
        val bind = code.checkedStep() as? EffectProofStep.Bind ?: return null
        val method = bind.methodCreation
        if (method != null) {
            val origin = method.origin ?: return null
            if (origin.virtual != null || method.target !in body.factorySlots) return null
            factories += method.target
        } else if (bind.staticCall == null && bind.returned == null) {
            val instance = (bind.invocation as? EffectProofInvocation.Named)?.instance ?: return null
            val name = instance.target
            if (!callee(name).sourceInterface.noThrow || callbackParameters(name).isNotEmpty() ||
                nominalAdmissions(name).isNotEmpty() || fieldAdmissions(name).isNotEmpty()) return null
            calls += instance
        }
        code = code.resume(bind.next, bound(0), addedBinders = 1)
        length++
    }
}

/** Follow a factory call and applications of its replies. Each application
 * consumes one certified layer. The final bind must return that very reply.
 * The proof reopens each issued receipt at the actual registry reached. */
private fun CheckedLinkedWorkers.forwardedClosureGoal(
    kernel: LymKernel, accessor: (LName) -> LName, withValues: Boolean,
): ReturnedClosureGoal? {
    if (callees.values.none { it.returnsNormalClosure }) return null
    var code = entry(0)
    val replies = mutableListOf<Int>()
    val targets = linkedSetOf<EffectCallInstance>()
    while (true) {
        val bind = code.checkedStep() as? EffectProofStep.Bind ?: return null
        val depth = when (val site = bind.invocation) {
            is EffectProofInvocation.Named -> {
                val target = site.instance ?: return null
                val producer = callee(target.target)
                if (!producer.returnsNormalClosure || fieldAdmissions(target.target).isNotEmpty() ||
                    nominalAdmissions(target.target).isNotEmpty()) return null
                targets += target
                producer.returnedClosureDepth
            }
            is EffectProofInvocation.Callback -> {
                val handle = site.handle as? LymTerm.BVar ?: return null
                val available = replies.getOrNull(replies.lastIndex - handle.index) ?: return null
                if (available < 2) return null
                available - 1
            }
            null -> if (bind.returned != null || bind.checkedJoin != null && code.first(bind.first).checkedSelection() != null) 0 else return null
            else -> return null
        }
        replies += depth
        code = code.resume(bind.next, bound(0), addedBinders = 1)
        if (depth > 0 && code.checkedReturnValue() == bound(0)) break
    }
    if (targets.size != body.registeredCalls.size || body.factorySlots.isNotEmpty() || body.callbackSlots.isNotEmpty()) return null
    val depth = replies.last()
    val shape = checkedCallbackShape(kernel, body.context, body.resultType, depth) ?: return null
    if (withValues && (!shape.hasTerminalValue(depth) || targets.any {
            val producer = callee(it.target)
            !producer.forwardsValueClosure && !(producer.returnsContractedClosure &&
                EffectCallbackType.shape(producer.sourceInterface.returnType)?.hasTerminalValue(1) == true)
        })) return null
    val requirements = LinkedWorkerRequirements(targets.toList(), emptyList(), returnedCalls = targets,
        returnedValues = withValues, callbackParameters = normalCallbackParameters(body.arguments))
    val calls = LinkedWorkerCalls.prepare(body.context, this, requirements, accessor, kernel = kernel) { _, call, _ ->
        linkedInvocationNormalType(call, accessor)
    }
    val context = calls.context
    val added = context.size - body.context.size
    val system = systemAt(context)
    val error = errorAt(context)
    val signature = linkedCallbackNormalSignature(system, error, calls.tableAt(context), shape.weaken(added), body.workUniverse)
    val contract = ReturnedClosureContract(signature, depth, values = accessor.takeIf { withValues })
    val program = applyConstant(sir.name, sir.workerUniverses, (context.size - 1 downTo added).map(::bound))
    val goal = applyConstant(contract.guarantee, signature.levels, contract.indices + listOf(calls.baseAt(context), program))
    return ReturnedClosureGoal(context, goal, requirements, depth, forwarded = true) {
        val registry = calls.registry()
        NormalExitProof(kernel, conditional = closedCallPolicy(context, error, registry), accessor = accessor, universe = body.workUniverse)
            .proveVirtual(context, system, error, body.resultAt(context), entry(added), registry, forward = contract)
    }
}

/** Certify an issued callback only if this worker returns the exact reply from its checked factory. */
internal fun returnedClosureGoal(
    kernel: LymKernel, worker: CheckedLinkedWorkers, accessor: (LName) -> LName, withValues: Boolean = false,
): ReturnedClosureGoal? {
    val body = worker.body
    val path = worker.factoryPath() ?: return worker.forwardedClosureGoal(kernel, accessor, withValues)
    val target = path.creation.origin.instance
    val callee = worker.callees[target.target] ?: return null
    if (!callee.hasNormalExitProof || worker.nominalAdmissions(target.target).isNotEmpty()) return null
    val parameters = normalCallbackParameters(body.arguments)
    val first = body.context.size - body.arguments.workerDomains.size
    // A factory can close over an admitted input. An arbitrary future handle
    // passed by the closure's caller has no receipt in the factory's entry scope.
    for (index in worker.callbackParameters(target.target)) {
        val actual = path.creation.capturedArguments.getOrNull(index) ?: return null
        if (parameters.none { actual == bound(body.context.size + path.prefixLength - first - it - 1) }) return null
    }
    val measured = (callee as? CheckedEffectProgram)?.measuredFieldNormal
    val captured = if (worker.fieldAdmissions(target.target).isEmpty()) null else {
        if (measured == null || path.prefixLength != 0) return null
        capturedCallbackField(kernel, worker, target, measured.field, accessor) ?: return null
    }

    val depth = 1 + if (captured == null) callee.returnedClosureDepth else 0
    val shape = checkedCallbackShape(kernel, body.context, body.resultType, depth)
        ?: throw CoreKernelException("nested callback evidence exceeds its checked return type")
    if (withValues && (captured != null || !shape.hasTerminalValue(depth) ||
            depth > 1 && !callee.forwardsValueClosure && !callee.returnsContractedClosure)) return null
    val requirements = LinkedWorkerRequirements(calls = (path.calls + target).toList(), factories = path.factories.toList(),
        callbacks = listOf(target), callbackParameters = parameters,
        returnedCalls = if (depth > 1) setOf(target) else emptySet(), returnedValues = withValues,
        measuredCalls = if (captured == null) emptySet() else setOf(target))
    val calls = LinkedWorkerCalls.prepare(body.context, worker, requirements, accessor, kernel = kernel) { scope, call, _ ->
        if (captured == null) linkedInvocationNormalType(call, accessor) else {
            LinkedMeasuredFieldInvocation(kernel, scope, call, checkNotNull(measured).field, accessor).type()
        }
    }
    val terminal = if (withValues && depth == 1) {
        accessor(LName("lym.program.semantics.LiveState.table"))
        ReturnedWorkerValues(calls.context, path.creation, calls, callee)
    } else null
    val context = terminal?.context ?: calls.context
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
    val contract = ReturnedClosureContract(signature, depth, field?.property(), accessor.takeIf { withValues })
    val indices = contract.indices + calls.baseAt(context)
    val program = applyConstant(worker.sir.name, worker.sir.workerUniverses, (context.size - 1 downTo added).map(::bound))
    return ReturnedClosureGoal(context, applyConstant(contract.guarantee, signature.levels, indices + program), requirements, depth, captured) {
        fun prove(scope: CoreContext, code: EffectProofCode, remaining: Int): LymTerm {
            val extra = scope.size - context.size
            if (remaining > 0) {
                val bind = code.checkedStep() as EffectProofStep.Bind
                val system = worker.systemAt(scope)
                val error = worker.errorAt(scope)
                val method = bind.methodCreation
                val head = if (method != null) {
                    val creation = calls.factory(method.target).creationArguments(scope, system, error, method)
                    applyConstant(factoryCreationNormal, listOf(body.workUniverse),
                        listOf(system, error, calls.tableAt(scope), calls.baseAt(scope)) + creation)
                } else if (bind.staticCall != null || bind.returned != null) {
                    NormalExitProof(kernel, accessor = accessor, universe = body.workUniverse)
                        .prove(scope, system, error, bind.reply, code.first(bind.first), registry)
                } else {
                    val call = bind.invocation as EffectProofInvocation.Named
                    registry.namedNormal(scope, system, error, bind.reply, bind.first, call, registry.registered(scope, call))
                }
                val tail = prove(scope.extend("reply", bind.reply), code.resume(bind.next, bound(0), addedBinders = 1), remaining - 1)
                return applyConstant(bindNormalThenExit, listOf(body.workUniverse), listOf(system, error, body.resultAt(scope),
                    calls.tableAt(scope), calls.baseAt(scope), bind.reply, bind.first, bind.next,
                    contract.observation().weaken(extra), head, LymTerm.Lam(bind.reply, tail)))
            }
            val site = checkNotNull(code.returnedFactory())
            val operands = site.adapter.factoryOperands
            val checked = if (field == null) registry.callbackWorkerNormal(scope, site) else {
                returnedMeasuredWorker(kernel, scope, calls, site, field)
            }
            val nested = if (depth > 1) {
                registry.callbackWorkerReturnsClosure(scope, site)
            } else terminal?.prove(scope, site)
            return applyConstant(contract.factoryLaw, signature.levels, indices.map { it.weaken(extra) } +
                listOf(operands[2], operands[4], operands[5], site.ticket, site.adapter.worker,
                    calls.callbackSelection(scope, target), site.capture, checked) + listOfNotNull(nested))
        }
        prove(context, worker.entry(added), path.prefixLength)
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
