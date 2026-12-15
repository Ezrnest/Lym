package lymc.installation

import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectCallbackType

internal val completesReturningClosure = LName("lym.program.semantics.callable.LinkedWorkerCompletesReturningClosure")
internal val nativeFactoryCompletesReturningClosure = LName("lym.program.semantics.callable.linkedNativeFactoryCompletesReturningClosure")
internal val completedClosureSelection = LName("lym.program.semantics.callable.completedClosureSelection")

internal val returnedClosureCompletionReferences = measuredCallbackCompletionReferences + measuredFieldPostReferences +
    setOf(completesReturningClosure, nativeFactoryCompletesReturningClosure, completedClosureSelection)

internal sealed interface ClosureCompletionCertificate {
    val theorem: LName
    val requirements: LinkedWorkerRequirements
}

internal data class ReturnedContractCertificate(
    override val theorem: LName, override val requirements: LinkedWorkerRequirements,
) : ClosureCompletionCertificate

internal val EffectCallbackType.Shape.hasRunContract: Boolean
    get() = bounds?.terminating == true || EffectCallbackType.hasPosts(errorType)

private val callable = LName("lym.program.semantics.callable")
internal val closureWorkerType = callable.child("LinkedClosureWorker")
internal val carrySelectedClosure = callable.child("carryLinkedSelectedClosure")
internal val selectedCompletion = callable.child("linkedSelectedClosureCompletionPost")
internal val selectedExit = callable.child("linkedSelectedClosureExitPost")
internal val linkedCompletedExit = callable.child("linkedCompletedExit")
internal val linkedExitNormalValuePost = callable.child("linkedExitNormalValuePost")
internal val returnedRunReferences = setOf(linkedSelectedClosureReceipt, readNominalFieldInEqualHeap, completesReturningClosure, nativeFactoryCompletesReturningClosure,
    completedClosureSelection, closureWorkerType, selectedCompletion, selectedExit, linkedCompletedExit,
    linkedExitNormalValuePost, carrySelectedClosure) + callbackNormalExitReferences

internal data class CheckedReturnedClosureCompletion(
    override val theorem: LName, val field: CheckedFieldCallbackAdmission, val model: MeasuredFieldValueModel,
    override val requirements: LinkedWorkerRequirements, val universeParameters: List<Int>,
) : ClosureCompletionCertificate

internal data class ReturnedClosureCompletionAt(
    val guard: LinkedMeasuredFieldGuarantee, val model: MeasuredFieldValueModel, val ready: LymTerm,
) {
    val signature get() = guard.signature
    val property get() = model.property(guard, ready, level(0))
    fun post(before: LymTerm): LymTerm = applyConstant(completedClosureSelection, signature.levels, signature.indices + listOf(property, before))

    fun map(transform: (LymTerm) -> LymTerm): ReturnedClosureCompletionAt =
        ReturnedClosureCompletionAt(guard.map(transform), model.map(transform), transform(ready))

    fun completes(base: LymTerm, program: LymTerm): LymTerm =
        applyConstant(completesReturningClosure, signature.levels, signature.indices + listOf(property, base, program))
}

internal fun LinkedCallReference.returnedClosureCompletionAt(
    kernel: LymKernel, scope: CoreContext, packet: LymTerm, checked: CheckedReturnedClosureCompletion, accessor: (LName) -> LName,
): ReturnedClosureCompletionAt {
    val arguments = arguments.decode(packet, accessor)
    val field = listOf(checked.field).at(kernel, scope, arguments.values, system, error, table, universe).single()
    val stateType = linkedNormalStateType(system, error, table, universe)
    val guard = field.measuredGuarantee(kernel, scope, stateType, accessor)
    val levels = checked.universeParameters.zip(instance.universeArguments).toMap()
    val model = checked.model.map { it.instantiateLevels(levels).instantiateArguments(arguments.all) }
    return ReturnedClosureCompletionAt(guard, model, guard.completionReadiness(stateType))
}

internal fun linkedInvocationReturnedClosureCompletionType(
    kernel: LymKernel, scope: CoreContext, call: LinkedCallReference,
    checked: CheckedReturnedClosureCompletion, accessor: (LName) -> LName,
): LymTerm {
    val under = call.weaken(1)
    val packet = bound(0)
    val observation = under.returnedClosureCompletionAt(kernel, scope.extend("argument", call.argumentType), packet, checked, accessor)
    return LymTerm.Pi("argument", call.argumentType, observation.completes(under.base, under.invoke(packet)))
}

internal class ReturnedClosureCompletionGoal(
    val context: CoreContext, val proposition: LymTerm, val field: CheckedFieldCallbackAdmission, val model: MeasuredFieldValueModel,
    val requirements: LinkedWorkerRequirements, val prove: () -> LymTerm,
)

/** Prove both the native factory's completed run and the body property of its actual returned handle. */
internal fun returnedClosureCompletionGoal(
    kernel: LymKernel, worker: CheckedLinkedWorkers, accessor: (LName) -> LName,
): ReturnedClosureCompletionGoal? {
    val body = worker.body
    val creation = worker.directlyReturnedCallback() ?: return null
    val target = creation.origin.instance
    val callee = worker.callees[target.target] as? CheckedEffectProgram ?: return null
    val measured = callee.measuredFieldCompletion ?: return null
    val field = capturedCallbackField(kernel, worker, target, measured.field, accessor) ?: return null
    val source = body.context
    val callbackArgument = creation.adapter.signature.first()
    val payloadScope = source.extend("callbackArguments", callbackArgument)
    val payload = LymTerm.App(creation.adapter.unpack.weaken(1), bound(0))
    val arguments = body.registeredCalls.getValue(target).signatureAt(payloadScope.size).arguments.decode(payload, accessor)
        .map { operand ->
            // Expose the checked captures before substituting into the model. Reducing the model
            // itself unfolds the nominal field address into the private representation.
            if (operand.usesOuterBinder(0)) kernel.whnf(payloadScope, operand) else operand
        }
    val appliedModel = measured.modelAt(target, arguments)
    val model = appliedModel.withoutPacket() ?: return null
    val authored = model.authoredModel(body) ?: return null
    val requirements = LinkedWorkerRequirements(listOf(target), emptyList(), callbacks = listOf(target),
        measuredCompletionCalls = setOf(target), callbackCreationLaws = true)
    val completion = LinkedFactoryCompletionPremises({ linkedFactoryCreationCompletes(it, accessor) }) { _, _ -> null }
    val calls = LinkedWorkerCalls.prepare(source, worker, requirements, accessor, factoryCompletion = completion) { scope, call, _ ->
        LinkedMeasuredFieldCompletionInvocation(kernel, scope, call, measured, accessor).type()
    }
    val context = calls.context
    val depth = context.size - source.size
    val universe = calls.universe
    val world = worker.systemAt(context)
    val error = worker.errorAt(context)
    val table = calls.tableAt(context)
    val base = calls.baseAt(context)
    val state = linkedNormalStateType(world, error, table, universe)
    val place = field.at(kernel, context, context.termAt(source.size - body.arguments.workerDomains.size + field.parameter), universe)
    val actual = LinkedCallbackField(place, place.signature(kernel, context, world, error, table, universe))
    val guard = actual.measuredGuarantee(kernel, context, state, accessor)
    val observation = ReturnedClosureCompletionAt(guard, model.map { it.weaken(depth) }, guard.completionReadiness(state))
    val program = applyConstant(worker.sir.name, worker.sir.workerUniverses, (context.size - 1 downTo depth).map(::bound))
    return ReturnedClosureCompletionGoal(context, observation.completes(base, program), field, authored, requirements) {
        val step = worker.entry(depth).checkedStep() as EffectProofStep.Bind
        val site = checkNotNull(step.callbackCreation)
        val operands = site.adapter.factoryOperands
        val checked = completedMeasuredWorker(kernel, context, calls, site, observation)
        applyConstant(nativeFactoryCompletesReturningClosure, observation.signature.levels,
            observation.signature.indices + listOf(observation.property, base, operands[2], operands[4], operands[5], site.ticket,
                site.adapter.worker, calls.callbackSelection(context, target), site.capture,
                calls.callbackCreationCompletion(context, step), checked))
    }
}

private fun MeasuredFieldValueModel.withoutPacket(): MeasuredFieldValueModel? {
    fun close(term: LymTerm): LymTerm? = term.withoutInnerBinders(1)
    val update = update ?: return null
    return MeasuredFieldValueModel(close(result) ?: return null,
        MeasuredFieldUpdate(CompletionFieldPlace(close(update.field.type) ?: return null, close(update.field.address) ?: return null,
            close(update.field.key) ?: return null), close(update.change) ?: return null))
}

private fun completedMeasuredWorker(
    kernel: LymKernel, scope: CoreContext, calls: LinkedWorkerCalls, site: EffectProofCallbackCreation,
    observation: ReturnedClosureCompletionAt,
): LymTerm {
    val (system, error) = observation.signature.indices
    val table = calls.tableAt(scope)
    val universe = calls.universe
    val base = calls.baseAt(scope)
    val worker = LymTerm.App(site.adapter.worker, site.capture)
    val registry = scope.extend("issued", linkedNormalRegistryType(system, error, table, universe))
    var inner = registry.extend("issuedGrowth", linkedNormalRegistryGrowth(system.weaken(1), error.weaken(1), table.weaken(1),
        base.weaken(1), bound(0), universe))
    var type: LymTerm = LymTerm.App(LymTerm.App(observation.property.weaken(2), worker.weaken(2)), bound(1))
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
