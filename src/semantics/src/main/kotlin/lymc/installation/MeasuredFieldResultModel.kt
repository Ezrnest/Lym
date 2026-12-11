package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.core.withoutInnerBinders

internal val measuredFieldCallPost = LName("lym.program.semantics.measuredFieldCallPost")
internal val measuredFieldCompletionBody = LName("lym.program.semantics.callable.LinkedMeasuredClosureBodyCompletion")

internal data class MeasuredFieldValueModel(val result: LymTerm, val update: MeasuredFieldUpdate?) {
    fun map(transform: (LymTerm) -> LymTerm): MeasuredFieldValueModel = MeasuredFieldValueModel(transform(result),
        update?.let { MeasuredFieldUpdate(it.field.map(transform), transform(it.change)) })

    fun postFamily(guard: LinkedMeasuredFieldGuarantee, ready: LymTerm): LymTerm {
        val signature = guard.signature
        val system = signature.indices[0]
        val error = signature.indices[1]
        val argument = signature.indices[3]
        val replies = signature.indices[4]
        val table = signature.indices[5]
        val universe = signature.levels.first()
        val state = linkedNormalStateType(system, error, table, universe)
        val admission = listOf(bound(2), bound(1), bound(0)).fold(ready.weaken(3), LymTerm::App)
        val natural = LymTerm.App(guard.measure.weaken(4), bound(2))
        val updates = checkNotNull(update)
        val observation = applyConstant(measuredFieldCallPost, listOf(universe), listOf(system.weaken(4), error.weaken(4),
            LymTerm.App(replies.weaken(4), bound(2)), updates.field.type.weaken(4), table.weaken(4), updates.field.address.weaken(4),
            updates.field.key.weaken(4), natural, updates.change.weaken(4), LymTerm.App(result.weaken(4), natural), bound(1)))
        return LymTerm.Lam("wrapped", guard.field.place.type, LymTerm.Lam("packet", argument.weaken(1),
            LymTerm.Lam("before", state.weaken(2), LymTerm.Lam("ready", admission, observation))))
    }

    fun property(guard: LinkedMeasuredFieldGuarantee, ready: LymTerm, readyRank: CoreLevel): LymTerm =
        applyConstant(measuredFieldCompletionBody, guard.signature.levels + readyRank,
            guard.signature.indices + listOf(guard.measure, ready, postFamily(guard, ready)))
}
internal data class MeasuredFieldUpdate(val field: CompletionFieldPlace, val change: LymTerm)

/** Propose the result fold of a worker with one measured callback argument. Its callers still prove the actual exit post. */
internal fun measuredFieldResultModel(kernel: LymKernel, worker: CheckedLinkedWorkers, field: CheckedFieldCallbackAdmission): MeasuredFieldValueModel? {
    val body = worker.body
    val scope = body.context
    val first = scope.size - body.arguments.workerDomains.size
    val parent = scope.termAt(first + body.arguments.parameterTypes.lastIndex)
    val receiver = scope.termAt(first + field.parameter)
    val place = field.at(kernel, scope, receiver, body.workUniverse)
    val zero = LymTerm.Const(CorePrelude.NAT.child("Zero"))
    val next = LymTerm.Const(CorePrelude.NAT.child("Succ"))
    val entry = worker.entry(0)
    fun specialize(code: EffectProofCode, value: LymTerm, added: Int): EffectProofCode = code.specialize { term ->
        val lifted = term.weaken(added)
        lifted.abstractOccurrences(parent.weaken(added))?.instantiateArguments(listOf(value)) ?: lifted
    }
    val baseScan = MeasuredResultTraversal(kernel, scope, place)
    val base = baseScan.result(scope, specialize(entry, zero, 0), predecessor = null) ?: return null
    val predecessor = scope.extend("predecessor", measuredCallbackArgument)
    val stepScan = MeasuredResultTraversal(kernel, scope, place)
    val step = stepScan.result(predecessor, specialize(entry, LymTerm.App(next, bound(0)), 1), predecessor = scope.size) as? LymTerm.Lam
        ?: return null
    val motive = LymTerm.Lam("index", measuredCallbackArgument, body.resultType.abstractOccurrences(parent) ?: body.resultType.weaken(1))
    val universe = kernel.whnf(predecessor, kernel.infer(predecessor, motive.body)) as? LymTerm.Sort ?: return null
    val fold = applyConstant(CorePrelude.NAT.child("rec"), listOf(universe.level), listOf(motive.weaken(1), base.weaken(1),
        LymTerm.Lam("predecessor", measuredCallbackArgument, step).weaken(1), bound(0)))
    val model = LymTerm.Lam("length", measuredCallbackArgument, fold)
    kernel.checkTerm(scope, model, LymTerm.Pi("length", measuredCallbackArgument, motive.body))
    val update = baseScan.updates.singleOrNull()?.takeIf { first ->
        val second = stepScan.updates.singleOrNull() ?: return@takeIf false
        first.field.key == second.field.key && kernel.isTypeDefEq(scope, first.field.type, second.field.type) &&
            kernel.isDefEq(scope, LymTerm.Pi(first.field.type, first.field.type.weaken(1)), first.change, second.change)
    }
    return MeasuredFieldValueModel(model, update)
}

private class MeasuredResultTraversal(private val kernel: LymKernel, private val entry: CoreContext, private val field: CallbackFieldPlace) {
    private data class ObservedField(val request: EffectProofField, val slot: Int)
    private val reads = mutableListOf<ObservedField>()
    val updates = mutableListOf<MeasuredFieldUpdate?>()

    fun result(scope: CoreContext, code: EffectProofCode, predecessor: Int?): LymTerm? =
        walk(scope, code, predecessor, access = null) { _, value, _, _ -> value }

    private fun walk(
        scope: CoreContext, code: EffectProofCode, predecessor: Int?, access: Int?,
        returned: (CoreContext, LymTerm, Int?, Int?) -> LymTerm?,
    ): LymTerm? {
        return when (val point = code.step(kernel, scope)) {
            is EffectProofStep.Exit -> if (point.raised) null else returned(scope, point.value, predecessor, access)
            is EffectProofStep.Selection -> {
                val (case, fields) = point.knownConstructor(kernel, scope) ?: return null
                walk(scope, code.selectUnder(case, 0, fields), predecessor, access, returned)
            }
            is EffectProofStep.Request -> {
                val request = point.field ?: return null
                val depth = scope.size - entry.size
                val selected = request.key == field.key.weaken(depth) &&
                    kernel.isDefEq(scope, measuredCallbackArgument, request.receiver, field.address.weaken(depth))
                if (request.written != null) {
                    updates.add(update(scope, request))
                    val reply = LymTerm.Const(CorePrelude.UNIT.child("unit"))
                    return walk(scope, code.afterRequest(point, reply), predecessor, if (selected) null else access, returned)
                }
                val opened = scope.extend("readValue", point.reply)
                reads.add(ObservedField(request, scope.size))
                val next = if (selected) scope.size else access
                walk(opened, code.afterRequest(point, bound(0), addedBinders = 1), predecessor, next, returned)?.withoutInnerBinders(1)
            }
            is EffectProofStep.Bind -> {
                val callback = point.invocation as? EffectProofInvocation.Callback
                if (callback != null) {
                    val index = predecessor?.let(scope::termAt) ?: return null
                    val handle = access?.let(scope::termAt) ?: return null
                    val input = callback.actualArguments.singleOrNull() ?: return null
                    val type = field.type.weaken(scope.size - entry.size)
                    if (!kernel.isDefEq(scope, type, handle, callback.handle) ||
                        !kernel.isDefEq(scope, measuredCallbackArgument, index, input)) return null
                    val received = scope.extend("smallerResult", point.reply)
                    val rest = walk(received, code.resume(point.next, bound(0), addedBinders = 1), null, access, returned) ?: return null
                    return LymTerm.Lam("smallerResult", point.reply, rest)
                }
                if (point.invocation != null || point.methodCreation != null || point.callbackCreation != null ||
                    point.callbackAdaptation != null || point.loop != null || point.virtualCall != null) return null
                val done = point.returned
                if (done != null) {
                    val observed = point.observedDone?.takeIf { it.matches(done) }
                    val next = if (observed == null) code.resume(point.next, done) else code.resumeObserved(point.next, done, observed)
                    return walk(scope, next, predecessor, access, returned)
                }
                walk(scope, code.first(point.first), predecessor, access) { actual, value, remaining, known ->
                    val resumed = code.resume(point.next, value, addedBinders = actual.size - scope.size)
                    walk(actual, resumed, remaining, known, returned)
                }
            }
            else -> null
        }
    }

    private fun update(scope: CoreContext, request: EffectProofField): MeasuredFieldUpdate? {
        val depth = scope.size - entry.size
        if (!kernel.isDefEq(scope, measuredCallbackArgument, request.receiver, field.address.weaken(depth)) ||
            distinctNominalFieldKeys(kernel, scope, request.key, field.key.weaken(depth)) == null) return null
        val read = reads.lastOrNull { read ->
            val added = scope.size - read.slot
            read.request.key.weaken(added) == request.key &&
                kernel.isDefEq(scope, measuredCallbackArgument, read.request.receiver.weaken(added), request.receiver) &&
                kernel.isTypeDefEq(scope, read.request.type.weaken(added), request.type)
        } ?: return null
        val value = checkNotNull(request.written)
        val part = value.abstractOccurrences(scope.termAt(read.slot)) ?: value.weaken(1)
        val change = LymTerm.Lam("beforeUpdate", request.type, part).withoutInnerBinders(depth) ?: return null
        val type = request.type.withoutInnerBinders(depth) ?: return null
        val key = request.key.withoutInnerBinders(depth) ?: return null
        return MeasuredFieldUpdate(CompletionFieldPlace(type, field.address, key), change)
    }
}
