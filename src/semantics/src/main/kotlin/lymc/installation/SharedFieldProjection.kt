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
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCore
import lymc.sir.NominalFieldOperand

internal val sharedFieldComputation = LName("lym.program.semantics.SharedFieldComputation")
private val nativeClosureFactoryRegistryOnly = LName("lym.program.semantics.nativeClosureFactoryRegistryOnly")
private val sharedFieldSet = LName("lym.program.semantics.SharedFieldSet")
private val sharedFieldMember = LName("lym.program.semantics.SharedFieldMember")
private val sharedFieldKeysApart = LName("lym.program.semantics.sharedFieldKeysApart")
private val nominalFieldKeysApart = LName("lym.program.semantics.nominalFieldKeysApart")
private val fieldKeyType = LymTerm.Const(LName("lym.program.heap.ObjectFieldKey"))
private val not = LName("lym.logic.Not")
private val andIntro = LName("lym.logic.And.intro")
private val trueIntro = LymTerm.Const(LName("lym.core.True.intro"))
internal val sharedFieldProjectionReferences = setOf(sharedFieldComputation, sharedFieldComputation.child("done"),
    sharedFieldComputation.child("bind"), sharedFieldComputation.child("read"), sharedFieldComputation.child("write"),
    sharedFieldComputation.child("allocate"), sharedFieldComputation.child("privatePrefix"), nativeClosureFactoryRegistryOnly,
    sharedFieldSet, sharedFieldSet.child("empty"), sharedFieldSet.child("field"), sharedFieldMember.child("first"),
    sharedFieldMember.child("later"), sharedFieldKeysApart, nominalFieldKeysApart, fieldKeyType.name, not, andIntro, trueIntro.name,
    CorePrelude.EQ, CorePrelude.EQ_REFL,
    EffectCore.computation, EffectCore.done, EffectCore.perform, EffectCore.readField, EffectCore.writeField, CorePrelude.NOTHING)

internal class SharedFieldFootprint(val fields: List<NominalFieldOperand>, publicUniverse: CoreLevel = level(0)) {
    val suffixes: List<LymTerm> = run {
        val rank = listOf(publicUniverse)
        val empty = LymTerm.Const(sharedFieldSet.child("empty"), rank)
        MutableList<LymTerm>(fields.size + 1) { empty }.apply {
            for (index in fields.indices.reversed()) {
                val field = fields[index]
                this[index] = applyConstant(sharedFieldSet.child("field"), rank, listOf(field.type, field.key, this[index + 1]))
            }
        }
    }
    val term: LymTerm get() = suffixes.first()
}

internal data class SharedFieldProjection(val publicComputation: LymTerm, val proof: LymTerm)

/** Construct a candidate public observation from the already checked worker points. */
internal fun projectSharedFields(
    kernel: LymKernel, scope: CoreContext, system: LymTerm, workerError: LymTerm, result: LymTerm,
    code: EffectProofCode, receiver: LymTerm, footprint: SharedFieldFootprint, workUniverse: CoreLevel,
    publicUniverse: CoreLevel,
): SharedFieldProjection {
    val low = listOf(publicUniverse)
    val levels = low + workUniverse
    val unit = LymTerm.Const(CorePrelude.UNIT)
    val publicError = LymTerm.Const(CorePrelude.NOTHING)
    val fields = footprint.fields
    val suffixes = footprint.suffixes
    val declared = footprint.term
    val members = mutableMapOf<Int, LymTerm>()
    val falseEquality = CorePrelude.eqRefl(CorePrelude.boolType(), LymTerm.Const(CorePrelude.BOOL.child("false")))
    fun apart(other: LymTerm, selected: LymTerm): LymTerm =
        applyConstant(nominalFieldKeysApart, emptyList(), listOf(other, selected, falseEquality))

    fun member(index: Int): LymTerm = members.getOrPut(index) {
        val selected = fields[index]
        var after: LymTerm = trueIntro
        for (next in fields.lastIndex downTo index + 1) {
            val sibling = fields[next].key
            val different = LymTerm.App(LymTerm.Const(not), CorePrelude.eqType(fieldKeyType, sibling, selected.key))
            val rest = applyConstant(sharedFieldKeysApart, low, listOf(suffixes[next + 1], selected.key))
            after = applyConstant(andIntro, emptyList(), listOf(different, rest, apart(sibling, selected.key), after))
        }
        val selectedField = listOf(selected.type, selected.key)
        var located = applyConstant(sharedFieldMember.child("first"), low, selectedField + listOf(suffixes[index + 1], after))
        for (prior in index - 1 downTo 0) {
            val sibling = fields[prior]
            located = applyConstant(sharedFieldMember.child("later"), low,
                selectedField + listOf(sibling.type, sibling.key, suffixes[prior + 1], apart(sibling.key, selected.key), located))
        }
        located
    }

    fun project(scope: CoreContext, code: EffectProofCode, privateReplies: List<Int>, at: (LymTerm) -> LymTerm): SharedFieldProjection {
        val s = at(system)
        val e = at(workerError)
        val a = at(result)
        val arguments = listOf(s, publicError, e, a, at(receiver), at(declared))
        fun signed(rule: String, publicComputation: LymTerm, operands: List<LymTerm>) =
            SharedFieldProjection(publicComputation,
                applyConstant(sharedFieldComputation.child(rule), levels, arguments + operands))
        fun unsupported(): Nothing = throw CoreKernelException("cannot project this worker point to its shared public fields")
        // A stable field can reduce to its initializer even when its source reference mentions a private address.
        fun expose(value: LymTerm): LymTerm = if (privateReplies.any { value.usesOuterBinder(scope.size - 1 - it) }) {
            kernel.whnf(scope, value)
        } else value

        fun exitAfterPrivateReply(reply: LymTerm, next: LymTerm, operation: String): Pair<LymTerm, LymTerm> {
            val inner = scope.extend("privateReply", reply)
            val tail = project(inner, code.resume(next, bound(0), addedBinders = 1), privateReplies + scope.size) {
                at(it).weaken(1)
            }
            val exposed = tail.publicComputation.withoutInnerBinders(1)
                ?: throw CoreKernelException("public observation depends on a private $operation reply")
            return exposed to LymTerm.Lam(reply, tail.proof)
        }

        return when (val point = code.step(kernel, scope)) {
            is EffectProofStep.Exit -> {
                if (point.raised) unsupported()
                val value = expose(point.value)
                val exposed = applyConstant(EffectCore.done, low, listOf(s, publicError, a, value))
                signed("done", exposed, listOf(value))
            }
            is EffectProofStep.Bind -> {
                val registryPrefix = point.callbackAdaptation?.let { adapted ->
                    val shape = adapted.adapter.target
                    applyConstant(nativeClosureFactoryRegistryOnly, listOf(workUniverse, shape.argumentUniverse, shape.resultUniverse),
                        adapted.adapter.bindOperands(s, e) + listOf(adapted.ticket, adapted.actualHandle))
                } ?: point.callbackCreation?.let { creation ->
                    val shape = EffectCallbackType.shape(kernel.whnf(scope, point.reply)) ?: unsupported()
                    val factory = creation.adapter.factoryOperands
                    val parameters = listOf(s, e, shape.errorType, factory[2], shape.argumentType, shape.resultFamily,
                        factory[4], factory[5], creation.ticket, creation.capture)
                    applyConstant(nativeClosureFactoryRegistryOnly, listOf(workUniverse, shape.argumentUniverse, shape.resultUniverse), parameters)
                }
                if (registryPrefix != null) {
                    val (exposed, tail) = exitAfterPrivateReply(point.reply, point.next, "callback creation")
                    return signed("privatePrefix", exposed, listOf(point.reply, point.first, registryPrefix, exposed, point.next, tail))
                }
                val value = expose(point.returned ?: unsupported())
                val tail = project(scope, code.resume(point.next, value), privateReplies, at)
                signed("bind", tail.publicComputation, listOf(point.reply, value, tail.publicComputation, point.next, tail.proof))
            }
            is EffectProofStep.Request -> {
                point.allocation?.let { allocation ->
                    val layout = allocation.layout ?: unsupported()
                    val (exposed, tail) = exitAfterPrivateReply(point.reply, point.next, "allocation")
                    return signed("allocate", exposed, listOf(allocation.cellType, allocation.origin, allocation.value, layout,
                        exposed, point.next, tail))
                }
                val request = point.field ?: unsupported()
                val index = fields.indexOfFirst { at(it.key) == request.key }
                if (index < 0) unsupported()
                val written = request.written?.let(::expose)
                val reply = if (written == null) request.type else unit
                val tail = project(scope.extend("reply", reply), code.resume(point.next, bound(0), addedBinders = 1), privateReplies) {
                    at(it).weaken(1)
                }
                val publicNext = LymTerm.Lam(reply, tail.publicComputation)
                val operands = listOf(s, request.type, request.receiver, request.key)
                val operation = if (written == null) {
                    applyConstant(EffectCore.readField, low, operands)
                } else applyConstant(EffectCore.writeField, low, operands + written)
                val exposed = applyConstant(EffectCore.perform, low, listOf(s, publicError, reply, a, operation, publicNext))
                val rule = if (written == null) "read" else "write"
                val field = listOf(request.type, request.key, at(member(index)))
                signed(rule, exposed, field + listOfNotNull(written) + listOf(publicNext, point.next, LymTerm.Lam(reply, tail.proof)))
            }
            is EffectProofStep.Selection -> {
                val computationType = applyConstant(EffectCore.computation, low, listOf(s, publicError, a))
                val (exposed, proof) = projectCheckedEffectSelection(kernel, scope, code, point, computationType,
                    { lowProgram, actual -> applyConstant(sharedFieldComputation, levels, arguments + listOf(lowProgram, actual)) }) {
                    inner, specialize, arm ->
                    val branch = project(inner, arm, privateReplies) { specialize(at(it)) }
                    branch.publicComputation to branch.proof
                } ?: unsupported()
                SharedFieldProjection(exposed, proof)
            }
            else -> unsupported()
        }
    }
    return project(scope, code, emptyList()) { it }
}
