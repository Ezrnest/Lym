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

private val semantics = LName("lym.program.semantics")
private val fieldUpdate = semantics.child("NominalFieldUpdateAt")
private val siblingFrame = semantics.child("NominalSiblingFrame")
private val iterateUpdate = semantics.child("iterateFieldUpdate")
private val countedField = semantics.child("countedNominalField")
private val conjunction = LName("lym.logic.And")
private val fieldKey = LymTerm.Const(LName("lym.program.heap.ObjectFieldKey"))
private val natural = LymTerm.Const(CorePrelude.NAT)
private val successor = LymTerm.Const(CorePrelude.NAT.child("Succ"))
private val plus = LName("lym.math.nat.plus")

internal val measuredFieldReadReferences = setOf(fieldUpdate, siblingFrame, iterateUpdate, countedField, plus, successor.name,
    conjunction.child("left"), conjunction.child("right"), fieldKey.name, semantics.child("nominalFieldKeysApart"),
    semantics.child("nominalFieldHolds"), LName("lym.program.heap.nominalFieldView"))

/** Transport an observation from the actual entry heap through one completed measured field call. */
internal fun completedMeasuredFieldRead(
    kernel: LymKernel, scope: CoreContext, rank: CoreLevel, world: LymTerm, oldHeap: LymTerm, reachedHeap: LymTerm,
    model: MeasuredFieldValueModel, index: LymTerm, actualPost: LymTerm, request: EffectProofField,
    oldValue: LymTerm, oldHeld: LymTerm,
): Pair<LymTerm, LymTerm>? {
    val update = model.update ?: return null
    val field = update.field
    if (request.written != null || !kernel.isDefEq(scope, natural, request.receiver, field.address)) return null
    val post = kernel.whnf(scope, kernel.infer(scope, actualPost)).constantApplication()
        ?.takeIf { it.first.name == conjunction && it.second.size == 2 } ?: return null
    val returned = post.second.first()
    val measured = returned.constantApplication()
        ?.takeIf { it.first.name == measuredResultAt && it.second.size == 4 }?.second ?: return null
    if (!kernel.isDefEq(scope, natural, measured[1], index)) return null

    val levels = listOf(rank)
    val repetitions = LymTerm.App(successor, index)
    val applyUpdate = LymTerm.Lam(field.type, applyConstant(iterateUpdate, levels,
        listOf(field.type.weaken(1), update.change.weaken(1), repetitions.weaken(1), bound(0))))
    val updateType = applyConstant(fieldUpdate, levels,
        listOf(world, field.type, oldHeap, reachedHeap, field.address, field.key, applyUpdate))
    val frameType = applyConstant(siblingFrame, levels, listOf(world, oldHeap, reachedHeap, field.address, field.key))
    val claims = ProofConjunction(listOf(returned, updateType, frameType))
    val (value, evidence) = if (kernel.isDefEq(scope, fieldKey, request.key, field.key)) {
        if (!kernel.isTypeDefEq(scope, request.type, field.type)) return null
        val updated = claims.project(1, actualPost)
        if (kernel.isTypeDefEq(scope, natural, field.type) &&
            kernel.isDefEq(scope, LymTerm.Pi(natural, natural), update.change, successor)) {
            val count = LymTerm.App(successor, applyConstant(plus, emptyList(), listOf(oldValue, index)))
            val counted = applyConstant(countedField, levels,
                listOf(world, oldHeap, reachedHeap, field.address, field.key, index, oldValue, oldHeld, updated))
            count to counted
        } else {
            LymTerm.App(applyUpdate, oldValue) to LymTerm.App(LymTerm.App(updated, oldValue), oldHeld)
        }
    } else {
        val distinct = distinctNominalFieldKeys(kernel, scope, request.key, field.key) ?: return null
        val framed = listOf(request.type, request.key, oldValue, distinct, oldHeld)
            .fold(claims.project(2, actualPost), LymTerm::App)
        oldValue to framed
    }
    val observed = ObservedFieldValue(request.type, request.receiver, request.key, value, evidence)
    return try {
        kernel.checkTerm(scope, evidence, observed.propositionAt(world, rank, reachedHeap, 0))
        value to evidence
    } catch (_: CoreKernelException) {
        null
    }
}
