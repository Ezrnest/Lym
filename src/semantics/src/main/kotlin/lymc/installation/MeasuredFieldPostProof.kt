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
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.succ
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallPacketArguments

private val semantics = LName("lym.program.semantics")
private val nominalFieldAt = semantics.child("NominalFieldAt")
private val readNominalField = semantics.child("readNominalField")
private val nominalWriteObservations = semantics.child("nominalWriteObservations")
private val composeNominalFieldUpdates = semantics.child("composeNominalFieldUpdates")
private val composeNominalSiblingFrames = semantics.child("composeNominalSiblingFrames")
private val nominalFieldUpdateAt = semantics.child("NominalFieldUpdateAt")
private val and = LName("lym.logic.And")
internal val measuredResultAt = semantics.child("MeasuredResultAt")
private val eqTrans = preludeName("lym.core.eqTrans")
private val eqSym = preludeName("lym.core.eqSym")
private val congrArg = preludeName("lym.core.congrArg")
private val natRec = CorePrelude.NAT.child("rec")
internal val heldNominalAllocation = semantics.child("heldNominalAllocation")
private val smallerClosureCompletion = semantics.child("callable.LinkedSmallerClosureCompletion")

internal val measuredFieldPostReferences = setOf(measuredFieldCallPost, measuredFieldCompletionBody, nominalWriteObservations,
    composeNominalFieldUpdates, composeNominalSiblingFrames, readNominalField, heldNominalAllocation, smallerClosureCompletion,
    nominalFieldUpdateAt, semantics.child("NominalSiblingFrame"), semantics.child("iterateFieldUpdate"),
    and, and.child("intro"), and.child("left"), and.child("right"), measuredResultAt, eqTrans, eqSym, congrArg, natRec)

/** Use induction only after a checked exit connects this result to its measured model. */
internal fun proveMeasuredValueBridge(kernel: LymKernel, scope: CoreContext, requested: LymTerm, observed: LymTerm): LymTerm? {
    val actual = kernel.infer(scope, observed).constantApplication()
        ?.takeIf { it.first.name == measuredResultAt && it.second.size == 4 }?.second ?: return null
    val (type, index, reply, model) = actual
    val goal = kernel.whnf(scope, requested).constantApplication()
        ?.takeIf { it.first.name == CorePrelude.EQ && it.second.size == 3 } ?: return null
    val (result, left, right) = goal.second
    if (!kernel.isTypeDefEq(scope, type, result)) return null
    val reverse = !kernel.isDefEq(scope, type, reply, left)
    if (reverse && !kernel.isDefEq(scope, type, reply, right)) return null
    val expected = if (reverse) left else right
    val inferredEquality = applyConstant(CorePrelude.EQ, goal.first.levels, listOf(type, model, expected))
    val size = kernel.whnf(scope, index)
    val body = inferredEquality.abstractOccurrences(size) ?: return null
    val family = LymTerm.Lam("length", measuredCallbackArgument, body)
    val zero = LymTerm.Const(CorePrelude.NAT.child("Zero"))
    val base = proveModelEquality(kernel, scope, LymTerm.App(family, zero), emptyList()) ?: return null
    val indexScope = scope.extend("previousLength", measuredCallbackArgument)
    val previous = LymTerm.App(family.weaken(1), bound(0))
    val stepScope = indexScope.extend("earlierEquality", previous)
    val successor = LymTerm.App(LymTerm.Const(CorePrelude.NAT.child("Succ")), bound(1))
    val goalAtStep = LymTerm.App(family.weaken(2), successor)
    val next = proveModelEquality(kernel, stepScope, goalAtStep, listOf(bound(0)))
        ?: proveFoldCongruence(kernel, stepScope, goalAtStep, bound(0)) ?: return null
    val step = LymTerm.Lam(measuredCallbackArgument, LymTerm.Lam(previous, next))
    val induction = applyConstant(natRec, listOf(level(0)), listOf(family, base, step, size))
    val transitive = applyConstant(eqTrans, goal.first.levels, listOf(type, reply, model, expected, observed, induction))
    val proof = if (reverse) applyConstant(eqSym, goal.first.levels, listOf(type, reply, expected, transitive)) else transitive
    return checkedProof(kernel, scope, requested, proof)
}

/** The two folds can hide the smaller values behind different reductions. */
private fun proveFoldCongruence(kernel: LymKernel, scope: CoreContext, goal: LymTerm, smaller: LymTerm): LymTerm? {
    val conclusion = kernel.whnf(scope, goal).constantApplication() ?: return null
    val previous = kernel.whnf(scope, kernel.infer(scope, smaller)).constantApplication() ?: return null
    val (result, first, _) = conclusion.second
    val (child, earlier, later) = previous.second
    val unfolded = kernel.whnf(scope, first)
    val operands = unfolded.constantApplication()?.second ?: return null
    return operands.asReversed().firstNotNullOfOrNull { operand ->
        if (!kernel.isTypeDefEq(scope, child, kernel.infer(scope, operand)) ||
            !kernel.isDefEq(scope, child, operand, earlier)) return@firstNotNullOfOrNull null
        val abstracted = unfolded.abstractOccurrences(operand) ?: return@firstNotNullOfOrNull null
        val function = LymTerm.Lam(child, abstracted)
        val proof = applyConstant(congrArg, previous.first.levels + conclusion.first.levels,
            listOf(child, result, function, earlier, later, smaller))
        checkedProof(kernel, scope, goal, proof)
    }
}

private fun checkedProof(kernel: LymKernel, scope: CoreContext, goal: LymTerm, proof: LymTerm): LymTerm? = try {
    kernel.checkTerm(scope, proof, goal)
    proof
} catch (_: CoreKernelException) {
    null
}

private fun proveModelEquality(kernel: LymKernel, scope: CoreContext, goal: LymTerm, facts: List<LymTerm>): LymTerm? = try {
    solveExitObservation(kernel, scope, goal, facts)
} catch (_: CoreKernelException) {
    null
}

internal data class CheckedMeasuredFieldCompletion(
    val theorem: LName, val field: CheckedFieldCallbackAdmission, val model: MeasuredFieldValueModel,
    val typeParameters: Int, val valueParameters: Int, val universeParameters: List<Int>,
) {
    fun modelAt(target: EffectCallInstance, arguments: EffectCallPacketArguments): MeasuredFieldValueModel {
        check(arguments.generics.size == typeParameters && arguments.declarationOperands.size == valueParameters)
        val levels = universeParameters.zip(target.universeArguments).toMap()
        return model.map { it.instantiateLevels(levels).instantiateArguments(arguments.all) }
    }
}

internal fun MeasuredFieldValueModel.authoredModel(body: CheckedEffectBody): MeasuredFieldValueModel? {
    val depth = body.context.size
    val authored = body.typeSlots + (depth - body.arguments.workerDomains.size until depth)
    val values = listOf(result) + update?.let { listOf(it.field.type, it.field.address, it.field.key, it.change) }.orEmpty()
    val unused = (0 until depth).filterNot(authored::contains)
    if (values.any { term -> unused.any { term.usesOuterBinder(depth - 1 - it) } }) return null
    val positions = authored.withIndex().associate { it.value to bound(authored.lastIndex - it.index) }
    val replacements = (0 until depth).map { positions[it] ?: LymTerm.Const(CorePrelude.UNIT.child("unit")) }
    return map { it.instantiateArguments(replacements) }
}

internal fun LinkedMeasuredFieldGuarantee.completionReadiness(state: LymTerm): LymTerm =
    LymTerm.Lam("wrapped", field.place.type, LymTerm.Lam("packet", signature.indices[3].weaken(1),
        LymTerm.Lam("before", state.weaken(2), field.weaken(3).readiness(bound(2), bound(0)))))

/** The smaller-call hypothesis is indexed by the same issued handle and the reached heap of each descent. */
internal class MeasuredFieldCompletionScope(
    kernel: LymKernel, start: CoreContext, world: LymTerm, error: LymTerm, table: LymTerm, base: LymTerm,
    parentIndex: LymTerm, field: LinkedCallbackField, modeled: MeasuredFieldValueModel, accessor: (LName) -> LName,
) {
    private val rank = field.signature.levels.first()
    private val state = linkedNormalStateType(world, error, table, rank)
    private val shape = checkNotNull(EffectCallbackType.shape(kernel.whnf(start, field.place.type)))
    private val guard = field.measuredGuarantee(kernel, start, state, accessor)
    private val parentPacket = shape.pack(listOf(parentIndex))
    private val ready = guard.completionReadiness(state)
    private val postFamily = modeled.postFamily(guard, ready)
    private val handleScope = start.extend("reentrantHandle", field.place.type)
    private val beforeScope = handleScope.extend("before", state.weaken(1))
    private val at = linkedNormalStateRegistry(world.weaken(2), error.weaken(2), table.weaken(2), bound(0), rank, accessor)
    private val growth = linkedNormalRegistryGrowth(world.weaken(2), error.weaken(2), table.weaken(2), base.weaken(2), at, rank)
    private val growthScope = beforeScope.extend("growth", growth)
    private val readyScope = growthScope.extend("ready", field.weaken(3).readiness(bound(2), bound(1)))
    private val smaller = applyConstant(smallerClosureCompletion, field.signature.levels + level(0),
        field.signature.indices.map { it.weaken(4) } + listOf(bound(3), base.weaken(4), guard.measure.weaken(4),
            LymTerm.App(ready.weaken(4), bound(3)), LymTerm.App(postFamily.weaken(4), bound(3)), parentPacket.weaken(4)))
    val context: CoreContext = readyScope.extend("smallerCall", smaller)
    private val added = context.size - start.size

    val reachedGuard = guard.map { it.weaken(added) }
    val reachedModel = modeled.map { it.weaken(added) }
    val parent = parentIndex.weaken(added)
    val prior: LymTerm get() = bound(0)
    val held: LymTerm get() = bound(1)
    val grew: LymTerm get() = bound(2)
    val before: LymTerm get() = bound(3)
    val handle: LymTerm get() = bound(4)
    val reachedPostFamily = postFamily.weaken(added)
    val post = listOf(handle, parentPacket.weaken(added), before, held).fold(reachedPostFamily, LymTerm::App)
}

/** Prove the observations of one actual worker return, using its write and the actual recursive exit, when present. */
internal fun proveMeasuredFieldPost(
    kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, model: MeasuredFieldValueModel,
    goal: LymTerm, write: CompletedProjectionChange.Write, descendant: LymTerm?, facts: List<LymTerm>, accessor: (LName) -> LName,
): LymTerm {
    val update = checkNotNull(model.update)
    val nominal = write.nominal ?: missing("the recursive field write needs its checked nominal member")
    val field = nominal.field
    val levels = listOf(rank)
    val location = listOf(world, write.before, field.address, field.view, field.key, nominal.witnessed)
    fun at(member: String): LymTerm = applyConstant(accessor(nominalFieldAt.child(member)), levels, location)
    val old = applyConstant(readNominalField, levels, location)
    val written = checkNotNull(write.target.written)
    val computed = LymTerm.App(update.change, old)
    if (!kernel.isDefEq(scope, update.field.type, written, computed)) missing("the recursive update changes the field model's actual write")
    val equality = CorePrelude.eqRefl(update.field.type, written, rank.succ())
    val prefix = applyConstant(nominalWriteObservations, levels, listOf(world, update.field.type, write.before, update.field.address,
        update.field.key, at("actual"), update.change, nominal.witnessed, written, equality, at("declared"), nominal.layout))
    val (updated, frame) = ProofConjunction(binary(kernel, scope, kernel.infer(scope, prefix))).projections(prefix)
    val observation = clauses(kernel, scope, goal)
    val (_, expectedUpdate, _) = observation
    val arguments = expectedUpdate.constantApplication()?.takeIf { it.first.name == nominalFieldUpdateAt }?.second
        ?: missing("the completed branch is missing its field-update observation")
    val after = arguments[3]
    val child = descendant?.let { evidence -> ProofConjunction(clauses(kernel, scope, kernel.infer(scope, evidence))).projections(evidence) }
    val closed = if (child == null) {
        listOf(updated, frame)
    } else {
        val childUpdate = kernel.infer(scope, child[1]).constantApplication()?.takeIf { it.first.name == nominalFieldUpdateAt }?.second
            ?: missing("the actual recursive reply has no field-update observation")
        val appended = applyConstant(composeNominalFieldUpdates, levels, listOf(world, update.field.type, write.before, write.after,
            after, update.field.address, update.field.key, update.change, childUpdate.last(), updated, child[1]))
        val framed = applyConstant(composeNominalSiblingFrames, levels,
            listOf(world, write.before, write.after, after, update.field.address, update.field.key, frame, child[2]))
        listOf(appended, framed)
    }
    val result = solveExitObservation(kernel, scope, observation.first(), facts + listOfNotNull(child?.first()))
    return ProofConjunction(observation).introduce(listOf(result) + closed)
}

private fun clauses(kernel: LymKernel, scope: CoreContext, proposition: LymTerm): List<LymTerm> {
    val (value, heap) = binary(kernel, scope, proposition)
    return listOf(value) + binary(kernel, scope, heap)
}

private fun binary(kernel: LymKernel, scope: CoreContext, proposition: LymTerm): List<LymTerm> =
    kernel.whnf(scope, proposition).constantApplication()?.takeIf { it.first.name == and && it.second.size == 2 }?.second
        ?: missing("a measured callback needs the checked result and field observations of this exit")

private fun missing(message: String): Nothing = throw CoreKernelException(message)
