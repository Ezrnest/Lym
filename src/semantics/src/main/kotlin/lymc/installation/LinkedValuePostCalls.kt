package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCore
import lymc.sir.SirValuePost

private val semantics = LName("lym.program.semantics")
private val heapType = semantics.child("Heap")
private val callable = semantics.child("callable")
private val linkedWorkerObservedExit = callable.child("LinkedWorkerObservedExit")
private val linkedWorkerConjoinNormalValuePosts = callable.child("linkedWorkerConjoinNormalValuePosts")
private val linkedWorkerExitAfterGrowth = callable.child("linkedWorkerExitAfterGrowth")
internal val selectedClosureObservedExit = callable.child("selectedClosureObservedExit")
private val linkedWorkerInvokeExit = callable.child("linkedWorkerInvokeExit")
private val and = LName("lym.logic.And")

internal val registeredValuePostReferences = linkedCallReferences + exitObservationReferences + setOf(
    heapType, EffectCore.exit, linkedWorkerObservedExit, linkedWorkerConjoinNormalValuePosts, linkedWorkerExitAfterGrowth,
)

internal val boundValuePostReferences = linkedFactoryReferences + linkedWorkerInvokeExit

internal data class LinkedValuePost(val predicate: LymTerm.Lam, val law: LymTerm)

internal fun conjoinLinkedValuePosts(
    posts: List<LinkedValuePost>, universe: CoreLevel, operands: List<LymTerm>,
): LinkedValuePost? = posts.reduceRightOrNull { first, second ->
    val law = applyConstant(linkedWorkerConjoinNormalValuePosts, listOf(universe),
        operands + listOf(first.predicate, second.predicate, first.law, second.law))
    LinkedValuePost(conjoinValuePredicates(first.predicate, second.predicate), law)
}

private fun conjoinValuePredicates(first: LymTerm.Lam, second: LymTerm.Lam): LymTerm.Lam =
    LymTerm.Lam("result", first.domain, applyConstant(and, emptyList(),
        listOf(first, second).map { LymTerm.App(it.weaken(1), bound(0)) }))

private fun signedValuePredicates(
    callee: EffectCallBinding, instance: EffectCallInstance, arguments: List<LymTerm>, result: LymTerm,
): List<LymTerm.Lam> {
    val levels = callee.sourceInterface.universeParameters.zip(instance.universeArguments).toMap()
    val underResult = arguments.map { it.weaken(1) } + bound(0)
    return callee.sourceInterface.postconditions.filterIsInstance<SirValuePost>().map { clause ->
        LymTerm.Lam("result", result, clause.proposition.instantiateLevels(levels).instantiateArguments(underResult))
    }
}

private fun onSuccessfulOutcome(
    predicate: LymTerm.Lam, outcomeCarrier: LymTerm.Const, result: LymTerm, universe: CoreLevel,
): LymTerm.Lam {
    val observed = ExitObservation(predicate, anyValue(outcomeCarrier)).predicate(outcomeCarrier, predicate.domain, universe)
    return LymTerm.Lam("outcome", result, LymTerm.App(observed.weaken(1), bound(0)))
}

/** Specialize only to the actual packed call. Outer binders in the
 * predicates already belong to this signature's declaration scope. */
internal fun EffectCallbackType.Shape.valuePredicate(packet: LymTerm, accessor: (LName) -> LName): LymTerm.Lam {
    val result = resultAt(packet)
    // Keep result bound while opening the packet. Outer contract captures
    // must still point past both the packet and the result.
    val operands = unpack(packet, accessor)
    return valuePosts().map { post ->
        LymTerm.Lam("result", result, post.proposition.instantiateArgumentsUnder(operands, under = 1))
    }.reduceRight(::conjoinValuePredicates)
}

/** An incoming contract is a condition on calls to this exact handle, including
 * its data and entry witnesses. The assumption is closed over the installed registry. */
internal class CallbackValuePostLaw(
    shape: EffectCallbackType.Shape, system: LymTerm, error: LymTerm, table: LymTerm, base: LymTerm,
    handle: LymTerm, universe: CoreLevel, accessor: (LName) -> LName,
) {
    private val opened = shape.weaken(1)
    private val result = opened.resultAt(bound(0))
    private val program = opened.invoke(universe, system.weaken(1), error.weaken(1), handle.weaken(1), bound(0))
    private val predicate = opened.valuePredicate(bound(0), accessor)
    val type = LymTerm.Pi("argument", shape.argumentType, linkedNormalValuePostType(system.weaken(1),
        error.weaken(1), result, table.weaken(1), base.weaken(1), program, predicate, universe))

    fun at(added: Int, packet: LymTerm, law: LymTerm): LinkedValuePost {
        val actual = predicate.weaken(added, 1).instantiateArguments(listOf(packet)) as LymTerm.Lam
        return LinkedValuePost(actual, LymTerm.App(law, packet))
    }
}

/** Prepare one law packet per selected call instance, retaining only the signed normal predicates. */
internal class RegisteredValuePostLaws(
    reference: LinkedCallReference, callee: EffectCallBinding, accessor: (LName) -> LName,
) {
    private val packed = bound(0)
    private val call = reference.weaken(1)
    private val result = LymTerm.App(call.resultFamily, packed)
    private val predicates = run {
        val actual = call.arguments.decode(packed, accessor)
        val outcomeCarrier = call.outcomeCarrier
        if (outcomeCarrier == null) {
            signedValuePredicates(callee, call.instance, actual.all, result)
        } else {
            val authored = call.authoredResult(actual.workerOperands)
            signedValuePredicates(callee, call.instance, actual.all, authored).map { predicate ->
                onSuccessfulOutcome(predicate, outcomeCarrier, result, call.universe)
            }
        }
    }
    private val laws = OrderedProofBundle(predicates.map { predicate ->
        val statement = linkedNormalValuePostType(call.system, call.error, result, call.table, call.base,
            call.invoke(packed), predicate, call.universe)
        LymTerm.Pi("argument", reference.argumentType, statement)
    })

    val type: LymTerm get() = laws.type

    fun at(checked: RegisteredProofCall, addedBinders: Int): LinkedValuePost? {
        val posts = predicates.mapIndexed { index, predicate ->
            val actual = predicate.weaken(addedBinders, 1).instantiateArguments(listOf(checked.argument)) as LymTerm.Lam
            val law = LymTerm.App(laws.member(checked.law, index, addedBinders), checked.argument)
            LinkedValuePost(actual, law)
        }
        val reference = checked.reference
        val reply = LymTerm.App(reference.resultFamily, checked.argument)
        val call = reference.invoke(checked.argument)
        val parameters = listOf(reference.system, reference.error, reply, reference.table, reference.base, call)
        return conjoinLinkedValuePosts(posts, reference.universe, parameters)
    }
}

/** The selected adapter supplies the signed conjunction at its actual capture and packet. */
internal fun linkedFactoryWorkerValuePostType(
    method: EffectBoundMethod, callee: EffectCallBinding, system: LymTerm, error: LymTerm, table: LymTerm,
    base: LymTerm, worker: LymTerm, universe: CoreLevel, accessor: (LName) -> LName,
): LymTerm = linkedFactoryWorkerType(method, accessor) { receiver, packet ->
    val arguments = method.sourceArguments(receiver, packet, accessor)
    val result = LymTerm.App(method.resultFamily(receiver, accessor), packet)
    val outcomeCarrier = method.outcomeCarrier
    val sourceResult = if (outcomeCarrier == null) result else method.returnType.weaken(2)
    val signed = signedValuePredicates(callee, method.signature.instance, arguments, sourceResult).reduceRight(::conjoinValuePredicates)
    val predicate = outcomeCarrier?.let { onSuccessfulOutcome(signed, it, result, universe) } ?: signed
    val program = LymTerm.App(LymTerm.App(worker.weaken(2), receiver), packet)
    linkedNormalValuePostType(system.weaken(2), error.weaken(2), result, table.weaken(2), base.weaken(2), program, predicate, universe)
}

internal fun LinkedProofRegistry.boundValuePostAt(
    scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, site: EffectProofInvocation.Bound,
): LinkedValuePost? {
    val call = valuePostInvocation(scope, system, error, site) ?: return null
    val outcomeCarrier = site.checked.outcomeCarrier
    val sourceResult = if (outcomeCarrier == null) result else site.checked.normalType
    val signed = signedValuePredicates(call.callee, call.instance, call.sourceArguments, sourceResult).reduceRight(::conjoinValuePredicates)
    val predicate = outcomeCarrier?.let { onSuccessfulOutcome(signed, it, result, universe) } ?: signed
    val worker = LymTerm.App(call.worker, site.argument)
    val post = LinkedValuePost(predicate, checkNotNull(call.lawAtEntry))
    val reached = advanceValuePost(scope, system, error, result, worker, post)
    val (pre, condition) = valuePostExitConditions(system, error, result, predicate, universe)
    val law = applyConstant(linkedWorkerInvokeExit, rank,
        call.invokeArguments + listOf(pre, condition, call.selection, reached.law))
    return LinkedValuePost(predicate, law)
}

internal fun LinkedProofRegistry.advanceValuePost(
    scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, program: LymTerm, post: LinkedValuePost,
): LinkedValuePost {
    val law = advanceFromEntry(scope, post.law) { before, after, growth, prior ->
        val (pre, condition) = valuePostExitConditions(system, error, result, post.predicate, universe)
        applyConstant(linkedWorkerExitAfterGrowth, rank, listOf(system, error, result, tableAt(scope),
            before, after, program, pre, condition, prior, growth))
    }
    return post.copy(law = law)
}

private fun valuePostExitConditions(
    system: LymTerm, error: LymTerm, result: LymTerm, predicate: LymTerm.Lam, universe: CoreLevel,
): Pair<LymTerm, LymTerm> {
    val heap = applyConstant(heapType, listOf(universe), listOf(system))
    val exit = applyConstant(EffectCore.exit, listOf(universe), listOf(error, result))
    val observed = ExitObservation(predicate, anyValue(error)).predicate(error, result, universe)
    return anyValue(heap) to LymTerm.Lam(exit, LymTerm.Lam(heap.weaken(1), LymTerm.App(observed.weaken(2), bound(1))))
}
