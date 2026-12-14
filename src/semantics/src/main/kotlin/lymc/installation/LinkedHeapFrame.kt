package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.succ
import lymc.core.type
import lymc.core.weaken
import lymc.sir.EffectCore

private val frameModule = LName("lym.program.semantics.callable")
private val outsideAddress = frameModule.child("outsideAddress")
private val outsideReceiver = frameModule.child("outsideReceiver")
private val addressObject = frameModule.child("addressObject")
private val observedFieldAtExit = frameModule.child("linkedWorkerObservedFieldAtExit")
private val trivialAtExit = frameModule.child("linkedWorkerTrivialAtExit")
private val conjoinAtExit = frameModule.child("linkedWorkerConjoinAtExit")
private val exitType = LName("lym.program.computation.Exit")
private val placeAddress = LName("lym.program.computation.PlaceAddress")
private val heap = LName("lym.program.semantics.Heap")
private val and = LName("lym.logic.And")
private val truth = LName("lym.core.True")
private val frameExitPost = frameModule.child("addNominalExitFrame")
private val frameCompletion = frameModule.child("addCompletedNominalFrame")
private val frameExit = frameModule.child("addReachedNominalFrame")
private val openNominalFrame = frameModule.child("openedNominalFrame")
private val nominalFieldHoldsAt = LName("lym.program.semantics.nominalFieldHoldsAt")
private val nominalFieldPlace = LName("lym.program.semantics.nominalFieldPlace")
private val readNominalField = LName("lym.program.semantics.readNominalField")

internal val linkedHeapFrameReferences = setOf(outsideAddress, observedFieldAtExit, trivialAtExit, conjoinAtExit,
    exitType, exitType.child("ok"), exitType.child("failed"))

internal val completionFrameReferences = setOf(outsideAddress, outsideReceiver, addressObject, frameExitPost, frameCompletion, frameExit, openNominalFrame,
    nominalFieldHoldsAt, readNominalField, nominalFieldPlace, placeAddress.child("whole"), placeAddress.child("slot")) +
    callSiteAccessReferences + addressSeparationReferences

/** A checked access law can frame the actual value at a field of an allocation it cannot write. */
internal class InvocationNominalFrame(
    val place: CompletionObjectPlace, private val field: CompletionField, private val saved: LymTerm,
    private val held: LymTerm, private val away: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm): InvocationNominalFrame =
        InvocationNominalFrame(place.map(transform), field.map(transform), transform(saved), transform(held), transform(away))

    fun extendPost(rank: List<CoreLevel>, parameters: List<LymTerm>, post: LymTerm): LymTerm =
        applyConstant(frameExitPost, rank, parameters + listOf(field.fieldType, post, field.address, field.key, saved))

    fun extendProof(
        proof: RunProof, rank: List<CoreLevel>, parameters: List<LymTerm>, program: LymTerm, before: LymTerm,
        terms: AccessBoundaryTerms, checked: LymTerm, post: LymTerm, finished: LymTerm,
    ): LymTerm = applyConstant(proof.rule(frameCompletion, frameExit), rank, parameters + listOf(field.fieldType,
        program, before, terms.reads, terms.writes, checked, field.address, field.key, saved, held, away, post, finished))

    fun open(rank: List<CoreLevel>, world: LymTerm, heap: LymTerm, actual: CompletionObject, evidence: LymTerm): LymTerm =
        applyConstant(openNominalFrame, rank, listOf(world, field.fieldType, heap, field.address, field.key, saved,
            field.at(heap, actual), evidence))
}

internal fun frameNominalRead(
    kernel: LymKernel, scope: CoreContext, world: LymTerm, universe: CoreLevel, before: LymTerm, writes: LymTerm,
    reader: HeapObservationReader, actual: CompletionObject, facts: List<LymTerm>, changes: List<CompletedProjectionChange>,
    objects: List<CompletionObject>,
): InvocationNominalFrame? {
    val field = checkNotNull(reader.nominalField)
    val address = applyConstant(placeAddress, emptyList(), listOf(world))
    val outside = LymTerm.Lam(address,
        applyConstant(outsideAddress, emptyList(), listOf(world.weaken(1), field.address.weaken(1), bound(0))))
    val apart = proveFrozenInclusion(kernel, scope, world, writes, outside) { inner, goal ->
        val premise = kernel.whnf(inner, goal) as? LymTerm.Pi ?: return@proveFrozenInclusion null
        val (head, terms) = premise.domain.constantApplication() ?: return@proveFrozenInclusion null
        if (head.name != CorePrelude.EQ || terms.size != 3) return@proveFrozenInclusion null
        val observed = terms[1]
        val written = terms[2]
        if (kernel.isDefEq(inner, LymTerm.Const(CorePrelude.NAT), observed, written)) return@proveFrozenInclusion null
        val added = inner.size - scope.size
        val known = ExitObservationProofs(kernel, inner, facts.map { it.weaken(added) }, includeLocalProofs = true)
        fun separate(other: LymTerm): LymTerm? {
            known.distinctAddresses(observed, other)?.let { return it }
            val writer = objects.firstOrNull {
                kernel.isDefEq(inner, LymTerm.Const(CorePrelude.NAT), other, it.address.weaken(added))
            } ?: return null
            return distinctAllocationAddresses(kernel, scope, universe, world, before, actual, writer)?.weaken(added)
        }
        val member = if (added == 2) inner.frozenReceiverMember() else null
        if (member == null) separate(written)
        else {
            // An arbitrary member of the other receiver is not definitionally
            // a concrete place. Eliminate its checked membership proof.
            val (system, other, address) = member
            val distinct = separate(other) ?: return@proveFrozenInclusion null
            applyConstant(outsideReceiver, emptyList(), listOf(system, observed, other, distinct, address, bound(0)))
        }
    } ?: return null
    val rank = listOf(universe)
    val operands = listOf(world, before, field.address, field.view, field.key)
    val location = field.at(before, actual)
    // A prior write may be the only reason the caller knows which value
    // this frame preserves. Use its proof at the invocation's own entry.
    val reached = reader.afterWrites(kernel, scope, universe, before, actual, changes) {
        ExitObservationProofs(kernel, scope, facts, includeLocalProofs = true)
    }
    val saved = reached?.value ?: applyConstant(readNominalField, rank, operands + location)
    val same = reached?.proof ?: CorePrelude.eqRefl(field.fieldType, saved, universe.succ())
    val held = applyConstant(nominalFieldHoldsAt, rank, operands + listOf(location, saved, same))
    return InvocationNominalFrame(reader.place, field, saved, held, apart)
}

internal enum class HeapFrameExit(val member: String) {
    RETURNED("ok"), RAISED("failed"),
}

/** Re-establish the entry observations using the proven policy and the actual completed run. */
internal fun tryPreserveLinkedHeapFacts(
    kernel: LymKernel, context: CoreContext, parameters: List<LymTerm>, first: LymTerm,
    reads: LymTerm, writes: LymTerm, childPre: LymTerm, program: LymTerm, ready: LymTerm, facts: HeapFacts,
    workUniverse: CoreLevel, exit: HeapFrameExit = HeapFrameExit.RETURNED,
): LymTerm? {
    if (facts.fields.isEmpty()) return null
    val rank = listOf(workUniverse)
    val (system, error, reply) = parameters
    val payload = if (exit == HeapFrameExit.RETURNED) reply else error
    val select = applyConstant(exitType.child(exit.member), rank, listOf(error, reply))
    val pre = facts.required
    val address = applyConstant(placeAddress, emptyList(), listOf(system))
    val heapType = applyConstant(heap, rank, listOf(system))
    val scope = context.extend("payload", payload).extend("heap", heapType.weaken(1))
    val core = kernel.typeQueries()
    val observations = facts.fields.map { field ->
        val outside = LymTerm.Lam(address,
            applyConstant(outsideAddress, emptyList(), listOf(system.weaken(1), field.receiver.weaken(1), bound(0))))
        val apart = proveFrozenInclusion(kernel, context, system, writes, outside) { scope, goal ->
            findFramePremise(core, scope, goal)
        } ?: return null
        val observed = field.propositionAt(system, workUniverse, bound(0), addedBinders = 2)
        val proof = applyConstant(observedFieldAtExit, rank, parameters + listOf(program, reads, writes, pre, childPre, payload, select,
            field.type, field.receiver, field.key, field.value,
            first, ready, apart, field.witness))
        observed to proof
    }

    val run = parameters + listOf(program, pre, payload, select)
    fun post(goal: LymTerm) = LymTerm.Lam(payload, LymTerm.Lam(heapType.weaken(1), goal))
    fun assemble(goal: LymTerm): LymTerm? {
        fun structural(proposition: LymTerm): LymTerm? {
            observations.firstOrNull { (type, _) -> core.hasSameStructure(type, proposition) }?.let { return it.second }
            val (head, operands) = proposition.constantApplication() ?: return null
            if (head.name == truth && operands.isEmpty()) return applyConstant(trivialAtExit, rank, run)
            if (head.name != and || operands.size != 2) return null
            val left = assemble(operands[0]) ?: return null
            val right = assemble(operands[1]) ?: return null
            return applyConstant(conjoinAtExit, rank, run + listOf(post(operands[0]), post(operands[1]), left, right))
        }

        structural(goal)?.let { return it }
        observations.firstOrNull { (type, _) -> core.isTypeDefEq(scope, type, goal) }?.let { return it.second }
        val reduced = core.whnf(scope, goal)
        return if (reduced === goal) null else structural(reduced)
    }

    return assemble(pre.weaken(2).applyKnownLambdas(listOf(bound(0))))
}

private fun findFramePremise(core: CoreTypeQueries, scope: CoreContext, goal: LymTerm): LymTerm? {
    val available = ArrayList<LymTerm>(scope.size)
    for (index in 0 until scope.size) {
        val type = checkNotNull(scope.lookup(index)).type.weaken(index + 1)
        if (core.hasSameStructure(type, goal)) return bound(index)
        available += type
    }
    val found = available.indexOfFirst { core.isTypeDefEq(scope, it, goal) }
    return if (found < 0) null else bound(found)
}

/** A loop may reuse a frame only if it holds for every admitted iteration of its chosen access policy. */
internal fun tryLinkedHeapFrame(
    kernel: LymKernel, context: CoreContext, parameters: List<LymTerm>,
    reads: LymTerm, writes: LymTerm, facts: HeapFacts, workUniverse: CoreLevel,
): LymTerm? {
    if (facts.fields.isEmpty()) return null
    val rank = listOf(workUniverse)
    val (system, error, table, base) = parameters
    val reply = type(workUniverse)
    val program = applyConstant(EffectCore.computation, rank, listOf(system.weaken(1), error.weaken(1), bound(0)))
    val access = applyConstant(linkedWorkerDataAccessFrom, rank, listOf(system.weaken(2), error.weaken(2), bound(1),
        table.weaken(2), base.weaken(2), reads.weaken(2), writes.weaken(2), bound(0), facts.required.weaken(2)))
    val scope = context.extend("X", reply).extend("program", program).extend("safe", access)
    val pre = facts.required.weaken(3)
    val heapType = applyConstant(heap, rank, listOf(system.weaken(3)))
    val ready = LymTerm.Lam(heapType, LymTerm.Lam(LymTerm.App(pre.weaken(1), bound(0)), bound(0)))
    val preservation = tryPreserveLinkedHeapFacts(kernel, scope,
        listOf(system.weaken(3), error.weaken(3), bound(2), table.weaken(3), base.weaken(3)),
        bound(0), reads.weaken(3), writes.weaken(3), pre, bound(1), ready, facts.map { it.weaken(3) }, workUniverse) ?: return null
    return LymTerm.Lam(reply, LymTerm.Lam(program, LymTerm.Lam(access, preservation)))
}
