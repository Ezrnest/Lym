package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.EffectCore
import lymc.sir.SirHeapReceiver
import lymc.sir.VirtualEffectCall

private val callable = LName("lym.program.semantics.callable")
private val virtualSlotCompletionAt = callable.child("LinkedVirtualSlotCompletionAt")
private val virtualHandleCompletionAt = callable.child("LinkedVirtualHandleCompletionAt")
internal val virtualSlotCompletionIntro = callable.child("linkedVirtualSlotCompletionIntro")
internal val withVirtualSlotCompletion = callable.child("withLinkedVirtualSlotCompletion")
internal val virtualSlotInvocationCompletion = callable.child("linkedVirtualSlotInvocationCompletionAt")
internal val retainVirtualSlotCompletion = callable.child("linkedVirtualSlotCompletionAfter")
internal val virtualHandleCompletionAfterGrowth = callable.child("linkedVirtualHandleCompletionAfterGrowth")
internal val virtualSlotCompletionAfterGrowth = callable.child("linkedVirtualSlotCompletionAfterGrowth")
internal val virtualSlotCompletionReferences = setOf(virtualSlotCompletionAt, virtualHandleCompletionAt,
    virtualSlotCompletionIntro, withVirtualSlotCompletion, virtualSlotInvocationCompletion, retainVirtualSlotCompletion,
    virtualHandleCompletionAfterGrowth, virtualSlotCompletionAfterGrowth, LName("lym.program.semantics.VirtualSlotReply"))

private val truth = LName("lym.core.True")

/** Completion of a signed root slot, with readiness for the actual argument packet and its entry heap. */
internal class VirtualCompletionSpec private constructor(
    val call: VirtualEffectCall,
    private val system: LymTerm, private val error: LymTerm, val argumentType: LymTerm, private val family: LymTerm,
    private val table: LymTerm, val ready: LymTerm, val post: LymTerm, val base: LymTerm,
    private val rank: CoreLevel, private val admissions: NominalCompletionAdmissions,
    val entries: Map<SirHeapReceiver.Parameter, CheckedNominalClass>,
) {
    val arguments: List<LymTerm> = listOf(system, error, argumentType, family, table, ready, post, base)
    val key = CorePrelude.textLiteral(call.slot.value)

    fun map(transform: (LymTerm) -> LymTerm): VirtualCompletionSpec = VirtualCompletionSpec(call,
        transform(system), transform(error), transform(argumentType), transform(family), transform(table),
        transform(ready), transform(post), transform(base), rank, admissions, entries)

    fun atBase(base: LymTerm): VirtualCompletionSpec = VirtualCompletionSpec(call, system, error, argumentType, family,
        table, ready, post, base, rank, admissions, entries)

    fun receipt(address: LymTerm, at: LymTerm): LymTerm =
        applyConstant(virtualSlotCompletionAt, listOf(rank), arguments + listOf(address, key, at))

    fun handleLaw(address: LymTerm, handle: LymTerm): LymTerm =
        applyConstant(virtualHandleCompletionAt, listOf(rank), arguments + listOf(address, handle))

    fun places(scope: CoreContext, actuals: List<LymTerm>): List<CompletionObjectPlace> =
        admissions.places(scope, rank, entries, actuals)

    fun prepared(heap: LymTerm, objects: List<CompletionObject>): LymTerm =
        allocationReadinessProof(system, rank, heap, objects, LymTerm.Const(truth), LymTerm.Const(truth.child("intro")))

    fun postAt(packet: LymTerm, before: LymTerm, prepared: LymTerm): LymTerm =
        post.applyKnownLambdas(listOf(packet, before, prepared))

    companion object {
        operator fun invoke(
            scope: CoreContext, call: VirtualEffectCall, system: LymTerm, error: LymTerm, table: LymTerm, base: LymTerm,
            stateType: LymTerm, rank: CoreLevel, admissions: NominalCompletionAdmissions, accessor: (LName) -> LName,
        ): VirtualCompletionSpec {
            if (!call.contract.guarantees.terminating) {
                throw CoreKernelException("virtual slot '${call.slot}' needs a signed #terminating guarantee")
            }
            val entries = admissions.parameters(call.arguments, call.contract)
            val family = call.resultFamily(accessor)
            val argumentType = family.domain
            val stateBinder = stateType.weaken(1)
            val readyBody = if (entries.isEmpty()) LymTerm.Const(truth) else {
                val entered = scope.extend("argument", argumentType).extend("before", stateBinder)
                val actuals = call.arguments.decode(bound(1), accessor).values
                val places = admissions.places(entered, rank, entries, actuals)
                val live = linkedNormalRegistryIndices(system, error, table, rank).map { it.weaken(2) }
                val heap = applyConstant(accessor(liveHeapProjection), listOf(rank), live + bound(0))
                allocationReadiness(system.weaken(2), rank, heap, places, LymTerm.Const(truth))
            }
            val ready = LymTerm.Lam(argumentType, LymTerm.Lam(stateBinder, readyBody))
            val exit = applyConstant(EffectCore.exit, listOf(rank), listOf(error.weaken(1), family.body))
            val post = LymTerm.Lam(argumentType, LymTerm.Lam(stateBinder, LymTerm.Lam(readyBody,
                LymTerm.Lam(exit.weaken(2), LymTerm.Lam(stateType.weaken(4), LymTerm.Const(truth))))))
            return VirtualCompletionSpec(call, system, error, argumentType, family, table, ready, post, base,
                rank, admissions, entries)
        }
    }
}
