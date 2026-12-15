package lymc.installation

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level

private val callable = LName("lym.program.semantics.callable")
private val linkedAllocationFreshReply = callable.child("linkedAllocationFreshReply")
internal val linkedInvokeFreshReply = callable.child("linkedInvokeFreshReply")
internal val freshReplyAfterGrowth = callable.child("freshReplyAfterGrowth")
internal val linkedWorkerBindFreshAccess = callable.child("linkedWorkerBindFreshAccess")
internal val linkedWorkerTrivialReplyPost = callable.child("linkedWorkerTrivialReplyPost")
private val linkedFreshReply = callable.child("LinkedFreshReply")
internal val allocationAccessReferences = setOf(
    linkedFreshReply, freshReplyAfterGrowth, linkedWorkerBindFreshAccess, linkedWorkerTrivialReplyPost,
    LName("lym.logic.And.left"), LName("lym.logic.And.right"),
)

/** Only the implementation side keeps the checked allocation operands. The
 * public invocation law states freshness of the nominal address, never its layout. */
internal class ConstructorAllocation private constructor(private val operands: List<LymTerm>) {
    fun workerLaw(request: LinkedInvocationAccess, actual: List<LymTerm>): LymTerm {
        val (cell, origin, value, pack, same) = operands.map { it.instantiateArguments(actual) }
        return applyConstant(linkedAllocationFreshReply, request.call.rank, request.parameters +
            listOf(cell, origin, value, pack, checkNotNull(request.terms.allocatedResult), same))
    }

    companion object {
        fun from(workers: CheckedLinkedWorkers, policy: CheckedAccessPolicy): ConstructorAllocation? {
            if (policy.boundary.allocatedResult == null) return null
            val code = workers.entry(0)
            val request = code.checkedStep() as EffectProofStep.Request
            val allocation = checkNotNull(request.allocation)
            val reply = code.afterRequest(request, bound(0), addedBinders = 1).checkedStep() as EffectProofStep.Exit
            check(!reply.raised)
            val pack = LymTerm.Lam(request.reply, reply.value)
            val same = LymTerm.Lam(request.reply,
                CorePrelude.eqRefl(LymTerm.Const(CorePrelude.NAT), allocation.replyAddress.body, level(1)))
            return ConstructorAllocation(listOf(allocation.cellType, allocation.origin, allocation.value, pack, same))
        }
    }
}

/** Keep the permission bound and, for constructors only, the independently
 * checked reply fact on exactly the same invocation and registration base. */
internal fun invocationAccessClaims(
    call: LinkedCallReference, reply: LymTerm, packet: LymTerm, terms: AccessBoundaryTerms,
): OrderedProofBundle {
    val parameters = listOf(call.system, call.error, reply, call.table, call.base)
    val invoke = call.invoke(packet)
    val access = applyConstant(linkedWorkerDataAccessFrom, call.rank,
        parameters + listOf(terms.reads, terms.writes, invoke, terms.pre))
    val fresh = terms.allocatedResult?.let {
        applyConstant(linkedFreshReply, call.rank, parameters + listOf(invoke, it))
    }
    return OrderedProofBundle(listOfNotNull(access, fresh))
}
