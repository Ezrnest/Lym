package lymc.installation

import lymc.core.LName
import lymc.core.LymKernel
import lymc.sir.CallableContract

private val callable = LName("lym.program.semantics.callable")
private val below = callable.child("LinkedRankedWorkerBelow")
private val belowStep = callable.child("linkedRankedWorkerStep")

internal val measuredGroupReferences = effectCompletionReferences + measuredOrderReferences + setOf(below, belowStep)

/** Every registered member contributes one completion step, including
 * members without incoming calls. The final law has no recursive premises. */
internal class MeasuredGroupCompletion(
    private val kernel: LymKernel, private val group: MeasuredWorkerGroup, admissions: NominalCompletionAdmissions,
    contractOf: (LName) -> CallableContract,
) {
    private val heap = (completionHeapProjections + completionTransportProjections).associateWith(group.accessor)
    val members = group.members.map { MeasuredPeer(group, it, contractOf(it.name), heap, admissions) }
    val induction = group.Induction(members.first().name.child("\$groupBelow"), below, belowStep, members.map { it.law })

    fun step(member: MeasuredPeer) = member.goal(kernel, members, induction, atEntry = false)

    fun completion(member: MeasuredPeer) = member.goal(kernel, members, induction, atEntry = true)
}
