package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

private val callable = LName("lym.program.semantics.callable")
private val below = callable.child("LinkedRankedWorkerAccessBelow")
private val belowStep = callable.child("linkedRankedWorkerAccessStep")

internal val measuredAccessReferences = fieldAccessReferences + setOf(below, belowStep)

/** Simultaneous footprint induction shares the completion order and deployment.
 * Only members with an authored bound can provide an access premise. */
internal class MeasuredGroupAccess(
    private val kernel: LymKernel, private val group: MeasuredWorkerGroup, policies: Map<LName, CheckedAccessPolicy>,
) {
    val members = group.members.mapNotNull { member -> policies[member.name]?.let { Peer(member, it) } }
    val induction = group.Induction(group.members.first().name.child("\$groupAccessBelow"), below, belowStep, members.map { it.law })

    inner class Peer(private val member: MeasuredWorkerGroup.Member, val policy: CheckedAccessPolicy) {
        val name = member.name
        private val workers = member.linked
        private val body = workers.body
        private val rank = body.workUniverse
        private val domain = member.family.domain
        private val linked = LinkedFieldAccess.prepare(group.handles, workers, group.accessor)

        init {
            if (policy.prefixes.isNotEmpty()) {
                throw CoreKernelException("measured recursive access needs induction over the frozen entry selectors")
            }
            check(linked.context.size == group.initial.size)
            // Range well-formedness is an independent obligation even on replay.
            val arguments = body.arguments
            val first = body.context.size - arguments.workerDomains.size
            val actual = arguments.decodeOperands(List(arguments.workerDomains.size) { body.context.termAt(first + it) })
            policy.rangeValidityAt(kernel, body.context, listOf(workers.systemAt(body.context)) + actual.values)?.let {
                kernel.checkTerm(body.context, it.prove(), it.proposition)
            }
        }

        val law: MeasuredInvocationLaw = run {
            val actual = body.arguments.decode(bound(0), group.accessor)
            val boundary = policy.boundary.at(rank, workers.systemAt(group.initial).weaken(1), actual.values, emptyList())
            val limits = listOf(boundary.reads, boundary.writes, boundary.pre).map { LymTerm.Lam(domain, it) }
            MeasuredInvocationLaw(member, name.child("\$accessStep"), listOf(rank, group.order.level), limits)
        }

        fun goal(atEntry: Boolean): MeasuredProofGoal {
            val scope = if (atEntry) group.selected else group.initial
            val atPacket = scope.extend("packet", domain)
            val claims = if (atEntry) null else induction.claimAt(LymTerm.App(member.measure, bound(0)), 1)
            val inside = if (claims == null) atPacket else atPacket.extend("smaller", claims.type)
            val added = inside.size - group.initial.size
            val packet = inside.termAt(scope.size)
            val actual = body.arguments.decode(packet, group.accessor)
            val system = workers.systemAt(inside)
            val limits = policy.boundary.at(rank, system, actual.values, emptyList())
            val result = member.family.applyKnownLambdas(listOf(packet))
            val operands = listOf(system, workers.errorAt(inside), result, limits.reads, limits.writes)
            val program = LymTerm.App(member.worker.weaken(added), packet)
            val statement = linked.goal(inside, operands, program, limits.pre)
            return MeasuredProofGoal(inside, statement) {
                if (claims == null) {
                    val ready = induction.atEntry(member, inside, packet)
                    applyConstant(law.stepName, emptyList(), List(group.initial.size, inside::termAt) + packet + ready)
                } else {
                    val priors = claims.map { it.weaken(1) }.projections(bound(0))
                    val hypotheses = members.mapIndexed { index, peer ->
                        peer.name to RecursiveAccessHypothesis(peer.policy, emptyList(), inside.size, priors[index]) {
                            group.order.decrease(name, peer.name, it)
                        }
                    }.toMap()
                    val substitutions = member.prefix.map { it.weaken(added) } + actual.workerOperands
                    proveMeasuredAccessStep(kernel, inside, workers, linked.underInduction(hypotheses),
                        substitutions, operands, limits.pre)
                }
            }
        }
    }
}
