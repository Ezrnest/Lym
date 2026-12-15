package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.type
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.EffectRecursionOrder

private val callable = LName("lym.program.semantics.callable")
private val selection = callable.child("SelectedWorkerFrom")
private val wellFoundedRec = preludeName("lym.logic.wellfounded.wellFoundedRec")

internal val measuredOrderReferences = EffectRecursionOrder.rankReferences + setOf(selection, wellFoundedRec, CorePrelude.NAT)

internal class MeasuredProofGoal(val context: CoreContext, val proposition: LymTerm, val prove: () -> LymTerm)

/** One invocation law in the simultaneous claim. The contract supplies its
 * own predicates and universe arguments, never the handle or the worker. */
internal class MeasuredInvocationLaw(
    val member: MeasuredWorkerGroup.Member, val stepName: LName, val levels: List<CoreLevel>, val predicates: List<LymTerm>,
)

/** Shared handle and registry telescope in declaration order. The members
 * have independent argument and result types, and may refer to a subset of
 * the handles in any order. Selection always uses the same specialization. */
internal class MeasuredWorkerGroup(workers: List<CheckedLinkedWorkers>, val accessor: (LName) -> LName) {
    private val first = workers.first()
    private val rank = first.body.workUniverse
    private val ambient = CoreContext.empty.extend("system", type(0)).let {
        if (first.sir.coreErrorType == null) it.extend("error", type(0)) else it
    }
    private val positions = workers.mapIndexed { index, worker -> worker.sir.name to index }.toMap()
    val order = WorkerInduction.forWorker(first.sir, workers.map { it.sir.name })
    private val families = workers.map { it.body.arguments.resultFamily(it.sir.returnType, accessor) }
    private val handles = families.fold(ambient) { scope, family ->
        scope.extend("handle", EffectCore.functionHandle(first.systemAt(scope), family, rank))
    }
    val registry = first.registry(handles)
    val initial = registry.scope
    private val table = listOf(first.systemAt(initial), first.errorAt(initial), initial.termAt(registry.tableSlot))
    private val base = initial.termAt(registry.baseSlot)

    private fun handle(index: Int) = initial.termAt(ambient.size + index)

    inner class Member(val linked: CheckedLinkedWorkers, val prefix: List<LymTerm>, index: Int) {
        val name = linked.sir.name
        val family = families[index]
        val signature = table + listOf(family.domain, family, handle(index))
        val selectionSlot = initial.size + index
        private val unpacked = linked.body.arguments.unpack(bound(0), accessor)
        val worker = LymTerm.Lam(family.domain, applyConstant(name, emptyList(), prefix.map { it.weaken(1) } + unpacked))
        val measure = order.projection(linked.sir, family.domain, unpacked)
    }

    val members = workers.mapIndexed { index, worker ->
        val body = worker.body
        val firstParameter = body.context.size - body.arguments.workerDomains.size
        val slots = body.recursiveSlots.entries.sortedBy { it.value }
        if (body.workUniverse != rank || firstParameter != ambient.size + slots.size ||
            slots.withIndex().any { (i, entry) -> entry.value != ambient.size + i } ||
            body.proofPoints.accessibleLoops.isNotEmpty() || body.calls.hasVirtualCalls || body.calls.hasVirtualBindings) {
            throw CoreKernelException("measured member '${worker.sir.name}' needs a common computation universe and only group call handles")
        }
        val prefix = List(ambient.size, initial::termAt) + slots.map { handle(positions.getValue(it.key)) }
        Member(worker, prefix, index)
    }
    val selected = members.foldIndexed(initial) { i, scope, member ->
        val arguments = member.signature + listOf(member.worker, base)
        val premise = applyConstant(selection, listOf(rank), arguments.map { it.weaken(i) })
        scope.extend("selected", premise)
    }

    /** The claim at a bound is the conjunction of all requested invocation laws
     * strictly below it. A subset of members may have an access contract. */
    inner class Induction(
        val name: LName, private val below: LName, private val belowStep: LName,
        private val laws: List<MeasuredInvocationLaw>,
    ) {
        fun claimAt(bound: LymTerm, added: Int) = ProofConjunction(laws.map { law ->
            val member = law.member
            val arguments = member.signature + base + order.parameters + member.measure + law.predicates
            applyConstant(below, law.levels, arguments.map { it.weaken(added) } + bound)
        })

        fun atEntry(member: Member, scope: CoreContext, packet: LymTerm): LymTerm {
            val size = LymTerm.App(member.measure, packet)
            val actual = member.linked.body.arguments.unpack(packet, accessor)
            val witness = order.witness(member.linked.sir, actual)
            return applyConstant(name, emptyList(), List(selected.size, scope::termAt) + size + witness)
        }

        /** Only the member steps are serialized. Reconstruct and check this entire induction on every installation. */
        fun goal(): MeasuredProofGoal {
            val added = selected.size - initial.size
            val atBound = claimAt(bound(0), added + 1)
            val type = order.type
            val tree = order.tree(bound(0))
            val statement = LymTerm.Pi("bound", type, LymTerm.Pi("accessible", tree, atBound.type.weaken(1)))
            return MeasuredProofGoal(selected, statement) {
                val claim = LymTerm.Lam(type, atBound.type)
                val less = LymTerm.App(LymTerm.App(order.relation, bound(0)), bound(1))
                val previous = LymTerm.Pi(type, LymTerm.Pi(less, LymTerm.App(claim.weaken(3), bound(1))))
                val step = selected.extend("bound", type).extend("previous", previous)
                val proofs = laws.map { law ->
                    val member = law.member
                    val arguments = member.signature + listOf(member.worker, base) + order.parameters +
                        member.measure + law.predicates
                    val each = applyConstant(law.stepName, emptyList(), List(initial.size, step::termAt))
                    applyConstant(belowStep, law.levels, arguments.map { it.weaken(added + 2) } +
                        listOf(step.termAt(member.selectionSlot), claim.weaken(2), each, bound(1), bound(0)))
                }
                val combined = atBound.map { it.weaken(1) }.introduce(proofs)
                val advance = LymTerm.Lam(type, LymTerm.Lam(previous, combined))
                val result = applyConstant(wellFoundedRec, listOf(order.level, level(0)),
                    order.parameters + listOf(claim.weaken(2), bound(1), bound(0), advance.weaken(2)))
                LymTerm.Lam(type, LymTerm.Lam(tree, result))
            }
        }
    }
}
