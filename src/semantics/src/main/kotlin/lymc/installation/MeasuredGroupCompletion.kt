package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.type
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.CallableContract
import lymc.sir.EffectCore
import lymc.sir.EffectRecursionOrder

private val callable = LName("lym.program.semantics.callable")
private val below = callable.child("LinkedRankedWorkerBelow")
private val belowStep = callable.child("linkedRankedWorkerStep")
private val selection = callable.child("SelectedWorkerFrom")
private val wellFoundedRec = preludeName("lym.logic.wellfounded.wellFoundedRec")

internal val measuredGroupReferences = effectCompletionReferences + EffectRecursionOrder.rankReferences +
    setOf(below, belowStep, wellFoundedRec, CorePrelude.NAT)

/**
 * The group claim at n is the conjunction of the invocation laws for all registered
 * members strictly below n. Each member keeps its own dependent packet and result.
 * There is one shared handle per member, including those not called by a given body.
 * Every selection points at a worker specialized with those same handles.
 */
internal class MeasuredGroupCompletion(
    private val kernel: LymKernel, workers: List<CheckedLinkedWorkers>,
    accessor: (LName) -> LName, admissions: NominalCompletionAdmissions, contractOf: (LName) -> CallableContract,
) {
    private val first = workers.first()
    private val rank = first.body.workUniverse
    private val ambient = CoreContext.empty.extend("system", type(0)).let {
        if (first.sir.coreErrorType == null) it.extend("error", type(0)) else it
    }
    private val positions = workers.mapIndexed { index, worker -> worker.sir.name to index }.toMap()
    private val order = WorkerInduction.forWorker(first.sir, workers.map { it.sir.name })
    private val families = workers.map { it.body.arguments.resultFamily(it.sir.returnType, accessor) }
    private val handles = families.fold(ambient) { scope, family ->
        scope.extend("handle", EffectCore.functionHandle(first.systemAt(scope), family, rank))
    }
    private val registry = first.registry(handles)
    private val initial = registry.scope
    private val table = listOf(first.systemAt(initial), first.errorAt(initial), initial.termAt(registry.tableSlot))
    private val base = initial.termAt(registry.baseSlot)
    private val heap = (completionHeapProjections + completionTransportProjections).associateWith(accessor)

    private fun handle(index: Int) = initial.termAt(ambient.size + index)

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
        MeasuredPeer(worker, prefix, registry, families[index], order, contractOf(worker.sir.name), accessor, heap, admissions)
    }
    private val signatures = members.mapIndexed { i, member ->
        table + listOf(member.family.domain, member.family, handle(i))
    }
    private val selected = members.foldIndexed(initial) { i, scope, member ->
        val arguments = signatures[i] + listOf(member.worker, base)
        val premise = applyConstant(selection, listOf(rank), arguments.map { it.weaken(i) })
        scope.extend("selected", premise)
    }
    val inductionName = first.sir.name.child("\$groupBelow")

    private fun claimAt(bound: LymTerm, added: Int) = ProofConjunction(members.mapIndexed { i, member ->
        val arguments = signatures[i] + base + order.parameters + listOf(member.measure, member.ready, member.post)
        applyConstant(below, member.levels, arguments.map { it.weaken(added) } + bound)
    })

    fun step(member: MeasuredPeer): EffectCompletionGoal = member.goal(kernel, initial, members, ::claimAt)

    fun completion(member: MeasuredPeer): EffectCompletionGoal = member.goal(kernel, selected, members, ::claimAt, inductionName)

    /** Only the member steps are serialized. Reconstruct and check this entire induction on every installation. */
    fun induction(): EffectCompletionGoal {
        val added = selected.size - initial.size
        val atBound = claimAt(bound(0), added + 1)
        val type = order.type
        val tree = order.tree(bound(0))
        val statement = LymTerm.Pi("bound", type, LymTerm.Pi("accessible", tree, atBound.type.weaken(1)))
        return EffectCompletionGoal(selected, statement) {
            val claim = LymTerm.Lam(type, atBound.type)
            val less = LymTerm.App(LymTerm.App(order.relation, bound(0)), bound(1))
            val previous = LymTerm.Pi(type, LymTerm.Pi(less, LymTerm.App(claim.weaken(3), bound(1))))
            val step = selected.extend("bound", type).extend("previous", previous)
            val proofs = members.mapIndexed { i, member ->
                val arguments = signatures[i] + listOf(member.worker, base) + order.parameters +
                    listOf(member.measure, member.ready, member.post)
                val each = applyConstant(member.stepName, emptyList(), List(initial.size, step::termAt))
                applyConstant(belowStep, member.levels, arguments.map { it.weaken(added + 2) } +
                    listOf(step.termAt(initial.size + i), claim.weaken(2), each, bound(1), bound(0)))
            }
            val combined = atBound.map { it.weaken(1) }.introduce(proofs)
            val advance = LymTerm.Lam(type, LymTerm.Lam(previous, combined))
            val result = applyConstant(wellFoundedRec, listOf(order.level, level(0)),
                order.parameters + listOf(claim.weaken(2), bound(1), bound(0), advance.weaken(2)))
            LymTerm.Lam(type, LymTerm.Lam(tree, result))
        }
    }
}
