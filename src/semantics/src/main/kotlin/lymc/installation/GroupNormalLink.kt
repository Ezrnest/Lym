package lymc.installation

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.weaken
import lymc.core.succ

internal data class LinkedGroupDeployment(
    val members: List<EffectGroupRow>, val environment: LymTerm, val group: LymTerm,
    val first: LymTerm, val capture: LymTerm, val registered: LymTerm, val registry: LymTerm,
    val selections: LymTerm, val growth: LymTerm,
)

private val linking = LName("lym.program.linking")
private val callable = LName("lym.program.semantics.callable")
private val trueType = LymTerm.Const(LName("lym.core.True"))
private val or = LName("lym.logic.Or")
private val truth = LymTerm.Const(LName("lym.core.True.intro"))
private val rank = listOf(level(0))

/** Close the conditional certificates with the exact roster of one registered group. */
internal class GroupNormalLink(
    private val image: EffectDispatchImage,
    private val scope: CoreContext,
    private val base: LymTerm,
    private val deployment: LinkedGroupDeployment,
    admitted: Set<Int>,
    private val contracts: EffectRegisteredContracts,
) {
    private val members = apply(image.accessor(linking.child("RecursiveGroup").child("members")),
        image.ambient + listOf(deployment.environment, deployment.group))
    private val registry = image.ambient + listOf(image.table, base)
    private val group = image.ambient + listOf(deployment.environment, deployment.group, deployment.first)
    private val flags = coreList(LymTerm.Const(CorePrelude.BOOL), rank, deployment.members.map { row ->
        LymTerm.Const(CorePrelude.BOOL.child(if (row.index in admitted) "true" else "false"))
    })
    private val staticAdmissions = apply(linking.child("groupAdmissionsFromFlags"), image.ambient + listOf(deployment.environment, members, flags))
    private val external = collectExternal(admitted)
    private val staticPolicy = apply(callable.child("groupNormalCalls"), group + listOf(staticAdmissions, external.policy))
    private val selections = apply(linking.child("groupSelectionsAfterGrowth"), image.ambient + listOf(
        image.table, deployment.environment, deployment.group, deployment.registered, deployment.capture,
        deployment.registry, base, deployment.selections, deployment.growth))
    private val positions = deployment.members.mapIndexed { position, row -> row.name to position }.toMap()
    private val stateful = deployment.members.any { it.index in admitted && it.normalCondition()?.calls?.stateful == true }
    private val admits = if (stateful) LymTerm.Lam(stateType(), admissionsAt(admitted)) else staticAdmissions
    private val policy = if (stateful) apply(callable.child("groupNormalCallsAt"), stateGroup() + listOf(admits, external.policy)) else staticPolicy
    private val cases = if (stateful) {
        val goal = apply(callable.child("GroupStateNormalCases"), image.ambient + listOf(
            image.table, deployment.environment, members, deployment.capture, base, policy, admits))
        val before = image.kernel.whnf(scope, goal) as LymTerm.Pi
        val withBefore = scope.extend(before.nameHint, before.domain)
        val growth = image.kernel.whnf(withBefore, before.codomain) as LymTerm.Pi
        val local = withBefore.extend(growth.nameHint, growth.domain)
        val point = GroupProofPoint(local, stateRegistry(bound(1)), bound(0))
        LymTerm.Lam(before.nameHint, before.domain, LymTerm.Lam(growth.nameHint, growth.domain,
            proveCases(admitted, point)))
    } else {
        proveCases(admitted)
    }
    private val groupArguments = listOf(deployment.environment, deployment.group, deployment.first, deployment.registered,
        base, admits, external.policy)
    private val evidence = listOf(CorePrelude.eqRefl(LymTerm.Const(CorePrelude.NAT), deployment.first), selections, cases, external.law)

    fun statefulInvocation(
        row: EffectRecursiveRow, packed: LymTerm, depth: Int, entry: LymTerm, reachesEntry: LymTerm, receipts: List<LymTerm>,
    ): LymTerm? {
        if (!stateful) return null
        val position = CorePrelude.natLiteral(BigInteger.valueOf(positions.getValue(row.name).toLong()))
        val at = stateRegistry(bound(0))
        val growth = linkedNormalRegistryGrowth(image.system, image.error, image.table, entry.weaken(1), at, level(0))
        val reached = at.weaken(1)
        val actual = callbackTerms(row, packed.weaken(2))
        val inputs = OrderedProofBundle(actual.map { it.type(reached) })
        val carried = receipts.zip(actual).map { (receipt, callback) ->
            callback.carry(entry.weaken(2), reached, receipt.weaken(2), bound(0))
        }
        val allowed = LymTerm.Lam(stateType(), LymTerm.Lam(growth, inputs.introduce(carried)))
        return apply(callable.child("linkedWorkerGroupStateMemberInvokeNormal"), image.ambient + image.table +
            (groupArguments + evidence).map { it.weaken(depth) } + listOf(position, truth, packed, entry, reachesEntry, allowed))
    }

    fun statelessWorker(row: EffectRecursiveRow, packed: LymTerm, checked: GroupNormalWorker): LymTerm {
        val caller = contracts.reference(row.index).weaken(1)
        val result = LymTerm.App(caller.resultFamily, packed)
        val program = LymTerm.App(contracts.capturedWorker(row.index).weaken(1), packed)
        val parameters = image.ambient + result + image.table + groupArguments.map { it.weaken(1) }
        return apply(callable.child("linkedWorkerGroupNormal"), parameters + program + evidence.map { it.weaken(1) } +
            condition(row, packed, checked, 1, emptyList()))
    }

    /** Build the roster from its deployed signatures. The linked group theorem checks it against the actual members. */
    private fun proveCases(admitted: Set<Int>, point: GroupProofPoint? = null): LymTerm {
        val outer = point?.context ?: scope
        val cases = deployment.members.map { row ->
            val domain = row.signature.argument.weaken(outer.size - scope.size)
            val applied = outer.extend("argument", domain)
            val admission = memberAdmission(row, admitted, point?.under(applied)?.registry)
            val checked = applied.extend("allowed", admission)
            val entered = point?.under(checked)
            val depth = checked.size - scope.size
            val packed = bound(1)
            val registry = entered?.registry ?: base.weaken(depth)
            val operands = workerCondition(row, packed, depth, registry)
            val goal = apply(callable.child(if (stateful) "LinkedWorkerNormalCondition" else "GroupWorkerNormalCase"), operands)
            val proof = if (row.index !in admitted) {
                applyConstant(LName("lym.logic.falseElimProp"), emptyList(), listOf(goal, bound(0)))
            } else {
                val conditional = row.normalCondition()
                if (conditional != null) {
                    val receipts = entered?.let { receiptBundle(row, packed, it.registry).let { bundle ->
                        bundle.types.indices.map { index -> bundle.member(bound(0), index) }
                    } }.orEmpty()
                    val law = condition(row, packed, conditional, depth, receipts, entered)
                    if (stateful) law else inject("inr", connective(checked, goal, or), law)
                } else {
                    val normal = row.program.normalExits as? CheckedEffectNormal.Portable
                        ?: throw CoreKernelException("admitted group member '${row.name}' needs a checked #nothrow proof")
                    check(row is EffectRecursiveRow)
                    val worker = LymTerm.App(contracts.capturedWorker(row.index).weaken(depth), packed)
                    val certificate = contracts.normalCertificate(row.index, normal.theorem, packed, depth)
                    val law = linkPortableWorkerNormal(image.ambient + listOf(row.program.sir.returnType, image.table, registry), worker, certificate)
                    if (stateful) apply(callable.child("closedLinkedWorkerNormalCondition"), operands + law)
                    else inject("inl", connective(checked, goal, or), law)
                }
            }
            LymTerm.Pi(domain, LymTerm.Pi(admission, goal)) to LymTerm.Lam(domain, LymTerm.Lam(admission, proof))
        }
        // groupNormalRoster ends with True, even for a nonempty member list.
        val bundle = OrderedProofBundle(cases.map { it.first } + trueType)
        return bundle.introduce(cases.map { it.second } + truth)
    }

    private fun condition(
        row: EffectGroupRow, packed: LymTerm, checked: GroupNormalWorker, depth: Int, receipts: List<LymTerm>,
        point: GroupProofPoint? = null,
    ): LymTerm {
        val arguments = checked.calls.peers.map { target -> groupWitness(target, depth, checked.calls.stateful) } +
            checked.calls.external.map { target -> externalWitness(target.target, depth, checked.calls.stateful) }
        val certificate = when (row) {
            is EffectRecursiveRow -> contracts.normalCertificate(row.index, checked.theorem, packed, depth)
            is EffectGroupLoop -> {
                val capture = listOf(deployment.capture)
                val prefix = row.workerPrefix.map { it.instantiateArguments(capture).weaken(depth) }
                applyConstant(checked.theorem, emptyList(), prefix + packed)
            }
        }
        val registry = point?.registry ?: base.weaken(depth)
        val premises = checked.calls.workerPremises?.let { requirements ->
            val reached = checkNotNull(point)
            image.linkedPremises(row.program, requirements, registry,
                { target -> contracts.normalAfterGrowth(contracts.slotOf(target), reached.context, reached.registry, reached.growth) },
                { error("loop workers are group members") }, depth, returnedClosure = { target ->
                    contracts.returnedClosureAfterGrowth(contracts.slotOf(target), reached.context, reached.registry, reached.growth)
                })
        }.orEmpty()
        val chosenPolicy = if (checked.calls.stateful) policy else staticPolicy
        val law = (premises + receipts + chosenPolicy.weaken(depth) + arguments).fold(certificate, LymTerm::App)
        return if (stateful && !checked.calls.stateful) {
            apply(callable.child("liftLinkedWorkerNormalCondition"), workerCondition(row, packed, depth, registry, staticPolicy) + law)
        } else law
    }

    private fun groupWitness(target: LName, depth: Int, atState: Boolean): LymTerm {
        val position = positions.getValue(target)
        val row = deployment.members[position]
        val index = CorePrelude.natLiteral(BigInteger.valueOf(position.toLong()))
        val domain = row.signature.argument.weaken(depth)
        if (!atState) {
            val local = (group + listOf(staticAdmissions, external.policy)).map { it.weaken(depth + 1) }
            return LymTerm.Lam(domain, apply(callable.child("groupNormalCallMember"), local + listOf(index, truth, bound(0), truth)))
        }
        val bundle = receiptBundle(row, bound(1), stateRegistry(bound(0)))
        val count = bundle.types.size
        val local = (stateGroup() + listOf(admits, external.policy)).map { it.weaken(depth + 2 + count) }
        val allowed = OrderedProofBundle(bundle.types.map { it.weaken(count) }).introduce((count - 1 downTo 0).map(::bound))
        val member = apply(callable.child("groupNormalCallMemberAt"), local + listOf(index, truth, bound(count + 1), bound(count), allowed))
        val accepted = bundle.types.withIndex().reversed().fold(member) { tail, (index, type) ->
            LymTerm.Lam("callbackNormal", type.weaken(index), tail)
        }
        return LymTerm.Lam(domain, LymTerm.Lam(stateType(), accepted))
    }

    private fun workerCondition(row: EffectGroupRow, packed: LymTerm, depth: Int, registry: LymTerm, allowed: LymTerm = policy): List<LymTerm> {
        val result = LymTerm.App(row.signature.family.weaken(depth), packed)
        val adapter = apply(image.accessor(linking.child("RecursiveMember").child("worker")), image.ambient + listOf(
            deployment.environment, row.member, deployment.capture))
        val program = LymTerm.App(adapter.weaken(depth), packed)
        return image.ambient + listOf(result, image.table, registry, allowed.weaken(depth), program)
    }

    private fun admissionsAt(admitted: Set<Int>): LymTerm {
        if (deployment.members.none { it.index in admitted && callbackArguments(it) != null }) return staticAdmissions.weaken(1)
        val parameters = image.ambient + deployment.environment
        val memberType = apply(linking.child("RecursiveMember"), parameters)
        val listRank = listOf(level(0).succ())
        var tail = coreList(memberType, listRank, emptyList())
        var admissions = apply(linking.child("groupAdmissionsFromFlags"), parameters + listOf(tail,
            coreList(LymTerm.Const(CorePrelude.BOOL), rank, emptyList())))
        for (row in deployment.members.asReversed()) {
            val member = row.member.weaken(1)
            val allowed = memberAdmission(row, admitted, stateRegistry(bound(1)))
            val head = LymTerm.Lam(row.signature.argument.weaken(1), allowed)
            admissions = apply(linking.child("consMemberAdmissions"), parameters + listOf(member, tail, head, admissions))
            tail = applyConstant(LName("lym.core.List.cons"), listRank, listOf(memberType, member, tail))
        }
        return admissions
    }

    /** The member argument is the innermost binder in both the admission and its case proof. */
    private fun memberAdmission(row: EffectGroupRow, admitted: Set<Int>, registry: LymTerm?): LymTerm = when {
        row.index !in admitted -> CorePrelude.falseType()
        registry == null -> trueType
        else -> receiptBundle(row, bound(0), registry).type
    }

    private fun stateType(): LymTerm = linkedNormalStateType(image.system, image.error, image.table, level(0))

    private fun stateRegistry(state: LymTerm): LymTerm =
        linkedNormalStateRegistry(image.system, image.error, image.table, state, level(0), image::accessor)

    private fun stateGroup() = image.ambient + image.table + group.drop(2)

    private fun callbackArguments(row: EffectGroupRow) = (row as? EffectRecursiveRow)?.program?.sourceInterface?.arguments
        ?.takeIf { normalCallbackParameters(it).isNotEmpty() }

    private fun callbackTerms(row: EffectGroupRow, packed: LymTerm): List<LinkedCallbackReceipt> {
        val arguments = callbackArguments(row) ?: return emptyList()
        return linkedCallbackReceipts(arguments, arguments.decode(packed, image::accessor), image.system, image.error, image.table, level(0))
    }

    private fun receiptBundle(row: EffectGroupRow, packed: LymTerm, registry: LymTerm): OrderedProofBundle =
        OrderedProofBundle(callbackTerms(row, packed).map { it.type(registry) })

    private fun collectExternal(admitted: Set<Int>): ExternalNormalRoster {
        val names = deployment.members.asSequence().filter { it.index in admitted }
            .flatMap { it.normalCondition()?.calls?.external.orEmpty() }.map { it.target }.distinct().toList()
        var policy = apply(callable.child("noNormalCalls"), listOf(image.system))
        var law = apply(callable.child("linkedCallNormalNone"), registry)
        val cases = names.asReversed().map { name ->
            val slot = contracts.slotOf(name)
            val call = contracts.reference(slot)
            val targets = listOf(image.system, call.argumentType, call.resultFamily, call.handle())
            val exact = apply(callable.child("ExactNormalCall"), targets)
            val exactLaw = apply(callable.child("linkedCallNormalExact"), registry + targets.drop(1) + contracts.normal(slot))
            val case = ExternalNormalCase(name, targets, exact, policy)
            law = apply(callable.child("linkedCallNormalEither"), registry + listOf(exact, policy, exactLaw, law))
            policy = apply(callable.child("eitherNormalCalls"), listOf(image.system, exact, policy))
            case
        }.asReversed()
        return ExternalNormalRoster(policy, law, cases)
    }

    private fun externalWitness(name: LName, depth: Int, atState: Boolean): LymTerm {
        val index = external.cases.indexOfFirst { it.name == name }
        val selected = external.cases[index]
        val added = depth + if (atState) 2 else 1
        val packet = bound(if (atState) 1 else 0)
        val call = selected.arguments.drop(1).map { it.weaken(added) } + packet
        val constructor = apply(callable.child("ExactNormalCall.at"), selected.arguments.map { it.weaken(added) } + packet)
        fun alternatives(case: ExternalNormalCase): List<LymTerm> = listOf(case.exact, case.tail).map { kind ->
            call.fold(kind.weaken(added), LymTerm::App)
        }
        var evidence = inject("inl", alternatives(selected), constructor)
        for (prior in index - 1 downTo 0) evidence = inject("inr", alternatives(external.cases[prior]), evidence)
        val admitted = if (atState) LymTerm.App(admits.weaken(added), bound(0)) else staticAdmissions.weaken(added)
        val recursive = apply(linking.child("GroupCalls"), group.map { it.weaken(added) } + admitted + call)
        val foreign = call.fold(external.policy.weaken(added), LymTerm::App)
        val allowed = inject("inr", listOf(recursive, foreign), evidence)
        return LymTerm.Lam(selected.arguments[1], if (atState) LymTerm.Lam(stateType(), allowed) else allowed)
    }

    private fun connective(local: CoreContext, goal: LymTerm, expected: LName): List<LymTerm> =
        image.kernel.whnf(local, goal).constantApplication()?.takeIf { it.first.name == expected && it.second.size == 2 }?.second
            ?: throw CoreKernelException("recursive normal exit cases do not match the checked group roster")
}

internal fun EffectGroupRow.normalCondition(): GroupNormalWorker? {
    val checked = program.normalExits as? CheckedEffectNormal.Group ?: return null
    return when (this) {
        is EffectRecursiveRow -> checked.member
        is EffectGroupLoop -> checked.iterations[name]
    }
}

private class GroupProofPoint(val context: CoreContext, val registry: LymTerm, val growth: LymTerm) {
    fun under(scope: CoreContext): GroupProofPoint =
        GroupProofPoint(scope, registry.weaken(scope.size - context.size), growth.weaken(scope.size - context.size))
}

private data class ExternalNormalCase(val name: LName, val arguments: List<LymTerm>, val exact: LymTerm, val tail: LymTerm)
private data class ExternalNormalRoster(val policy: LymTerm, val law: LymTerm, val cases: List<ExternalNormalCase>)

private fun apply(name: LName, arguments: List<LymTerm>): LymTerm = applyConstant(name, rank, arguments)
private fun inject(side: String, alternatives: List<LymTerm>, proof: LymTerm): LymTerm =
    applyConstant(or.child(side), emptyList(), alternatives + proof)
