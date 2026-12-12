package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.succ
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCore
import lymc.sir.SirEffectTerminator
import lymc.sir.VirtualEffectCall

private val semantics = LName("lym.program.semantics")
private val callable = semantics.child("callable")
private val virtualSlotAccess = callable.child("LinkedVirtualSlotAccessAt")
private val useVirtualSlotAccess = callable.child("linkedVirtualSlotAccessAt")
private val doneBindAt = callable.child("linkedWorkerDoneBindAccessAt")
private val bindAccessAt = callable.child("linkedWorkerBindAccessAtPortableTail")
private val linkEntry = preludeName("lym.program.linking.linkEntry")
private val entryCursor = semantics.child("entryCursor")
private val entryDataBound = semantics.child("EntryDataBound")

internal val virtualFieldAccessReferences = setOf(virtualSlotAccess, useVirtualSlotAccess, doneBindAt, bindAccessAt,
    linkEntry, entryCursor, entryDataBound, semantics.child("EntryState"),
    LName("lym.program.computation.PublishedCode"), LName("lym.core.List"))

/** The signed slot policy after transporting its declared owner and type arguments along the actual receiver view. */
internal class CheckedVirtualAccessPolicy(
    val policy: CheckedAccessPolicy, private val owner: CheckedNominalInstance, val view: CheckedNominalUpcast?,
) {
    fun ranges(system: LymTerm, receiver: LymTerm, values: List<LymTerm>): AccessBoundaryTerms =
        policy.boundary.at(level(0), system, listOf(view?.apply(receiver) ?: receiver) + values, emptyList(),
            owner.arguments, owner.levels)
}

private data class EntrySlotAccess(
    val call: VirtualEffectCall, val address: LymTerm, val reads: LymTerm.Lam, val writes: LymTerm.Lam, val binder: Int,
)

/** A named worker's checked access policy whose published proof needs the specified actual slot receipts. */
internal class ForwardedVirtualAccess(val callee: EffectCallBinding) {
    val admissions: List<CheckedNominalAdmission> = callee.virtualAccessAdmissions.map { expected ->
        callee.publicNominalAdmissions.single { it.parameter == expected.parameter && it.call.slot == expected.slot }
    }
}

private data class NamedAccessLaw(val checked: ForwardedVirtualAccess, val binder: Int)

private data class SlotAccessTerms(
    val arguments: List<LymTerm>, val address: LymTerm, val reads: LymTerm.Lam, val writes: LymTerm.Lam,
)

private data class SelectedAccess(val reads: LymTerm, val writes: LymTerm, val proof: LymTerm, val target: LName)

private fun virtualAccessParameters(
    call: VirtualEffectCall, policy: CheckedVirtualAccessPolicy, system: LymTerm, error: LymTerm, table: LymTerm,
    receiver: LymTerm, before: LymTerm, accessor: (LName) -> LName,
): SlotAccessTerms {
    val family = call.resultFamily(accessor)
    val operands = call.arguments.decode(bound(0), accessor).values
    val ranges = policy.ranges(system.weaken(1), receiver.weaken(1), operands)
    val reads = LymTerm.Lam(family.domain, ranges.reads)
    val writes = LymTerm.Lam(family.domain, ranges.writes)
    val address = LymTerm.App(call.receiverAddress, receiver)
    return SlotAccessTerms(listOf(system, error, family.domain, family, table, reads, writes, address,
        CorePrelude.textLiteral(call.slot.value), before), address, reads, writes)
}

private fun boundAt(
    rank: List<CoreLevel>, system: LymTerm, error: LymTerm, result: LymTerm, table: LymTerm, program: LymTerm,
    reads: LymTerm, writes: LymTerm, before: LymTerm,
): LymTerm {
    val ambient = listOf(system, error, result)
    val entry = applyConstant(linkEntry, rank, ambient + listOf(table, program))
    val at = applyConstant(entryCursor, rank, ambient + listOf(entry, before))
    return applyConstant(entryDataBound, rank, ambient + listOf(entry, reads, writes, at))
}

private fun forwardedSlotAccessType(
    reference: LinkedCallReference, checked: ForwardedVirtualAccess, accessor: (LName) -> LName,
    policyAt: (VirtualEffectCall) -> CheckedVirtualAccessPolicy,
): LymTerm {
    val underPacket = reference.weaken(1)
    val stateType = linkedNormalStateType(underPacket.system, underPacket.error, underPacket.table, reference.universe)
    val current = reference.weaken(2)
    val packet = bound(1)
    val before = bound(0)
    val arguments = current.arguments.decode(packet, accessor)
    val levels = checked.callee.sourceInterface.universeParameters.zip(reference.instance.universeArguments).toMap()
    val policy = checkNotNull(checked.callee.accessPolicy)
    if (policy.prefixes.isNotEmpty()) throw CoreKernelException("virtual access forwarding needs direct published ranges")
    val terms = policy.boundary.at(reference.universe, current.system, arguments.values, emptyList(), arguments.generics, levels)
    val domains = checked.admissions.map { admission ->
        val parameters = virtualAccessParameters(admission.call, policyAt(admission.call), current.system, current.error,
            current.table, arguments.values[admission.parameter], before, accessor)
        applyConstant(virtualSlotAccess, reference.rank, parameters.arguments)
    }
    val result = current.resultFamily.applyKnownLambdas(listOf(packet))
    val selected = boundAt(reference.rank, current.system, current.error, result, current.table, current.invoke(packet),
        terms.reads, terms.writes, before)
    val withReceipts = domains.mapIndexed { index, type -> type.weaken(index) }.foldRight(selected.weaken(domains.size), LymTerm::Pi)
    return LymTerm.Pi("argument", reference.argumentType, LymTerm.Pi("before", stateType, withReceipts))
}

/** Conditional only on the real slot receipt in the entry state. The proof consumes it at the actual invocation. */
internal fun virtualFieldAccessGoal(
    kernel: LymKernel, workers: CheckedLinkedWorkers, caller: CheckedAccessPolicy, accessor: (LName) -> LName,
    forwarded: Map<EffectCallInstance, ForwardedVirtualAccess>,
    policyAt: (VirtualEffectCall) -> CheckedVirtualAccessPolicy,
): FieldAccessGoal {
    val body = workers.body
    val site = workers.sir.name
    fun reject(detail: String): Nothing = throw CoreKernelException("virtual access in '$site' $detail")
    if (body.workUniverse != level(0) || caller.prefixes.isNotEmpty()) reject("needs a rank-zero entry with direct frozen ranges")
    val initial = body.context
    val rank = listOf(body.workUniverse)
    val system = workers.systemAt(initial)
    val error = workers.errorAt(initial)
    val codeType = applyConstant(EffectCore.publishedCode, rank, listOf(system, error))
    val tableType = applyConstant(LName("lym.core.List"), listOf(body.workUniverse.succ()), listOf(codeType))
    val tableSlot = initial.size
    val registry = if (forwarded.isEmpty()) null else workers.registry(initial)
    var linked = registry?.scope ?: initial.extend("table", tableType)
    val namedLaws = forwarded.mapValues { (instance, checked) ->
        val reference = workers.reference(instance, linked, checkNotNull(registry))
        val law = NamedAccessLaw(checked, linked.size)
        linked = linked.extend("calleeAccess", forwardedSlotAccessType(reference, checked, accessor, policyAt))
        law
    }
    val beforeType = linkedNormalStateType(workers.systemAt(linked), workers.errorAt(linked), linked.termAt(tableSlot), body.workUniverse)
    val beforeSlot = linked.size
    var context = linked.extend("before", beforeType)
    val start = initial.size - body.arguments.workerDomains.size
    fun parameters(scope: CoreContext) = listOf(workers.systemAt(scope), workers.errorAt(scope))
    val localAdmissions = body.calls.virtualCalls.map { invocation ->
        if (invocation.binding != null) reject("needs direct selection at the reached receiver")
        invocation.nominalAdmission ?: reject("needs a checked receiver from this entry")
    }.toList()
    val forwardedAdmissions = body.calls.invocations.entries.flatMap { (site, invocation) ->
        if (invocation !is CheckedEffectInvocationSite) return@flatMap emptyList()
        val named = site as? SirEffectTerminator.Invoke ?: return@flatMap emptyList()
        val callee = forwarded[named.instance] ?: return@flatMap emptyList()
        callee.admissions.map { expected ->
            val parameter = invocation.nominalParameterOrigins[expected.parameter]
                ?: reject("cannot forward the slot of '${named.target}' from a different receiver")
            CheckedNominalAdmission(parameter, expected.call)
        }
    }
    val receipts = (localAdmissions + forwardedAdmissions).distinctBy { Triple(it.parameter, it.call.target, it.call.slot) }
        .sortedWith(compareBy({ it.parameter }, { it.call.slot }, { it.call.target })).map { admission ->
        val call = admission.call
        val policy = policyAt(call)
        val receiver = context.termAt(start + admission.parameter)
        val law = virtualAccessParameters(call, policy,
            workers.systemAt(context), workers.errorAt(context), context.termAt(tableSlot), receiver, context.termAt(beforeSlot), accessor)
        val statement = applyConstant(virtualSlotAccess, rank, law.arguments)
        EntrySlotAccess(call, law.address, law.reads, law.writes, context.size).also {
            context = context.extend("slotAccess", statement)
        }
    }
    val indices = body.typeSlots.map(context::termAt)
    val authored = body.arguments.parameterTypes.indices.map { context.termAt(start + it) }
    val world = workers.systemAt(context)
    val boundary = caller.boundary.at(body.workUniverse, world, authored, emptyList(), indices)
    val ranges = caller.rangeValidityAt(kernel, context, listOf(world) + indices + authored)
    val result = body.resultAt(context)
    val table = context.termAt(tableSlot)
    val before = context.termAt(beforeSlot)
    val worker = applyConstant(site, workers.sir.workerUniverses, List(initial.size, context::termAt))
    val proposition = boundAt(rank, world, workers.errorAt(context), result, table, worker, boundary.reads, boundary.writes, before)

    fun issuedSlot(call: VirtualEffectCall, address: LymTerm): EntrySlotAccess {
        val natural = LymTerm.Const(CorePrelude.NAT)
        return receipts.firstOrNull { candidate ->
            candidate.call.target == call.target && candidate.call.slot == call.slot &&
                kernel.isDefEq(context, natural, candidate.address.weaken(context.size - candidate.binder), address)
        } ?: reject("needs a receipt for the actual receiver of '${call.target}'")
    }

    fun direct(virtual: EffectProofVirtualCall): SelectedAccess {
        val receipt = issuedSlot(virtual.call, virtual.address)
        val depth = context.size - receipt.binder
        val readForPacket = receipt.reads.weaken(depth) as LymTerm.Lam
        val writeForPacket = receipt.writes.weaken(depth) as LymTerm.Lam
        val reads = readForPacket.applyKnownLambdas(listOf(virtual.packet))
        val writes = writeForPacket.applyKnownLambdas(listOf(virtual.packet))
        val family = virtual.call.resultFamily(accessor)
        val proof = applyConstant(useVirtualSlotAccess, rank, parameters(context) + listOf(family.domain, family,
            table, readForPacket, writeForPacket, virtual.address, CorePrelude.textLiteral(virtual.call.slot.value), before,
            virtual.packet, context.termAt(receipt.binder)))
        return SelectedAccess(reads, writes, proof, virtual.call.target)
    }

    fun named(instance: EffectCallInstance, call: EffectProofInvocation.Named, available: NamedAccessLaw): SelectedAccess {
        val reference = workers.reference(instance, context, checkNotNull(registry))
        val arguments = reference.arguments.decode(call.argument, accessor)
        val binding = available.checked.callee
        val levels = binding.sourceInterface.universeParameters.zip(instance.universeArguments).toMap()
        val ranges = checkNotNull(binding.accessPolicy).boundary.at(body.workUniverse, world, arguments.values, emptyList(),
            arguments.generics, levels)
        val slotProofs = available.checked.admissions.map { admission ->
            val receiver = arguments.values[admission.parameter]
            context.termAt(issuedSlot(admission.call, admission.address(receiver)).binder)
        }
        val proof = (listOf(call.argument, before) + slotProofs).fold(context.termAt(available.binder), LymTerm::App)
        return SelectedAccess(ranges.reads, ranges.writes, proof, instance.target)
    }

    fun prove(code: EffectProofCode): LymTerm {
        val prefix = code.step(kernel, context) as? EffectProofStep.Bind ?: reject("needs a checked invocation and continuation")
        val (reply, first, next) = prefix
        val ambient = parameters(context) + listOf(result, table, reply)
        val invocation = prefix.invocation as? EffectProofInvocation.Named
        val forwardedLaw = invocation?.instance?.let { instance -> namedLaws[instance]?.let { named(instance, invocation, it) } }
        val selected = prefix.virtualCall?.let(::direct) ?: forwardedLaw
        if (selected == null) {
            val returned = prefix.returned ?: code.first(first).checkedReturnValue()
                ?: reject("needs a current slot receipt after a state-changing prefix")
            val tail = prove(code.resume(next, returned))
            return applyConstant(doneBindAt, rank, ambient + listOf(returned, next, boundary.reads, boundary.writes, before, tail))
        }
        fun include(callee: LymTerm, parent: LymTerm, clause: String): LymTerm =
            proveFrozenInclusion(kernel, context, world, callee, parent, code.staticFacts())
                ?: reject("cannot prove callee #$clause is contained at '${selected.target}' on this receiver")
        val readInto = include(selected.reads, boundary.reads, "reads")
        val writeInto = include(selected.writes, boundary.writes, "modifies")
        val returned = context.extend("reply", reply)
        val tailOperands = parameters(context) + listOf(result, boundary.reads, boundary.writes)
        val tail = proveFrozenAccess(kernel, returned, tailOperands.mapAccessOperands { it.weaken(1) },
            code.resume(next, bound(0), addedBinders = 1), HeapFacts.none(world, body.workUniverse).underReply(), null, body.workUniverse)
        return applyConstant(bindAccessAt, rank, ambient + listOf(first, selected.reads, selected.writes, boundary.reads, boundary.writes,
            next, before, selected.proof, readInto, writeInto, LymTerm.Lam(reply, tail)))
    }
    val publicReceipts = (localAdmissions + forwardedAdmissions).map { PublishedVirtualAccessAdmission(it.parameter, it.call.slot) }
        .distinct().sortedWith(compareBy({ it.parameter }, { it.slot }))
    return FieldAccessGoal(context, proposition, linked = null, rangeValidity = ranges, virtualAdmissions = publicReceipts) {
        prove(workers.entry(context.size - initial.size))
    }
}
