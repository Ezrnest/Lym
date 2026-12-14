package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.prop
import lymc.core.weaken
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallPacketArguments

internal val linkedWorkerDataAccessFrom = LName("lym.program.semantics.callable.LinkedWorkerDataAccessFrom")
private val includeFrozenPlace = LName("lym.program.semantics.includeFrozenPlace")
private val extendFrozenPlace = LName("lym.program.semantics.extendFrozenPlace")
private val emptyFrozenPlaces = LName("lym.program.semantics.emptyFrozenPlaces")
private val heap = LName("lym.program.semantics.Heap")
private val placeAddress = LName("lym.program.computation.PlaceAddress")
private val nominalFieldHolds = LName("lym.program.semantics.nominalFieldHolds")
private val nominalFieldView = LName("lym.program.heap.nominalFieldView")
private val conjunction = LName("lym.logic.And")
private val truth = LymTerm.Const(LName("lym.core.True"))
private val trueIntro = LymTerm.Const(truth.name.child("intro"))
private val falseProposition = LymTerm.Const(CorePrelude.FALSE_PROP)
private val natural = LymTerm.Const(CorePrelude.NAT)
private val fieldKeyType = LymTerm.Const(LName("lym.program.heap.ObjectFieldKey"))

internal val callSiteAccessReferences = setOf(
    linkedWorkerDataAccessFrom,
    includeFrozenPlace, extendFrozenPlace, emptyFrozenPlaces, heap, placeAddress,
    nominalFieldHolds, nominalFieldView, conjunction, conjunction.child("intro"), truth.name, trueIntro.name, falseProposition.name,
) + frozenSlotAccessReferences + frozenReceiverAccessReferences

/** A caller requests the callee's published access policy for this registered handle. */
internal fun linkedInvocationAccessType(
    reference: LinkedCallReference,
    callee: EffectCallBinding,
    accessor: (LName) -> LName,
): LymTerm = linkedInvocationAccess(reference, callee, accessor).proposition()

/** The premise and its deployed proof share one checked worker and selector telescope. */
internal class LinkedInvocationAccess(
    private val domains: List<LymTerm>, val call: LinkedCallReference, val arguments: EffectCallPacketArguments,
    val packet: LymTerm, val frozen: List<LymTerm>, val result: LymTerm, val terms: AccessBoundaryTerms,
    private val receiptParameters: List<Int>,
) {
    val depth: Int get() = domains.size
    val growth: LymTerm? get() = if (receiptParameters.isEmpty()) null else bound(receiptParameters.size)
    val receipts = receiptParameters.withIndex().associate { (index, parameter) ->
        parameter to bound(receiptParameters.lastIndex - index)
    }
    fun context(scope: CoreContext): CoreContext = domains.fold(scope) { at, type -> at.extend(null, type) }
    val parameters: List<LymTerm> get() = listOf(call.system, call.error, result, call.table, call.base)

    fun proposition(): LymTerm {
        val access = applyConstant(linkedWorkerDataAccessFrom, call.rank,
            parameters + listOf(terms.reads, terms.writes, call.invoke(packet), terms.pre))
        return domains.foldRight(access, LymTerm::Pi)
    }

    fun close(proof: LymTerm): LymTerm = domains.foldRight(proof, LymTerm::Lam)
}

internal fun linkedInvocationAccess(
    reference: LinkedCallReference, callee: EffectCallBinding, accessor: (LName) -> LName,
): LinkedInvocationAccess {
    val boundary = callee.accessPolicy?.boundary
        ?: throw CoreKernelException("registered call to '${callee.name}' needs a checked access premise")
    val levels = callee.accessLevels(reference.instance.universeArguments)
    val workers = reference.arguments.workerDomains
    val withWorkers = reference.weaken(workers.size)
    val actuals = withWorkers.arguments.decodeOperands(workers.indices.reversed().map(::bound))
    val selectorTypes = boundary.selectorTypesAt(actuals.generics, actuals.values, levels)
    val initial = withWorkers.weaken(selectorTypes.size)
    val entered = actuals.map { it.weaken(selectorTypes.size) }
    val demands = callee.callbackPolicies.keys.toList()
    // A caller may have obtained the actual handle after the callee was
    // registered. Quantify only over extensions of that original registry.
    val extra = if (demands.isEmpty()) emptyList() else {
        val registry = linkedNormalRegistryType(initial.system, initial.error, initial.table, initial.universe)
        val inner = initial.weaken(1)
        val growth = linkedNormalRegistryGrowth(inner.system, inner.error, inner.table, inner.base, bound(0), inner.universe)
        val active = initial.weaken(2).copy(base = bound(1))
        val requests = callbackAccessRequests(active, entered.map { it.weaken(2) }, callee)
        listOf(registry, growth) + requests.mapIndexed { index, request -> request.proposition().weaken(index) }
    }
    val call = if (extra.isEmpty()) initial else initial.weaken(extra.size).copy(base = bound(demands.size + 1))
    val arguments = entered.map { it.weaken(extra.size) }
    val packet = call.arguments.pack(arguments.workerOperands, accessor)
    val frozen = selectorTypes.indices.reversed().map { bound(it + extra.size) }
    val result = if (call.outcomeCarrier == null) call.authoredResult(arguments.workerOperands)
        else call.resultFamily.applyKnownLambdas(listOf(packet))
    val terms = boundary.at(call.universe, call.system, arguments.values, frozen, arguments.generics, levels)
    val domains = workers + selectorTypes.mapIndexed { index, type -> type.weaken(index) }
    return LinkedInvocationAccess(domains + extra, call, arguments, packet, frozen, result, terms, demands)
}

/** A per-application access premise attached to the handle in this packet. */
internal class CallbackAccessRequest(
    private val domains: List<LymTerm>, val site: EffectProofInvocation.Callback,
    val supplied: List<LymTerm>, val frozen: List<LymTerm>, val terms: AccessBoundaryTerms,
    val call: LinkedCallReference, val program: LymTerm, val reply: LymTerm,
) {
    fun context(scope: CoreContext): CoreContext = domains.fold(scope) { at, type -> at.extend(null, type) }
    fun close(proof: LymTerm): LymTerm = domains.foldRight(proof, LymTerm::Lam)
    fun proposition(): LymTerm {
        val law = applyConstant(linkedWorkerDataAccessFrom, call.rank, listOf(call.system, call.error, reply,
            call.table, call.base, terms.reads, terms.writes, program, terms.pre))
        return domains.foldRight(law, LymTerm::Pi)
    }
}

internal fun callbackAccessRequests(
    reference: LinkedCallReference, arguments: EffectCallPacketArguments, callee: EffectCallBinding,
): List<CallbackAccessRequest> = callee.callbackPolicies.map { (parameter, policy) ->
    val shape = checkNotNull(reference.arguments.callbackShapeForPacket(parameter, arguments))
    val domains = shape.callArguments().workerDomains
    val generic = arguments.generics.map { it.weaken(domains.size) }
    val values = arguments.values.take(parameter).map { it.weaken(domains.size) } +
        domains.indices.reversed().take(shape.parameterTypes.size).map(::bound)
    val levels = callee.accessLevels(reference.instance.universeArguments)
    val selectors = policy.boundary.selectorTypesAt(generic, values, levels)
    val frozen = selectors.indices.reversed().map(::bound)
    val depth = domains.size + selectors.size
    val call = reference.weaken(depth)
    val inputs = domains.indices.reversed().map { bound(it + selectors.size) }
    val opened = shape.weaken(depth)
    val packet = opened.pack(inputs)
    val handle = arguments.values[parameter].weaken(depth)
    val program = opened.invoke(call.universe, call.system, call.error, handle, packet)
    val terms = policy.boundary.at(call.universe, call.system, values.map { it.weaken(selectors.size) },
        frozen, generic.map { it.weaken(selectors.size) }, levels)
    CallbackAccessRequest(domains + selectors.mapIndexed { index, type -> type.weaken(index) },
        EffectProofInvocation.Callback(handle, packet), inputs, frozen, terms, call, program, opened.resultAt(packet))
}

internal fun linkedFactoryWorkerAccessType(
    method: EffectBoundMethod, system: LymTerm, error: LymTerm, table: LymTerm, base: LymTerm, worker: LymTerm,
    boundary: LinkedAccessBoundary, universe: CoreLevel, accessor: (LName) -> LName,
): LymTerm = linkedFactoryWorkerType(method, accessor) { receiver, packet ->
    val data = method.sourceArguments(receiver, packet, accessor).take(method.signature.parameterTypes.size)
    val selectorTypes = boundary.selectorTypesAt(emptyList(), data)
    val added = selectorTypes.size
    val actualReceiver = receiver.weaken(added)
    val argument = packet.weaken(added)
    val result = LymTerm.App(method.resultFamily(actualReceiver, accessor), argument)
    val depth = added + 2
    val program = LymTerm.App(LymTerm.App(worker.weaken(depth), actualReceiver), argument)
    boundary.invocationLaw(universe, listOf(system.weaken(depth), error.weaken(depth), result, table.weaken(depth), base.weaken(depth)),
        program, data.map { it.weaken(added) }, emptyList(), selectorTypes)
}

internal fun LinkedAccessBoundary.invocationLaw(
    universe: CoreLevel, parameters: List<LymTerm>, program: LymTerm, arguments: List<LymTerm>, typeArguments: List<LymTerm>,
    selectorTypes: List<LymTerm>, levels: Map<Int, CoreLevel> = emptyMap(),
): LymTerm {
    val frozen = selectorTypes.indices.reversed().map(::bound)
    val terms = at(universe, parameters.first(), arguments, frozen, typeArguments, levels)
    val law = applyConstant(linkedWorkerDataAccessFrom, listOf(universe), parameters + listOf(terms.reads, terms.writes, program, terms.pre))
    return selectorTypes.foldRightIndexed(law) { index, selector, rest -> LymTerm.Pi(selector.weaken(index), rest) }
}

private fun EffectCallBinding.accessLevels(universes: List<CoreLevel>): Map<Int, CoreLevel> =
    sourceInterface.universeParameters.zip(universes).toMap()

internal data class CalleeAccessProof(
    val law: LymTerm,
    val terms: AccessBoundaryTerms,
    val ready: LymTerm,
    val readInto: LymTerm,
    val writeInto: LymTerm,
)

internal fun instantiateCallAccess(
    kernel: LymKernel,
    context: CoreContext,
    system: LymTerm,
    callee: EffectCallBinding,
    data: List<LymTerm>,
    typeArguments: List<LymTerm>,
    universeArguments: List<CoreLevel>,
    universe: CoreLevel,
    heapFacts: HeapFacts,
    parentReads: LymTerm,
    parentWrites: LymTerm,
    facts: List<CheckedEffectStaticFact>,
    invokeLaw: (List<LymTerm>, AccessBoundaryTerms) -> LymTerm,
): CalleeAccessProof {
    val access = callee.accessPolicy
        ?: throw CoreKernelException("call to '${callee.name}': no checked #reads/#modifies contract")
    if (data.size != callee.sourceInterface.arguments.parameterTypes.size) {
        throw CoreKernelException("call to '${callee.name}': arguments differ from the checked access contract")
    }
    return instantiateCallAccess(kernel, context, system, callee.name, access, data, typeArguments,
        callee.accessLevels(universeArguments), universe, heapFacts, parentReads, parentWrites, facts, invokeLaw)
}

internal fun instantiateCallAccess(
    kernel: LymKernel,
    context: CoreContext,
    system: LymTerm,
    target: LName,
    access: CheckedAccessPolicy,
    data: List<LymTerm>,
    typeArguments: List<LymTerm>,
    levels: Map<Int, CoreLevel>,
    universe: CoreLevel,
    heapFacts: HeapFacts,
    parentReads: LymTerm,
    parentWrites: LymTerm,
    facts: List<CheckedEffectStaticFact>,
    invokeLaw: (List<LymTerm>, AccessBoundaryTerms) -> LymTerm,
): CalleeAccessProof {
    fun reject(detail: String): Nothing = throw CoreKernelException("call to '$target': $detail")

    val observed = ArrayList<ObservedFieldValue>(access.prefixes.size)
    for (prefix in access.prefixes) {
        val field = prefix.path.at(typeArguments, data, levels)
        val slot = prefix.path.receiverSlot
        val objectValue = prefix.path.projectedReceiver?.instantiateLevels(levels)?.instantiateArguments(typeArguments + data)
            ?: if (slot < data.size) data[slot] else observed[slot - data.size].value
        val receiver = LymTerm.App(field.addressAccessor, objectValue)
        val fact = heapFacts.observeField(kernel, context, field.type, receiver, field.key)
            ?: reject("cannot establish the current value of qualifier '${field.field.owner}.${field.field.spelling}'")
        observed.add(fact)
    }

    val frozen = observed.map { it.value }
    val terms = access.boundary.at(universe, system, data, frozen, typeArguments, levels)
    val (reads, writes) = terms
    val readInto = proveFrozenInclusion(kernel, context, system, reads, parentReads, facts)
        ?: reject("callee #reads is not contained in the caller's entry #reads range")
    val core = kernel.typeQueries()
    val writeInto = if (core.hasSameStructure(reads, writes) && core.hasSameStructure(parentReads, parentWrites)) readInto else {
        proveFrozenInclusion(kernel, context, system, writes, parentWrites, facts)
            ?: reject("callee #modifies is not contained in the caller's entry #modifies range")
    }

    val ready = establishCallHeapPre(system, universe, heapFacts.required, observed)
    return CalleeAccessProof(invokeLaw(frozen, terms), terms, ready, readInto, writeInto)
}

/** Use the field operands already established on this heap before attempting Core conversion. */
internal fun HeapFacts.observeField(
    kernel: LymKernel, context: CoreContext, type: LymTerm, receiver: LymTerm, key: LymTerm,
): ObservedFieldValue? {
    val core = kernel.typeQueries()
    return fields.firstOrNull { field ->
        (core.hasSameStructure(key, field.key) || core.isDefEq(context, fieldKeyType, key, field.key)) &&
            (core.hasSameStructure(receiver, field.receiver) || core.isDefEq(context, natural, receiver, field.receiver)) &&
            (core.hasSameStructure(type, field.type) || core.isTypeDefEq(context, type, field.type))
    }
}

internal fun ObservedFieldValue.propositionAt(
    system: LymTerm, universe: CoreLevel, state: LymTerm, addedBinders: Int,
): LymTerm {
    val rank = listOf(universe)
    val fieldKey = key.weaken(addedBinders)
    val view = applyConstant(nominalFieldView, rank, listOf(type.weaken(addedBinders), fieldKey))
    return applyConstant(nominalFieldHolds, rank,
        listOf(system.weaken(addedBinders), state, receiver.weaken(addedBinders), view, fieldKey, value.weaken(addedBinders)))
}

private fun establishCallHeapPre(
    system: LymTerm, universe: CoreLevel, prior: LymTerm,
    selectors: List<ObservedFieldValue>,
): LymTerm {
    val heapType = applyConstant(heap, listOf(universe), listOf(system))
    val facts = LymTerm.App(prior.weaken(1), bound(0))
    val proof = if (selectors.isEmpty()) trueIntro else {
        val state = bound(1)
        val priorEvidence = bound(0)
        val clauses = selectors.map { it.propositionAt(system, universe, state, addedBinders = 2) }
        val witnesses = selectors.map { LymTerm.App(LymTerm.App(it.witness.weaken(2), state), priorEvidence) }
        OrderedProofBundle(clauses + truth).introduce(witnesses + trueIntro)
    }
    return LymTerm.Lam("heap", heapType, LymTerm.Lam("observed", facts, proof))
}

internal fun proveFrozenInclusion(
    kernel: LymKernel, context: CoreContext, system: LymTerm, callee: LymTerm, caller: LymTerm,
    facts: List<CheckedEffectStaticFact> = emptyList(),
    proveAt: (CoreContext, LymTerm) -> LymTerm? = { scope, goal ->
        try {
            provePlaceMembership(kernel, scope, goal, facts.underBinders(scope.size - context.size))
        } catch (_: CoreKernelException) {
            null
        }
    },
): LymTerm? {
    val core = kernel.typeQueries()
    val addressType = applyConstant(placeAddress, emptyList(), listOf(system))
    val predicateType = LymTerm.Pi(addressType, prop())
    fun inclusion(proof: LymTerm): LymTerm {
        return LymTerm.Lam(addressType, LymTerm.Lam(LymTerm.App(callee.weaken(1), bound(0)), proof))
    }
    fun isConstant(predicate: LymTerm, result: LymTerm): Boolean =
        predicate is LymTerm.Lam && predicate.body == result && core.hasSameStructure(predicate.domain, addressType)
    fun unrestrictedFallback(): LymTerm? {
        val unrestricted = LymTerm.Lam(addressType, truth)
        return if (kernel.isDefEq(context, predicateType, caller, unrestricted)) inclusion(trueIntro) else null
    }
    if (core.hasSameStructure(callee, caller)) return inclusion(bound(0))
    if (isConstant(caller, truth)) return inclusion(trueIntro)

    val places = mutableListOf<Pair<LymTerm.Const, List<LymTerm>>>()
    var rest = callee
    while (true) {
        val (head, arguments) = rest.constantApplication() ?: break
        if (!(head.name == includeFrozenPlace && arguments.size == 3 ||
                head.name == includeFrozenReceiver && arguments.size == 3 ||
                head.name == includeFrozenSlots && arguments.size == 5)) break
        rest = arguments.last()
        places.add(head to arguments)
    }
    val empty = LymTerm.Lam(addressType, falseProposition)
    if (!isConstant(rest, falseProposition) && !kernel.isDefEq(context, predicateType, rest, empty)) return unrestrictedFallback()
    var proof = applyConstant(emptyFrozenPlaces, emptyList(), listOf(system, caller))
    for ((kind, arguments) in places.asReversed()) {
        val remaining = arguments.last()
        val place = arguments[1]
        val placeOperands = arguments.drop(1).dropLast(1)
        val (rule, member) = when (kind.name) {
            includeFrozenPlace -> extendFrozenPlace to (proveAt(context, LymTerm.App(caller, place)) ?: return unrestrictedFallback())
            includeFrozenReceiver -> {
                val inside = insideFrozenReceiverType(system.weaken(1), place.weaken(1), bound(0))
                val scope = context.extend("address", addressType).extend("receiverMember", inside)
                val proofOfMember = proveAt(scope, LymTerm.App(caller.weaken(2), bound(1))) ?: return unrestrictedFallback()
                extendFrozenReceiver to LymTerm.Lam(addressType, LymTerm.Lam(inside, proofOfMember))
            }
            else -> {
                val lower = arguments[2]
                val upper = arguments[3]
                val from = orderBound(lower.weaken(1), bound(0))
                val until = orderBound(nextSlot(bound(1)), upper.weaken(2))
                val inner = context.extend("slot", natural).extend("lowerBound", from).extend("upperBound", until)
                val address = applyConstant(placeAddress.child("slot"), emptyList(),
                    listOf(system.weaken(3), place.weaken(3), bound(2)))
                val proofOfMember = proveAt(inner, LymTerm.App(caller.weaken(3), address)) ?: return unrestrictedFallback()
                extendFrozenSlots to LymTerm.Lam(natural, LymTerm.Lam(from, LymTerm.Lam(until, proofOfMember)))
            }
        }
        proof = applyConstant(rule, emptyList(), listOf(system) + placeOperands + listOf(remaining, caller, member, proof))
    }
    return proof
}
