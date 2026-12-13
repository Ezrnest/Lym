package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.prop
import lymc.core.type
import lymc.core.weaken
import lymc.sir.EffectCore
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallInstance
import lymc.sir.SirEffectFunction
import lymc.sir.effectPartialLoops

private val rank = listOf(level(0))
internal val groupNormalExitReferences = setOf(normalExitConditionWithCalls, namedEffectHandle, linkedNormalCallPolicy,
    LName("lym.program.semantics.EntryState"), LName("lym.program.semantics.RegistryGrowth"))

/** Premises of a conditional worker certificate, in the order of its actual call capabilities. */
internal data class GroupNormalCalls(
    val peers: List<LName>, val external: List<EffectCallInstance>, val workerPremises: LinkedWorkerRequirements?,
) {
    val stateful: Boolean get() = workerPremises != null
}

internal data class GroupNormalExitGoal(val calls: GroupNormalCalls, val goal: NormalExitGoal)
internal data class GroupNormalExitGoals(val member: GroupNormalExitGoal, val iterations: Map<LName, GroupNormalExitGoal>) {
    fun inOrder(): List<GroupNormalExitGoal> = listOf(member) + iterations.values
}
internal data class GroupNormalWorker(val theorem: LName, val calls: GroupNormalCalls)

internal fun groupNormalExitGoals(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, workers: Map<LName, SirEffectFunction>,
    peerArguments: Map<LName, EffectArgumentTelescope>, annotated: Set<LName>, requirements: NormalExitRequirements,
    namedCallbackParameters: (LName) -> List<Int>,
    accessor: (LName) -> LName,
): GroupNormalExitGoals {
    val sir = linkedWorkers.sir
    val body = linkedWorkers.body
    val loops = body.partialLoops.map { it.first }
    val loopNames = loops.associateBy { it.name }
    val regions = effectPartialLoops(sir.blocks).associate { (loop, control) -> control.ordinal to loop.iteration.blocks }
    val callbackGroup = peerArguments.keys.any { namedCallbackParameters(it).isNotEmpty() }
    if (callbackGroup && loops.isNotEmpty()) {
        throw CoreKernelException("a partial loop worker needs callback receipts for its checked capture packet")
    }

    fun premises(required: NormalExitRequirements?, self: CheckedPartialLoopWorker? = null): GroupNormalCalls {
        val linked = required?.linked
        val factories = linked?.factories.orEmpty()
        val peers = required?.peers.orEmpty()
        for (peer in peers) if (peer !in annotated) {
            throw CoreKernelException("call to recursive member '$peer' needs a checked #nothrow proof")
        }
        val direct = linked?.calls.orEmpty()
        for (instance in direct) if (!linkedWorkers.callee(instance.target).sourceInterface.noThrow) {
            throw CoreKernelException("call to '${instance.target}' needs a checked #nothrow proof")
        }
        val loopCalls = linked?.loops.orEmpty().map { loops[it].name } + listOfNotNull(self?.name)
        val callbackFactories = linked?.callbacks.orEmpty()
        val callbackAdapters = linked?.callbackAdapters.orEmpty()
        val callbackTargets = required?.callbackCalls.orEmpty()
        // Receipt-bearing external calls consume their evidence at the reached registry.
        val (linkedCalls, policyCalls) = direct.partition { instance ->
            instance in callbackTargets || namedCallbackParameters(instance.target).isNotEmpty()
        }
        val stateful = callbackGroup || factories.isNotEmpty() || callbackFactories.isNotEmpty() || callbackAdapters.isNotEmpty() || linkedCalls.isNotEmpty() ||
            required?.hasMatch == true ||
            required?.restoresCleanup == true
        val workerPremises = if (stateful) LinkedWorkerRequirements(linkedCalls, factories,
            factoryNormals = linked?.factoryNormals.orEmpty(), callbacks = callbackFactories,
            callbackParameters = linked?.callbackParameters.orEmpty(), callbackAdapters = callbackAdapters) else null
        return GroupNormalCalls(peers + loopCalls.distinct(), policyCalls, workerPremises)
    }

    fun condition(
        initial: CoreContext, result: LymTerm, worker: LymTerm, calls: GroupNormalCalls, code: (Int) -> EffectProofCode,
    ): GroupNormalExitGoal {
        val system = initial.at(0)
        val error = sir.coreErrorType ?: initial.at(1)
        val capabilities = calls.peers.map { name ->
            val loop = loopNames[name]
            val family = loop?.operands(system, error)?.resultFamily ?: workers.getValue(name).let { peer ->
                peer.arguments.resultFamily(peer.returnType, accessor)
            }
            val local = loop?.slot ?: body.recursiveSlots.getValue(name)
            NormalCallCapability(family.domain, family, initial.at(local), peerArguments[name])
        } + calls.external.map { instance ->
            val call = body.registeredCalls.getValue(instance)
            val family = call.familyAt(initial.size)
            val argument = family.domain
            val slot = call.codeSlot
            val handle = applyConstant(namedEffectHandle, rank,
                listOf(system, error, argument, family, initial.at(slot), initial.at(slot + 2)))
            NormalCallCapability(argument, family, handle, null)
        }
        val registry = calls.workerPremises?.let { premises ->
            LinkedWorkerCalls.prepare(initial, linkedWorkers, premises, accessor, kernel = kernel) { _, call, _ ->
                linkedInvocationNormalType(call, accessor)
            }
        }
        return GroupNormalExitGoal(calls, groupCondition(kernel, initial, system, error, result, worker, capabilities, registry, accessor, code))
    }

    val source = body.context
    val entry = applyConstant(sir.name, emptyList(), (source.size - 1 downTo 0).map(::bound))
    val member = condition(source, body.resultType, entry, premises(requirements), linkedWorkers::entry)
    val iterations = buildMap {
        val pending = ArrayDeque(requirements.loopRoutes.entries)
        while (pending.isNotEmpty()) {
            val (ordinal, route) = pending.removeFirst()
            val loop = loops[ordinal]
            if (loop.name in this) continue
            val prefix = loop.prefix
            val operands = loop.operands(prefix.at(0), sir.coreErrorType ?: prefix.at(1))
            val handleType = EffectCore.functionHandle(prefix.at(0), operands.resultFamily)
            val self = prefix.extend("self", handleType)
            val selfOperands = operands.weaken(1)
            val initial = self.extend("packed", selfOperands.argumentType)
            val step = loop.step(List(loop.slot, self::at), accessor)
            val system = self.at(0)
            val error = sir.coreErrorType ?: self.at(1)
            val runner = loop.registeredBody(system, error, bound(0), step, loop.again(system, error), selfOperands)
            val required = normalExitRequirements(regions.getValue(loop.ordinal), body, groupWorker = true,
                hasRegisteredBackEdge = true, inheritedRoute = route, namedCallbackParameters = namedCallbackParameters)
            val packed = bound(0)
            val computation = LymTerm.App(runner.weaken(1), packed)
            val entryOperands = selfOperands.weaken(1)
            val goal = condition(initial, entryOperands.resultAt(packed), computation, premises(required, loop)) { added ->
                val first = LymTerm.App(step.weaken(1), packed)
                body.proofPoints.auxiliary(loop.ordinal, computation, first, List(loop.slot, initial::at),
                    loop.unpackArguments(packed, entryOperands)).weaken(added)
            }
            put(loop.name, goal)
            pending.addAll(checkNotNull(required).loopRoutes.entries)
        }
    }
    return GroupNormalExitGoals(member, iterations)
}

private fun groupCondition(
    kernel: LymKernel, initial: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, worker: LymTerm,
    capabilities: List<NormalCallCapability>, registry: LinkedWorkerCalls?, accessor: (LName) -> LName, code: (Int) -> EffectProofCode,
): NormalExitGoal {
    val premises = registry?.context ?: initial
    val policySlot = premises.size
    fun policy(scope: CoreContext) = scope.at(policySlot)
    val policyType = if (registry == null) {
        normalCallPolicy(system)
    } else {
        val added = premises.size - initial.size
        applyConstant(linkedNormalCallPolicy, rank,
            listOf(system.weaken(added), error.weaken(added), registry.tableAt(premises)))
    }
    var context = premises.extend("allowed", policyType)
    val witnesses = capabilities.map { call ->
        val slot = context.size
        val opened = call.handle.weaken(slot - initial.size + 1)
        val condition = normalCallAt(policy(context).weaken(1), call.argument, call.family, opened, bound(0))
        val allowed = if (registry == null) condition else {
            val after = context.extend("argument", call.argument)
            val world = system.weaken(after.size - initial.size)
            val failure = error.weaken(after.size - initial.size)
            val before = linkedNormalStateType(world, failure, registry.tableAt(after), level(0))
            val state = after.extend("before", before)
            val table = registry.tableAt(state)
            val at = linkedNormalStateRegistry(world.weaken(1), failure.weaken(1), table, bound(0), level(0), accessor)
            val types = call.arguments?.let { signature -> linkedCallbackReceiptTypes(signature,
                signature.decode(bound(1), accessor), world.weaken(1), failure.weaken(1), table, at, level(0)) }.orEmpty()
            val claim = LymTerm.App(condition.weaken(1), bound(0))
            val allReceipts = types.withIndex().reversed().fold(claim.weaken(types.size)) { tail, (index, type) ->
                LymTerm.Pi("callbackNormal", type.weaken(index), tail)
            }
            LymTerm.Pi("before", before, allReceipts)
        }
        context = context.extend("callAllowed", LymTerm.Pi("argument", call.argument, allowed))
        slot
    }
    val added = context.size - initial.size
    val world = system.weaken(added)
    val failure = error.weaken(added)
    val terms = listOf(world, failure, result.weaken(added))
    val program = listOf(policy(context), worker.weaken(added))
    val admit = ScopedProofSearch { queries, scope, leaf ->
        val application = leaf as? LymTerm.App ?: return@ScopedProofSearch null
        val handle = application.function as? LymTerm.App ?: return@ScopedProofSearch null
        val family = handle.function as? LymTerm.App ?: return@ScopedProofSearch null
        val argument = family.function as? LymTerm.App ?: return@ScopedProofSearch null
        val allowed = policy(scope)
        if (argument.function != allowed) return@ScopedProofSearch null
        val shifted = scope.size - initial.size
        val position = capabilities.indexOfFirst { call ->
            // A proof leaf must still refer to the checked call capability after case specialization.
            val prefix = listOf(call.argument, call.family, call.handle.weaken(shifted)).fold(allowed, LymTerm::App)
            application.function == prefix || queries.isTypeDefEq(scope, argument.argument, call.argument) &&
                queries.isDefEq(scope, LymTerm.Pi(null, call.argument, prop()), application.function, prefix)
        }
        if (position < 0) return@ScopedProofSearch null
        LymTerm.App(scope.at(witnesses[position]), application.argument)
    }
    if (registry == null) {
        val proposition = applyConstant(normalExitConditionWithCalls, rank, terms + program)
        return NormalExitGoal(context, proposition) { proveNormalExitConditionWithCalls(kernel, context, proposition, admit) }
    }
    val proposition = applyConstant(linkedWorkerNormalCondition, rank, terms + listOf(registry.tableAt(context), registry.baseAt(context)) + program)
    return NormalExitGoal(context, proposition) {
        val live = ConditionalNormalProof(::policy, permits = { point ->
            val (argument, family, handle, packet) = point.operands
            val shift = point.scope.size - initial.size
            val position = capabilities.indexOfFirst { call ->
                val expected = call.handle.weaken(shift)
                handle == expected && kernel.isTypeDefEq(point.scope, argument, call.argument) &&
                    kernel.isDefEq(point.scope, LymTerm.Pi(null, call.argument, type(0)), family, call.family)
            }
            if (position < 0) null else {
                val call = capabilities[position]
                val receipts = call.arguments?.let(::normalCallbackParameters).orEmpty().map { parameter ->
                    val actual = point.arguments.getOrNull(parameter)
                        ?: throw CoreKernelException("recursive call needs its actual callback argument ${parameter + 1}")
                    point.registry.callbackReceiptAfterGrowth(point.scope, actual, point.tableAtCall, point.growth)
                }
                (listOf(packet, point.before) + receipts).fold(point.scope.at(witnesses[position]), LymTerm::App)
            }
        })
        NormalExitProof(kernel, conditional = live, accessor = accessor).prove(context, world, failure,
            result.weaken(added), code(added), registry.registry())
    }
}

private data class NormalCallCapability(
    val argument: LymTerm, val family: LymTerm, val handle: LymTerm, val arguments: EffectArgumentTelescope?,
)

internal fun normalCallPolicy(system: LymTerm): LymTerm = LymTerm.Pi("X", type(0),
    LymTerm.Pi("B", LymTerm.Pi(null, bound(0), type(0)),
        LymTerm.Pi("f", applyConstant(EffectCore.function, List(3) { level(0) }, listOf(system.weaken(2), bound(1), bound(0))),
            LymTerm.Pi("x", bound(2), prop()))))

private fun normalCallAt(policy: LymTerm, argument: LymTerm, family: LymTerm, handle: LymTerm, value: LymTerm): LymTerm =
    listOf(argument, family, handle, value).fold(policy, LymTerm::App)

private fun CoreContext.at(slot: Int): LymTerm = bound(size - 1 - slot)
