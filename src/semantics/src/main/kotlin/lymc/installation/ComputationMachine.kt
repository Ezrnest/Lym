package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.equivalentTo
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.succ
import lymc.signature.preludeName

/** The actual machine state and its checked heap projection. */
sealed class CheckedMachineState {
    abstract val term: LymTerm
    abstract val heap: CheckedHeap
    internal val scope get() = heap.scope

    class Heap internal constructor(override val heap: CheckedHeap) : CheckedMachineState() {
        override val term get() = heap.term
    }

    class Live internal constructor(override val term: LymTerm, override val heap: CheckedHeap) : CheckedMachineState()
}

/** A checked atomic transition and the continuation selected by its reply. */
class CheckedMachineStep internal constructor(
    val request: HeapRequest,
    val before: CheckedMachineState,
    val reply: LymTerm,
    val after: CheckedMachineState,
    val witness: LymTerm,
    val continuation: CheckedComputation,
    internal val next: CheckedContinuation,
    val directHeapStep: CheckedHeapStep? = null,
    internal val createdEntry: CreatedClosureEntry? = null,
)

/** The code assignment established when checking a single creation step. */
internal class CreatedClosureEntry(val key: LymTerm, val resolvedSite: LymTerm)

/** The worker and validity evidence for the handle selected in the actual call state. */
class CheckedInvocation internal constructor(
    val body: CheckedComputation,
    internal val step: ComputationStep.Invoke,
    internal val before: CheckedMachineState,
    internal val validity: LymTerm,
)

internal val linkedComputationFamily = LName("lym.program.linking.LinkedComputation")
private val machineFamily = LName("lym.program.semantics.Machine")
private val heapStep = LName("lym.program.semantics.HeapStep")
private val liveState = LName("lym.program.semantics.LiveState")
private val liveStep = LName("lym.program.semantics.LiveStep")
private val heapOp = LName("lym.program.computation.HeapOp")
private val computation = LName("lym.program.computation.Computation")
private val bodyFamily = LName("lym.program.computation.Bodies")
private val handle = LName("lym.program.identity.Fn")
private val registry = LName("lym.program.semantics.Registry")
private val closure = LName("lym.program.semantics.ClosureEntry")
private val validFn = LName("lym.program.semantics.ValidFn")
private val resolveBody = preludeName("lym.program.semantics.resolveBody")
private val listIndexDecision = LName("lym.collections.listIndexDecision")
private val inBounds = LName("lym.logic.Decidable.isTrue")
private val optionSome = LName("lym.core.Option.some")
private val truth = LName("lym.core.True")
private val trueIntro = truth.child("intro")
private val and = LName("lym.logic.And")
private val emptyEntryState = LName("lym.program.semantics.emptyEntryState")
private val entryCreateStep = LName("lym.program.semantics.entryCreateStep")
private val entryInstallGroup = LName("lym.program.semantics.entryInstallGroup")
private val entryProgram = LName("lym.program.semantics.entryProgram")
private val entryState = LName("lym.program.semantics.EntryState")
private val entryMachine = LName("lym.program.semantics.entryMachine")
private val entryRegistration = LName("lym.program.semantics.entryRegistration")
private val entryRuns = LName("lym.program.semantics.EntryRuns")
private val tableSite = LName("lym.program.linking.tableSite")
private val context = CoreContext.empty
internal val registrationPreparationFamily = LName("lym.program.semantics.RegistrationPreparation")

private class LinkedEntry(
    val term: LymTerm,
    val table: LymTerm,
    val stateType: LymTerm,
    val sites: LymTerm,
    val admission: LymTerm,
)

private class CheckedInvocationResolver(val function: LymTerm, val registry: LymTerm, val bodies: LymTerm)

/** The operational rules of one checked machine, shared by observation and certificate assembly. */
internal class ComputationMachine private constructor(
    val scope: ComputationScope,
    private val term: LymTerm,
    private val linked: LinkedEntry?,
) {
    private val kernel = scope.kernel
    private val rank = scope.rank
    private val system = scope.system
    private val payloadLevels = listOf(rank)
    private val stateType = linked?.stateType ?: scope.heap.heapType
    val levels: List<CoreLevel>
    val parameters: List<LymTerm>
    private val atomic: LymTerm
    private val registryLevels = listOf(rank, level(0), level(0))
    private val invocationResolver by lazy(::checkInvocationResolver)

    init {
        val signature = kernel.whnf(context, kernel.infer(context, term)).constantApplication()
        if (signature?.first?.name != machineFamily || signature.first.levels.size != 2 || signature.second.size != 5 ||
            !signature.first.levels[0].equivalentTo(rank) || !kernel.isTypeDefEq(context, signature.second[0], system) ||
            !kernel.isTypeDefEq(context, signature.second[3], scope.errorType) ||
            !kernel.isTypeDefEq(context, signature.second[4], stateType)) {
            reject("expected a Machine for the computation's system, error type and ${if (linked == null) "Heap" else "EntryState"}")
        }
        levels = signature.first.levels
        parameters = signature.second + term
        atomic = scope.field(term, machineFamily, "atomic")
        val rule = if (linked == null) heapStep else liveStep
        val fixed = linked?.ruleParameters() ?: listOf(system)
        val canonical = lccTerm {
            lam("T", type(rank)) { lam("op", const(heapOp, rank)(system, "T".v)) {
                lam("before", stateType) { lam("reply", "T".v) { lam("after", stateType) {
                    applyConstant(rule, payloadLevels, fixed + listOf("T".v, "op".v, "before".v, "reply".v, "after".v))
                } } }
            } }
        }
        if (!kernel.isDefEq(context, atomic, canonical)) reject("expected the canonical ${rule.value.substringAfterLast('.')} relation")
    }

    fun step(perform: ComputationStep.Perform, before: CheckedMachineState): CheckedMachineStep {
        requireState(before)
        require(perform.next.scope === scope) { "request belongs to another checked computation" }
        val request = perform.request
        val next = perform.next
        if (linked == null) {
            val step = perform.stepHeap(before.heap)
            return CheckedMachineStep(request, before, step.reply, step.after.state(), step.witness, step.continuation, next, step)
        }
        if (request is HeapRequest.Create) return create(request, before, next, linked)
        if (request is HeapRequest.InstallGroup) return installGroup(request, before, next, linked)

        val heap = perform.stepHeap(before.heap)
        val table = scope.field(before.term, liveState, "table")
        val operands = listOf(request.replyType, request.term, table, heap.before.term, heap.reply, heap.after.term, heap.witness)
        val witness = applyConstant(liveStep.child("heap"), payloadLevels, linked.ruleParameters() + operands)
        return liveTransition(request, before, next, witness, heap)
    }

    private fun create(
        request: HeapRequest.Create, before: CheckedMachineState, next: CheckedContinuation, entry: LinkedEntry,
    ): CheckedMachineStep {
        val selected = LymTerm.App(entry.sites, request.site)
        val resolved = kernel.whnf(context, selected).constantApplication()
        if (resolved?.first?.name != optionSome || resolved.second.size != 2) reject("creation site is absent from the entry code table")
        val key = resolved.second[1]
        val creation = applyConstant(entryCreateStep, payloadLevels,
            listOf(system, scope.errorType, entry.table, key, request.site, request.capture, before.term))
        val witness = scope.withReflexiveArgument(creation, "creation site selects a different code entry")
        return liveTransition(request, before, next, witness, createdEntry = CreatedClosureEntry(key, witness.argument))
    }

    private fun installGroup(
        request: HeapRequest.InstallGroup, before: CheckedMachineState, next: CheckedContinuation, entry: LinkedEntry,
    ): CheckedMachineStep {
        val install = applyConstant(entryInstallGroup, payloadLevels,
            listOf(system, scope.errorType, entry.table, request.batch, before.term))
        val binding = kernel.whnf(context, kernel.infer(context, install)) as? LymTerm.Pi
            ?: reject("expected checked bindings for the installation batch")
        val checked = checkBatchBindings(binding.domain)
        val witness = LymTerm.App(install, checked)
        return liveTransition(request, before, next, witness)
    }

    // LinkedBatch reduces to one capture-type equality per slot, in registration order.
    private fun checkBatchBindings(binding: LymTerm): LymTerm {
        val constructors = ArrayDeque<LymTerm>()
        var goal = binding
        while (true) {
            val reduced = kernel.whnf(context, goal)
            if (reduced == LymTerm.Const(truth)) break
            val shape = reduced.constantApplication()
            if (shape?.first?.name != and || shape.second.size != 2) reject("invalid batch binding proposition")
            val (head, tail) = shape.second
            val premise = kernel.whnf(context, head)
            if (premise == CorePrelude.falseType()) reject("installation batch site is absent from the entry code table")
            val equality = scope.reflexiveEvidence(premise, "installation batch capture type does not match the linked code")
            constructors.addLast(applyConstant(scope.record(and).constructorName, shape.first.levels, listOf(head, tail, equality)))
            goal = tail
        }
        var proof: LymTerm = LymTerm.Const(trueIntro)
        while (constructors.isNotEmpty()) proof = LymTerm.App(constructors.removeLast(), proof)
        return proof
    }

    private fun liveTransition(
        request: HeapRequest, before: CheckedMachineState, next: CheckedContinuation, witness: LymTerm,
        heapStep: CheckedHeapStep? = null,
        createdEntry: CreatedClosureEntry? = null,
    ): CheckedMachineStep {
        val conclusion = kernel.whnf(context, kernel.infer(context, witness)).constantApplication()
        if (conclusion?.first?.name != liveStep || conclusion.second.size != 10) reject("live rule has the wrong result")
        // A newly issued dependent handle stays in the exact form used by the registration rule.
        val reply = heapStep?.reply ?: conclusion.second[8]
        val after = conclusion.second[9]
        val expected = listOf(request.replyType, request.term, before.term, reply, after).fold(atomic, LymTerm::App)
        kernel.checkTerm(context, witness, expected)
        val continuation = heapStep?.continuation ?: next.resume(CheckedComputationValue(scope, reply, request.replyType))
        val state = CheckedMachineState.Live(after, heapStep?.after ?: before.heap)
        return CheckedMachineStep(request, before, reply, state, witness, continuation, next, createdEntry = createdEntry)
    }

    fun registrationParameters(result: LymTerm): List<LymTerm> {
        val entry = checkNotNull(linked)
        return parameters.take(4) + listOf(entry.sites, entry.admission, result)
    }

    /** Apply the constructor through the actual transition, leaving its continuation proof open. */
    fun registrationStep(step: CheckedMachineStep): LymTerm {
        val parameters = registrationParameters(step.continuation.resultType)
        return when (val request = step.request) {
            is HeapRequest.Create -> {
                val created = checkNotNull(step.createdEntry)
                applyConstant(registrationPreparationFamily.child("register"), payloadLevels, parameters + listOf(
                    created.key, request.site, request.capture, step.before.term, created.resolvedSite,
                    LymTerm.Const(trueIntro), step.next.function,
                ))
            }
            is HeapRequest.InstallGroup -> applyConstant(registrationPreparationFamily.child("publish"), payloadLevels,
                parameters + listOf(request.batch, step.before.term, step.reply, step.after.term, step.witness, step.next.function))
            else -> error("expected a checked entry registration step")
        }
    }

    private fun LinkedEntry.ruleParameters(): List<LymTerm> = parameters.take(3) + listOf(sites, admission)

    private fun checkInvocationResolver(): CheckedInvocationResolver {
        val (_, keyType, spec) = parameters
        val result = lccTerm { lam("A", type(rank)) { const(computation, rank)(system, scope.errorType, "A".v) } }
        val resolverLevels = registryLevels + rank.succ()
        val resolver = applyConstant(resolveBody, resolverLevels, listOf(system, keyType, spec, result))
        val registryType = applyConstant(registry, registryLevels, listOf(system, keyType, spec))
        val bodiesType = applyConstant(bodyFamily, listOf(rank, level(0), rank.succ()), listOf(keyType, spec, result))
        val signature = lccTerm {
            pi("A", type(rank)) { pi("B", pi("x", "A".v) { type(rank) }) {
                pi("reg", registryType) { pi("f", const(handle, level(0), rank, rank)(system, "A".v, "B".v)) {
                    pi("bodies", bodiesType) {
                        val valid = applyConstant(validFn, registryLevels,
                            listOf(system, keyType, spec, "reg".v, "A".v, "B".v, "f".v))
                        pi("valid", valid) { pi("arg", "A".v) {
                            const(computation, rank)(system, scope.errorType, "B".v("arg".v))
                        } }
                    }
                } }
            } }
        }
        kernel.checkTerm(context, resolver, signature)
        val record = scope.record(machineFamily)
        fun projection(field: String): LymTerm {
            val name = record.projectionNames[record.fieldNames.indexOf(field)]
            val accessor = name.child("\$accessor")
            val selected = if (kernel.environment.lookup(accessor) != null) accessor else name
            return applyConstant(selected, levels, parameters)
        }
        return CheckedInvocationResolver(resolver, projection("registry"), projection("bodies"))
    }

    fun enter(step: ComputationStep.Invoke, before: CheckedMachineState): CheckedInvocation {
        requireState(before)
        require(step.computation.scope === scope) { "call belongs to another checked computation" }
        val (_, keyType, spec) = parameters
        val resolver = invocationResolver
        val siteRegistry = LymTerm.App(resolver.registry, before.term)
        val rows = scope.field(siteRegistry, registry, "entries")
        val address = scope.field(step.callee, handle, "id")
        val rowType = applyConstant(closure, listOf(rank, level(0)), listOf(keyType, spec))
        val decision = applyConstant(listIndexDecision, payloadLevels, listOf(rowType, rows, address))
        val bound = kernel.whnf(context, decision).constantApplication()
        if (bound?.first?.name != inBounds || bound.second.size != 2) reject("call handle is not registered at this heap")

        val validityFields = listOf(system, keyType, spec, siteRegistry, step.argumentType, step.resultFamily, step.callee)
        val checkedBounds = applyConstant(scope.record(validFn).constructorName, registryLevels, validityFields + bound.second[1])
        val validity = scope.withReflexiveArgument(checkedBounds, "the registered call has a different signature")
        // The resolver's checked telescope consumes the operands of this checked Invoke, the
        // machine's actual registry and bodies, and the validity evidence established above.
        val arguments = listOf(step.argumentType, step.resultFamily, siteRegistry, step.callee, resolver.bodies, validity, step.argument)
        val body = CheckedComputation(scope, arguments.fold(resolver.function, LymTerm::App), step.computation.resultType)
        return CheckedInvocation(body, step, before, validity)
    }

    fun entryProposition(result: LymTerm, before: LymTerm, outcome: LymTerm, after: LymTerm): LymTerm? = linked?.let {
        applyConstant(entryRuns, payloadLevels, listOf(system, scope.errorType, result, it.term, it.admission, before, outcome, after))
    }

    fun requireState(state: CheckedMachineState) {
        require(state.scope === scope && (state is CheckedMachineState.Live) == (linked != null)) {
            "state belongs to another checked machine"
        }
    }

    companion object {
        fun heap(scope: ComputationScope, machine: LymTerm): ComputationMachine = ComputationMachine(scope, machine, null)

        fun linked(
            opened: OpenComputationDefinition, initial: LymTerm?, dataAccess: CheckedLinkedAccess? = null,
            normalExits: CheckedLinkedNormalExits? = null,
        ): ComputationExecution {
            val scope = opened.scope
            val entry = opened.term
            val result = opened.result
            val levels = listOf(scope.rank)
            val types = listOf(scope.system, scope.errorType)
            val table = scope.field(entry, linkedComputationFamily, "table")
            val stateType = applyConstant(entryState, levels, types + table)
            val state = initial?.also(scope::checkInput) ?: applyConstant(emptyEntryState, levels, types + table)
            scope.kernel.checkTerm(context, state, stateType)
            val machine = applyConstant(entryMachine, levels, types + table)
            val sites = applyConstant(tableSite, levels, types + table)
            val admission = applyConstant(entryRegistration, levels, types + table)
            val body = applyConstant(entryProgram, levels, types + listOf(result, entry, state))
            val computation = scope.computation(body, result)
            val before = CheckedMachineState.Live(state, CheckedHeap(scope, scope.field(state, liveState, "heap")))
            return ComputationExecution(computation, before,
                ComputationMachine(scope, machine, LinkedEntry(entry, table, stateType, sites, admission)), dataAccess, normalExits)
        }
    }

    private fun reject(message: String): Nothing = throw CoreKernelException("execution certificate: $message")
}

internal fun applyConstant(name: LName, levels: List<CoreLevel>, arguments: List<LymTerm>): LymTerm {
    val constant: LymTerm = LymTerm.Const(name, levels)
    return arguments.fold(constant, LymTerm::App)
}
