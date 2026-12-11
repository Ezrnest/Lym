package lymc.installation

import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.termDependencies
import lymc.core.trustedAxiomsOf
import lymc.sir.SirFieldPost
import java.math.BigInteger

/** A kernel-checked execution judgment for the exact computation, machine and states. */
class CheckedComputationRun internal constructor(
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
)

/** A kernel-checked small-step prefix up to the exact observed machine state. */
class CheckedComputationPrefix internal constructor(
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
    val steps: Int,
    val after: CheckedMachineState,
)

/** The exact leading registration steps and their resulting computation and state. */
class CheckedRegistrationPreparation internal constructor(
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
    val steps: Int,
    val continuation: CheckedComputation,
    val after: CheckedMachineState,
)

/** Access of the actual linked entry, conditional on its entry heap observations. */
class CheckedLinkedAccess internal constructor(
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
)

/** Normal exits of all completed runs of the actual linked entry. */
class CheckedLinkedNormalExits internal constructor(
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
)

/**
 * The linked entry's request law permits name creation. Its proof admits the
 * generated registrations and requires the strict request-free law at the source worker.
 */
class CheckedLinkedPurity internal constructor(
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
)

/** A field postcondition instantiated in the exact deployed code image. */
class CheckedLinkedFieldPostcondition internal constructor(
    val claim: SirFieldPost,
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
)

private val semantics = LName("lym.program.semantics")
private val runs = semantics.child("Runs")
private val cursorFamily = semantics.child("Cursor")
private val stackType = semantics.child("Stack")
private val stepFamily = semantics.child("Step")
private val prefixFamily = semantics.child("Prefix")
private val prefixCompletion = semantics.child("prefixCompletion")
private val exists = LName("lym.logic.Exists")
private val exit = LName("lym.program.computation.Exit")
private val natType = LymTerm.Const(CorePrelude.NAT)
private val context = CoreContext.empty

/** Observe operational witnesses with the exact installed machine, then assemble certificates from them. */
class ComputationExecution internal constructor(
    val initial: CheckedComputation,
    val before: CheckedMachineState,
    private val machine: ComputationMachine,
    val dataAccess: CheckedLinkedAccess? = null,
    val normalExits: CheckedLinkedNormalExits? = null,
) {
    fun step(perform: ComputationStep.Perform, before: CheckedMachineState): CheckedMachineStep = machine.step(perform, before)

    fun enter(step: ComputationStep.Invoke, before: CheckedMachineState): CheckedInvocation = machine.enter(step, before)

    fun trace(): ComputationTrace = ComputationTrace(initial, before, machine)
}

/** Collect observed edges in order. Only [prefix] and [finish] issue checked certificates. */
class ComputationTrace internal constructor(
    private val initial: CheckedComputation,
    private val before: CheckedMachineState,
    private val machine: ComputationMachine,
) {
    private sealed interface Position {
        val type: LymTerm

        data class Active(val computation: CheckedComputation) : Position {
            override val type get() = computation.resultType
        }

        data class Yielded(override val type: LymTerm, val value: CheckedComputationValue, val raised: Boolean) : Position
    }

    private sealed interface Frame {
        val rest: LymTerm
        val result: LymTerm

        data class Bind(val next: CheckedContinuation, override val rest: LymTerm, override val result: LymTerm) : Frame
        data class Handle(val handler: CheckedContinuation, override val rest: LymTerm, override val result: LymTerm) : Frame
    }

    private class Edge(val proof: LymTerm, val cursor: LymTerm, val state: CheckedMachineState, val registration: CheckedMachineStep?)
    private data class PrefixWitness(val proof: LymTerm, val length: LymTerm)

    private val scope = machine.scope
    private val payloadLevels = listOf(scope.rank)
    private val cursorParameters = listOf(scope.system, scope.errorType, machine.parameters[4], initial.resultType)
    private val stackParameters = listOf(scope.system, scope.errorType, initial.resultType)
    private val judgmentParameters = machine.parameters + initial.resultType
    private val prefixJudgment = applyConstant(prefixFamily, machine.levels, judgmentParameters)
    private val advancePrefix = applyConstant(prefixFamily.child("advance"), machine.levels, judgmentParameters)
    private val stepRules = mutableMapOf<String, LymTerm>()
    private var position: Position = Position.Active(initial)
    private var stack = applyConstant(stackType.child("empty"), payloadLevels, stackParameters)
    private val firstCursor = cursorAt(position, stack, before)
    private var state = before
    private val edges = mutableListOf<Edge>()
    private val frames = ArrayDeque<Frame>()

    fun bind(step: ComputationStep.Bind) {
        val result = active().resultType
        require(step.first.scope === scope && step.next.scope === scope) { "bind operands belong to another execution trace" }
        val saved = Frame.Bind(step.next, stack, result)
        val nextStack = applyConstant(stackType.child("bind"), payloadLevels,
            stackParameters + listOf(step.first.resultType, result, step.next.function, stack))
        val proof = rule("bind", step.first.resultType, result, step.first.term, step.next.function, stack, state.term)
        record(proof, Position.Active(step.first), nextStack)
        frames.addLast(saved)
    }

    fun handle(step: ComputationStep.Handle) {
        val result = active().resultType
        require(step.first.scope === scope && step.handler.scope === scope) { "handler operands belong to another execution trace" }
        val saved = Frame.Handle(step.handler, stack, result)
        val nextStack = applyConstant(stackType.child("handle"), payloadLevels,
            stackParameters + listOf(result, step.handler.function, stack))
        val proof = rule("handle", result, step.first.term, step.handler.function, stack, state.term)
        record(proof, Position.Active(step.first), nextStack)
        frames.addLast(saved)
    }

    fun perform(step: CheckedMachineStep) {
        val result = active().resultType
        require(step.before === state && step.next.scope === scope) { "request transition starts outside this execution trace" }
        machine.requireState(step.after)
        val proof = rule("perform", step.request.replyType, result, step.request.term, step.next.function, stack,
            state.term, step.reply, step.after.term, step.witness)
        val registration = step.takeIf {
            (edges.isEmpty() || edges.last().registration != null) &&
                (step.request is HeapRequest.Create || step.request is HeapRequest.InstallGroup)
        }
        record(proof, Position.Active(step.continuation), nextState = step.after, registration = registration)
    }

    fun invoke(call: CheckedInvocation) {
        val step = call.step
        require(call.before === state && step.computation === active()) { "call starts outside this execution trace" }
        val proof = rule("invoke", step.argumentType, step.resultFamily, step.callee, step.argument, stack, state.term,
            call.validity)
        record(proof, Position.Active(call.body))
    }

    fun terminal(value: CheckedComputationValue, raised: Boolean) {
        val result = active().resultType
        require(value.scope === scope) { "terminal value belongs to another execution trace" }
        val proof = rule(if (raised) "raise" else "done", result, value.term, stack, state.term)
        record(proof, Position.Yielded(result, value, raised))
    }

    fun resume(next: CheckedComputation) {
        val yielded = yielded(raised = false)
        val frame = frames.lastOrNull() as? Frame.Bind ?: error("resuming a computation requires a bind frame")
        require(next.scope === scope) { "bind continuation belongs to another execution trace" }
        val proof = rule("resume", yielded.type, frame.result, yielded.value.term, frame.next.function, frame.rest, state.term)
        record(proof, Position.Active(next), frame.rest)
        frames.removeLast()
    }

    fun unwind() {
        val yielded = yielded(raised = true)
        val frame = frames.lastOrNull() as? Frame.Bind ?: error("unwinding a computation requires a bind frame")
        val proof = rule("unwind", yielded.type, frame.result, yielded.value.term, frame.next.function, frame.rest, state.term)
        record(proof, yielded.copy(type = frame.result), frame.rest)
        frames.removeLast()
    }

    fun pass() {
        val yielded = yielded(raised = false)
        val frame = frames.lastOrNull() as? Frame.Handle ?: error("passing a result through a handler requires a handler frame")
        val proof = rule("pass", frame.result, yielded.value.term, frame.handler.function, frame.rest, state.term)
        record(proof, yielded.copy(type = frame.result), frame.rest)
        frames.removeLast()
    }

    fun catchError(next: CheckedComputation) {
        val yielded = yielded(raised = true)
        val frame = frames.lastOrNull() as? Frame.Handle ?: error("catching an exception requires a handler frame")
        require(next.scope === scope) { "error continuation belongs to another execution trace" }
        val proof = rule("catchError", frame.result, yielded.value.term, frame.handler.function, frame.rest, state.term)
        record(proof, Position.Active(next), frame.rest)
        frames.removeLast()
    }

    fun prefix(): CheckedComputationPrefix = prefix(edges.size)

    fun prefix(steps: Int): CheckedComputationPrefix {
        require(steps in 0..edges.size) { "execution prefix length must be within the observed trace" }
        val last = edges.getOrNull(steps - 1)
        val end = last?.cursor ?: firstCursor
        val proposition = prefixType(length(steps), end)
        val witness = prefixProof(steps, end)
        val axioms = verify(proposition, witness.proof, if (steps > 0) advancePrefix else null)
        return CheckedComputationPrefix(proposition, witness.proof, axioms, steps, last?.state ?: before)
    }

    /** Certify the current nonempty prefix while it still consists only of entry registrations. */
    fun registrationPreparation(): CheckedRegistrationPreparation? {
        if (edges.lastOrNull()?.registration == null) return null
        val continuation = active()
        val parameters = machine.registrationParameters(initial.resultType)
        val endpoint = listOf(continuation.term, state.term)
        val proposition = applyConstant(registrationPreparationFamily, payloadLevels, parameters +
            listOf(initial.term, before.term, length(edges.size)) + endpoint)
        var proof = applyConstant(registrationPreparationFamily.child("complete"), payloadLevels, parameters + endpoint)
        for (index in edges.lastIndex downTo 0) {
            val registration = machine.registrationStep(checkNotNull(edges[index].registration))
            proof = (listOf(length(edges.lastIndex - index)) + endpoint + proof).fold(registration, LymTerm::App)
        }
        return CheckedRegistrationPreparation(proposition, proof, verify(proposition, proof), edges.size, continuation, state)
    }

    fun finish(state: CheckedMachineState, value: CheckedComputationValue, raised: Boolean): CheckedComputationRun {
        require(state === this.state && value.scope === scope && frames.isEmpty()) {
            "completion must cover the observed exit with an empty continuation stack"
        }
        yielded(raised)
        val count = edges.size
        val end = edges.last().cursor
        val trace = prefixProof(count, end)
        val predicate = LymTerm.Lam("steps", natType, prefixType(bound(0), end))
        val witnessConstructor = checkNotNull(scope.kernel.environment.lookupInductive(exists)).constructors.single().name
        val reaches = applyConstant(witnessConstructor, listOf(level(1)), listOf(natType, predicate, trace.length, trace.proof))
        val result = initial.resultType
        val outcome = outcome(result, value.term, raised)
        val execution = listOf(result, initial.term, before.term, outcome, state.term)
        val proof = applyConstant(prefixCompletion, machine.levels, machine.parameters + execution + reaches)
        val proposition = machine.entryProposition(result, before.term, outcome, state.term)
            ?: applyConstant(runs, machine.levels, machine.parameters + execution)
        return CheckedComputationRun(proposition, proof, verify(proposition, proof, advancePrefix))
    }

    private fun active(): CheckedComputation = (position as? Position.Active)?.computation
        ?: error("execution trace expects an active computation")

    private fun yielded(raised: Boolean): Position.Yielded = (position as? Position.Yielded)?.takeIf { it.raised == raised }
        ?: error("execution trace expects a matching yielded exit")

    private fun record(
        proof: LymTerm, next: Position, nextStack: LymTerm = stack, nextState: CheckedMachineState = state,
        registration: CheckedMachineStep? = null,
    ) {
        val end = cursorAt(next, nextStack, nextState)
        edges.add(Edge(proof, end, nextState, registration))
        position = next
        stack = nextStack
        state = nextState
    }

    private fun cursorAt(position: Position, stack: LymTerm, state: CheckedMachineState): LymTerm = when (position) {
        is Position.Active -> applyConstant(cursorFamily.child("active"), machine.levels,
            cursorParameters + listOf(position.type, position.computation.term, stack, state.term))
        is Position.Yielded -> applyConstant(cursorFamily.child("yielded"), machine.levels,
            cursorParameters + listOf(position.type, outcome(position.type, position.value.term, position.raised), stack,
                state.term))
    }

    private fun outcome(type: LymTerm, value: LymTerm, raised: Boolean): LymTerm =
        applyConstant(exit.child(if (raised) "failed" else "ok"), payloadLevels, listOf(scope.errorType, type, value))

    private fun rule(name: String, vararg fields: LymTerm): LymTerm =
        fields.fold(stepRules.getOrPut(name) { applyConstant(stepFamily.child(name), machine.levels, judgmentParameters) }, LymTerm::App)

    private fun prefixType(length: LymTerm, end: LymTerm): LymTerm =
        listOf(firstCursor, length, end).fold(prefixJudgment, LymTerm::App)

    private fun prefixProof(steps: Int, end: LymTerm): PrefixWitness {
        var proof = applyConstant(prefixFamily.child("empty"), machine.levels, judgmentParameters + end)
        var tailLength: LymTerm = LymTerm.Const(CorePrelude.NAT.child("Zero"))
        val successor = LymTerm.Const(CorePrelude.NAT.child("Succ"))
        for (index in steps - 1 downTo 0) {
            val start = edges.getOrNull(index - 1)?.cursor ?: firstCursor
            val edge = edges[index]
            // Use the tail constructor's own length index at this boundary. Only callers
            // requesting a numeric prefix need conversion to a compact natural literal.
            proof = listOf(start, edge.cursor, end, tailLength, edge.proof, proof).fold(advancePrefix, LymTerm::App)
            tailLength = LymTerm.App(successor, tailLength)
        }
        return PrefixWitness(proof, tailLength)
    }

    private fun length(steps: Int): LymTerm = CorePrelude.natLiteral(BigInteger.valueOf(steps.toLong()))

    private fun verify(proposition: LymTerm, proof: LymTerm, sharedPrefix: LymTerm? = null): Set<LName> {
        val checker = scope.kernel.copy()
        if (sharedPrefix != null) checker.infer(context, sharedPrefix)
        checker.checkTerm(context, proof, proposition)
        return checker.environment.trustedAxiomsOf(termDependencies(proposition, proof))
    }
}
