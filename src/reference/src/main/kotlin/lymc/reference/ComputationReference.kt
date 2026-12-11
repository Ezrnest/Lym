package lymc.reference

import lymc.core.CoreKernelException
import lymc.core.LymTerm
import lymc.installation.CheckedComputation
import lymc.installation.CheckedContinuation
import lymc.installation.CheckedHeap
import lymc.installation.CheckedHeapStep
import lymc.installation.CheckedComputationPrefix
import lymc.installation.CheckedRegistrationPreparation
import lymc.installation.CheckedComputationRun
import lymc.installation.CheckedMachineState
import lymc.installation.CheckedMachineStep
import lymc.installation.CheckedComputationValue
import lymc.installation.ComputationStep
import lymc.installation.HeapRequest
import lymc.installation.ComputationExecution

/** Progress, requests, checked atomic transitions and exits of the reference driver. */
sealed interface ComputationObservation {
    data class AwaitingReply(val request: HeapRequest) : ComputationObservation
    data class HeapTransition(val step: CheckedHeapStep) : ComputationObservation
    data class StateTransition(val step: CheckedMachineStep) : ComputationObservation
    data class Returned(val value: LymTerm) : ComputationObservation
    data class Raised(val error: LymTerm) : ComputationObservation
    data object Yielded : ComputationObservation
}

/** Drive one installed computation using its checked machine or caller replies. */
class ComputationReference private constructor(
    initial: CheckedComputation,
    initialState: CheckedMachineState?,
    private val machine: ComputationExecution?,
) {
    constructor(initial: CheckedComputation) : this(initial, null, null)
    constructor(initial: CheckedComputation, initialHeap: LymTerm) : this(initial, initial.heap(initialHeap).state(), null)
    constructor(initial: CheckedComputation, initialHeap: LymTerm, machine: LymTerm) :
        this(initial.runProof(initial.heap(initialHeap), machine))
    constructor(run: ComputationExecution) : this(run.initial, run.before, run)

    private sealed interface Frame {
        data class Bind(val next: CheckedContinuation) : Frame
        data class Handle(val handler: CheckedContinuation) : Frame
    }

    private class Exit(val value: CheckedComputationValue, val raised: Boolean)

    private val trace = machine?.trace()
    private var current = initial
    private val frames = ArrayDeque<Frame>()
    private var pending: ComputationStep.Perform? = null
    // Keep an observed exit until its stack transfer or final certification succeeds.
    private var yielded: Exit? = null
    private var finished: ComputationObservation? = null
    var state: CheckedMachineState? = initialState
        private set
    val heap: CheckedHeap? get() = state?.heap
    var certificate: CheckedComputationRun? = null
        private set

    /** Certify the observed prefix when running with a checked machine. */
    fun prefix(): CheckedComputationPrefix? = trace?.prefix()

    /** Certify an earlier prefix by its number of machine steps. */
    fun prefix(steps: Int): CheckedComputationPrefix? = trace?.prefix(steps)

    /** Certify the observed entry registration prefix before the first other machine step. */
    fun registrationPreparation(): CheckedRegistrationPreparation? = trace?.registrationPreparation()

    /** Observe up to [maxSteps] Core constructor steps, including any heap transition or exit. */
    fun advance(maxSteps: Int): ComputationObservation {
        require(maxSteps > 0) { "a reference observation needs a positive step budget" }
        finished?.let { return it }
        pending?.let { return ComputationObservation.AwaitingReply(it.request) }
        val exit = yielded
        if (exit != null) completeExit(exit)?.let { return it }
        repeat(maxSteps) {
            when (val step = current.step()) {
                is ComputationStep.Bind -> {
                    trace?.bind(step)
                    frames.addLast(Frame.Bind(step.next))
                    current = step.first
                }
                is ComputationStep.Handle -> {
                    trace?.handle(step)
                    frames.addLast(Frame.Handle(step.handler))
                    current = step.first
                }
                is ComputationStep.Perform -> {
                    state?.let { before ->
                        if (machine != null) {
                            val transition = machine.step(step, before)
                            checkNotNull(trace).perform(transition)
                            current = transition.continuation
                            state = transition.after
                            return transition.directHeapStep?.let { ComputationObservation.HeapTransition(it) }
                                ?: ComputationObservation.StateTransition(transition)
                        }
                        val transition = step.stepHeap(before.heap)
                        current = transition.continuation
                        state = transition.after.state()
                        return ComputationObservation.HeapTransition(transition)
                    }
                    pending = step
                    return ComputationObservation.AwaitingReply(step.request)
                }
                is ComputationStep.Invoke -> {
                    val assembly = machine ?: throw CoreKernelException("an invocation needs a checked reference machine")
                    val call = assembly.enter(step, checkNotNull(state))
                    checkNotNull(trace).invoke(call)
                    current = call.body
                }
                is ComputationStep.Done -> transfer(step.value, raised = false)?.let { return it }
                is ComputationStep.Raise -> transfer(step.error, raised = true)?.let { return it }
            }
        }
        return ComputationObservation.Yielded
    }

    /** Supply a typed response to the pending request. A rejected response leaves the request pending. */
    fun reply(value: LymTerm) {
        val request = checkNotNull(pending) { "there is no pending heap request" }
        current = request.reply(value)
        pending = null
    }

    private fun transfer(value: CheckedComputationValue, raised: Boolean): ComputationObservation? {
        trace?.terminal(value, raised)
        val exit = Exit(value, raised)
        yielded = exit
        return completeExit(exit)
    }

    private fun completeExit(exit: Exit): ComputationObservation? {
        while (frames.isNotEmpty()) {
            val next = when (val frame = frames.last()) {
                is Frame.Bind -> if (exit.raised) {
                    trace?.unwind()
                    null
                } else {
                    frame.next.resume(exit.value).also { trace?.resume(it) }
                }
                is Frame.Handle -> if (exit.raised) {
                    frame.handler.resume(exit.value).also { trace?.catchError(it) }
                } else {
                    trace?.pass()
                    null
                }
            }
            frames.removeLast()
            if (next != null) {
                current = next
                yielded = null
                return null
            }
        }
        certificate = trace?.finish(checkNotNull(state), exit.value, exit.raised)
        val result = if (exit.raised) ComputationObservation.Raised(exit.value.term) else ComputationObservation.Returned(exit.value.term)
        finished = result
        yielded = null
        return result
    }
}
