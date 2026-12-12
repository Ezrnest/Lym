package lymc.installation

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.signature.preludeName
import lymc.sir.EffectValuePacket
import lymc.sir.EffectValueRefinement
import lymc.sir.SirCase
import lymc.sir.SirValue
import lymc.sir.isUnitConstructor

internal val pureLoopRunner = preludeName("lym.program.loop.runCheckedWhileStep")

/** Source operands and control edges extracted from the corresponding Core encoding. */
internal data class CheckedPureLoop(
    val initial: List<SirValue>,
    val step: SirValue.Lambda,
    val header: List<SirValue.Let>,
    val guardBindings: List<SirValue.Let>,
    val guard: SirValue.Match,
    val guardArguments: List<SirValue>,
    val active: SirCase,
    val activeBody: SirValue,
    val stopped: SirCase,
    val stoppedBody: SirValue,
    val next: SirValue,
    val nextValues: List<SirValue>,
    val output: List<SirValue.Let>,
    val continuation: SirValue,
)

private val loopStep = LName("lym.program.control.LoopStep")
private val refinement = EffectValueRefinement.family
private val pair = EffectValuePacket.pair

/** Validate which constructs belong to the loop encoding. Ordinary SIR/Core checking checks the operands. */
internal fun checkPureLoopLayout(
    binding: SirValue.Let, packetSlot: Int, reject: (String) -> Nothing,
): CheckedPureLoop {
    val layout = checkNotNull(binding.loop)

    fun rejectLayout(reason: String): Nothing = reject("pure loop $reason")

    fun constructor(value: SirValue, family: LName, name: String, fields: Int): List<SirValue> {
        val result = value as? SirValue.Constructor
        if (result == null || result.family != family || result.name != family.child(name) ||
            result.fields.size != fields) rejectLayout("needs the canonical '${family.child(name)}' constructor")
        return result.fields
    }

    fun refined(value: SirValue): SirValue {
        val (data, proof) = constructor(value, refinement, "intro", 2)
        if (proof !is SirValue.Proof) rejectLayout("refinement needs an erased proof")
        return data
    }

    fun stateFields(value: SirValue): List<SirValue> = buildList {
        var state = if (layout.invariant) refined(value) else value
        if (layout.carried == 0) {
            if (!state.isUnitConstructor()) rejectLayout("empty state needs Unit")
        } else {
            repeat(layout.carried - 1) {
                val (first, rest) = constructor(state, pair, "intro", 2)
                add(first as? SirValue.Local ?: rejectLayout("state field needs an evaluated local"))
                state = rest
            }
            add(state as? SirValue.Local ?: rejectLayout("state field needs an evaluated local"))
        }
    }

    fun bindings(body: SirValue, count: Int): Pair<List<SirValue.Let>, SirValue> {
        var rest = body
        val prefix = buildList {
            repeat(count) {
                val current = rest as? SirValue.Let ?: rejectLayout("is missing a local binding")
                add(current)
                rest = current.body
            }
        }
        return prefix to rest
    }

    fun receiver(value: SirValue, family: LName, field: String): SirValue {
        val projection = value as? SirValue.Projection
        if (projection == null || projection.field.family != family ||
            projection.field.projection != family.child(field)) rejectLayout("changes an ordered state projection")
        return projection.receiver
    }

    fun projections(fields: List<SirValue.Let>, output: Boolean) {
        for ((index, field) in fields.withIndex()) {
            if (field.loop != null) rejectLayout("changes a generated state binding")
            var value = field.initializer
            if (index != fields.lastIndex) value = receiver(value, pair, "first")
            repeat(index) { value = receiver(value, pair, "second") }
            if (layout.invariant) value = receiver(value, refinement, "value")
            if (output) value = receiver(value, refinement, "value")
            if (value != SirValue.Local(packetSlot)) rejectLayout("projects a different state")
        }
    }

    val call = binding.initializer as? SirValue.Call ?: rejectLayout("expects a checked runner call")
    if (call.name != pureLoopRunner || call.arguments.size != 3 || call.arguments[0] !is SirValue.Ghost) {
        rejectLayout("expects its registered runner and erased measure")
    }
    val step = call.arguments[1] as? SirValue.Lambda ?: rejectLayout("expects an inline step function")
    if (step.binders.size != 1) rejectLayout("step needs one state binder")
    val initial = stateFields(call.arguments[2])
    val (header, afterHeader) = bindings(step.body, layout.carried)
    projections(header, output = false)
    val (guards, afterGuards) = bindings(afterHeader, layout.guardBindings)
    val application = afterGuards as? SirValue.Apply
    val guard = (application?.function ?: afterGuards) as? SirValue.Match
        ?: rejectLayout("expects a conditional guard")
    val guardArguments = application?.arguments.orEmpty()
    if (guardArguments.any {
            it !is SirValue.Local && it !is SirValue.IndexUse && it !is SirValue.TypeValue && it !is SirValue.Proof
        }) rejectLayout("guard may only forward evaluated bindings or erased arguments")
    val (trueName, falseName) = when (guard.family) {
        CorePrelude.BOOL -> {
            if (guardArguments.lastOrNull() !is SirValue.Proof) rejectLayout("Bool guard needs an erased equation")
            "true" to "false"
        }
        decisionFamily -> "isTrue" to "isFalse"
        else -> rejectLayout("guard needs Bool or Decidable")
    }
    val active = guard.cases.singleOrNull { it.constructor == guard.family.child(trueName) }
        ?: rejectLayout("guard needs one active branch")
    val stopped = guard.cases.singleOrNull { it.constructor == guard.family.child(falseName) }
        ?: rejectLayout("guard needs one stopped branch")
    if (guard.cases.size != 2) rejectLayout("guard has an unexpected branch")

    fun body(case: SirCase): SirValue {
        if (guardArguments.isEmpty()) return case.body
        val lambda = case.body as? SirValue.Lambda ?: rejectLayout("guard case must bind forwarded arguments")
        if (lambda.binders.size != guardArguments.size) rejectLayout("guard case changes its forwarded argument order")
        return lambda.body
    }

    val activeBody = body(active)
    val stoppedBody = body(stopped)
    val exitValue = constructor(stoppedBody, loopStep, "exit", 1).single()
    if (refined(exitValue) != SirValue.Local(packetSlot)) rejectLayout("exit changes the current state")

    var next = activeBody
    while (next is SirValue.Let) next = next.body
    val nextValue = constructor(next, loopStep, "next", 1).single()
    val nextValues = stateFields(refined(nextValue))
    val (output, continuation) = bindings(binding.body, layout.carried)
    projections(output, output = true)
    return CheckedPureLoop(initial, step, header, guards, guard, guardArguments, active, activeBody, stopped,
        stoppedBody, next, nextValues, output, continuation)
}
