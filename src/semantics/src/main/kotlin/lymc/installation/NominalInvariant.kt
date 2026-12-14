package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectRequirement
import lymc.sir.NominalObservation
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirHeapObservation
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit
import lymc.sir.effectTerminators

/** A constructor proves every condition about the actual argument values
 * before allocation. Only the anonymous premises, never the private names,
 * are part of the call packet. Public premises precede private ones. */
internal fun CheckedNominalClass.initializationRequirements(): List<EffectRequirement> {
    val arity = constructor.parameters.size
    return invariants.mapIndexed { prior, property ->
        val actual = property.inputs.map { index -> bound(arity + prior - 1 - index) }
        EffectRequirement(null, property.body.instantiateArguments(actual, arity + prior))
    }
}

private fun CheckedNominalClass.fieldsAt(
    property: NominalObservation, receiver: SirHeapReceiver, phase: SirHeapPhase,
): List<SirHeapObservation> = property.inputs.map { index ->
    SirHeapObservation(phase, receiver, SirHeapProjection.Field(observationName(index)))
}

internal fun CheckedNominalClass.initializationPosts(arguments: EffectArgumentTelescope): List<SirHeapPost> =
    invariants.filterNot { it.privateToOwner }.map { property ->
        val fields = fieldsAt(property, SirHeapReceiver.Result, SirHeapPhase.EXIT)
        SirHeapPost(fields, property.body.weaken(arguments.workerDomains.size + 1, under = fields.size))
    }

internal data class InvariantPost(val property: NominalObservation, val claim: SirHeapPost)

/** Rebuild the preservation obligations during installation, including
 * replay. A method never obtains a free assumption about the incoming heap.
 * Each law relates its own entrance and exit on the same receiver. */
internal fun CheckedNominalClass.invariantPosts(sir: SirEffectFunction, noThrow: Boolean): List<InvariantPost> {
    if (invariants.isEmpty()) return emptyList()
    val protected = invariants.flatMap { it.inputs }.mapTo(hashSetOf()) { constructor.parameters[it].spelling }
    val steps = effectTerminators(sir.blocks).toList()
    var open = false
    val hasLoop = steps.any { it is SirEffectTerminator.Loop }
    val changed = steps.filterIsInstance<SirEffectTerminator.WriteField>().filter {
        it.field.owner == name && it.field.spelling in protected
    }.toSet()
    for (step in steps) {
        if (step is SirEffectTerminator.WriteField && step in changed) {
            if (step.receiver.index != sir.firstValueSlot) {
                throw CoreKernelException("class invariant of '$name' only authorizes writes on the current receiver")
            }
            open = true
        }
        if ((open || hasLoop && changed.isNotEmpty()) &&
            (step is SirEffectTerminator.Invocation || step is SirEffectTerminator.InvokeCallback)) {
            throw CoreKernelException("call in '${sir.name}' may observe an open class invariant of '$name'")
        }
    }

    val receiver = SirHeapReceiver.Parameter(0)
    val exits = if (noThrow) listOf(SirPostExit.RETURNED) else SirPostExit.entries
    val prefix = sir.arguments.typeParameters.size - typeParameters.size + sir.arguments.workerDomains.size + 1
    return invariants.flatMap { property ->
        val entry = fieldsAt(property, receiver, SirHeapPhase.ENTRY)
        val exit = fieldsAt(property, receiver, SirHeapPhase.EXIT)
        val before = property.body.weaken(prefix, under = entry.size).weaken(exit.size)
        val after = property.body.weaken(prefix + entry.size, under = exit.size)
        val preservation = LymTerm.Pi(before, after.weaken(1))
        exits.map { InvariantPost(property, SirHeapPost(entry + exit, preservation, it)) }
    }
}
