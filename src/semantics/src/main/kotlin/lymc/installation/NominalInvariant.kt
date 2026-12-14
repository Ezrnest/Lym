package lymc.installation

import java.util.IdentityHashMap
import lymc.core.CoreKernelException
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCore
import lymc.sir.EffectRequirement
import lymc.sir.NominalObservation
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirHeapObservation
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapPredicate
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit
import lymc.sir.SirProofHeapInput
import lymc.sir.SirProofHeapObservation
import lymc.sir.SirValue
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

/** Find places at which a receiver with outstanding writes could become
 * observable. Each branch starts with its actual incoming obligations. The
 * handler and cleanup see all writes from the protected region. A back edge
 * can carry any write in the iteration, even to its first call. */
internal class InvariantReentry private constructor(
    private val owner: CheckedNominalClass, private val receiver: SirValue.Local,
) {
    private val sites = IdentityHashMap<SirEffectTerminator, Set<NominalObservation>>()
    private val fields = owner.invariants.flatMap { property ->
        property.inputs.map { index -> owner.constructor.parameters[index].spelling to property }
    }.groupBy({ it.first }, { it.second })

    fun obligations(site: SirEffectTerminator, scopeSize: Int): List<Pair<String, SirHeapPredicate>> {
        val affected = sites[site] ?: return emptyList()
        val added = scopeSize - EffectCore.ambientBinders - owner.typeParameters.size
        return affected.map { property ->
            val inputs = property.inputs.map { index ->
                val field = SirHeapProjection.Field(owner.observationName(index))
                SirProofHeapInput.Reached(SirProofHeapObservation(receiver, field))
            }
            property.spelling to SirHeapPredicate(inputs, property.body.weaken(added, under = inputs.size))
        }
    }

    private fun written(step: SirEffectTerminator): List<NominalObservation> {
        if (step !is SirEffectTerminator.WriteField || step.field.owner != owner.name) return emptyList()
        val affected = fields[step.field.spelling] ?: return emptyList()
        if (step.receiver != receiver) {
            throw CoreKernelException("class invariant of '${owner.name}' only authorizes writes on the current receiver")
        }
        return affected
    }

    private fun scan(blocks: List<SirEffectBlock>, incoming: Set<NominalObservation>): Set<NominalObservation> {
        var open = incoming
        for (block in blocks) {
            val step = block.end
            val observe = when (step) {
                is SirEffectTerminator.Invocation, is SirEffectTerminator.InvokeCallback -> true
                is SirEffectTerminator.ReadField -> step.observation != null
                is SirEffectTerminator.WriteField -> step.receiver != receiver
                is SirEffectTerminator.WriteArraySlot, is SirEffectTerminator.WriteIndexedSlot -> true
                else -> false
            }
            if (observe && open.isNotEmpty()) sites[step] = sites[step].orEmpty() + open
            open = when (step) {
                is SirEffectTerminator.WriteField -> open + written(step)
                is SirEffectTerminator.Selection -> scan(step.whenTrue.blocks, open) + scan(step.whenFalse.blocks, open)
                is SirEffectTerminator.Match -> step.cases.fold(open) { union, case -> union + scan(case.region.blocks, open) }
                is SirEffectTerminator.Handling -> scan(step.handler.blocks, scan(step.protected.blocks, open))
                is SirEffectTerminator.Cleanup -> scan(step.cleanup.blocks, scan(step.protected.blocks, open))
                is SirEffectTerminator.MatchException -> scan(step.matched.blocks, open) + scan(step.unmatched.blocks, open)
                is SirEffectTerminator.UpcastException -> scan(step.body.blocks, open)
                is SirEffectTerminator.Loop -> {
                    val body = step.iteration.blocks
                    scan(body, open + effectTerminators(body).flatMap(::written))
                }
                else -> open
            }
        }
        return open
    }

    companion object {
        fun plan(owner: CheckedNominalClass?, sir: SirEffectFunction): InvariantReentry? {
            if (owner == null || owner.invariants.isEmpty()) return null
            val plan = InvariantReentry(owner, SirValue.Local(sir.firstValueSlot))
            plan.scan(sir.blocks, emptySet())
            return plan.takeIf { it.sites.isNotEmpty() }
        }
    }
}
