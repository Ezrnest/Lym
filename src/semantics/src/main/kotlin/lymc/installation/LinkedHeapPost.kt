package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.sir.EffectCallPacketArguments
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit

internal data class HeapPostObjects(val context: CoreContext, val objects: Map<Int, CompletionObject>)

internal data class HeapPostResult(val type: LymTerm, val shape: CompletionObjectShape)

internal sealed interface HeapPostObservation {
    fun map(transform: (LymTerm) -> LymTerm): HeapPostObservation
    fun atExitValue(value: LymTerm): HeapObservationValue

    data class Fixed(val observation: HeapObservationValue) : HeapPostObservation {
        override fun map(transform: (LymTerm) -> LymTerm): HeapPostObservation = Fixed(observation.map(transform))
        override fun atExitValue(value: LymTerm): HeapObservationValue = observation
    }

    /** The reader's terms are under one binder for the actual normal result. */
    data class Result(val type: LymTerm, val reader: HeapObservationReader) : HeapPostObservation {
        override fun map(transform: (LymTerm) -> LymTerm): HeapPostObservation = Result(transform(type), reader.map { term ->
            (transform(LymTerm.Lam(type, term)) as LymTerm.Lam).body
        })

        override fun atExitValue(value: LymTerm): HeapObservationValue =
            HeapObservationValue.Reached(reader.map { it.instantiateArguments(listOf(value)) })
    }
}

/** The payload binder comes from the actual exit selected by this contract. */
internal class ReachedHeapPostcondition(
    val exit: SirPostExit,
    private val proposition: LymTerm, private val inputs: List<LymTerm>, private val observations: List<HeapPostObservation>,
) {
    fun map(transform: (LymTerm) -> LymTerm): ReachedHeapPostcondition =
        ReachedHeapPostcondition(exit, proposition, inputs.map(transform), observations.map { it.map(transform) })

    fun atExitValue(value: LymTerm): HeapStatePredicate =
        HeapStatePredicate(proposition, inputs + value, observations.map { it.atExitValue(value) })

    fun reachedFields(): List<HeapObservationReader> =
        observations.filterIsInstance<HeapPostObservation.Fixed>()
            .mapNotNull { (it.observation as? HeapObservationValue.Reached)?.reader }
            .filter { it.nominalField != null }
}

/** Use the authored value order for the position and description premises of a heap contract. */
internal fun openHeapPostObjects(
    scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm, places: Map<Int, CompletionObjectPlace>,
): HeapPostObjects {
    val ordered = places.entries.sortedBy { it.key }
    var context = scope
    for ((_, place) in ordered) {
        val extra = context.size - scope.size
        val current = place.map { it.weaken(extra) }
        val system = world.weaken(extra)
        val before = heap.weaken(extra)
        context = context.extend("position", current.positionType(system, rank, before))
            .extend("declared", current.descriptionType(system, rank, before).weaken(1))
    }
    val extra = context.size - scope.size
    val objects = ordered.mapIndexed { index, (parameter, place) ->
        val later = (ordered.lastIndex - index) * 2
        parameter to CompletionObject(place.map { it.weaken(extra) }, bound(later + 1), bound(later))
    }.toMap()
    return HeapPostObjects(context, objects)
}

/** Specialize an installed heap contract with the logical packet and the current object admissions. */
internal fun reachedHeapPost(
    kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, beforeHeap: LymTerm,
    arguments: EffectCallPacketArguments, objects: Map<Int, CompletionObject>, claim: SirHeapPost, layouts: HeapObservationLayouts,
    result: HeapPostResult?,
): ReachedHeapPostcondition {
    val readers = mutableMapOf<Pair<Int, SirHeapProjection>, HeapObservationReader>()
    val observations = claim.observations.map { observation ->
        when (val receiver = observation.receiver) {
            is SirHeapReceiver.Parameter -> {
                val at = objects[receiver.index]
                    ?: throw CoreKernelException("heap postcondition needs a witnessed allocation for its observation")
                val reader = readers.getOrPut(receiver.index to observation.projection) {
                    val actual = arguments.values.getOrNull(receiver.index)
                        ?: throw CoreKernelException("heap postcondition has no actual argument for its observation")
                    heapObservationReader(kernel, scope, world, rank, actual, at.place, observation.projection, layouts)
                }
                HeapPostObservation.Fixed(when (observation.phase) {
                    SirHeapPhase.ENTRY -> HeapObservationValue.Saved(reader.observe(rank, beforeHeap, at.position))
                    SirHeapPhase.EXIT -> HeapObservationValue.Reached(reader)
                })
            }
            SirHeapReceiver.Result -> {
                val returned = result ?: throw CoreKernelException("heap postcondition needs the checked nominal result layout")
                val actual = bound(0)
                val place = returned.shape.map { it.weaken(1) }.at(actual)
                val reader = heapObservationReader(kernel, scope.extend("result", returned.type), world.weaken(1), rank,
                    actual, place, observation.projection, layouts)
                HeapPostObservation.Result(returned.type, reader)
            }
        }
    }
    return ReachedHeapPostcondition(claim.exit, claim.proposition, arguments.all, observations)
}
