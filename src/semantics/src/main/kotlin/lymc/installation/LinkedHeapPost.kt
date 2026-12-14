package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.succ
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectEntryPath
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit

internal data class HeapPostObjects(
    val context: CoreContext, val objects: Map<SirHeapReceiver.Parameter, CompletionObject>, val facts: List<LymTerm> = emptyList(),
    val selected: Map<ObservedReceiver, CompletionObject> = emptyMap(),
)

/** Every proof about a worker's entry observations is conditional on the
 * packet values being reads at that same entry. The caller must supply
 * those equalities for this invocation, including a statically proved one. */
internal class HeapEntryReads(
    private val paths: List<EffectEntryPath>, private val layouts: HeapObservationLayouts, private val receivers: List<ObservedReceiver>,
) {
    private data class Read(
        val reader: HeapObservationReader, val receiver: CompletionObject,
        val type: LymTerm, val actual: LymTerm, val packet: LymTerm,
    ) {
        fun equality(rank: CoreLevel): LymTerm = CorePrelude.eqType(type, actual, packet, rank.succ())
    }

    private fun reads(
        kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm,
        values: List<LymTerm>, observations: List<LymTerm>, objects: Map<SirHeapReceiver.Parameter, CompletionObject>,
    ): List<Read> {
        if (observations.size != paths.size) throw CoreKernelException("entry heap packet has the wrong number of observations")
        return paths.mapIndexed { index, path ->
            val receiver = objects[SirHeapReceiver.Parameter(path.parameter)]
                ?: throw CoreKernelException("an entry observation needs the receiver's current heap position")
            val reader = heapObservationReader(kernel, scope, world, rank, values[path.parameter], receiver.place, path.projection, layouts)
            val actual = reader.observe(rank, heap, receiver.position)
            Read(reader, receiver, reader.type, actual, observations[index])
        }
    }

    fun open(
        kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm,
        arguments: EffectCallPacketArguments, places: Map<SirHeapReceiver.Parameter, CompletionObjectPlace>,
    ): HeapPostObjects {
        val positioned = openHeapPostObjects(scope, world, rank, heap, places)
        if (paths.isEmpty() && receivers.isEmpty()) return positioned
        val extra = positioned.context.size - scope.size
        val packet = arguments.map { it.weaken(extra) }
        val equations = reads(kernel, positioned.context, world.weaken(extra), rank, heap.weaken(extra),
            packet.values, packet.observations, positioned.objects)
        val entered = equations.foldIndexed(positioned.context) { i, at, read ->
            at.extend("entryRead", read.equality(rank).weaken(i))
        }
        val selection = EntrySelections(kernel, positioned.context, world.weaken(extra), rank, heap.weaken(extra),
            packet.values, positioned.objects, layouts)
        val selected = receivers.associateWith { selection.read(it).place }
        val added = entered.size - scope.size
        val (context, children) = openPositions(entered, world.weaken(added), rank, heap.weaken(added),
            selected.mapValues { (_, place) -> place.map { it.weaken(equations.size) } })
        val depth = context.size - positioned.context.size
        val objects = positioned.objects.mapValues { (_, value) -> value.map { it.weaken(depth) } }
        val facts = equations.indices.reversed().map { bound(it + context.size - entered.size) }
        return HeapPostObjects(context, objects, facts, children)
    }

    fun apply(
        kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm,
        values: List<LymTerm>, observations: List<LymTerm>, objects: Map<SirHeapReceiver.Parameter, CompletionObject>,
        changes: List<CompletedProjectionChange>, facts: List<LymTerm>, available: List<CompletionObject>,
        claims: List<SirHeapPost>, law: LymTerm,
    ): LymTerm? {
        val known by lazy(LazyThreadSafetyMode.NONE) { ExitObservationProofs(kernel, scope, facts, includeLocalProofs = true) }
        val equations = reads(kernel, scope, world, rank, heap, values, observations, objects).map { read ->
            if (kernel.isDefEq(scope, read.type, read.actual, read.packet)) {
                CorePrelude.eqRefl(read.type, read.actual, rank.succ())
            } else {
                val prior = read.reader.afterWrites(kernel, scope, rank, heap, read.receiver, changes) { known }
                if (prior != null && kernel.isDefEq(scope, read.type, prior.value, read.packet)) prior.proof
                else known.prove(read.equality(rank))
            }
        }
        val atEntry = equations.fold(law, LymTerm::App)
        if (receivers.isEmpty()) return atEntry
        val selection = EntrySelections(kernel, scope, world, rank, heap, values, objects, layouts)
        return receivers.fold(atEntry) { current, path ->
            val reads = claims.flatMap { claim ->
                claim.observations.filter { it.phase == SirHeapPhase.ENTRY && ObservedReceiver.from(claim, it) == path }
            }.map { it.projection }.distinct()
            selection.read(path).apply(available, changes, { known }, current, reads) ?: return null
        }
    }
}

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

    /** A nested post can require both the entry field and the allocation
     * it selects. Resolve the latter at the actual call site. */
    fun framedReads(current: (HeapObservationReader) -> LymTerm?): List<HeapObservationReader> {
        val fixed = observations.map { (it as? HeapPostObservation.Fixed)?.observation }
        return fixed.mapNotNull { item ->
            when (item) {
                is HeapObservationValue.Reached -> item.reader
                is HeapObservationValue.Selected -> {
                    val value = when (val input = fixed[item.source]) {
                        is HeapObservationValue.Saved -> input.value
                        is HeapObservationValue.Reached -> current(input.reader)
                        else -> null
                    } ?: return@mapNotNull null
                    item.reader.map { it.instantiateArguments(listOf(value)) }
                }
                else -> null
            }
        }
    }
}

/** Use the authored value order for the position and description premises of a heap contract. */
internal fun openHeapPostObjects(
    scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm, places: Map<SirHeapReceiver.Parameter, CompletionObjectPlace>,
): HeapPostObjects {
    val (context, objects) = openPositions(scope, world, rank, heap, places)
    return HeapPostObjects(context, objects)
}

private fun <K> openPositions(
    scope: CoreContext, world: LymTerm, rank: CoreLevel, heap: LymTerm, places: Map<K, CompletionObjectPlace>,
): Pair<CoreContext, Map<K, CompletionObject>> {
    val ordered = places.entries.toList()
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
    return context to objects
}

/** Specialize an installed heap contract with the logical packet and the current object admissions. */
internal fun reachedHeapPost(
    kernel: LymKernel, scope: CoreContext, world: LymTerm, rank: CoreLevel, beforeHeap: LymTerm,
    arguments: EffectCallPacketArguments, objects: Map<SirHeapReceiver.Parameter, CompletionObject>, claim: SirHeapPost, layouts: HeapObservationLayouts,
    result: HeapPostResult?, selectedInputs: Map<ObservedReceiver, CompletionObject> = emptyMap(),
): ReachedHeapPostcondition {
    val readers = mutableMapOf<Pair<SirHeapReceiver.Parameter, SirHeapProjection>, HeapObservationReader>()
    val inputs = mutableMapOf<Int, LymTerm>()
    val saved = mutableMapOf<Int, LymTerm>()
    val observations = claim.observations.mapIndexed { slot, observation ->
        when (val receiver = observation.receiver) {
            is SirHeapReceiver.Observed -> {
                val path = receiver.path
                val domain = inputs[path.index] ?: throw CoreKernelException("heap selection needs its actual preceding observation")
                val inner = scope.extend("observed", domain)
                val selected = layouts.select(kernel, inner, path, bound(0))
                val place = layouts.place(kernel, inner, rank, selected)
                val reader = heapObservationReader(kernel, inner, world.weaken(1), rank, selected, place, observation.projection, layouts)
                val value = when (observation.phase) {
                    SirHeapPhase.EXIT -> HeapObservationValue.Selected(path.index, domain, reader)
                    SirHeapPhase.ENTRY -> {
                        val input = selectedInputs[ObservedReceiver.from(claim, observation)]
                            ?: throw CoreKernelException("a selected entry observation needs its actual allocation")
                        val source = saved[path.index] ?: throw CoreKernelException("a selected entry field needs its saved value")
                        val at = reader.map { it.instantiateArguments(listOf(source)) }
                        HeapObservationValue.Saved(at.observe(rank, beforeHeap, input.position))
                    }
                }
                HeapPostObservation.Fixed(value)
            }
            is SirHeapReceiver.Parameter -> {
                val at = objects[receiver]
                    ?: throw CoreKernelException("heap postcondition needs a witnessed allocation for its observation")
                val reader = readers.getOrPut(receiver to observation.projection) {
                    val actual = arguments.values.getOrNull(receiver.index)
                        ?: throw CoreKernelException("heap postcondition has no actual argument for its observation")
                    val selected = layouts.select(kernel, scope, receiver, actual)
                    heapObservationReader(kernel, scope, world, rank, selected, at.place, observation.projection, layouts)
                }
                inputs[slot] = reader.type
                HeapPostObservation.Fixed(when (observation.phase) {
                    SirHeapPhase.ENTRY -> HeapObservationValue.Saved(reader.observe(rank, beforeHeap, at.position).also {
                        saved[slot] = it
                    })
                    SirHeapPhase.EXIT -> HeapObservationValue.Reached(reader)
                })
            }
            SirHeapReceiver.Result -> {
                val returned = result ?: throw CoreKernelException("heap postcondition needs the checked nominal result layout")
                val actual = bound(0)
                val place = returned.shape.map { it.weaken(1) }.at(actual)
                val reader = heapObservationReader(kernel, scope.extend("result", returned.type), world.weaken(1), rank,
                    actual, place, observation.projection, layouts)
                // The selected allocation is resolved from the actual returned field.
                // Its storage type is available outside the result binder when
                // the field type depends only on the input telescope.
                reader.type.withoutInnerBinders(1)?.let { inputs[slot] = it }
                HeapPostObservation.Result(returned.type, reader)
            }
        }
    }
    return ReachedHeapPostcondition(claim.exit, claim.proposition, arguments.all, observations)
}
