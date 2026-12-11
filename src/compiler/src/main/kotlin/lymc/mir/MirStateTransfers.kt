package lymc.mir

/** The actual cleanup completion slot and the destination it supplies on a restored route. */
internal data class MirResumedState(
    val sourcePosition: Int,
    val source: MirEffectBinding,
    val destination: MirEffectBinding,
)

internal class MirCleanupState(
    val alignedSlots: List<List<MirEffectBinding>>,
    val fixedSlots: List<Int>,
    val resumes: Map<Int, List<MirResumedState>>,
)

/** Interpret the ordinary and implicit argument positions of an already checked control-flow graph. */
internal class MirStateTransfers(function: MirFunction) {
    private val blocks = function.blocks.associateBy { it.id }

    fun parameters(block: Int): List<MirEffectBinding> = blocks.getValue(block).parameters

    /** Exceptional transfer arguments begin after the actual caught object. */
    fun arguments(edge: MirEffectEdge, exceptional: Boolean = false): List<Pair<MirEffectBinding, MirValue>> =
        parameters(edge.target).drop(if (exceptional) 1 else 0).zip(edge.arguments)

    val cleanups: Map<MirEffectTerminator.Cleanup, MirCleanupState> = buildMap {
        for (block in function.blocks) {
            val end = block.terminator as? MirEffectTerminator.Cleanup ?: continue
            put(end, cleanupState(end))
        }
    }

    /** Slots whose presence is part of the call, match, or exception representation. */
    val fixedSlots: Set<Int> = buildSet {
        fun retain(block: Int) = parameters(block).forEach { add(it.slot) }
        retain(0)
        for (block in function.blocks) when (val end = block.terminator) {
            is MirEffectTerminator.Match -> end.cases.forEach { retain(it.target) }
            is MirEffectTerminator.MatchException -> retain(end.matched)
            is MirEffectTerminator.UpcastException -> retain(end.body)
            is MirEffectTerminator.Handle -> add(parameters(end.handler).first().slot)
            is MirEffectTerminator.Cleanup -> addAll(cleanups.getValue(end).fixedSlots)
            else -> Unit
        }
    }

    private fun cleanupState(end: MirEffectTerminator.Cleanup): MirCleanupState {
        val cleanup = parameters(end.cleanup)
        val stateSize = cleanup.size
        val completed = end.completed?.let(::parameters)
        val normal = end.captures.mapNotNull { (it.resume as? MirCleanupResume.Next)?.join }.singleOrNull()
        val ports = end.captures.map { parameters(it.port) } + listOfNotNull(completed, normal?.let(::parameters))
        val state = listOf(cleanup) + ports.map { it.takeLast(stateSize) }
        // Cleanup captures and its completion share one positional state shape. Keep each column together.
        val aligned = cleanup.indices.map { position -> state.map { it[position] } }
        val payloads = ports.flatMap { it.dropLast(stateSize) }.map { it.slot }
        if (completed == null) return MirCleanupState(aligned, payloads, emptyMap())

        fun resume(target: Int?, positions: List<Int>): List<MirResumedState> {
            if (target == null) return emptyList()
            return positions.zip(parameters(target).takeLast(positions.size)) { position, binding ->
                MirResumedState(position, completed[position], binding)
            }
        }

        val resumed = end.captures.associate { capture ->
            val restored = when (val route = capture.resume) {
                is MirCleanupResume.Next -> resume(route.join, (completed.size - stateSize until completed.size).toList())
                is MirCleanupResume.Return -> resume(route.target, route.stateSlots)
                is MirCleanupResume.Raise -> resume(route.target, route.stateSlots)
                is MirCleanupResume.Loop -> resume(route.target, route.stateSlots)
            }
            capture.port to restored
        }
        return MirCleanupState(aligned, payloads, resumed)
    }
}
