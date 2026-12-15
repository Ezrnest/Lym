package lymc.elab

import lymc.frontend.SourceSpan

internal enum class ContextMatch { EXACT, PARENT, INSTANCE }

/** Depth of the outermost binding needed by a complete implicit application. */
internal data class ContextOverloadRank(
    val depth: Int? = null, val match: ContextMatch = ContextMatch.EXACT, val ambiguity: LogicDiagnostic? = null,
) {
    fun withContext(selected: LexicalContextResolution.Selected, ambiguity: LogicDiagnostic? = null) =
        ContextOverloadRank(this.depth?.let { minOf(it, selected.depth) } ?: selected.depth,
            maxOf(match, selected.evidence.match), this.ambiguity ?: ambiguity)
}

internal data class ContextOverload<T>(val value: T, val exactExplicit: Boolean, val context: ContextOverloadRank)

internal fun <T> selectContextOverload(
    spelling: String, span: SourceSpan, candidates: List<ContextOverload<T>>,
): T? {
    val ordinary = candidates.filter { it.exactExplicit }.ifEmpty { candidates }
    val depth = ordinary.mapNotNull { it.context.depth }.maxOrNull()
    val nearest = ordinary.filter { it.context.depth == depth }
    val rank = nearest.minOfOrNull { it.context.match }
    val best = nearest.filter { it.context.match == rank }
    if (best.size > 1) throw LogicDiagnostic(span, "ambiguous call to '$spelling'")
    val selected = best.singleOrNull() ?: return null
    selected.context.ambiguity?.let { throw it }
    return selected.value
}
