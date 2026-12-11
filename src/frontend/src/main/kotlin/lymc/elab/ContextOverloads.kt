package lymc.elab

import lymc.frontend.SourceSpan

/** Depth of the outermost binding needed by a complete implicit application. */
internal data class ContextOverloadRank(
    val depth: Int? = null, val projected: Boolean = false, val ambiguity: LogicDiagnostic? = null,
) {
    fun withContext(depth: Int, projected: Boolean, ambiguity: LogicDiagnostic? = null) =
        ContextOverloadRank(this.depth?.let { minOf(it, depth) } ?: depth,
            this.projected || projected, this.ambiguity ?: ambiguity)
}

internal data class ContextOverload<T>(val value: T, val exactExplicit: Boolean, val context: ContextOverloadRank)

internal fun <T> selectContextOverload(
    spelling: String, span: SourceSpan, candidates: List<ContextOverload<T>>,
): T? {
    val ordinary = candidates.filter { it.exactExplicit }.ifEmpty { candidates }
    val depth = ordinary.mapNotNull { it.context.depth }.maxOrNull()
    val nearest = ordinary.filter { it.context.depth == depth }
    val best = nearest.filterNot { it.context.projected }.ifEmpty { nearest }
    if (best.size > 1) throw LogicDiagnostic(span, "ambiguous call to '$spelling'")
    val selected = best.singleOrNull() ?: return null
    selected.context.ambiguity?.let { throw it }
    return selected.value
}
