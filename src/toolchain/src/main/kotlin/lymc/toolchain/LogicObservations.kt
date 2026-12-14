package lymc.toolchain

import lymc.core.CoreBinding
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.render
import lymc.frontend.ContextTrace
import lymc.frontend.SourceSpan
import lymc.frontend.TacticTrace

/** Diagnostic observations are request-local. They carry no authority to publish declarations. */
internal class LogicObservations(
    private val source: String? = null,
    private val line: Int = 0,
    private val column: Int = 0,
    private val recordReads: Boolean = false,
    recordTactics: Boolean = false,
    recordContexts: Boolean = false,
) {
    private data class Goal(val span: SourceSpan, val bindings: List<CoreBinding>, val type: LymTerm)

    private val candidates = linkedMapOf<Pair<SourceSpan, String>, MutableSet<LName>>()
    private val equations = linkedMapOf<Pair<SourceSpan, LName>, MutableSet<LName>>()
    private val matchingGoals = linkedSetOf<Goal>()
    private var goalSpanLength = Int.MAX_VALUE
    val observesGoals: Boolean get() = source != null
    // Workspace goals have absolute origins. Bundled Prelude sources use manifest-relative paths.
    val acceptsCheckedPrelude: Boolean = !recordReads &&
        (source?.let { java.nio.file.Path.of(it).isAbsolute } ?: (recordTactics || recordContexts))
    private val tactics = if (recordTactics) mutableListOf<TacticTrace>() else null
    val onTactic: ((TacticTrace) -> Unit)? = tactics?.let { traces -> { trace -> traces += trace } }
    val tacticTrace: List<TacticTrace>? get() = tactics
    private val contexts = if (recordContexts) mutableListOf<ContextTrace>() else null
    val onContext: ((ContextTrace) -> Unit)? = contexts?.let { traces -> { trace -> traces += trace } }
    val contextTrace: List<ContextTrace>? get() = contexts
    val dependencyReads: List<String>? get() = if (recordReads) reads() else null

    fun describeGoals(): String? = matchingGoals.takeIf { it.isNotEmpty() }?.joinToString("\n\n") { goal ->
        buildString {
            appendLine("proof goal at ${goal.span}")
            for (binding in goal.bindings) appendLine("${binding.nameHint ?: "_"} : ${binding.type.render()}")
            append("⊢ ${goal.type.render()}")
        }
    }

    fun lookup(spelling: String, span: SourceSpan, choices: List<LName>) {
        if (recordReads) candidates.getOrPut(span to spelling, ::linkedSetOf).addAll(choices)
    }

    fun equationObserver(span: SourceSpan, declaration: LName): ((LName) -> Unit)? {
        if (!recordReads) return null
        val source = span to declaration
        return { equation -> equations.getOrPut(source, ::linkedSetOf).add(equation) }
    }

    fun reads(): List<String> = buildList {
        for ((query, choices) in candidates) add("${query.first} ${query.second} -> ${choices.toList()}")
        for ((source, uses) in equations) add("${source.first} ${source.second} unfolds ${uses.toList()}")
    }

    fun goal(span: SourceSpan, bindings: List<CoreBinding>, type: LymTerm) {
        if (source == null || span.sourcePath != source || line !in span.start.line..span.end.line) return
        if (line == span.start.line && column < span.start.column || line == span.end.line && column >= span.end.column) return
        val length = span.end.offset - span.start.offset
        if (length > goalSpanLength) return
        if (length < goalSpanLength) matchingGoals.clear()
        goalSpanLength = length
        matchingGoals.add(Goal(span, bindings, type))
    }
}
