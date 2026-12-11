package lymc.frontend

enum class Severity {
    ERROR,
    WARNING,
    NOTE,
}

data class Diagnostic(
    val severity: Severity,
    val message: String,
    val span: SourceSpan? = null,
    val code: String = "source.check",
) {
    val locatedMessage: String get() = span?.let { "$message at $it" } ?: message

    override fun toString(): String = "${severity.name.lowercase()}: $locatedMessage"
}

class DiagnosticBag {
    private val diagnostics = mutableListOf<Diagnostic>()

    internal val size: Int get() = diagnostics.size

    fun add(diagnostic: Diagnostic) {
        diagnostics.add(diagnostic)
    }

    fun error(message: String, span: SourceSpan? = null) {
        diagnostics += Diagnostic(Severity.ERROR, message, span)
    }

    fun warning(message: String, span: SourceSpan? = null) {
        diagnostics += Diagnostic(Severity.WARNING, message, span)
    }

    fun note(message: String, span: SourceSpan? = null) {
        diagnostics += Diagnostic(Severity.NOTE, message, span)
    }

    fun all(): List<Diagnostic> = diagnostics.toList()
}
