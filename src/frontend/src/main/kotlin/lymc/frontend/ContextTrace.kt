package lymc.frontend

/** One lexical search, emitted in completion order. Premises precede their builder.
 * A successful trial may still lose overload selection or fail subsequent type checks. */
data class ContextTrace(
    val span: SourceSpan,
    val kind: String,
    val target: String,
    val via: List<String>,
    val result: String,
    val choices: List<String>,
    val scopes: List<Scope>,
) {
    /** Counts of operations actually reached at a lexical depth, before merging equal candidates. */
    class Scope(val depth: Int) {
        var bindings: Int = 0
            internal set
        var parentEdges: Int = 0
            internal set
        var rules: Int = 0
            internal set
        var attempts: Int = 0
            internal set
        var candidates: Int = 0
            internal set
    }
}
