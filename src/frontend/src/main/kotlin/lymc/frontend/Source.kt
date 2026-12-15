package lymc.frontend

data class SourceFile(
    val path: String,
    val text: String,
)

fun String.isLymSourcePath(): Boolean = endsWith(".lym", ignoreCase = true) || isPureLymSourcePath()

internal fun String.isPureLymSourcePath(): Boolean = endsWith(".lymx", ignoreCase = true)

internal val SourceSpan.permitsLanguageExceptions: Boolean
    get() = sourcePath?.isPureLymSourcePath() != true

data class SourceLocation(
    val offset: Int,
    val line: Int,
    val column: Int,
    val sourcePath: String? = null,
) {
    override fun toString(): String = "${sourcePath?.let { "$it:" }.orEmpty()}$line:$column"
}

data class SourceSpan(
    val start: SourceLocation,
    val end: SourceLocation,
) {
    init {
        require(start.sourcePath == end.sourcePath) { "a source span cannot cross files" }
    }
    val sourcePath: String? get() = start.sourcePath
    override fun toString(): String = start.toString()
}

fun spanOf(source: String, startOffset: Int, endOffset: Int, sourcePath: String? = null): SourceSpan {
    fun location(offset: Int): SourceLocation {
        var line = 1
        var column = 1
        var i = 0
        while (i < offset && i < source.length) {
            if (source[i] == '\n') {
                line += 1
                column = 1
            } else {
                column += 1
            }
            i += 1
        }
        return SourceLocation(offset, line, column, sourcePath)
    }
    return SourceSpan(location(startOffset), location(endOffset))
}
