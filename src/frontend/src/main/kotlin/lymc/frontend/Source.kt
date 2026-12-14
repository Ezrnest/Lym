package lymc.frontend

data class SourceFile(
    val path: String,
    val text: String,
)

/** Keep the diagnostic origin, including its directory, out of a
 * published declaration's file identity. Multiple roots can supply
 * identically named files to one package. The package's file order is
 * recorded in a local snapshot and reconstructed by its reader. */
fun privateFileOrdinals(origins: List<String>): Map<String, Int> {
    val counts = mutableMapOf<String, Int>()
    return origins.associateWith { origin ->
        val file = origin.sourceFileName()
        val ordinal = counts.getOrDefault(file, 0)
        counts[file] = ordinal + 1
        ordinal
    }
}

internal fun String.sourceFileName(): String = substringAfterLast('/').substringAfterLast('\\')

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
