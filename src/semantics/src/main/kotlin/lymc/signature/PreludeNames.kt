package lymc.signature

import java.io.InputStream
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.core.LName

/** Host references to the distribution's source declarations, never a fallback for an arbitrary Core lookup. */
private object PreludeNames {
    private const val resource = "META-INF/lym-prelude-callables"
    private val suffixes = load()

    private fun load(): Map<String, String> {
        val origin = Path.of(checkNotNull(javaClass.protectionDomain.codeSource).location.toURI())
        if (Files.isDirectory(origin)) {
            // Gradle keeps the resource and class outputs in separate directories.
            val location = javaClass.classLoader.getResources(resource).toList().single()
            check(location.protocol == "file") { "expected a local compiler Prelude index" }
            return location.openStream().use(::read)
        }
        // An installed checker must never take its symbol bindings from another archive.
        return JarFile(origin.toFile()).use { jar ->
            val entry = checkNotNull(jar.getJarEntry(resource)) { "missing compiler Prelude callable index" }
            jar.getInputStream(entry).use(::read)
        }
    }

    private fun read(input: InputStream): Map<String, String> = buildMap {
        val signature = Regex("\\\$overload[0-9a-f]{64}")
        input.bufferedReader().forEachLine { line ->
            val key = line.substringBefore('\t')
            val suffix = line.substringAfter('\t', "")
            check(key.isNotBlank() && (suffix == "?" || signature.matches(suffix)) && put(key, suffix) == null) {
                "invalid compiler Prelude binding '$key'"
            }
        }
        check(isNotEmpty()) { "empty compiler Prelude callable index" }
    }

    fun suffix(key: String): String {
        val suffix = suffixes[key] ?: return ""
        check(suffix != "?") { "ambiguous compiler Prelude binding '$key' requires an explicit signature" }
        return suffix
    }
}

/** Non-callable declarations and operators use their declared Core names. */
fun preludeName(qualified: String): LName = LName(qualified + PreludeNames.suffix(qualified))

fun LName.preludeMember(member: String): LName = preludeName("$value.$member")

fun privatePreludeSpelling(path: String, spelling: String): String = spelling + PreludeNames.suffix("$path.$spelling")
