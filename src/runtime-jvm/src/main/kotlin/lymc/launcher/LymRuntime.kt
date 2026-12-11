package lymc.launcher

import java.io.IOException
import java.lang.reflect.InvocationTargetException
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat
import java.util.Properties
import java.util.jar.JarFile
import java.util.zip.ZipInputStream

const val JVM_ENTRY_CLASS = "lym.generated.LymEntry"
const val JVM_METADATA_FILE = "META-INF/lym-jvm.properties"
const val JVM_TARGET_LIBRARY = "META-INF/lym/jvm-library.properties"
const val JVM_LINK_PLAN = "META-INF/lym/jvm-link-plan.bin"
const val JVM_LINKED_LIBRARY_COUNT = "linkedLibraries"
internal const val JVM_LIBRARY_INTERFACE = "META-INF/lym/library-interface.tsv"
internal const val JVM_LOGICAL_INTERFACE = "META-INF/lym/checked-interface.bin"
internal const val JVM_DEPENDENCY_INDEX = "META-INF/lym/launch-dependencies.tsv"
internal const val JVM_LIBRARY_DIRECTORY = "META-INF/lym/launch-libraries/"
internal fun jvmLibraryResource(index: Int) = "$JVM_LIBRARY_DIRECTORY$index.jar"
internal fun classFile(name: String): String = name.replace('.', '/') + ".class"

/** Deployment data can be replaced without changing the compiled client. */
fun isJvmLinkedResource(name: String): Boolean =
    name == JVM_DEPENDENCY_INDEX || name.startsWith(JVM_LIBRARY_DIRECTORY)

/** Store linked JAR snapshots using the same ordered digest index the launcher verifies. */
fun linkedJvmResources(libraries: List<ByteArray>): Map<String, ByteArray> {
    if (libraries.isEmpty()) return emptyMap()
    return buildMap {
        put(JVM_DEPENDENCY_INDEX, libraries.joinToString("\n", postfix = "\n", transform = ::jvmArchiveDigest).toByteArray())
        libraries.forEachIndexed { index, bytes -> put(jvmLibraryResource(index), bytes) }
    }
}

/** Host methods and result wire codes used by executable JARs. */
object JvmCommandLineAbi {
    const val MAIN = "main"
    const val INVOKE = "invoke"
    const val INVOKE_VALUE = "invokeValue"
    const val BOOL = "BOOL"
    const val NAT = "NAT"
    const val INT = "INT"
    const val SIZE = "SIZE"
    const val UINT16 = "UINT16"
    const val INT32 = "INT32"
    const val INT64 = "INT64"
    const val FLOAT64 = "FLOAT64"
    const val TEXT = "TEXT"
    const val UNIT = "UNIT"
    const val PAIR = "PAIR"
    const val CONSTRUCTOR = "CONSTRUCTOR"
    const val ARRAY = "ARRAY"
    const val LIST = "LIST"
    const val ERASED_LIST = "ERASED_LIST"
    const val END = "END"
}

class JvmArtifactException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)

internal fun jvmApplicationMetadata(files: Map<String, ByteArray>): Properties = Properties().apply {
    val bytes = files[JVM_METADATA_FILE] ?: throw JvmArtifactException("JAR has no Lym executable entry")
    bytes.inputStream().use(::load)
}

internal fun Properties.linkedLibraryCount(): Int? = getProperty(JVM_LINKED_LIBRARY_COUNT)?.let { count ->
    count.toIntOrNull()?.takeIf { it >= 0 && it.toString() == count }
        ?: throw JvmArtifactException("invalid linked JVM library count in executable metadata")
}

internal fun loadCommandLineEntry(jar: Path): Class<*> {
    val files = readJvmApplicationFiles(jar)
    val metadata = try {
        jvmApplicationMetadata(files)
    } catch (error: IllegalArgumentException) {
        throw JvmArtifactException("invalid executable JAR '$jar': ${error.message}", error)
    }
    if (metadata["mainClass"] != JVM_ENTRY_CLASS || metadata.containsKey("entryClass") || metadata.containsKey("input")) {
        throw JvmArtifactException("JAR has no Lym command-line entry")
    }
    return loadJvmApplicationClass(files, metadata.linkedLibraryCount())
}

internal fun launchJvmApplication(jar: Path, arguments: Array<String>) {
    try {
        loadCommandLineEntry(jar).getMethod(JvmCommandLineAbi.MAIN, Array<String>::class.java).invoke(null, arguments)
    } catch (error: InvocationTargetException) {
        throw error.targetException
    } catch (error: ReflectiveOperationException) {
        throw JvmArtifactException("could not launch Lym entry: ${error.message}", error)
    }
}

internal fun readJvmApplicationFiles(jar: Path): Map<String, ByteArray> {
    val name = jar.fileName.toString().lowercase()
    if (name.endsWith(".lym") || name.endsWith(".lymx")) {
        throw JvmArtifactException("Lym source requires compilation with lymc: '$jar'")
    }
    if (name.endsWith(".lymi")) throw JvmArtifactException("logical interface is not executable: '$jar'")
    val files = try {
        JarFile(jar.toFile()).use { archive ->
            if (archive.getJarEntry(JVM_LOGICAL_INTERFACE) != null) {
                throw JvmArtifactException("logical interface is not executable: '$jar'")
            }
            if (archive.getJarEntry(JVM_METADATA_FILE) == null) {
                if (archive.getJarEntry(JVM_LINK_PLAN) != null) {
                    throw JvmArtifactException("JVM link input requires lymc link-jvm before it can run: '$jar'")
                }
                val kind = if (archive.getJarEntry(JVM_LIBRARY_INTERFACE) != null ||
                    archive.getJarEntry(JVM_TARGET_LIBRARY) != null) "Lym library JAR is not executable"
                else "JAR has no Lym executable entry"
                throw JvmArtifactException("$kind: '$jar'")
            }
            buildMap<String, ByteArray> {
                for (entry in archive.entries()) {
                    if (entry.isDirectory) continue
                    if (containsKey(entry.name)) throw JvmArtifactException("duplicate JAR entry '${entry.name}'")
                    put(entry.name, archive.getInputStream(entry).use { it.readBytes() })
                }
            }
        }
    } catch (error: IOException) {
        throw JvmArtifactException("could not read executable JAR '$jar': ${error.message}", error)
    }
    return files
}

private class JvmApplicationLoader(
    private val files: Map<String, ByteArray>, private val libraries: Map<String, ByteArray>,
) : ClassLoader(JvmArtifactException::class.java.classLoader) {
    // Class identity is local to the executable except for the host and Kotlin runtime.
    override fun loadClass(name: String, resolve: Boolean): Class<*> = synchronized(getClassLoadingLock(name)) {
        val file = classFile(name)
        val bytes = files[file] ?: libraries[file]
        if (bytes == null) {
            if (name.startsWith("lym.generated.")) throw ClassNotFoundException(name)
            return@synchronized super.loadClass(name, resolve)
        }
        val type = findLoadedClass(name) ?: defineClass(name, bytes, 0, bytes.size)
        if (resolve) resolveClass(type)
        type
    }

    override fun getResourceAsStream(name: String): java.io.InputStream? =
        (files[name] ?: libraries[name])?.inputStream() ?: super.getResourceAsStream(name)

    fun nativeResource(name: String): ByteArray? = files[name]
}

internal fun nativeJvmResource(caller: Class<*>, name: String, maxBytes: Int): ByteArray {
    val loader = caller.classLoader
    val bytes = try {
        if (loader is JvmApplicationLoader) loader.nativeResource(name)
        else caller.getResourceAsStream("/$name")?.use { it.readNBytes(maxBytes + 1) }
    } catch (failure: IOException) {
        throw JvmArtifactException("could not read pinned native JAR '$name': ${failure.message}", failure)
    }
    return bytes ?: throw JvmArtifactException("missing pinned native JAR '$name'")
}

internal fun loadJvmApplicationClass(files: Map<String, ByteArray>, linkedLibraryCount: Int?): Class<*> {
    val libraries = try {
        readLibraries(files, linkedLibraryCount)
    } catch (error: IOException) {
        throw JvmArtifactException("could not read linked libraries: ${error.message}", error)
    }
    val loader = JvmApplicationLoader(files, libraries)
    if (classFile(JVM_ENTRY_CLASS) !in files) throw JvmArtifactException("Lym executable is missing its entry class")
    return try {
        loader.loadClass(JVM_ENTRY_CLASS)
    } catch (error: ClassNotFoundException) {
        throw JvmArtifactException("could not load Lym entry: ${error.message}", error)
    } catch (error: LinkageError) {
        throw JvmArtifactException("could not load Lym entry: ${error.message}", error)
    }
}

private fun readLibraries(files: Map<String, ByteArray>, expectedCount: Int?): Map<String, ByteArray> {
    val index = files[JVM_DEPENDENCY_INDEX]?.toString(Charsets.UTF_8)
    val embedded = files.keys.filter { it.startsWith(JVM_LIBRARY_DIRECTORY) }
    if (index == null) {
        if ((expectedCount ?: 0) > 0 || embedded.isNotEmpty()) {
            throw JvmArtifactException("missing linked JVM library index")
        }
        val requiresLinking = files[JVM_LIBRARY_INTERFACE]?.toString(Charsets.UTF_8)
            ?.lineSequence()?.any { it.startsWith("dependency\t") } == true
        if (requiresLinking) throw JvmArtifactException("executable requires linked libraries; prepare a runnable JAR with lymc link-jvm --jar")
        return emptyMap()
    }
    val digests = index.lineSequence().filter(String::isNotEmpty).toList()
    if (expectedCount != null && digests.size != expectedCount) {
        throw JvmArtifactException("executable declares $expectedCount linked JVM libraries, index contains ${digests.size}")
    }
    val indexed = digests.indices.mapTo(hashSetOf(), ::jvmLibraryResource)
    val unindexed = embedded.firstOrNull { it !in indexed }
    if (unindexed != null) throw JvmArtifactException("unindexed linked JVM library '$unindexed'")
    return buildMap<String, ByteArray> {
        for ((number, row) in digests.withIndex()) {
            val name = jvmLibraryResource(number)
            val archive = files[name] ?: throw JvmArtifactException("missing linked library '$name'")
            if (row != jvmArchiveDigest(archive)) throw JvmArtifactException("linked library SHA-256 mismatch for '$name'")
            ZipInputStream(archive.inputStream()).use { zip ->
                while (true) {
                    val item = zip.nextEntry ?: break
                    if (!item.isDirectory && item.name.endsWith(".class")) {
                        val bytes = zip.readBytes()
                        val application = files[item.name]
                        if (application != null && !application.contentEquals(bytes)) {
                            throw JvmArtifactException("application conflicts with linked class '${item.name}'")
                        }
                        val previous = putIfAbsent(item.name, bytes) ?: continue
                        if (!previous.contentEquals(bytes)) throw JvmArtifactException("conflicting linked class '${item.name}'")
                    }
                }
            }
        }
    }
}

internal fun jvmArchiveDigest(bytes: ByteArray): String =
    HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))
