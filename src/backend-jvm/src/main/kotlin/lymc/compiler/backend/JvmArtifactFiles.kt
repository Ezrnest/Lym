package lymc.compiler.backend

import java.io.IOException
import java.nio.file.FileAlreadyExistsException
import java.nio.file.Files
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import java.nio.file.StandardCopyOption
import java.security.DigestOutputStream
import java.security.MessageDigest
import java.util.HexFormat
import java.util.jar.JarEntry
import java.util.jar.JarFile
import java.util.jar.JarOutputStream
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_LINKED_LIBRARY_COUNT
import lymc.launcher.JVM_METADATA_FILE

const val LYM_LICENSE_PATH = "META-INF/lym/LICENSE"
const val KOTLIN_EXECUTABLE_MANIFEST = "META-INF/MANIFEST.MF"

val lymLicense: String by lazy {
    checkNotNull(KotlinBackendException::class.java.getResourceAsStream("/$LYM_LICENSE_PATH"))
        .bufferedReader(Charsets.UTF_8).use { it.readText() }
}

fun writeLymLicense(directory: Path) {
    val target = directory.resolve(LYM_LICENSE_PATH)
    Files.createDirectories(target.parent)
    Files.writeString(target, lymLicense)
}

private fun jvmCompilerMetadata(): String = buildString {
    appendLine("jvmTarget=$JVM_TARGET")
    appendLine("kotlinCompilerFlags=${kotlinJvmCompilerFlags.joinToString(" ")}")
    appendLine("javaFlags=$JVM_ENABLE_PREVIEW")
    appendLine("kotlinVersion=$kotlinJvmCompilerVersion")
    appendLine("runtime=org.jetbrains.kotlin:kotlin-stdlib:$kotlinJvmCompilerVersion")
}

internal fun jvmEntryMetadata(hasNativeResources: Boolean, linkedLibraryCount: Int): String = buildString {
    appendLine("mainClass=$JVM_ENTRY_CLASS")
    append(jvmCompilerMetadata())
    if (hasNativeResources || linkedLibraryCount != 0) appendLine("runtime.lym=lym-runtime")
    appendLine("$JVM_LINKED_LIBRARY_COUNT=$linkedLibraryCount")
    appendLine("resource.0=$LYM_LICENSE_PATH")
}

fun writeJvmClassDirectory(output: Path, files: Map<String, ByteArray>) = publishDirectory(output) { directory ->
    files.forEach { (name, contents) ->
        val target = directory.resolve(name).normalize()
        require(target.startsWith(directory) && target != directory) { "invalid class output '$name'" }
        Files.createDirectories(target.parent)
        Files.write(target, contents)
    }
}

/** Replace the previous executable after the new archive is complete. */
internal fun writeJvmJar(output: Path, files: Map<String, ByteArray>): String =
    stageOutput(output) { temporary, destination ->
        require(JVM_METADATA_FILE in files) { "missing Lym executable metadata" }
        if (Files.exists(destination, NOFOLLOW_LINKS) && !isExecutableJar(destination)) {
            throw FileAlreadyExistsException(destination.toString(), null, "output already exists and is not a Lym executable JAR")
        }
        val manifest = files[KOTLIN_EXECUTABLE_MANIFEST] ?: jvmManifest(commandLine = true)
        val digest = writeJvmArchive(temporary, mapOf(KOTLIN_EXECUTABLE_MANIFEST to manifest) + files)
        Files.move(temporary, destination, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
        digest
    }

/** Hash the complete archive, including the central directory written by close(). */
internal fun writeJvmArchive(path: Path, entries: Map<String, ByteArray>): String {
    val digest = MessageDigest.getInstance("SHA-256")
    JarOutputStream(DigestOutputStream(Files.newOutputStream(path), digest).buffered()).use { jar ->
        for ((name, contents) in entries) {
            jar.putNextEntry(JarEntry(name).also { it.time = 0L })
            jar.write(contents)
            jar.closeEntry()
        }
    }
    return HexFormat.of().formatHex(digest.digest())
}

private fun isExecutableJar(path: Path): Boolean {
    if (!Files.isRegularFile(path, NOFOLLOW_LINKS)) return false
    return try {
        JarFile(path.toFile()).use { it.getJarEntry(JVM_METADATA_FILE) != null }
    } catch (_: IOException) {
        false
    }
}

fun jvmManifest(commandLine: Boolean): ByteArray = buildString {
    append("Manifest-Version: 1.0\r\n")
    if (commandLine) append("Main-Class: $JVM_ENTRY_CLASS\r\n")
    append("\r\n")
}.toByteArray(Charsets.UTF_8)

fun publishDirectory(output: Path, write: (Path) -> Unit) = publish(output) { temporary ->
    write(Files.createDirectory(temporary))
}

fun publish(output: Path, write: (Path) -> Unit) = stageOutput(output) { temporary, destination ->
    write(temporary)
    Files.move(temporary, destination)
    Unit
}

/** Keep a completely written file on its destination filesystem until publication finishes. */
fun <T> stageOutput(output: Path, action: (Path, Path) -> T): T {
    val destination = output.toAbsolutePath().normalize()
    val parent = destination.parent ?: throw IOException("invalid output path '$destination'")
    Files.createDirectories(parent)
    val staging = Files.createTempDirectory(parent, ".lym-export-")
    try {
        return action(staging.resolve("output"), destination)
    } finally {
        staging.toFile().deleteRecursively()
    }
}
