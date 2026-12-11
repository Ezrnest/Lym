package lymc.compiler.backend

import java.io.ByteArrayOutputStream
import java.io.File
import java.io.PrintStream
import java.nio.file.Files
import java.nio.file.Path
import lymc.launcher.JvmCommandLineAbi
import org.jetbrains.kotlin.cli.common.ExitCode
import org.jetbrains.kotlin.cli.jvm.K2JVMCompiler
import org.jetbrains.kotlin.config.KotlinCompilerVersion

class KotlinBackendException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)

const val JVM_TARGET = "28"
const val JVM_ENABLE_PREVIEW = "--enable-preview"
val kotlinJvmCompilerVersion: String get() = KotlinCompilerVersion.VERSION
val kotlinJvmCompilerFlags: List<String> = java.util.List.of(
    "-jvm-target", JVM_TARGET, "-Xjvm-enable-preview", "-Xfull-value-classes", "-Xvalhalla-value-classes",
    // Checked layouts establish non-null operands. Native entry adapters validate their own results.
    "-Xno-call-assertions",
)

fun kotlinStdlib(): Path = Path.of(Unit::class.java.protectionDomain.codeSource.location.toURI())

/** Compile the generated entry and any provider classes in their own JVM packages. */
fun compileKotlinJvmSources(
    sources: Map<String, String>, dependencies: List<Map<String, ByteArray>> = emptyList(), usesHostRuntime: Boolean = false,
): Map<String, ByteArray> {
    require(sources.isNotEmpty()) { "no generated Kotlin sources" }
    for (fileName in sources.keys) {
        require(fileName.endsWith(".kt") && Path.of(fileName).fileName.toString() == fileName) {
            "invalid Kotlin source file name '$fileName'"
        }
    }
    val directory = Files.createTempDirectory("lym-kotlinc")
    try {
        val inputs = sources.map { (fileName, source) -> Files.writeString(directory.resolve(fileName), source) }
        val classes = Files.createDirectory(directory.resolve("classes"))
        val classpath = buildList {
            if (usesHostRuntime) add(Path.of(JvmCommandLineAbi::class.java.protectionDomain.codeSource.location.toURI()))
            for ((index, files) in dependencies.withIndex()) {
                val location = Files.createDirectory(directory.resolve("dependency-$index"))
                for ((name, bytes) in files) {
                    val target = location.resolve(name).normalize()
                    require(target.startsWith(location) && target != location) { "invalid JVM dependency class '$name'" }
                    Files.createDirectories(target.parent)
                    Files.write(target, bytes)
                }
                add(location)
            }
        }
        compileKotlinJvmSources(inputs, classes, classpath)
        return Files.walk(classes).use { paths ->
            paths.filter(Files::isRegularFile).sorted().toList().associate { path ->
                classes.relativize(path).joinToString("/") to Files.readAllBytes(path)
            }
        }
    } finally {
        directory.toFile().deleteRecursively()
    }
}

fun compileKotlinJvmSources(
    sources: List<Path>, output: Path, dependencies: List<Path> = emptyList(), moduleName: String? = null,
) {
    if (sources.isEmpty()) return
    val classpath = (listOf(kotlinStdlib()) + dependencies).joinToString(File.pathSeparator)
    val arguments = buildList {
        addAll(kotlinJvmCompilerFlags)
        add("-no-stdlib")
        add("-no-reflect")
        if (moduleName != null) addAll(listOf("-module-name", moduleName))
        addAll(listOf("-classpath", classpath, "-d", output.toString()))
        sources.mapTo(this, Path::toString)
    }
    val messages = ByteArrayOutputStream()
    val result = PrintStream(messages, true, Charsets.UTF_8).use { diagnostics ->
        K2JVMCompiler().exec(diagnostics, *arguments.toTypedArray())
    }
    if (result != ExitCode.OK) {
        val subject = moduleName?.let { " for module '$it'" }.orEmpty()
        throw KotlinBackendException("Kotlin compilation failed$subject ($result)\n${messages.toString(Charsets.UTF_8).trim()}")
    }
}
