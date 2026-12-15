package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.ConcurrentHashMap

// Only fixed provider outputs may be shared. Keep no paths, sessions or client state from the issuing test.
internal class FixedArtifact {
    private class Snapshot(val bytes: ByteArray, val digest: String)
    private var snapshot: Snapshot? = null

    @Synchronized
    fun write(output: Path, issue: () -> String): String {
        val saved = snapshot
        if (saved != null) {
            Files.write(output, saved.bytes)
            return saved.digest
        }
        val digest = issue()
        snapshot = Snapshot(Files.readAllBytes(output), digest)
        return digest
    }

    fun publish(root: Path, module: String, files: List<Path>, libraries: List<LogicLibraryInput> = emptyList()): LogicLibraryInput {
        val output = root.resolve("$module.lymlib")
        val digest = write(output) {
            CompilationSession(libraries).use {
                it.publishInterface(files, listOf(root.resolve("sources")), output, module).sha256
            }
        }
        files.forEach(Files::delete)
        return LogicLibraryInput(output, digest)
    }
}

internal class FixedProviders {
    // Different resources can declare the same module.
    private val archives = ConcurrentHashMap<String, FixedArtifact>()

    fun publish(root: Path, relative: String, file: Path): LogicLibraryInput =
        archives.computeIfAbsent(relative) { FixedArtifact() }.publish(root, relative.substringBefore('/'), listOf(file))
}
