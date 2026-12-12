package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.application.writeJvmLibraryArchive
import lymc.launcher.JVM_TARGET_LIBRARY
import org.junit.jupiter.api.io.TempDir

class JvmLibraryArchiveTest {
    @TempDir lateinit var root: Path

    private val chunkSize = 1024 * 1024

    private fun fullLibrary(chunk: ByteArray) = (0 until 64).associate { "Module$it.class" to chunk }

    @Test fun theExpandedLimitIncludesTheReceiptAndPreservesPreviousOutput() {
        val output = root.resolve("api.jar")
        val entries = fullLibrary(ByteArray(chunkSize))
        val digest = writeJvmLibraryArchive(output, entries)
        JarFile(output.toFile()).use { jar ->
            assertEquals(64L * chunkSize, jar.entries().asSequence().sumOf { it.size })
        }
        assertContains(assertFailsWith<IllegalArgumentException> {
            writeJvmLibraryArchive(output, entries + (JVM_TARGET_LIBRARY to byteArrayOf(1)))
        }.message.orEmpty(), "expanded JVM library exceeds the byte limit")
        assertEquals(digest, ArtifactIdentity.file(output).hex)
    }

    @Test fun incompressibleEntriesCanFitTheExpandedBudgetButExceedTheArchiveLimit() {
        val output = root.resolve("oversized.jar")
        // Each ZIP entry has an independent compression stream. Reuse the same input buffer for every entry.
        val entries = fullLibrary(Random(1).nextBytes(chunkSize))
        assertContains(assertFailsWith<IllegalArgumentException> {
            writeJvmLibraryArchive(output, entries)
        }.message.orEmpty(), "JVM library '$output' exceeds the byte limit")
        assertFalse(Files.exists(output))
    }
}
