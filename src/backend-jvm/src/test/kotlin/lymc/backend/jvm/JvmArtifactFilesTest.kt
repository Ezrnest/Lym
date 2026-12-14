package lymc.backend.jvm

import java.nio.file.FileAlreadyExistsException
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.compiler.backend.writeJvmJar
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_METADATA_FILE
import org.junit.jupiter.api.io.TempDir

class JvmArtifactFilesTest {
    @TempDir lateinit var directory: Path

    @Test fun executablePublicationPreservesExistingFilesUntilAReplacementIsComplete() {
        val source = Files.writeString(directory.resolve("Main.lym"), "fun main(): Nat = 1")
        val sourceBytes = Files.readAllBytes(source)
        val entry = JVM_ENTRY_CLASS.replace('.', '/') + ".class"
        val metadata = "mainClass=$JVM_ENTRY_CLASS\n".encodeToByteArray()
        val original = mapOf(JVM_METADATA_FILE to metadata, entry to byteArrayOf(1))
        val replacement = original + (entry to byteArrayOf(2))
        assertContains(assertFailsWith<FileAlreadyExistsException> {
            writeJvmJar(source, original)
        }.message.orEmpty(), "is not a Lym executable JAR")
        assertContentEquals(sourceBytes, Files.readAllBytes(source))

        val executable = directory.resolve("Main.jar")
        writeJvmJar(executable, original)
        val originalBytes = Files.readAllBytes(executable)
        // Fail after writing the valid entries but before publishing the replacement.
        val oversizedName = "x".repeat(65_536)
        assertFailsWith<IllegalArgumentException> {
            writeJvmJar(executable, replacement + (oversizedName to byteArrayOf()))
        }
        assertContentEquals(originalBytes, Files.readAllBytes(executable))

        val digest = writeJvmJar(executable, replacement)
        assertEquals(ArtifactIdentity.file(executable).hex, digest)
        JarFile(executable.toFile()).use { archive ->
            assertContentEquals(replacement.getValue(entry), archive.getInputStream(archive.getJarEntry(entry)).use { it.readBytes() })
        }
    }
}
