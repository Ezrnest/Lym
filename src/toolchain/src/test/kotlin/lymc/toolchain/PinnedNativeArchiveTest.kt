package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import org.junit.jupiter.api.io.TempDir

class PinnedNativeArchiveTest {
    @TempDir lateinit var root: Path

    object Host {
        @JvmStatic fun keep(value: Boolean) = value
        @JvmStatic fun keep(value: String) = value
        @JvmStatic fun flip(value: Boolean) = !value
    }

    private val owner = Host::class.java.name
    private val entry = owner.replace('.', '/') + ".class"

    private fun hostJar(vararg resources: String): Path {
        val path = root.resolve("host.jar")
        JarOutputStream(Files.newOutputStream(path)).use { jar ->
            jar.putNextEntry(JarEntry(entry))
            checkNotNull(Host::class.java.getResourceAsStream("/$entry")).use { it.copyTo(jar) }
            jar.closeEntry()
            for (resource in resources) {
                jar.putNextEntry(JarEntry(resource))
                jar.closeEntry()
            }
        }
        return path
    }

    private fun reject(message: String): Nothing = error(message)

    @Test fun multipleBindingsUseTheSameAuthenticatedBaseClass() {
        val path = hostJar("META-INF/versions/28/$entry", "module-info.class")
        val digest = ArtifactIdentity.file(path)
        val archive = PinnedNativeArchive.read(path, digest.hex, ::reject)
        assertEquals(listOf("(Ljava/lang/String;)Ljava/lang/String;", "(Z)Z"), archive.descriptorsOf(owner, "keep", ::reject))
        Files.write(path, byteArrayOf(1))
        archive.image.copyBytes().fill(0)
        assertEquals(listOf("(Z)Z"), archive.descriptorsOf(owner, "flip", ::reject))
        assertEquals(digest, ArtifactIdentity.content(archive.image.copyBytes()))
        assertContains(assertFailsWith<IllegalStateException> {
            PinnedNativeArchive.read(path, digest.hex, ::reject)
        }.message.orEmpty(), "SHA-256 mismatch")
    }

    @Test fun aDuplicateClassOutsideTheSelectedOwnerInvalidatesTheArchive() {
        val path = hostJar("HelperA.class", "HelperB.class")
        // JarOutputStream forbids duplicate names. Rename the second entry in both ZIP headers without changing lengths.
        val entries = Files.readAllBytes(path).toString(Charsets.ISO_8859_1)
        Files.write(path, entries.replace("HelperB.class", "HelperA.class").toByteArray(Charsets.ISO_8859_1))
        assertContains(assertFailsWith<IllegalStateException> {
            PinnedNativeArchive.read(path, ArtifactIdentity.file(path).hex, ::reject)
        }.message.orEmpty(), "duplicate native class 'HelperA.class'")
    }
}
