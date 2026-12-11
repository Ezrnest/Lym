package lymc.launcher

import java.io.ByteArrayOutputStream
import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import java.util.jar.Manifest
import javax.tools.ToolProvider
import lym.generated.LymEntry
import lymc.runtime.LymExecutionError
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class LymRuntimeTest {
    @TempDir lateinit var directory: Path

    @Test fun anApplicationJarKeepsTheOriginalCommandLineArguments() {
        val entry = loadCommandLineEntry(fixture(includeEntry = true))
        val arguments = arrayOf("12", "", "--flag", "中文")
        entry.getMethod("main", Array<String>::class.java).invoke(null, arguments)
        assertEquals(arguments.toList(), (entry.getMethod("getArguments").invoke(null) as Array<*>).toList())
    }

    @Test fun anArchiveWithoutItsOwnEntryCannotBorrowOneFromTheHostClasspath() {
        val failure = assertFailsWith<JvmArtifactException> { loadCommandLineEntry(fixture(includeEntry = false)) }
        assertContains(failure.message.orEmpty(), "missing its entry class")
    }

    @Test fun aPreparedClientRequiresLinkageBeforeLoading() {
        val jar = fixture(includeEntry = true, dependencies = mapOf(JVM_LINK_PLAN to byteArrayOf()), runnable = false)
        val failure = assertFailsWith<JvmArtifactException> { loadCommandLineEntry(jar) }
        assertContains(failure.message.orEmpty(), "requires lymc link-jvm before it can run")
    }

    @Test fun aLinkedExecutableNeedsItsIndexAtLoadTime() {
        val embedded = mapOf(jvmLibraryResource(0) to byteArrayOf(1))
        for ((count, dependencies) in listOf("1" to emptyMap(), "1" to embedded, null to embedded)) {
            val jar = fixture(includeEntry = true, dependencies = dependencies, linkedLibraryCount = count)
            val failure = assertFailsWith<JvmArtifactException> { loadCommandLineEntry(jar) }
            assertContains(failure.message.orEmpty(), "missing linked JVM library index")
        }
    }

    @Test fun executableMetadataRequiresTheCompleteLinkedIndex() {
        val malformed = fixture(includeEntry = false, linkedLibraryCount = "-1")
        assertContains(assertFailsWith<JvmArtifactException> {
            loadCommandLineEntry(malformed)
        }.message.orEmpty(), "invalid linked JVM library count")

        val dependencies = linkedJvmResources(listOf(byteArrayOf(1)))
        val truncated = fixture(includeEntry = true, dependencies = dependencies, linkedLibraryCount = "2")
        assertContains(assertFailsWith<JvmArtifactException> {
            loadCommandLineEntry(truncated)
        }.message.orEmpty(), "declares 2 linked JVM libraries, index contains 1")
    }

    @Test fun aLinkedLibraryMustMatchItsRecordedDigest() {
        fun library(marker: Int): ByteArray {
            val bytes = ByteArrayOutputStream()
            JarOutputStream(bytes).use { archive ->
                archive.putNextEntry(JarEntry("marker"))
                archive.write(marker)
                archive.closeEntry()
            }
            return bytes.toByteArray()
        }

        val dependencies = linkedJvmResources(listOf(library(1)))
        val application = fixture(includeEntry = true, dependencies = dependencies, linkedLibraryCount = "1")
        assertEquals(LymEntry::class.java.name, loadCommandLineEntry(application).name)

        val resource = jvmLibraryResource(0)
        val tampered = fixture(includeEntry = true, dependencies = dependencies + (resource to library(2)), linkedLibraryCount = "1")
        val failure = assertFailsWith<JvmArtifactException> { loadCommandLineEntry(tampered) }
        assertContains(failure.message.orEmpty(), "linked library SHA-256 mismatch for '$resource'")
    }

    @Test fun sourceAndJvmLibraryAreNotExecutable() {
        val source = Files.writeString(directory.resolve("Main.lym"), "fun main(): Nat = 1")
        assertContains(assertFailsWith<JvmArtifactException> {
            loadCommandLineEntry(source)
        }.message.orEmpty(), "requires compilation with lymc")

        val library = fixture(includeEntry = false, dependencies = mapOf(JVM_TARGET_LIBRARY to byteArrayOf()), runnable = false)
        assertContains(assertFailsWith<JvmArtifactException> {
            loadCommandLineEntry(library)
        }.message.orEmpty(), "Lym library JAR is not executable")
    }

    @Test fun anApplicationCannotShadowADifferentClassFromItsLinkedLibrary() {
        val library = ByteArrayOutputStream()
        JarOutputStream(library).use { archive ->
            archive.putNextEntry(JarEntry("lym/generated/LymEntry.class"))
            archive.write(byteArrayOf(1))
            archive.closeEntry()
        }
        val jar = fixture(includeEntry = true, dependencies = linkedJvmResources(listOf(library.toByteArray())))
        val failure = assertFailsWith<JvmArtifactException> { loadCommandLineEntry(jar) }
        assertContains(failure.message.orEmpty(), "application conflicts with linked class")
    }

    @Test fun nativeTargetsLoadThePinnedBaseClassAndCheckItsActualDescriptor() {
        fun hostClass(name: String, value: Int): ByteArray {
            val source = Files.createDirectories(directory.resolve(name)).resolve("Probe.java")
            Files.writeString(source, """
                package host;
                public class Probe {
                    public static java.math.BigInteger value() { return java.math.BigInteger.valueOf($value); }
                    public static java.math.BigInteger negative() { return java.math.BigInteger.valueOf(-1); }
                }
            """.trimIndent())
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-d", source.parent.toString(), source.toString()))
            return Files.readAllBytes(source.parent.resolve("host/Probe.class"))
        }
        val base = hostClass("base", 7)
        val spoof = hostClass("spoof", 99)
        val header = Manifest().apply {
            mainAttributes.putValue("Manifest-Version", "1.0")
            mainAttributes.putValue("Multi-Release", "true")
        }
        val output = ByteArrayOutputStream()
        JarOutputStream(output, header).use { jar ->
            for ((name, bytes) in mapOf("host/Probe.class" to base, "META-INF/versions/28/host/Probe.class" to spoof)) {
                jar.putNextEntry(JarEntry(name))
                jar.write(bytes)
                jar.closeEntry()
            }
        }
        val archive = output.toByteArray()
        val digest = jvmArchiveDigest(archive)
        val resources = pinnedNativeJvmResources(mapOf(digest to archive))
        val executable = fixture(includeEntry = true, dependencies = resources + ("host/Probe.class" to spoof))
        val caller = loadCommandLineEntry(executable)
        val descriptor = "()Ljava/math/BigInteger;"
        assertEquals(BigInteger.valueOf(7), JvmNativeHost.nat(caller, digest, "host.Probe", "value", descriptor, emptyArray()))
        assertEquals(BigInteger.valueOf(-1), JvmNativeHost.integer(caller, digest, "host.Probe", "negative", descriptor, emptyArray()))
        assertFailsWith<LymExecutionError> { JvmNativeHost.nat(caller, digest, "host.Probe", "negative", descriptor, emptyArray()) }
        assertFailsWith<JvmArtifactException> { JvmNativeHost.bool(caller, digest, "host.Probe", "value", "()Z", emptyArray()) }

        URLClassLoader(arrayOf(executable.toUri().toURL()), ClassLoader.getPlatformClassLoader()).use { loader ->
            val classpathCaller = loader.loadClass("host.Probe")
            assertEquals(BigInteger.valueOf(7), JvmNativeHost.nat(classpathCaller, digest, "host.Probe", "value", descriptor, emptyArray()))
        }
        val resource = resources.keys.single()
        val tampered = loadCommandLineEntry(fixture(includeEntry = true, dependencies = mapOf(resource to (archive + 0.toByte()))))
        assertContains(assertFailsWith<JvmArtifactException> {
            JvmNativeHost.nat(tampered, digest, "host.Probe", "value", descriptor, emptyArray())
        }.message.orEmpty(), "SHA-256 mismatch")
    }

    private fun fixture(
        includeEntry: Boolean, dependencies: Map<String, ByteArray> = emptyMap(), linkedLibraryCount: String? = null,
        runnable: Boolean = true,
    ): Path {
        val destination = directory.resolve("application.jar")
        JarOutputStream(Files.newOutputStream(destination)).use { jar ->
            fun add(path: String, bytes: ByteArray) {
                jar.putNextEntry(JarEntry(path))
                jar.write(bytes)
                jar.closeEntry()
            }
            val metadata = buildString {
                appendLine("mainClass=lym.generated.LymEntry")
                if (linkedLibraryCount != null) appendLine("$JVM_LINKED_LIBRARY_COUNT=$linkedLibraryCount")
            }
            if (runnable) add(JVM_METADATA_FILE, metadata.toByteArray())
            dependencies.forEach(::add)
            if (includeEntry) {
                val path = "lym/generated/LymEntry.class"
                val bytes = checkNotNull(LymEntry::class.java.getResourceAsStream("/$path")).use { it.readBytes() }
                add(path, bytes)
            }
        }
        return destination
    }
}
