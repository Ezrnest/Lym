package lymc.backend.jvm

import java.nio.ByteBuffer
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.application.CheckedJvmLinkPlan
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LibraryRequirement
import lymc.backend.jvm.application.linkPlanResource
import lymc.compiler.backend.KotlinBackendException
import lymc.compiler.backend.writeJvmArchive
import lymc.launcher.JVM_LINK_PLAN
import lymc.launcher.JVM_METADATA_FILE
import lymc.launcher.isJvmLinkedResource
import lymc.launcher.linkedJvmResources
import org.junit.jupiter.api.io.TempDir

class JvmLinkInputTest {
    @TempDir lateinit var root: Path

    @Test fun reloadsThePinnedClientAndPlanWithoutReadingTheOldDeployment() {
        val symbol = "library.read"
        val origin = ArtifactIdentity.content(byteArrayOf(1)).hex
        val abi = ArtifactIdentity.content(byteArrayOf(2)).hex
        val plan = CheckedJvmLinkPlan(mapOf(symbol to LibraryRequirement(origin, abi)), mapOf(symbol to origin))
        val resource = linkPlanResource(plan)
        val name = "lym/generated/LymEntry.class"
        val clientClass = byteArrayOf(1, 2, 3)
        val linked = root.resolve("linked.jar")
        val previous = linkedJvmResources(listOf(byteArrayOf(4, 5, 6)))
        writeJvmArchive(linked, mapOf(name to clientClass, JVM_METADATA_FILE to byteArrayOf()) + resource + previous)
        val linkedDigest = ArtifactIdentity.file(linked).hex
        val original = JvmLinkInput.read(linked, linkedDigest)
        val prepared = root.resolve("prepared.jar")
        val digest = original.write(prepared)
        assertEquals(linkedDigest, ArtifactIdentity.file(linked).hex)
        assertEquals(ArtifactIdentity.file(prepared).hex, digest)
        JvmLinkInput.read(prepared, digest)
        JarFile(prepared.toFile()).use { archive ->
            fun contents(path: String) = archive.getInputStream(archive.getJarEntry(path)).use { it.readBytes() }
            assertContentEquals(clientClass, contents(name))
            assertContentEquals(resource.second, contents(JVM_LINK_PLAN))
            assertNull(archive.getJarEntry(JVM_METADATA_FILE))
            assertEquals(emptyList(), archive.entries().asSequence().map { it.name }.filter(::isJvmLinkedResource).toList())
        }

        assertContains(assertFailsWith<IllegalArgumentException> {
            JvmLinkInput.read(prepared, origin)
        }.message.orEmpty(), "SHA-256 does not match")
    }

    @Test fun refusesToPublishAClientOneByteOverTheExpandedLimit() {
        val chunk = ByteArray(1024 * 1024)
        val files = buildMap {
            put("lym/generated/LymEntry.class", byteArrayOf(1))
            repeat(64) { put("resource-$it", chunk) }
        }
        val client = JvmLinkInput(files, CheckedJvmLinkPlan(emptyMap(), emptyMap()))
        val output = root.resolve("oversized.jar")
        assertContains(assertFailsWith<IllegalArgumentException> {
            client.write(output)
        }.message.orEmpty(), "expanded JVM client exceeds the byte limit")
        assertFalse(Files.exists(output))
    }

    @Test fun countsTheManifestAndPlanAgainstTheArchiveEntryLimit() {
        val empty = byteArrayOf()
        val files = buildMap {
            put("lym/generated/LymEntry.class", byteArrayOf(1))
            repeat(65_534) { put("resource-$it", empty) }
        }
        val client = JvmLinkInput(files, CheckedJvmLinkPlan(emptyMap(), emptyMap()))
        val output = root.resolve("too-many.jar")
        assertContains(assertFailsWith<IllegalArgumentException> {
            client.write(output)
        }.message.orEmpty(), "too many archive entries")
        assertFalse(Files.exists(output))
    }

    @Test fun rejectsPinnedClientsWithRetiredByteAndScalarEntryPlans() {
        val plan = CheckedJvmLinkPlan(emptyMap(), emptyMap())
        val entry = "lym/generated/LymEntry.class" to byteArrayOf(1)
        val retired = mapOf("byte-chunk" to 0x4C594D02, "hashed-methods" to 0x4C594D03, "host-scalar" to 0x4C594D04)
        for ((kind, version) in retired) {
            val oldPlan = ByteBuffer.wrap(linkPlanResource(plan).second).putInt(version).array()
            val old = root.resolve("$kind.jar")
            writeJvmArchive(old, mapOf(entry, JVM_LINK_PLAN to oldPlan))
            assertContains(assertFailsWith<IllegalArgumentException> {
                JvmLinkInput.read(old, ArtifactIdentity.file(old).hex)
            }.message.orEmpty(), "unsupported JVM link plan; recompile")
        }
    }

    @Test fun anOldExecutableRequiresRecompilationBeforeLinkage() {
        val old = root.resolve("old.jar")
        writeJvmArchive(old, mapOf(JVM_METADATA_FILE to byteArrayOf()))
        assertContains(assertFailsWith<KotlinBackendException> {
            JvmLinkInput.read(old, ArtifactIdentity.file(old).hex)
        }.message.orEmpty(), "has no checked link plan; recompile")
    }
}
