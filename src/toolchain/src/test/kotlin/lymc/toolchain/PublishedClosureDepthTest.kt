package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.core.termDependencies
import lymc.elab.LogicDiagnostic
import lymc.installation.PublishedModuleInterface
import lymc.signature.preludeName
import org.junit.jupiter.api.io.TempDir

class PublishedClosureDepthTest {
    @TempDir lateinit var root: Path

    @Test fun importedNestedCallsNeedEachCheckedReply() {
        val provider = root.resolve("api").createDirectories().resolve("Pick.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public fun pick(a: Nat)(b: Nat)(c: Nat): Nat #nothrow = b
        """.trimIndent())
        val archive = root.resolve("api.lymi")
        val published = CompilationSession().use {
            LogicLibraryInput(archive, it.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Call.lym")
        client.writeText("""
            package client
            import lym.core.*
            import api.pick
            public fun call(): Nat #nothrow = pick(1)(2)(3)
        """.trimIndent())
        val contents = PublishedLogicLibrary.read(published).contents
        val module = contents.modules.getValue("api")
        val surface = assertNotNull(module.surface)
        val effect = surface.effects.single()
        assertEquals(2, effect.returnedClosureDepth)
        fun withDepth(depth: Int): LogicLibraryInput {
            val altered = PublishedModuleInterface(surface.core, listOf(effect.copy(returnedClosureDepth = depth)),
                surface.signatures, surface.accessors, surface.ghostParameters, surface.nominalClasses,
                surface.pureNominalOwners, surface.purePostconditions, surface.constructorParameters)
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to module.copy(surface = altered))))
            return LogicLibraryInput(Files.write(root.resolve("depth-$depth.lymi"), bytes), ArtifactIdentity.content(bytes).hex)
        }
        CompilationSession(listOf(published)).use {
            val call = it.check(listOf(client), listOf(root)).selectExport("client.call")
            val local = call.owner.replayDependencies(call.name)
            assertContains(local.certificates.keys, call.name.child("\$normalExits"))
            assertEquals(emptySet(), local.axioms)
        }
        // The same declared return type with only one receipt cannot authorize the third group.
        val missing = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(withDepth(1))).use { it.check(listOf(client), listOf(root)) }
        }
        assertContains(missing.message.orEmpty(), "callback invocation needs")
        val excess = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(withDepth(3))).use { it.checkLibraryFor("api.pick") }
        }
        assertContains(excess.message.orEmpty(), "invalid returned callback guarantee")
    }

    @Test fun replayLinksReceiptsAcrossReusedAndInterleavedHandles() {
        val provider = root.resolve("api").createDirectories().resolve("Nested.lym")
        provider.writeText("""
            package api
            import lym.core.*
            private fun pick(a: Nat)(b: Nat)(c: Nat)(d: Nat): Nat #nothrow = b
            public fun call(x: Nat): Nat #nothrow {
                val left = pick(x)
                val right = pick(1)
                val first = left(2)
                val second = right(3)
                val saved = first(4)
                val other = second(5)(6)
                return saved(first(7)(other))
            }
        """.trimIndent())
        val archive = root.resolve("nested.snapshot")
        val snapshot = CompilationSession().use {
            LogicLibraryInput.localSnapshot(archive, it.writeLocalBuildSnapshot(listOf(provider), listOf(root), archive))
        }
        Files.delete(provider)
        CompilationSession(listOf(snapshot)).use {
            val call = it.checkLibraryFor("api.call").selectExport("api.call")
            val linked = call.owner.linkedEffectNormalExitsOf(call.name)
            assertEquals(emptySet(), linked.axioms)
            assertContains(termDependencies(linked.proof, null), preludeName("lym.program.semantics.callable.returnedClosureWith"))
        }
    }
}
