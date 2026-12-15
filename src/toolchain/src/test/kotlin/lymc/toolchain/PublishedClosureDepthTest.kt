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
import lymc.installation.EffectProofs
import lymc.installation.PublishedModuleInterface
import lymc.signature.preludeName
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class PublishedClosureDepthTest {
    @TempDir lateinit var root: Path

    @Test fun anIssuedContractRequiresAnActualContractOnItsPublicReturnType() {
        val provider = root.resolve("api").createDirectories().resolve("Keep.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun keep(): Keep #nothrow = { x -> x }
            public fun plain(): (fun(x: Nat): Nat #nothrow) #nothrow = { x -> 0 }
        """.trimIndent())
        val declared = provider.functionNames()
        val archive = root.resolve("api.lymi")
        val published = CompilationSession().use {
            LogicLibraryInput(archive, it.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val contents = PublishedLogicLibrary.read(published).contents
        val module = contents.modules.getValue("api")
        val surface = assertNotNull(module.surface)
        val effects = surface.effects.associateBy { it.name }
        val checked = effects.getValue(declared("api.keep"))
        val plain = effects.getValue(declared("api.plain"))
        assertEquals(true, checked.returnsContractedClosure)
        assertEquals(false, plain.returnsContractedClosure)
        assertEquals(1, checked.returnedClosureDepth)
        assertEquals(1, plain.returnedClosureDepth)
        fun change(name: String, advertised: Boolean): LogicLibraryInput {
            val changed = surface.effects.map {
                if (it.name == declared(name)) it.copy(returnsContractedClosure = advertised) else it
            }
            val altered = PublishedModuleInterface(surface.core, changed, surface.signatures, surface.accessors,
                surface.ghostParameters, surface.nominalClasses, surface.pureNominalOwners, surface.purePostconditions,
                surface.constructorParameters)
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to module.copy(surface = altered))))
            return LogicLibraryInput(Files.write(root.resolve("$name.lymi"), bytes), ArtifactIdentity.content(bytes).hex)
        }
        val forged = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(change("api.plain", true))).use { it.checkLibraryFor("api.plain") }
        }
        assertContains(forged.message.orEmpty(), "invalid returned callback contract")
        val client = root.resolve("client").createDirectories().resolve("Call.lym")
        val calls = """
            package client
            import lym.core.*
            import api.*
            public fun call(n: Nat): Nat #nothrow #ensures { result == n } {
                val left = keep()
                val x = left(n)
                val right = keep()
                return left(right(x))
            }
        """.trimIndent()
        CompilationSession(listOf(published)).use { session ->
            client.writeText(calls)
            val call = session.check(listOf(client), listOf(root)).selectExport("client.call")
            assertEquals(emptySet(), call.owner.replayDependencies(call.name).axioms)
            for (bad in listOf(
                calls.replace("left(n)", "left(0)"),
                calls.replace("right = keep()", "right = plain()"),
                calls.replace("#nothrow #ensures", "#nothrow #terminating #ensures"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(root)) }
            }
        }
        client.writeText(calls)
        val missing = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(change("api.keep", false))).use { it.check(listOf(client), listOf(root)) }
        }
        assertContains(missing.message.orEmpty(), "could not establish #ensures")
    }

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

    @Test fun nestedCallbackAliasesPreserveBothCheckedRepliesAcrossPublication() {
        val calls = """
            val a = plain(1)(2)(3)
            val b = aliased(a)(4)(5)
            return wrapped(b)(6)(7)
        """
        val provider = root.resolve("api").createDirectories().resolve("Aliases.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public type Action = fun(Nat): Nat #nothrow
            public type Two = fun(Nat): Action #nothrow
            public type Wrap<A> = fun(Nat): A #nothrow
            private fun first(a: Nat)(b: Nat)(c: Nat): Nat #nothrow #ensures { result == a } = a
            public fun plain(a: Nat)(b: Nat)(c: Nat): Nat #nothrow = a
            public fun aliased(x: Nat): Two #nothrow = first(x)
            public fun wrapped(x: Nat): Wrap<Action> #nothrow = first(x)
            private fun localCall(): Nat #nothrow { $calls }
        """.trimIndent())
        val archive = root.resolve("api.lymi")
        val published = CompilationSession().use {
            LogicLibraryInput(archive, it.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val surface = assertNotNull(PublishedLogicLibrary.read(published).contents.modules.getValue("api").surface)

        val client = root.resolve("client").createDirectories().resolve("Call.lym")
        client.writeText("""
            package client
            import lym.core.*
            import api.*
            public fun call(): Nat #nothrow { $calls }
        """.trimIndent())
        CompilationSession(listOf(published)).use {
            val api = it.checkLibraryFor("api.plain")
            val expected = listOf("api.plain", "api.aliased", "api.wrapped").associate { name -> api.declarationName(name) to 2 }
            assertEquals(expected, surface.effects.associate { effect -> effect.name to effect.returnedClosureDepth })
            val call = it.check(listOf(client), listOf(root)).selectExport("client.call")
            val replay = call.owner.replayDependencies(call.name)
            assertContains(replay.certificates.keys, call.name.child("\$normalExits"))
            assertEquals(emptySet(), replay.axioms)
        }
    }

    @Test fun forwardedFactoriesPublishOnlyTheRemainingLayersAndReplayAtTheActualReturn() {
        val provider = root.resolve("factories").createDirectories().resolve("Layers.lym")
        val definitions = Files.readString(testResource("fixtures/program-contracts/factories/provider/factories/Layers.lym"))
        provider.writeText(definitions + "\n" + """
            public fun call(a: Cell,b: Cell,n: Nat): Nat #nothrow {
                val select = selectFor(a,b)
                val first = select(true)
                val second = selectWriter(a,b,false)
                return first(second(n))
            }
        """.trimIndent())
        val names = provider.functionNames()
        val snapshot = root.resolve("layers.snapshot")
        val archive = root.resolve("layers.lymi")
        val (saved, published) = CompilationSession().use { session ->
            val saved = LogicLibraryInput.localSnapshot(snapshot,
                session.writeLocalBuildSnapshot(listOf(provider), listOf(root), snapshot))
            saved to LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val effects = assertNotNull(PublishedLogicLibrary.read(published).contents.modules.getValue("factories").surface).effects
        fun depth(name: String): Int {
            val effect = effects.single { it.name == names("factories.$name") }
            assertEquals(name != "call", effect.forwardsValueClosure)
            assertEquals(false, effect.returnsContractedClosure)
            return effect.returnedClosureDepth
        }
        assertEquals(4, depth("start"))
        assertEquals(3, depth("factory"))
        assertEquals(2, depth("selectFor"))
        assertEquals(1, depth("selectWriter"))
        assertEquals(0, depth("call"))
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("client").createDirectories().resolve("Use.lym")
        val calls = """
            package client
            import lym.core.*
            import factories.*
            public fun interleave(a: Cell,b: Cell,n: Nat): Nat #nothrow #ensures { result == n } {
                val select = selectFor(a,b)
                val first = select(false)
                val x = first(n)
                val second = selectWriter(a,b,true)
                val y = second(x)
                check { y == x } by proof { @assumption() }
                return first(y)
            }
        """.trimIndent()
        val clientSnapshot = root.resolve("client.snapshot")
        val issued = CompilationSession(listOf(published)).use { session ->
            client.writeText(calls)
            val digest = session.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), clientSnapshot)
            client.writeText(calls.replace("first(y)", "first(0)"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            Files.delete(client)
            LogicLibraryInput.localSnapshot(clientSnapshot, digest)
        }
        CompilationSession(listOf(published, issued)).use { restored ->
            val call = restored.checkLibraryFor("client.interleave").selectExport("client.interleave")
            assertEquals(emptySet(), call.owner.replayDependencies(call.name).axioms)
        }
        CompilationSession(listOf(saved)).use { restored ->
            val call = restored.checkLibraryFor("factories.call").selectExport("factories.call")
            val linked = call.owner.linkedEffectNormalExitsOf(call.name)
            assertEquals(emptySet(), linked.axioms)
            assertContains(termDependencies(linked.proof, null), preludeName("lym.program.semantics.callable.returnedClosureWith"))
            val replay = call.owner.replayDependencies(call.name)
            assertEquals(emptySet(), replay.axioms)
            assertContains(replay.certificates.keys, names("factories.selectWriter").child("\$returnedValueClosure"))
        }
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("factories")
        val step = module.steps.single { it.candidate.replayName == names("factories.selectWriter") }
        val proof = assertNotNull(step.effectProofs)
        val normal = assertNotNull(proof.normalExits)
        assertNotNull(normal.returnedValueClosure)
        for (replacement in listOf(null, assertNotNull(normal.returnedClosure))) {
            val changed = EffectProofs(normal.copy(returnedValueClosure = replacement), proof.dataAccess, proof.postconditions,
                proof.purity, proof.publicObservation, proof.termination, proof.completionPoints, proof.literalWorkers)
            val steps = module.steps.map { if (it === step) it.copy(effectProofs = changed) else it }
            val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("factories" to module.copy(steps = steps))))
            val forged = Files.write(root.resolve("forged.snapshot"), bytes)
            assertFailsWith<LogicInputError> {
                CompilationSession(listOf(LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex))).use {
                    it.checkLibraryFor("factories.call")
                }
            }
        }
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
