package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.sir.SirDeclaredAccess
import org.junit.jupiter.api.io.TempDir

class ReferencePublicationTest {
    @TempDir lateinit var root: Path

    private val source = """
        package cells
        import lym.core.*
        import lym.math.nat.order.*
        public class Cell(var n: Nat) {
            public fun tick(): Unit #nothrow #noescape(this) { this.n = Nat.Succ(this.n) }
        }
        public class Sink(var ref: Cell)
        public class Failed(val objectRef: Cell): RuntimeException("test")
        public fun bump(c: Cell): Unit #nothrow #noescape(c) #modifies { c.n } {
            val alias = c
            alias.n = Nat.Succ(alias.n)
        }
        public fun raw(c: Cell): Unit #nothrow { c.n = 0 }
        public fun choose(c: Cell,d: Cell): Cell #nothrow = d
    """.trimIndent()

    @Test fun publicationChecksAllAliasesAndDoesNotWaitForAnExit() {
        val provider = root.resolve("cells").createDirectories().resolve("Cell.lym")
        CompilationSession().use { compiler ->
            val good = """
                public fun both(c: Cell,d: Cell): Nat #noescape(c) #noescape(d) {
                    if (true) { c.n = d.n } else { d.n = c.n }
                    return c.n
                }
                public fun send(c: Cell): Nat #noescape(c) {
                    val alias = c
                    bump(alias)
                    c.tick()
                    return c.n
                }
                public fun guarded(c: Cell,x: Nat): Nat #noescape(c) #requires { x == 0 } = x
            """.trimIndent()
            provider.writeText(source + "\n" + good)
            compiler.check(listOf(provider), listOf(root))
            for ((declaration, channel) in listOf(
                "c: Cell,d: Cell): Cell #noescape(c) = d" to "return",
                "c: Cell): Pair<Nat,Cell> #noescape(c) = (0,c)" to "return",
                "c: Cell): Sink #noescape(c) = Sink(c)" to "return",
                "c: Cell): Nat #noescape(c) = throw Failed(c)" to "exception",
                "c: Cell,s: Sink): Unit #noescape(c) { val old = s.ref; s.ref = c; s.ref = old }" to "write",
                "c: Cell,d: Cell,s: Sink): Unit #noescape(c) { if (false) { s.ref = d } }" to "write",
                "c: Cell,x: Nat): Nat #noescape(c) #requires { x == 0 } else throw Failed(c) = x" to "entry failure",
                "c: Cell): Unit #noescape(c) { raw(c) }" to "call",
                "n: Nat): Nat #noescape(n) = n" to "object",
                "c: Cell): Nat #noescape(unknown) = c.n" to "parameter",
            )) {
                provider.writeText(source + "\npublic fun leak(" + declaration)
                val failure = assertFailsWith<LogicDiagnostic>(declaration) { compiler.check(listOf(provider), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#noescape", message = declaration)
                assertContains(failure.message.orEmpty(), channel, message = declaration)
            }
        }
    }

    @Test fun signaturesPreservePositionsAndReplayRejectsAnUnprovedPromise() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Cell.lym")
        val snapshot = root.resolve("cells.snapshot")
        val header = root.resolve("cells.lymlib")
        provider.writeText(source)
        val choose = provider.functionName("cells.choose")
        val (original, published) = CompilationSession().use { compiler ->
            val digest = compiler.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val abi = compiler.publishInterface(listOf(provider), listOf(providerRoot), header)
            LogicLibraryInput.localSnapshot(snapshot, digest) to LogicLibraryInput(header, abi.sha256)
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        val use = """
            package use
            import cells.*
            public fun forward(c: Cell): Nat #nothrow #noescape(c) {
                val alias = c
                bump(alias)
                c.tick()
                return c.n
            }
        """.trimIndent()
        for (input in listOf(original, published)) CompilationSession(listOf(input)).use { compiler ->
            client.writeText(use)
            val proof = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.forward")
            assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
            client.writeText(use.replace("bump(alias)", "raw(alias)"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "#noescape")
        }
        val surface = assertNotNull(PublishedLogicLibrary.read(published).contents.modules.getValue("cells").surface)
        assertEquals(2, surface.effects.count { it.contract.access?.noEscape == listOf(0) })
        val contents = PublishedLogicLibrary.read(original).contents
        val module = contents.modules.getValue("cells")
        val step = module.steps.single { it.candidate.replayName == choose }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val forged = candidate.copy(access = SirDeclaredAccess(null, null, listOf(0)))
        val altered = module.copy(steps = module.steps.map { if (it === step) it.copy(candidate = forged) else it })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("cells" to altered)))
        val file = Files.write(root.resolve("forged.snapshot"), bytes)
        val input = LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)
        CompilationSession(listOf(input)).use { compiler ->
            assertFailsWith<LogicInputError> { compiler.checkLibraryFor(choose.value) }
        }
    }
}
