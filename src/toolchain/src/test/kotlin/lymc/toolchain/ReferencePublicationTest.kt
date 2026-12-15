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

    @Test fun onlyAnUnpublishedAllocationCanTemporarilyHoldTheProtectedObject() {
        val file = root.resolve("cells").createDirectories().resolve("Cell.lym")
        val definitions = source + "\n" + """
            public class Output(var slot: Sink)
            public fun observe(h: Sink): Nat #nothrow = h.ref.n
            public fun protectedCall(c: Cell,h: Sink): Nat #nothrow #noescape(c) = h.ref.n
            public fun fill(c: Cell,d: Cell,out: Output): Nat #nothrow #noescape(c) {
                val h = Sink(d)
                val alias = h
                alias.ref = c
                val result = h.ref.n
                h.ref = d
                return result
            }
        """.trimIndent()
        val snapshot = root.resolve("local.snapshot")
        val digest = CompilationSession().use { compiler ->
            file.writeText(definitions)
            val receipt = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for ((variant, channel) in listOf(
                definitions.replace("val h = Sink(d)", "val h = out.slot") to "field write",
                definitions.replace("alias.ref = c", "out.slot = h; alias.ref = c") to "field write",
                definitions.replace("h.ref = d", "out.slot = alias; h.ref = d") to "field write",
                definitions.replace("val result = h.ref.n", "val result = observe(alias)") to "call to 'observe'",
                definitions.replace("alias.ref = c", "val old = out.slot; old.ref = c") to "field write",
                definitions.replace("alias.ref = c", "protectedCall(c,h); alias.ref = c") to "field write",
            )) {
                file.writeText(variant)
                val error = assertFailsWith<LogicDiagnostic>(variant) { compiler.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), "#noescape")
                assertContains(error.message.orEmpty(), channel)
            }
            receipt
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val entry = compiler.checkLibraryFor("cells.fill").selectExport("cells.fill")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
        }
    }

    @Test fun factoryChecksThePublicFailureEvenWhenThePrivateWorkerOnlyReceivesProofs() {
        val provider = root.resolve("cells").createDirectories().resolve("Cell.lym")
        val definitions = source + "\n" + """
            public type Guard = fun(c: Cell,x: Nat): Unit #nothrow #noescape(c) #requires { x == 0 } else throw Failed(c)
            public fun make(): Guard #nothrow = { c,x -> { c.n = x } }
        """.trimIndent()
        CompilationSession().use { compiler ->
            for (bad in listOf(
                definitions,
                definitions.substringBefore("public fun make") + "public fun run(f: Guard): Nat #nothrow = 0",
                source + "\npublic fun run<A: Type>(c: Cell,n: Nat,a:A): Nat #noescape(c) #requires { n == 0 } else throw Failed(c) = n",
            )) {
                provider.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(root)) }
                assertContains(failure.message.orEmpty(), "parameter 1 through entry failure")
            }
            provider.writeText(definitions.replace(" else throw Failed(c)", ""))
            compiler.check(listOf(provider), listOf(root))
        }
    }

    @Test fun recursivePeersAndCallbackWorkersMustProtectTheInvokedObject() {
        val provider = root.resolve("cells").createDirectories().resolve("Cell.lym")
        val definitions = source + "\n" + """
            public type Step = fun(target: Cell): Unit #nothrow #noescape(target)
            public type Plain = fun(target: Cell): Unit #nothrow
            public fun send(c: Cell, act: Step): Nat #nothrow #noescape(c) {
                act(c)
                return c.n
            }
            public fun run(c: Cell, d: Cell, f: fun(): Unit #nothrow #noescape(c)): Nat #noescape(c) #nothrow {
                f()
                return c.n
            }
            public fun viaBound(c: Cell): Nat #nothrow #noescape(c) {
                val caller: fun(): Unit #nothrow #noescape(c) = c.tick
                caller()
                return c.n
            }
            public fun local(c: Cell): Nat #nothrow #noescape(c) {
                val act: Step = { target -> { target.n = Nat.Succ(target.n) } }
                return send(c, act)
            }
            mutual {
                public fun first(c: Cell,again: Bool): Unit #noescape(c) {
                    if (again) { second(false,c) } else { c.n = Nat.Succ(c.n) }
                }
                private fun second(again: Bool,c: Cell): Unit #noescape(c) { first(c,again) }
            }
        """.trimIndent()
        val snapshot = root.resolve("group.snapshot")
        CompilationSession().use { compiler ->
            for (bad in listOf(
                definitions.replace("act: Step):", "act: Plain):"),
                definitions.replace("f: fun(): Unit #nothrow #noescape(c)", "f: fun(): Unit #nothrow #noescape(d)"),
                definitions.replace("private fun second(again: Bool,c: Cell): Unit #noescape(c)",
                    "private fun second(again: Bool,c: Cell): Unit"),
                definitions.replace("target.n = Nat.Succ(target.n)", "raw(target)"),
                definitions.replace("= c.tick", "= { -> raw(c) }"),
            )) {
                provider.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#noescape")
            }
            provider.writeText(definitions)
            val digest = compiler.writeLocalBuildSnapshot(listOf(provider), listOf(root), snapshot)
            val name = provider.functionName("cells.local")
            Files.delete(provider)
            compiler.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(snapshot, digest)))
            val checked = compiler.checkLibraryFor(name.value)
            assertNotNull(checked.effectExecutionEntry("cells.local"))
            assertNotNull(checked.effectExecutionEntry("cells.first"))
        }
    }

    @Test fun aScopedHandleCanBeCalledButCannotReachAPublicationChannel() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("actions").createDirectories().resolve("Scope.lym")
        val preamble = """
            package actions
            import lym.core.*
            public type Action = fun(n: Nat): Nat #nothrow #terminating #reads {} #modifies {}
            public class Sink(var stored: Action)
            public fun apply(f: Action,n: Nat): Nat #terminating #nothrow #noescape(f) {
                val invoke = f
                return invoke(n)
            }
            public fun plain(f: Action,n: Nat): Nat #nothrow = f(n)
            public fun transfer(f: Action,n: Nat): Nat #nothrow #noescape(f) = apply(f,n)
            public fun first(f: Action,g: Action): Nat #nothrow #noescape(f) = f(1)
        """.trimIndent()
        val exposed = "public fun save(f: Action,s: Sink): Nat #nothrow { val n = f(1); s.stored = f; return n }"
        val snapshot = root.resolve("actions.snapshot")
        val surface = root.resolve("actions.lymlib")
        val inputs = CompilationSession().use { compiler ->
            for ((variant, reason) in listOf(
                "f: Action): Action #noescape(f) = f" to "return type",
                "f: Action): Sink #noescape(f) = Sink(f)" to "return type",
                "f: Action,s: Sink): Nat #noescape(f) { val g = f; val n = g(1); val old = s.stored; s.stored = g; s.stored = old; return n }" to "field write",
                "f: Action,s: Sink): Unit #noescape(f) { if (false) { s.stored = f } }" to "field write",
                "f: Action,g: Action): Nat #noescape(f) = first(g,f)" to "call to 'first'",
                "f: Action): Nat #noescape(f) = plain(f,1)" to "call to 'plain'",
                "f: fun(): Nat #nothrow): Nat #noescape(f) = f()" to "write bound",
                "s: Sink,f: fun(): Nat #nothrow #modifies {s.stored}): Nat #noescape(f) = f()" to "callback write",
                "f: fun(): Nat #throws RuntimeException #modifies {}): Nat #noescape(f) = f()" to "callback invocation",
            )) {
                provider.writeText(preamble + "\npublic fun escape(" + variant)
                val failure = assertFailsWith<LogicDiagnostic>(variant) { compiler.check(listOf(provider), listOf(providerRoot)) }
                assertContains(failure.message.orEmpty(), "#noescape", message = variant)
                assertContains(failure.message.orEmpty(), reason, message = variant)
            }
            // The identical write is a legal program with no such promise.
            provider.writeText(preamble + "\n" + exposed)
            val digest = compiler.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val header = compiler.publishInterface(listOf(provider), listOf(providerRoot), surface)
            listOf(LogicLibraryInput.localSnapshot(snapshot, digest), LogicLibraryInput(surface, header.sha256))
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val entry = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        for (input in inputs) CompilationSession(listOf(input)).use { session ->
            val relay = """
                package use
                import actions.*
                public fun run(f: Action): Nat #nothrow #noescape(f) = transfer(f,1)
            """.trimIndent()
            entry.writeText(relay)
            session.check(listOf(entry), listOf(clientRoot))
            entry.writeText(relay.replace("transfer(f,1)", "plain(f,1)"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(entry), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "#noescape")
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
