package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.sir.EffectLiteralWorkerCandidate
import org.junit.jupiter.api.io.TempDir

class EffectCallbackContractTest {
    @TempDir lateinit var root: Path

    @Test fun savedHandlesAndForwardedCallsUseThePublishedPredicate() {
        val file = root.resolve("steps").createDirectories().resolve("Library.lym")
        file.writeText("""
            package steps
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun twice(f: Keep, n: Nat): Nat #nothrow #ensures { result == n } = f(f(n))
            public fun keep(n: Nat): Nat #nothrow #ensures { result == n } = n
            public fun local(n: Nat): Nat #nothrow #ensures { result == n } {
                val cb: Keep = { x -> x }
                return cb(n)
            }
        """.trimIndent())
        val header = root.resolve("steps.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), listOf(root), header) }
        Files.delete(file)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val program = """
            package client
            import steps.*
            public fun saved(f: Keep, x: Nat): Nat #nothrow #ensures { result == x } {
                val cb = f
                return cb(cb(x))
            }
            public fun forward(f: Keep, x: Nat): Nat #nothrow #ensures { result == x } = twice(f, x)
            public fun entry(x: Nat): Nat #nothrow #ensures { result == x } = twice(keep, x)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(program)
            val checked = session.check(listOf(client), listOf(root)).selectExport("client.entry")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf("twice(keep, 0)", "twice({ n -> 0 }, x)")) {
                client.writeText(program.replace("twice(keep, x)", bad))
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(root)) }
            }
        }
    }

    @Test fun droppingBothTheWorkerClauseAndItsProofCannotForgeAHandle() {
        val file = root.resolve("binding").createDirectories().resolve("Maker.lym")
        file.writeText("""
            package binding
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun make(): Keep #nothrow = { x -> x }
        """.trimIndent())
        val name = file.functionNames()("binding.make")
        val archive = root.resolve("maker.snapshot")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput.localSnapshot(archive, publisher.writeLocalBuildSnapshot(listOf(file), listOf(root), archive))
        }
        Files.delete(file)
        fun check(library: LogicLibraryInput) = CompilationSession(listOf(library)).use {
            it.checkLibraryFor(name.value).selectExport(name.value)
        }
        val checked = check(input)
        val deps = checked.owner.replayDependencies(name)
        assertEquals(emptySet(), deps.axioms)
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("binding")
        val changed = module.steps.map { step ->
            if (step.candidate.replayName != name) return@map step
            val program = step.candidate as DeclarationCandidate.EffectProgram
            val proofs = assertNotNull(step.effectProofs)
            val actual = program.literalWorkers.single()
            assertEquals(1, actual.postconditions.size)
            val stripped = EffectLiteralWorkerCandidate(actual.sir, actual.definition, actual.loopWorkers)
            val proof = proofs.literalWorkers.single()
            step.copy(candidate = program.copy(literalWorkers = listOf(stripped)),
                effectProofs = EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions, proofs.purity,
                    proofs.publicObservation, proofs.termination, proofs.completionPoints,
                    listOf(EffectProofs(proof.normalExits, proof.dataAccess, emptyList()))))
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("binding" to module.copy(steps = changed))))
        val forged = Files.write(root.resolve("missing.snapshot"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            check(LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "lacks the requested #ensures")
    }

    @Test fun aWeakerViewCanForgetButCannotInventAResultLaw() {
        val file = root.resolve("views").createDirectories().resolve("Views.lym")
        val source = """
            package views
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public type Plain = fun(x: Nat): Nat #nothrow
            public type Zero = fun(x: Nat): Nat #nothrow #ensures { result == 0 }
            public fun apply(f: Keep): Nat #nothrow {
                val g: Plain = f
                return g(4)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("views.apply")
            for (bad in listOf(
                source.replace("g: Plain", "g: Zero"),
                source.replace("f: Keep", "f: Plain").replace("g: Plain", "g: Keep"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun eachInvocationUsesTheHeapAtItsOwnEntry() {
        val file = root.resolve("state").createDirectories().resolve("Counter.lym")
        val source = """
            package state
            import lym.core.*
            public class Counter(var value: Nat)
            public fun twice(c: Counter, f: fun(x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) }, n: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } = f(f(n))
            public fun run(c: Counter, n: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
                twice(c, { x -> { c.value = Nat.Succ(c.value); x } }, n)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.run")
            for (bad in listOf(
                source.replace("f(f(n))", "f(n)"),
                source.replace("c.value = Nat.Succ(c.value)", "c.value = 0"),
                source.replace("c.value = Nat.Succ(c.value); ", ""),
                source.replace("run(c: Counter,", "run(c: Counter, d: Counter,").replace("c.value = Nat.Succ(c.value)", "d.value = Nat.Succ(d.value)"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun callbacksUseTheActualObjectOperandAcrossPublication() {
        val file = root.resolve("state").createDirectories().resolve("Counter.lym")
        file.writeText("""
            package state
            import lym.core.*
            public class Counter(var value: Nat)
            public type Step = fun(c: Counter, n: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures { result == n }
            public fun apply(f: Step, c: Counter, x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) }
                #ensures { result == x } = f(c, f(c, x))
        """.trimIndent())
        val header = root.resolve("counter.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), listOf(root), header) }
        Files.delete(file)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val program = """
            package client
            import state.*
            import lym.core.*
            public fun run(c: Counter, d: Counter, x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } #ensures { result == x } =
                apply({ box, y -> { box.value = Nat.Succ(box.value); y } }, c, x)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(program)
            val checked = session.check(listOf(client), listOf(root)).selectExport("client.run")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf(
                program.replace("}, c, x)", "}, d, x)"),
                program.replace("; y }", "; 0 }"),
                program.replace("box.value =", "c.value ="),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(root)) }
            }
        }
    }

    @Test fun aLocalClosureRetainsItsActualCaptureAfterAnotherBinding() {
        val file = root.resolve("state").createDirectories().resolve("Local.lym")
        val source = """
            package state
            import lym.core.*
            public class Cell(var value: Nat)
            public fun local(c: Cell, d: Cell, x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
                val tick: fun(n: Nat): Nat #nothrow #ensures { c.value == Nat.Succ(old(c.value)) } =
                    { n -> { c.value = Nat.Succ(c.value); n } }
                val other: fun(n: Nat): Nat #nothrow #ensures { d.value == Nat.Succ(old(d.value)) } =
                    { n -> { d.value = Nat.Succ(d.value); n } }
                return tick(tick(x))
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.local")
            file.writeText(source.replace("tick(tick(x))", "tick(other(x))"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun aCallbackCanRelateTheReachedFieldToTheActualReply() {
        val file = root.resolve("state").createDirectories().resolve("Cell.lym")
        val source = """
            package state
            public class Cell(var value: Nat)
            public fun read(c: Cell, f: fun(): Nat #nothrow #ensures { c.value == result }): Nat
                #nothrow #ensures { c.value == result } = f()
            public fun unchanged(c: Cell, f: fun(): Nat #nothrow #ensures { c.value == old(c.value) }): Nat
                #nothrow #ensures { c.value == old(c.value) } = f()
            public fun use(c: Cell): Nat #nothrow {
                val n = unchanged(c, { -> 0 })
                return read(c, { -> c.value })
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.use")
            file.writeText(source.replace("-> c.value", "-> 0"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun aHandlerSeesTheWriteBeforeFailure() {
        val file = root.resolve("state").createDirectories().resolve("Attempt.lym")
        val source = """
            package state
            import lym.core.*
            public class Count(var value: Nat)
            public class Missing(): Exception("missing")
            public fun attempt(c: Count, f: fun(fail: Bool): Nat #throws Missing
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures throws { c.value == Nat.Succ(old(c.value)) }, fail: Bool): Nat #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) } =
                try { f(fail) } catch { case caught: Exception => c.value }
            public fun run(c: Count, issue: Missing, fail: Bool): Nat #nothrow =
                attempt(c, { stop -> {
                    c.value = Nat.Succ(c.value)
                    if (stop) { throw issue }
                    7
                } }, fail)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.run")
            for (bad in listOf(
                source.replace("c.value = Nat.Succ(c.value)", "").replace("7", "c.value = Nat.Succ(c.value); 7"),
                source.replace("throw issue", "c.value = 0; throw issue"),
                source.replace("#ensures throws { c.value == Nat.Succ(old(c.value)) }", ""),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun aSecondFailureRetainsTheFirstWriteAndTheSameException() {
        val file = root.resolve("state").createDirectories().resolve("Retry.lym")
        val source = """
            package state
            import lym.core.*
            public class Count(var value: Nat)
            public fun retry(c: Count, issue: RuntimeException, f: fun(stop: Bool): Nat #throws RuntimeException
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures throws { if (stop) ((error == issue) ∧ (c.value == Nat.Succ(old(c.value)))) else False }
            ): RuntimeException #nothrow
                #ensures { result == issue } #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
                try { f(false); f(true); issue } catch { case caught: RuntimeException => caught }
            public fun run(c: Count, issue: RuntimeException, other: RuntimeException): RuntimeException #nothrow =
                retry(c, issue, { stop -> {
                    c.value = Nat.Succ(c.value)
                    if (stop) { throw issue }
                    7
                } })
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.run")
            for (bad in listOf(
                source.replace("throw issue", "throw other"),
                source.replace("f(false)", "f(true)"),
                source.replace("if (stop) { throw issue }", "if (true) { throw issue }"),
                source.replace("error == issue", "error == error"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun resultFollowsTheActualArgumentAndBinding() {
        val file = root.resolve("calls").createDirectories().resolve("Calls.lym")
        val source = """
            package calls
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun twice(f: Keep, n: Nat): Nat #nothrow #ensures { result == n } = f(f(n))
            private fun identity(x: Nat): Nat #nothrow #ensures { result == x } = x
            public fun apply(n: Nat): Nat #nothrow = twice(identity, n)
            public fun run(n: Nat): Nat #nothrow = twice({ x -> x }, n)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("calls.run")
            for (bad in listOf(
                source.replace("f(f(n))", "f(f(0))"),
                source.replace("x -> x", "x -> 0"),
                source.replace("#ensures { result == x } = x", "#ensures { result == 0 } = 0"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }
}
