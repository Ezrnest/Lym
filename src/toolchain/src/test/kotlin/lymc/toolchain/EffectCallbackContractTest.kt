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
