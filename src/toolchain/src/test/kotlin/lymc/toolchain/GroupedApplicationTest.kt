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
import kotlin.test.assertNotEquals
import lymc.artifact.ArtifactIdentity
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class GroupedApplicationTest {
    @TempDir lateinit var root: Path

    @Test fun anEmptyFinalGroupDistinguishesFactoryCompletionFromDeclaredTermination() {
        val source = root.resolve("groups").createDirectories().resolve("Delay.lym")
        source.writeText("""
            package groups
            private fun delayed(n: Nat)(): Nat #nothrow = n
            private fun verified(n: Nat)(): Nat #nothrow #terminating = n
            public fun apply(n: Nat): Nat #nothrow = verified(delayed(n)())()
        """.trimIndent())
        val archive = root.resolve("delay.snapshot")
        val input = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(source), listOf(root), archive))
        }
        Files.delete(source)
        CompilationSession(listOf(input)).use { session ->
            val entry = assertNotNull(session.checkLibraryFor("groups.apply").effectExecutionEntry("groups.apply"))
            val calls = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.InvokeCallback>().toList()
            assertEquals(listOf(0), calls.map { it.arguments.size })
        }

        // Both workers have one value parameter. Arity alone cannot detect a forged flag.
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("groups")
        val pkg = module.packages.getValue("groups")
        val file = pkg.files.single()
        for (name in listOf("delayed", "verified")) {
            val changed = file.copy(declarations = file.declarations.map { group -> group.map { symbol ->
                if (symbol.sourceSpelling == name) symbol.copy(effectGroupWorker = !symbol.effectGroupWorker) else symbol
            } })
            val altered = module.copy(packages = mapOf("groups" to pkg.copy(files = listOf(changed))))
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("groups" to altered)))
            val wrong = Files.write(root.resolve("$name.snapshot"), bytes)
            val rejected = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(LogicLibraryInput.localSnapshot(wrong, ArtifactIdentity.content(bytes).hex))).use {
                    it.checkLibraryFor("groups.apply")
                }
            }
            assertContains(rejected.message.orEmpty(), "differ from its checked effect signature")
        }
    }

    @Test fun eachApplicationProducesTheActualHandleForTheNextGroup() {
        val source = root.resolve("groups").createDirectories().resolve("Calls.lym")
        source.writeText("""
            package groups
            import lym.core.*
            public fun choose(first: Nat)(flag: Bool, alternate: Nat)(last: Bool): Nat =
                if (flag) first else if (last) alternate else Nat.Zero

            public fun direct(n: Nat): Nat = choose(n)(false, 7)(true)
            public fun saved(n: Nat): Nat {
                val select = choose(n)
                val finalStep = select(true, 7)
                return finalStep(false)
            }
            private fun delayed(n: Nat)(): Nat #nothrow = n
            public fun invokeEmpty(n: Nat): Nat #nothrow = delayed(n)()
        """.trimIndent())
        val snapshot = root.resolve("groups.snapshot")
        val input = CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (name in listOf("direct", "saved")) {
                val entry = assertNotNull(checked.effectExecutionEntry("groups.$name"))
                val calls = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.InvokeCallback>().toList()
                assertEquals(listOf(2, 1), calls.map { it.arguments.size })
                assertNotEquals(calls.first().handle, calls.last().handle)
            }
            val empty = assertNotNull(checked.effectExecutionEntry("groups.invokeEmpty"))
            val invocation = effectTerminators(empty.sir.blocks).filterIsInstance<SirEffectTerminator.InvokeCallback>().single()
            assertEquals(0, invocation.arguments.size)
            LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot))
        }
        Files.delete(source)
        CompilationSession(listOf(input)).use { session ->
            val restored = session.checkLibraryFor("groups.choose")
            var entry = assertNotNull(restored.effectExecutionEntry("groups.choose"))
            for (arity in listOf(1, 3)) {
                val binding = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.BindFunction>().single()
                assertEquals(arity, binding.captures.size)
                entry = assertNotNull(entry.calleeOf(binding.target))
            }
        }
    }

    @Test fun ordinaryProgramsRespectTheGroupsOfLocalTotalFunctions() {
        val source = root.resolve("groups").createDirectories().resolve("Total.lym")
        fun program(call: String) = """
            package groups
            import lym.core.*
            fun flat(a: Nat, b: Nat, c: Nat): Nat #total = a
            public fun apply(t: Nat): Nat {
                val direct: fun(Nat)(Nat, Nat): Nat #total = { a -> { b, c -> flat(a, b, c) } }
                val source = flat
                val f: fun(Nat)(Nat, Nat): Nat #total = { a -> { b, c -> source(a, b, c) } }
                val g = f(t)
                val ungrouped = source(t, t, t)
                return $call
            }
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(program("g(t, t)"))
            session.check(listOf(source), listOf(root))
            for (call in listOf("direct(t, t, t)", "f(t, t, t)", "f(t)(t)(t)", "g(t)(t)")) {
                source.writeText(program(call))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
                assertContains(error.message.orEmpty(), "parameter group")
            }
            for (name in listOf("flat", "source")) {
                source.writeText(program("g(t, t)").replace("{ a -> { b, c -> $name(a, b, c) } }", name))
                val error = assertFailsWith<LogicDiagnostic>(name) { session.check(listOf(source), listOf(root)) }
                assertContains(error.message.orEmpty(), "parameter group")
            }
        }
    }

    @Test fun tailArgumentsMustMatchTheReturnedCallable() {
        val source = root.resolve("groups").createDirectories().resolve("Bad.lym")
        source.writeText("""
            package groups
            fun choose(first: Nat)(flag: Bool, alternate: Nat): Nat = if (flag) first else alternate
            public fun wrong(n: Nat): Nat = choose(n)(true)
        """.trimIndent())
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "effect callback needs its authored positional arguments")
    }
}
