package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class HigherOrderResultGroupsTest {
    @TempDir lateinit var root: Path

    @Test fun directAndSavedResultsKeepTheDeclaredArrowsInBothKindsOfCaller() {
        val client = root.resolve("client").createDirectories().resolve("Calls.lym")
        CompilationSession().use { compiler ->
            for (mode in listOf(" #total", "")) {
                val source = """
                    package client
                    private fun keep(f: Nat -> Nat -> Nat): Nat -> Nat -> Nat #total = f
                    private fun flipped(f: (Nat, Nat) -> Nat): (Nat, Nat) -> Nat #total = f

                    public fun separate(f: Nat -> Nat -> Nat, x: Nat, y: Nat): Nat$mode = keep(f)(x)(y)
                    public fun together(f: (Nat, Nat) -> Nat, x: Nat, y: Nat): Nat$mode = flipped(f)(x, y)
                    public fun savedSeparate(f: Nat -> Nat -> Nat, x: Nat, y: Nat): Nat$mode {
                        val g = keep(f)
                        return g(x)(y)
                    }
                    public fun savedTogether(f: (Nat, Nat) -> Nat, x: Nat, y: Nat): Nat$mode {
                        val h = flipped(f)
                        return h(x, y)
                    }
                """.trimIndent()
                checkCalls(compiler, client, source, listOf("keep(f)", "g"), listOf("flipped(f)", "h"))
            }
        }
    }

    @Test fun renamedGenericResultsSurvivePublicationAndSkipOnlyTheFactoryProof() {
        val provider = root.resolve("api").createDirectories().resolve("Functions.lym")
        provider.writeText("""
            package api
            public type Curried<A> = A -> A -> A
            public type Together<A> = (A, A) -> A
            public fun keep<A>(f: Curried<A>): Curried<A> #total = f
            public fun guarded<A>(a: A, b: A, f: Together<A>): Together<A> #total
                #requires static { same: a == b } = f
        """.trimIndent())
        val archive = root.resolve("functions.lymlib")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Calls.lym")
        val source = """
            package client
            import api.Curried as Steps
            import api.Together as Both
            import api.keep as preserve
            import api.guarded as choose

            public fun separate(f: Steps<Nat>, x: Nat, y: Nat): Nat #total = preserve<Nat>(f)(x)(y)
            public fun together(f: Both<Nat>, x: Nat, y: Nat): Nat #total = choose<Nat>(x, x, f)(x, y)
            public fun saved(f: Both<Nat>, x: Nat, y: Nat): Nat {
                val h = choose(x, x, f)
                return h(x, y)
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            checkCalls(compiler, client, source, listOf("preserve<Nat>(f)"), listOf("choose<Nat>(x, x, f)", "h"))
            client.writeText(source.replace("val h = choose(x, x, f)", "val h = choose(x, y, f)"))
            val missing = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'same'")
        }
    }

    private fun checkCalls(
        compiler: CompilationSession, client: Path, source: String, separate: List<String>, together: List<String>,
    ) {
        client.writeText(source)
        compiler.check(listOf(client), listOf(root))
        // Both arrows have the same kernel type. Change just one call in each failing program.
        for (callee in separate + together) {
            val merged = callee in separate
            val valid = if (merged) "$callee(x)(y)" else "$callee(x, y)"
            val invalid = if (merged) "$callee(x, y)" else "$callee(x)(y)"
            val expected = if (merged) "needs 1 arguments, got 2" else "needs 2 arguments, got 1"
            client.writeText(source.replaceFirst(valid, invalid))
            val failure = assertFailsWith<LogicDiagnostic>(invalid) { compiler.check(listOf(client), listOf(root)) }
            assertContains(failure.message.orEmpty(), "parameter group", message = invalid)
            assertContains(failure.message.orEmpty(), expected, message = invalid)
        }
    }
}
