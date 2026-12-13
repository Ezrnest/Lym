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

class FunctionGroupingTest {
    @TempDir lateinit var root: Path

    @Test fun genericIdentityPreservesInferredAndExplicitFunctionGroups() {
        CompilationSession().use { compiler ->
            for (mode in listOf(" #total", "")) {
                val source = """
                    package client
                    private fun pass<A>(value: A): A #total = value
                    public fun separate(f: Nat -> Nat -> Nat, x: Nat, y: Nat): Nat$mode = pass(f)(x)(y)
                    public fun together(f: (Nat, Nat) -> Nat, x: Nat, y: Nat): Nat$mode =
                        pass<(Nat, Nat) -> Nat>(f)(x, y)
                    public fun saved(f: Nat -> Nat -> Nat, flat: (Nat, Nat) -> Nat, x: Nat, y: Nat): Nat$mode {
                        val g = pass<Nat -> Nat -> Nat>(f)
                        val alias = g
                        return alias(x)(y)
                    }
                    public fun inferred(f: (Nat, Nat) -> Nat, x: Nat, y: Nat): Nat$mode {
                        val h = pass(f)
                        return h(x, y)
                    }
                """.trimIndent()
                checkVariants(compiler, source,
                    "pass(f)(x)(y)" to "pass(f)(x, y)",
                    "pass<(Nat, Nat) -> Nat>(f)(x, y)" to "pass<(Nat, Nat) -> Nat>(f)(x)(y)",
                    "alias(x)(y)" to "alias(x, y)",
                    "h(x, y)" to "h(x)(y)",
                    "pass<Nat -> Nat -> Nat>(f)" to "pass<Nat -> Nat -> Nat>(flat)",
                )
            }
        }
    }

    @Test fun anInferredFunctionResultMayComeFromAnotherFunction() {
        CompilationSession().use { compiler ->
            val source = """
                package client
                private fun via<A>(k: Nat -> A): A #total = k(0)
                public fun call(f: Nat -> Nat -> Nat): Nat #total = via({ x: Nat -> f })(1)(2)
                public fun flat(f: (Nat, Nat) -> Nat): Nat #total = via({ x: Nat -> f })(1,2)
            """.trimIndent()
            checkVariants(compiler, source,
                "via({ x: Nat -> f })(1)(2)" to "via({ x: Nat -> f })(1,2)",
                "via({ x: Nat -> f })(1,2)" to "via({ x: Nat -> f })(1)(2)",
            )
        }
    }

    @Test fun changingGroupsAtBindingsArgumentsAndReturnsRequiresAnAdapter() {
        CompilationSession().use { compiler ->
            for (mode in listOf(" #total", "")) {
                val source = """
                    package client
                    private fun apply(f: (Nat, Nat) -> Nat): Nat #total = f(1, 2)
                    public fun bind(f: Nat -> Nat -> Nat): Nat$mode {
                        val g: (Nat, Nat) -> Nat = { x, y -> f(x)(y) }
                        return apply(g)
                    }
                    public fun argument(f: Nat -> Nat -> Nat): Nat$mode = apply({ x, y -> f(x)(y) })
                    public fun separate(f: (Nat, Nat) -> Nat): Nat -> Nat -> Nat$mode =
                        { x -> { y -> f(x, y) } }
                    public fun together(f: Nat -> Nat -> Nat): (Nat, Nat) -> Nat$mode =
                        { a, b -> f(a)(b) }
                """.trimIndent()
                checkVariants(compiler, source,
                    "val g: (Nat, Nat) -> Nat = { x, y -> f(x)(y) }" to "val g: (Nat, Nat) -> Nat = f",
                    "apply({ x, y -> f(x)(y) })" to "apply(f)",
                    "{ x -> { y -> f(x, y) } }" to "f",
                    "{ a, b -> f(a)(b) }" to "f",
                )
            }
        }
    }

    @Test fun publishedAliasesAndRenamedFunctionsKeepTheSameGroups() {
        val provider = root.resolve("api").createDirectories().resolve("Functions.lym")
        provider.writeText("""
            package api
            public type Curried<A> = A -> A -> A
            public type Together<A> = (A, A) -> A
            public fun pass<A>(value: A): A #total = value
            public fun invoke(f: Together<Nat>, x: Nat, y: Nat): Nat #total = f(x, y)
        """.trimIndent())
        val archive = root.resolve("functions.lymlib")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val source = """
            package client
            import api.Curried as Steps
            import api.Together as Both
            import api.pass as preserve
            import api.invoke as runBoth

            public type Binary = Both<Nat>
            public fun separate(f: Steps<Nat>, x: Nat, y: Nat): Nat #total = preserve(f)(x)(y)
            public fun saved(f: Binary, split: Steps<Nat>, x: Nat, y: Nat): Nat {
                val g = preserve<Binary>(f)
                return g(x, y)
            }
            public fun adapted(f: Steps<Nat>, x: Nat, y: Nat): Nat #total =
                runBoth({ a, b -> f(a)(b) }, x, y)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            checkVariants(compiler, source,
                "preserve(f)(x)(y)" to "preserve(f)(x, y)",
                "g(x, y)" to "g(x)(y)",
                "preserve<Binary>(f)" to "preserve<Binary>(split)",
                "runBoth({ a, b -> f(a)(b) }, x, y)" to "runBoth(f, x, y)",
            )
        }
    }

    private fun checkVariants(compiler: CompilationSession, source: String, vararg mismatches: Pair<String, String>) {
        val file = root.resolve("client").createDirectories().resolve("Calls.lym")
        file.writeText(source)
        compiler.check(listOf(file), listOf(root))
        // Change just one boundary. The underlying Pi types still match in every negative case.
        for ((valid, invalid) in mismatches) {
            check(valid in source) { valid }
            file.writeText(source.replaceFirst(valid, invalid))
            val failure = assertFailsWith<LogicDiagnostic>(invalid) { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "parameter group", message = invalid)
        }
    }
}
