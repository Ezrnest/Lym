package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class ContextOperatorTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun infixAndPrefixOperatorsUseThePublishedDictionaryAndItsActualOutput() {
        val provider = source("ops/Add.lymx", """
            package ops
            universe u, v, w
            public interface Add<A: Type u, B: Type v, out R: Type w> { fun plus(x: A, y: B): R }
            public operator("+", infixl) fun applyAdd<A: Type u, B: Type v, R: Type w>(
                context op: Add<A, B, R>, x: A, y: B): R #transparent = op.plus(x, y)
            public operator("-", prefix) fun twice<A: Type u, R: Type v>(
                x: A, context op: Add<A, A, R>): R #transparent = x + x
            public interface Sum<A: Type u> {
                context val add: Add<A, A, A>
                theorem comm(x: A, y: A): x + y == y + x
            }
            public operator("*", infixl) fun fromContext(context x: Nat, y: Bool): Nat #transparent = x
        """.trimIndent())
        val library = root.resolve("ops.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), roots, library, "ops") }
        Files.delete(provider)
        val client = source("client/Use.lymx", "")
        val base = """
            package client
            import ops.*
            universe u, v, w
            public theorem law<A: Type u, B: Type v, R: Type w>(context op: Add<A, B, R>, x: A, y: B):
                x + y == op.plus(x, y) by proof { @exact(refl) }
            public theorem swap<A: Type u>(s: Sum<A>, x: A, y: A):
                withContext(op = s.add) { x + y } == s.add.plus(y, x) by proof { @exact(s.comm(x, y)) }
            public fun both<A: Type u, R: Type v>(context op: Add<A, A, R>, x: A): R #transparent = -x
            public theorem unaryLaw<A: Type u, R: Type v>(context op: Add<A, A, R>, x: A):
                both(x) == op.plus(x, x) by proof { @exact(refl) }
            public theorem explicit(x: Nat, b: Bool): x * b == x by proof { @exact(refl) }
            public fun choose(a: Add<Nat, Nat, Bool>, b: Add<Nat, Nat, Nat>, x: Nat): Bool =
                withContext(a, b) { applyAdd(a, x, x) }
        """.trimIndent()
        clientSession(listOf(LogicLibraryInput(library, publication.sha256))).use { session ->
            fun check(extra: String = ""): CheckedCompilation {
                client.writeText("$base\n$extra")
                return session.check(listOf(client), roots)
            }
            val checked = check()
            for (name in listOf("law", "swap", "unaryLaw", "explicit")) {
                val declaration = LName("client.$name")
                checked.selectExport(declaration.value).owner.replay(declaration)
            }
            val ambiguous = assertFailsWith<LogicDiagnostic> {
                check("public fun bad(context a: Add<Nat, Nat, Bool>, context b: Add<Nat, Nat, Nat>, x: Nat): Bool = x + x")
            }
            assertContains(ambiguous.message.orEmpty(), "ambiguous lexical context")
            val missing = assertFailsWith<LogicDiagnostic> { check("public fun bad(x: Nat): Bool = x + x") }
            assertContains(missing.message.orEmpty(), "missing lexical context")
            assertContains(missing.message.orEmpty(), "ops.Add")
        }
    }

    @Test fun comparisonReflectionSkipsInferredSlotsButNeverSkipsEitherActualOperand() {
        val file = source("tests/Compare.lymx", "")
        val header = """
            package tests
            import lym.logic.*
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natEqualIff
            import lym.math.nat.order.natLe
            import lym.math.nat.order.natLeBool
            import lym.math.nat.order.natLeBoolIff
        """.trimIndent()
        CompilationSession().use { session ->
            fun check(body: String) {
                file.writeText("$header\n${body.trimIndent()}")
                session.check(listOf(file), roots)
            }
            check("""
                public operator("==", infix) fun same(x: Nat, context fallback: Nat, y: Nat): Bool
                    #ensures { Iff<result == true, x == y> } by proof { @exact(natEqualIff(x, y)) } = natEqual(x, y)
                public operator("<", infix) fun smaller(context base: Nat, x: Nat, y: Nat): Bool
                    #ensures { Iff<result == true, natLe(Nat.Succ(x), y)> } by proof {
                        @exact(natLeBoolIff(Nat.Succ(x), y))
                    } = natLeBool(Nat.Succ(x), y)
                public fun compare(context base: Nat, x: Nat, y: Nat): Bool = x == y
                public theorem ordered(context base: Nat, x: Nat, y: Nat, lt: x < y):
                    natLe(Nat.Succ(x), y) by proof { @exact(lt) }
            """)
            for (op in listOf("==", "<")) {
                val invalid = assertFailsWith<LogicDiagnostic> {
                    check("""
                        public operator("$op", infix) fun unrelated(x: Nat, context other: Nat, y: Nat): Bool
                            #ensures { Iff<result == true, x == other> } by proof {
                                @exact(natEqualIff(x, other))
                            } = natEqual(x, other)
                    """)
                }
                assertContains(invalid.message.orEmpty(), "requires a checked #ensures")
            }
            val partial = assertFailsWith<LogicDiagnostic> {
                check("public operator(\"+\", infixl) fun partial(context a: Nat, x: Bool, context b: Nat): Nat = a")
            }
            assertContains(partial.message.orEmpty(), "expects 2 value parameter(s), found 1")
        }
    }
}
