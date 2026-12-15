package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class CheckedComparisonTest {
    @TempDir lateinit var root: Path

    @Test fun annotatedInputsDeterminePredicateCodomainsBeforeComparisonElaboration() {
        val file = root.resolve("predicates").createDirectories().resolve("Compare.lymx")
        val source = """
            package predicates
            import lym.core.*
            import lym.math.int.*
            public theorem transport(x: Int, y: Int, path: x == y): y == x by proof {
                @exact(subst({ t: Int -> t == x }, x, y, path, eqRefl(x)))
            }
            public theorem reflexive<A: Type, B: Type>(r: (A, B) -> Prop, x: A, y: B, h: r(x, y)): r(x, y)
                by proof { @exact(h) }
            public theorem equal(x: Int): x == x by proof {
                @exact(reflexive({ a: Int, b: Int -> a == b }, x, x, eqRefl(x)))
            }
            public fun test<A: Type>(p: A -> Bool, x: A): Bool #transparent = p(x)
            public fun same(x: Int, y: Int): Bool #transparent = test({ a: Int -> a == y }, x)
            public theorem agrees(x: Int, y: Int): same(x, y) == intEqual(x, y) by proof { @exact(refl) }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(source)
            compiler.check(listOf(file), listOf(root)).program("predicates.same").prepare()
            file.writeText(source.replace("t == x", "t == y"))
            assertContains(assertFailsWith<LogicDiagnostic> {
                compiler.check(listOf(file), listOf(root))
            }.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun executableComparisonsMustCertifyTheActualOperandsAndResult() {
        val file = root.resolve("bad").createDirectories().resolve("Operations.lymx")
        CompilationSession().use { compiler ->
            val signature = "fun compare(left: Nat, right: Nat): Bool"
            for (token in listOf("==", "<", ">", "<=", ">=", "≤", "≥")) {
                file.writeText("package bad\npublic operator(\"$token\", infix) $signature = false")
                val error = assertFailsWith<LogicDiagnostic>(token) { compiler.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), "requires a checked #ensures")
            }
            for (claim in listOf("result == true, left == left", "result == true, right == right",
                "result == true, result == true", "true == true, left == right")) {
                file.writeText("""
                    package bad
                    public operator("<", infix) $signature
                        #ensures { Iff<$claim> } = true
                """.trimIndent())
                val error = assertFailsWith<LogicDiagnostic>(claim) { compiler.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), "requires a checked #ensures")
            }
            for (claim in listOf("true == true, left == right", "result == true, left == left",
                "result == true, result == true", "result == true, right == left")) {
                file.writeText("""
                    package bad
                    public operator("==", infix) $signature
                        #ensures { Iff<$claim> } = true
                """.trimIndent())
                val error = assertFailsWith<LogicDiagnostic>(claim) { compiler.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), "requires a checked #ensures")
            }
        }
    }

    @Test fun aCertifiedRelationIsUsedInPropositionPositionsAndWhenABooleanIsSaved() {
        val file = root.resolve("orders").createDirectories().resolve("Orders.lymx")
        file.writeText("""
            package orders
            import lym.math.nat.order.*
            import lym.logic.Not

            public theorem relation(i: Nat, n: Nat, valid: i < n): Lt<i,n> by proof { @exact(valid) }
            fun below(i: Nat, n: Nat): Bool #requires static { i < n } = true
            fun outside(i: Nat, n: Nat): Bool #requires static { Not<(i < n)> } = false
            public fun checkIndex(i: Nat, n: Nat): Bool {
                val valid = i < n
                return if (valid) below(i, n) else outside(i, n)
            }
        """.trimIndent())
        CompilationSession().use { it.check(listOf(file), listOf(root)) }
    }
}
