package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class TextComparisonReflectionTest {
    @TempDir lateinit var root: Path

    @Test fun textAndBooleanEqualityProveBothBranchesForTheComparedOperands() {
        val source = root.resolve("characters").createDirectories().resolve("Guard.lym")
        val declarations = """
            package characters
            import lym.collections.listEqualBy
            import lym.logic.Not
            import lym.logic.bool.boolEqual
            import lym.text.*

            fun same<A>(left: A, right: A): Bool #total #requires static { equal: left == right } = true
            fun apart<A>(left: A, right: A): Bool #total #requires static { different: Not<left == right> } = false

            public fun flags(x: Bool, y: Bool): Bool #total =
                if (x == y) same(x, y) else apart(x, y)
            public fun unequal(x: Char, y: Char): Bool #total =
                if (x != y) apart(x, y) else same(x, y)
            public fun different(x: String, y: String): Bool #total {
                val changed = x != y
                return if (changed) apart(x, y) else same(x, y)
            }
            public fun codeUnits(x: Char, y: Char): Bool #total =
                if (x == y) same(x, y) else apart(x, y)
            public fun strings(x: String, y: String): Bool #total {
                val accepted = x == y
                return if (accepted) same(x, y) else apart(x, y)
            }
            public fun asCallback(xs: List<Char>, ys: List<Char>): Bool #total =
                listEqualBy(xs, ys, charEqual)
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(declarations)
            session.check(listOf(source), listOf(root))
            source.writeText(declarations + "\n" + """
                public fun invalid(x: String, y: String, z: String): Bool #total =
                    if (x == y) same(x, z) else false
            """.trimIndent())
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'equal'")
        }
    }
}
