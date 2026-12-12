package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class GroupedApplicationJvmTest {
    @TempDir lateinit var root: Path

    @Test fun eachGroupEvaluatesOnceAndTheLastApplicationRunsTheBody() {
        val source = root.resolve("groups").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package groups
            import lym.core.*

            private class Counter(var value: Nat)
            private fun tick(c: Counter): Nat #nothrow {
                c.value = Nat.Succ(c.value)
                return c.value
            }
            private fun record(c: Counter, a: Nat)(b: Nat)(d: Nat): List<Nat> {
                val entered = tick(c)
                return [a, b, d, entered]
            }
            public fun entry(): List<List<Nat>> {
                val c = Counter(0)
                val first = record(c, tick(c))
                val next = first(tick(c))
                val one = next(tick(c))
                val two = next(tick(c))
                val three = record(c, tick(c))(tick(c))(tick(c))
                return [one, two, three]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("groups.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("grouped.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[[1, 2, 3, 4], [1, 2, 5, 6], [7, 8, 9, 10]]", runtime.display())
        }
    }
}
