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

class DynamicGroupJvmTest {
    @TempDir lateinit var root: Path

    @Test fun argumentsRunOnceAndFailureBelongsToTheFinalApplication() {
        val source = root.resolve("groups").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package groups
            import lym.core.*
            private class Counter(var count: Nat)
            private fun tick(c: Counter): Nat #nothrow {
                c.count = Nat.Succ(c.count)
                return c.count
            }
            private fun pick(a: Nat)(b: Nat)(c: Nat): Nat #total #requires { a == c } = b
            public fun entry(): List<Nat> {
                val counter = Counter(0)
                val partial = pick(tick(counter))
                val select = partial(tick(counter))
                val before = counter.count
                val accepted = try { select(1) } catch { case caught: RuntimeException => 97 }
                val rejected = try { select(tick(counter)) }
                    catch { case caught: RuntimeException => 99 }
                val again = try { select(1) } catch { case caught: RuntimeException => 98 }
                return [before, accepted, rejected, again, counter.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("groups.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("dynamic-groups.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[2, 2, 99, 2, 3]", runtime.display())
        }
    }
}
