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

class EffectGroupContractJvmTest {
    @TempDir lateinit var root: Path

    @Test fun captureRunsOnceAndOnlyTheLastGroupCanThrow() {
        val source = root.resolve("groups").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package groups
            import lym.core.*
            private class Counter(var count: Nat)
            private class Missing(): Exception("missing")
            private fun tick(c: Counter): Nat #nothrow {
                c.count = Nat.Succ(c.count)
                return c.count
            }
            private fun pick(a: Nat)(b: Nat)(c: Nat): Nat #requires { a == c } = b
            private fun checked(a: Nat)(flag: Bool): Nat #throws Missing #requires static { a == a } {
                if (flag) { throw Missing() }
                return a
            }
            public fun entry(): List<Nat> {
                val counter = Counter(0)
                val select = pick(tick(counter))(tick(counter))
                val before = counter.count
                val accepted = try { select(1) } catch { case caught: RuntimeException => 97 }
                val rejected = try { select(tick(counter)) } catch { case caught: RuntimeException => 99 }
                val again = try { select(1) } catch { case caught: RuntimeException => 98 }
                val checkFlag = checked(tick(counter))
                val raised = try { checkFlag(true) } catch { case caught: Missing => 96 }
                val direct = try { checked(tick(counter))(false) } catch { case caught: Missing => 95 }
                return [before, accepted, rejected, again, raised, direct, counter.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("groups.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("effect-groups.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[2, 2, 99, 2, 96, 5, 5]", runtime.display())
        }
    }
}
