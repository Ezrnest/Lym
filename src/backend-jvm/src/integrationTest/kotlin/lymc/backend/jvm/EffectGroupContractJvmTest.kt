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

    @Test fun callbackUsesTheOriginalCaptureOnEveryInvocation() {
        val source = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package callbacks
            import lym.core.*
            private type Action = fun(Nat): Nat #nothrow
            private class Counter(var count: Nat)
            private fun tick(c: Counter): Nat #nothrow {
                c.count = Nat.Succ(c.count)
                return c.count
            }
            private fun first(a: Nat)(b: Nat): Nat #nothrow #ensures { result == a } = a
            private fun same(a: Nat, b: Nat)(later: Nat): Nat #nothrow #requires static { a == b } = a
            private fun make(x: Nat): Action #nothrow = first(x)
            private fun use(f: Action, x: Nat): Nat #nothrow = f(x)
            public fun entry(): List<Nat> #nothrow {
                val counter = Counter(0)
                val partial = first(tick(counter))
                val a = use(partial, 3)
                val b = use(partial, 4)
                val c = use(first(tick(counter)), 5)
                val f = make(tick(counter))
                val d = use(same(c, c), 7)
                return [a, b, c, f(6), d, counter.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("callbacks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("callbacks.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[1, 1, 2, 3, 2, 3]", runtime.display()) }
    }

    @Test fun exceptionalCallbackRaisesOnlyOnApplication() {
        val source = root.resolve("exceptional").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package exceptional
            import lym.core.*
            private class Missing(): Exception("missing")
            private type Action = fun(Bool): Nat #throws Missing
            private fun choose(a: Nat)(fail: Bool): Nat #throws Missing #requires static { a == a } {
                if (fail) { throw Missing() }
                return a
            }
            public fun entry(): List<Nat> {
                val f: Action = choose(7)
                val first = try { f(false) } catch { case caught: Missing => 81 case other: Exception => 91 }
                val second = try { f(true) } catch { case caught: Missing => 82 case other: Exception => 92 }
                return [first, second]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("exceptional.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("exceptional.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[7, 82]", runtime.display()) }
    }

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
