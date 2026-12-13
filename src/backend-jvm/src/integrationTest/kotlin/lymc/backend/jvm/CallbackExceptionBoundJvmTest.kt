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

class CallbackExceptionBoundJvmTest {
    @TempDir lateinit var root: Path

    @Test fun anExceptionalFinalGroupPreservesItsCapturedReceiverAndFailure() {
        val source = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package callbacks
            public class Missing(var count: Nat): Exception("missing")
            private fun read(cell: Missing)(fail: Bool): Nat #throws Missing {
                if (fail) { cell.count = 29; throw cell }
                return cell.count
            }
            private fun apply(f: fun(Bool): Nat #throws Missing, fail: Bool): Nat #nothrow =
                try { f(fail) } catch {
                    case caught: Missing => caught.count
                    case other: Exception => 99
                }
            public fun entry(): List<Nat> {
                val cell = Missing(7)
                val saved = read(cell)
                val before = apply(saved, false)
                val direct = try { read(cell)(true) } catch {
                    case caught: Missing => caught.count
                    case other: Exception => 98
                }
                cell.count = 11
                val again = apply(saved, false)
                val viaCallback = apply(saved, true)
                return [before, direct, again, viaCallback, cell.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("callbacks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("exceptional-callback.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[7, 29, 11, 29, 29]", it.display()) }
    }

    @Test fun widerSignaturesExecuteTheCheckedWorkers() {
        val source = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package callbacks
            public class Missing(): Exception("missing")
            private fun apply(f: fun(Nat): Nat, n: Nat): Nat = f(n)
            private fun identity(x: Nat): Nat #nothrow = x
            private fun first(x: Nat)(y: Nat): Nat #throws Missing = x
            public fun entry(): Nat {
                val f: fun(Nat): Nat = identity
                val widened: fun(Nat): Nat #throws Missing = identity
                val start = apply(f, 42)
                return try {
                    val g: fun(Nat): Nat #throws Missing = first(widened(start))
                    g(17)
                } catch {
                    case caught: Missing => 83
                    case other: Exception => 93
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("callbacks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("callbacks.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("42", it.display()) }
    }
}
