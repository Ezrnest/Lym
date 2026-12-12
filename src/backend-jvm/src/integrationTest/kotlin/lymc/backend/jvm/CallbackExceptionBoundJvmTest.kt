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
                val g: fun(Nat): Nat #throws Missing = first(apply(f, 42))
                return g(17)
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
