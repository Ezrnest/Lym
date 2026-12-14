package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import lymc.erasure.lowerToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class TotalCallbackContractJvmTest {
    @TempDir lateinit var root: Path

    @Test fun erasedCallbackEvidenceLeavesBothApplicationsAndTheirActualValues() {
        val source = root.resolve("steps").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package steps
            import lym.core.*
            private type Step = fun(x: Nat): Nat #total
                #requires static { valid: x == 1 } #ensures { result == 1 }
            private fun twice(f: Step, x: Nat): Nat #total
                #requires static { start: x == 1 } #ensures { result == 1 } = f(f(x))
            private fun keep(n: Nat): Nat #total
                #requires static { same: n == 1 } #ensures { result == 1 } by proof { @exact(same) } = n

            private type Increment = fun(x: Nat): Nat #total
                #requires static { valid: x == x } #ensures { result == Nat.Succ(x) }
            private fun advance(f: Increment, x: Nat): Nat #total {
                val next = f
                return next(next(x))
            }
            public fun entry(n: Nat): List<Nat> #total =
                [twice(keep, 1), twice({ x -> x }, 1), advance({ x -> Nat.Succ(x) }, n)]
        """.trimIndent())
        val program = CompilationSession().use { it.check(listOf(source), listOf(root)).program("steps.entry").prepare() }
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val jar = root.resolve("steps.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[1, 1, 2]", runtime.display(0))
            assertEquals("[1, 1, 42]", runtime.display(40))
        }
    }
}
