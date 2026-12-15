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

class RankedTraversalJvmTest {
    @TempDir lateinit var root: Path

    @Test fun theProgressBinderShadowsOuterStateEvenInsideCleanup() {
        val file = root.resolve("shadow").createDirectories().resolve("Run.lym")
        file.writeText("""
            package shadow

            import lym.core.*
            import lym.program.iteration.*

            public fun entry(n: Size): Pair<Size, Size> #terminating #nothrow {
                var p: Size = 7
                var observed: Size = 9
                for (_ in n.indices) progress (_, p) {
                    try { continue } finally { observed = p }
                }
                return (observed, p)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("shadow.entry"))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("shadow.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(9, 7)", runtime.display(0))
            assertEquals("(0, 7)", runtime.display(1))
            assertEquals("(2, 7)", runtime.display(3))
        }
    }

    @Test fun halfOpenBoundsAndCleanupUseTheActualSuccessorInBothDirections() {
        val file = root.resolve("ranges").createDirectories().resolve("Run.lym")
        file.writeText("""
            package ranges

            import lym.core.*
            import lym.collections.SizeRange
            import lym.program.iteration.*

            public fun entry(start: Size, end: Size, stop: Bool): Pair<Size, Size> #terminating #nothrow {
                var last: Size = 0
                var cleanups: Size = 0
                for (i in SizeRange(start, end).ascending()) {
                    try {
                        last = i
                        if (stop) { break }
                        continue
                    } finally { cleanups = cleanups + 1 }
                }
                for (j in SizeRange(start, end).descending()) {
                    try {
                        last = last + j
                        if (stop) { break }
                        continue
                    } finally { cleanups = cleanups + 1 }
                }
                return (last, cleanups)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("ranges.entry"))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("ranges.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(13, 6)", runtime.display(2, 5, false))
            assertEquals("(6, 2)", runtime.display(2, 5, true))
            assertEquals("(0, 2)", runtime.display(0, 1, false))
            assertEquals("(0, 0)", runtime.display(5, 2, false))
            assertEquals("(0, 0)", runtime.display(Int.MAX_VALUE, Int.MAX_VALUE, false))
        }
    }
}
