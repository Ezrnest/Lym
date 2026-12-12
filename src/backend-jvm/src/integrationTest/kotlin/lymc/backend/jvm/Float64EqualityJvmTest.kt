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

class Float64EqualityJvmTest {
    @TempDir lateinit var root: Path

    @Test fun logicalAndNumericComparisonsKeepTheirOwnRuntimeSemantics() {
        val source = root.resolve("floating").createDirectories().resolve("Equality.lym")
        source.writeText("""
            package floating
            import lym.core.*
            public fun compare(a: Float64, b: Float64): Pair<Bool, Bool> #total =
                (a == b, float64NumericEqual(a, b))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = compilation.program("floating.compare").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("floating.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(true, false)", runtime.display(Double.NaN, Double.fromBits(0x7ff8000000000001L)))
            assertEquals("(false, true)", runtime.display(0.0, -0.0))
            assertEquals("(true, true)", runtime.display(-2.5, -2.5))
            assertEquals("(false, false)", runtime.display(2.5, -2.5))
        }
    }
}
