package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class Float64EqualityTest {
    @TempDir lateinit var root: Path

    @Test fun executableEqualityAndNumericComparisonDisagreeOnNaNAndSignedZero() {
        val source = root.resolve("floating").createDirectories().resolve("Equality.lymx")
        val definitions = """
            package floating
            import lym.core.*
            import lym.logic.decidable.decide

            public fun same(a: Float64, b: Float64): Bool #transparent = a == b
            public theorem reflexive(x: Float64): same(x, x) == true by proof { @exact(float64EqualSelf(x)) }
            public theorem nanValue(): same(float64NaN, float64NaN) == true by proof { @exact(refl) }
            public theorem nanNumeric(): float64NumericEqual(float64NaN, float64NaN) == false by proof { @exact(refl) }
            public theorem zeroValue(): same(float64Zero(true), float64Zero(false)) == false by proof { @exact(refl) }
            public theorem zeroNumeric(): float64NumericEqual(float64Zero(true), float64Zero(false)) == true by proof {
                @exact(refl)
            }
            public theorem zeroDecision(): decide(float64DecidableEq(float64Zero(true), float64Zero(false))) == false by proof {
                @exact(refl)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(definitions)
            session.check(listOf(source), listOf(root))
            source.writeText(definitions + "\n" + """

                public theorem wrong(): float64Zero(true) == float64Zero(false) by proof {
                    @exact(float64EqualSound(float64Zero(true), float64Zero(false))(zeroNumeric()))
                }
            """.trimIndent())
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
        }
    }
}
