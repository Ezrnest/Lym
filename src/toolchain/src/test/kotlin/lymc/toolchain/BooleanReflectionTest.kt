package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class BooleanReflectionTest {
    @TempDir lateinit var root: Path

    @Test fun onlyTheGuardedIndexMayDischargeTheLastApplication() {
        val source = root.resolve("bounds").createDirectories().resolve("Read.lym")
        val definitions = """
            package bounds
            import lym.core.*
            import lym.logic.*
            import lym.collections.array.*
            import lym.logic.decidable.decide

            fun yes<P: Prop>(d: Decidable<P>): Bool #total #requires static { P } = true
            fun no<P: Prop>(d: Decidable<P>): Bool #total #requires static { Not<P> } = false
            public fun choose<P: Prop>(d: Decidable<P>): Bool #total {
                val accepted = decide(d)
                return if (accepted) yes(d) else no(d)
            }

            fun at<A, n: Size>(xs: Array<A, n>)(i: Size): A #total
                #requires static (valid: arrayInBounds(xs, i))
            = xs[i]

            fun outside<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total
                #requires static (invalid: Not<arrayInBounds(xs, i)>)
            = fallback

            public fun getOr<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total {
                val read = at(xs)
                val valid = i < xs.size
                if (valid) { return read(i) }
                return outside(xs, i, fallback)
            }

            public fun direct<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total =
                if (i < xs.size) at(xs)(i) else outside(xs, i, fallback)
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(definitions)
            session.check(listOf(source), listOf(root))
            for (guard in listOf("j < xs.size", "i < ys.size", "flag")) {
                source.writeText(definitions + "\n" + """
                    public fun invalid<A, n: Size, m: Size>(xs: Array<A, n>, ys: Array<A, m>,
                        i: Size, j: Size, flag: Bool, fallback: A): A #total {
                        val read = at(xs)
                        val valid = $guard
                        return if (valid) read(i) else fallback
                    }
                """.trimIndent())
                val failure = assertFailsWith<LogicDiagnostic>(guard) { session.check(listOf(source), listOf(root)) }
                assertContains(failure.message.orEmpty(), "missing static evidence for precondition 'valid'")
            }
        }
    }
}
