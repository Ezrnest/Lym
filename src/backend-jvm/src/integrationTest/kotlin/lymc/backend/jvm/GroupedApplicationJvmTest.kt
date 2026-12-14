package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class GroupedApplicationJvmTest {
    @TempDir lateinit var root: Path

    @Test fun eachGroupEvaluatesOnceAndTheLastApplicationRunsTheBody() {
        val source = root.resolve("groups").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package groups
            import lym.core.*

            private class Counter(var value: Nat)
            private fun tick(c: Counter): Nat #nothrow {
                c.value = Nat.Succ(c.value)
                return c.value
            }
            private fun record(c: Counter, a: Nat)(b: Nat)(d: Nat): List<Nat> {
                val entered = tick(c)
                return [a, b, d, entered]
            }
            public fun entry(): List<List<Nat>> {
                val c = Counter(0)
                val first = record(c, tick(c))
                val next = first(tick(c))
                val one = next(tick(c))
                val two = next(tick(c))
                val three = record(c, tick(c))(tick(c))(tick(c))
                return [one, two, three]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("groups.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("grouped.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[[1, 2, 3, 4], [1, 2, 5, 6], [7, 8, 9, 10]]", runtime.display())
        }
    }

    @Test fun staticEvidenceIsErasedWhenCallingAPartialApplicationTwice() {
        val source = root.resolve("groups").createDirectories().resolve("Select.lym")
        source.writeText("""
            package groups
            public fun select<A>(a: A)(b: A, c: A): A #total
                #requires static { same: a == b }
                #ensures { result == c } by proof { @exact(refl) } = c

            public fun entry(x: Nat, y: Nat): Pair<Nat, Nat> #total {
                val partial = select(x)
                return (partial(x, y), partial(x, x))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = compilation.program("groups.entry").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("select.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(17, 42)", it.display(42, 17)) }
    }

    @Test fun savedDecisionGuardsTheActualReadAtTheArrayBoundary() {
        val source = root.resolve("groups").createDirectories().resolve("Read.lym")
        source.writeText("""
            package groups
            import lym.core.*
            import lym.collections.array.*

            fun at<A, n: Size>(xs: Array<A, n>)(i: Size): A #total
                #requires static { valid: arrayInBounds(xs, i) }
            = xs[i]

            fun getOr<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total {
                val read = at(xs)
                val valid = i < xs.size
                if (valid) { return read(i) }
                return fallback
            }

            public fun entry(i: Nat): Nat #total {
                val xs = fill<Nat>(Size(2), 42)
                return getOr(xs, Size(i), 17)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = compilation.program("groups.entry").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("read.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("42", runtime.display(0))
            assertEquals("42", runtime.display(1))
            assertEquals("17", runtime.display(2))
            assertEquals("17", runtime.display(20))
        }
    }
}
