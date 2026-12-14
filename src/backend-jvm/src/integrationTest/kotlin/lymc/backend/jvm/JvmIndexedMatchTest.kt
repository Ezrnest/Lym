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

class JvmIndexedMatchTest {
    @TempDir lateinit var root: Path

    @Test fun dependentDataAfterBothProofsRetainTheirOwnArgumentOrder() {
        val source = root.resolve("labels").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package labels
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            public inductive class Point<row: Nat, column: Nat>: Type {
                case top<c: Nat>(x: Nat): Point<Zero, c>
                case left<r: Nat>(x: Nat): Point<Succ(r), Zero>
                case interior<r: Nat, c: Nat>(x: Nat): Point<Succ(r), Succ(c)>
            }
            public inductive class Label<r: Nat, c: Nat, p: Point<r, c>>: Type {
                case marked(value: Nat): Label<r, c, p>
            }
            private fun get<r: Nat, c: Nat>(p: Point<r, c>, label: Label<r, c, p>): Nat #total =
                when (label) { case Label.marked(x) => x }
            private fun read<r: Nat, c: Nat>(p: Point<Succ(r), Succ(c)>,
                first: Label<Succ(r), Succ(c), p>, second: Label<Succ(r), Succ(c), p>): Pair<Nat, Nat> #total =
                when (p) {
                    case Point.interior(i, j, x) =>
                        Pair<Nat, Nat>(get<Succ(i), Succ(j)>(p, second), get<Succ(i), Succ(j)>(p, first))
                }
            public fun entry(n: Nat): Pair<Nat, Nat> #nothrow {
                val p = Point.interior<1, 0>(42)
                return read<1, 0>(p, Label.marked<2, 1, p>(n), Label.marked<2, 1, p>(Succ(n)))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("labels.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("labels.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(8, 7)", runtime.display(7))
            assertEquals("(1, 0)", runtime.display(0))
        }
    }

    @Test fun twoErasedIndexEquationsLeaveOnlyTheSelectedPayloadAndOneEvaluation() {
        val source = root.resolve("points").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package points
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            public inductive class Point<row: Nat, column: Nat>: Type {
                case top<c: Nat>(x: Nat): Point<Zero, c>
                case left<r: Nat>(x: Nat): Point<Succ(r), Zero>
                case interior<r: Nat, c: Nat>(x: Nat, y: Nat): Point<Succ(r), Succ(c)>
            }
            private fun payload<r: Nat, c: Nat>(p: Point<Succ(r), Succ(c)>): Pair<Nat, Nat> #total = when (p) {
                case Point.interior(i, j, x, y) => Pair<Nat, Nat>(y, x)
            }
            private class Counter(var n: Nat)
            private fun next(counter: Counter): Point<2, 1> #nothrow {
                val x = counter.n
                counter.n = Succ(x)
                return Point.interior<1, 0>(x, counter.n)
            }
            public fun entry(n: Nat): Pair<Pair<Nat, Nat>, Nat> #nothrow {
                val counter = Counter(n)
                val point = payload<1, 0>(next(counter))
                return Pair<Pair<Nat, Nat>, Nat>(point, counter.n)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("points.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("points.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("((8, 7), 8)", runtime.display(7))
            assertEquals("((1, 0), 1)", runtime.display(0))
        }
    }
}
