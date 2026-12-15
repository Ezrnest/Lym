package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import org.junit.jupiter.api.io.TempDir

class RankedTraversalTest {
    @TempDir lateinit var root: Path

    @Test fun exhaustionTransportsHeapPredicatesAndEachDirectionYieldsItsOwnIndex() {
        val file = root.resolve("sample").createDirectories().resolve("Run.lym")
        val source = """
            package sample

            import lym.core.*
            import lym.logic.*
            import lym.collections.SizeRange
            import lym.math.nat.order.*
            import lym.program.iteration.*

            public class Box(var size: Size, var mark: Nat)

            public ghost fun marked(value: Nat, position: Size): Prop #transparent =
                value == Nat.Succ(position.toNat)

            public fun finish(b: Box, n: Size): Size #terminating #nothrow
                #reads { b } #modifies { b }
                #ensures { result == n }
                #ensures { b.size == n }
                #ensures { marked(b.mark, n) } {
                var p: Size = 7
                b.size = 0
                b.mark = Nat.Succ(Nat.Zero)
                for (i in n.indices) progress (_, p) yield (q, live)
                    #invariant { b.size == p }
                    #invariant { marked(b.mark, p) }
                    #invariant { natLe(p.toNat, n.toNat) }
                    #exits { p == n } by proof {
                        @have(bound, natLe(p.toNat, n.toNat)) { @assumption() }
                        @have(stopped, sizeLess(p, n) == false) { @assumption() }
                        @rewriteBack(sizeFromNatProjection(p))
                        @rewriteBack(sizeFromNatProjection(n))
                        @exact(congrArg({ k: Nat -> Size(k) }, p.toNat, n.toNat,
                            sizeRangeEnd<SizeRange(0, n), p.toNat>(Or.inr(And(leZero(p.toNat), bound)),
                                natLeBoolFalseLt(Nat.Succ(p.toNat), n.toNat, stopped), leZero(n.toNat))))
                    } {
                    check { i == p } by proof { @exact(eqRefl(p)) }
                    check { Lt<i.toNat, n.toNat> } by proof {
                        @exact(natLeBoolTrue(Nat.Succ(i.toNat), n.toNat, live))
                    }
                    b.mark = Nat.Succ(q.toNat)
                    b.size = q
                }
                return b.size
            }

            public fun reverse(start: Size, end: Size): Unit #terminating #nothrow {
                for (i in SizeRange(start, end).descending()) progress (_, p) yield (q, live) {
                    check { i == q } by proof { @exact(eqRefl(q)) }
                    check { Lt<start.toNat, p.toNat> } by proof {
                        @exact(natLeBoolTrue(Nat.Succ(start.toNat), p.toNat, live))
                    }
                }
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            assertNotNull(checked.effectExecutionEntry("sample.finish"))
            assertNotNull(checked.effectExecutionEntry("sample.reverse"))

            fun reject(before: String, after: String, reason: String) {
                file.writeText(source.replace(before, after))
                val failure = assertFailsWith<IllegalArgumentException>(before) {
                    session.check(listOf(file), listOf(root))
                }
                assertContains(failure.message.orEmpty(), reason)
            }

            reject("b.size = q", "p = i", "assignment needs a mutable local")
            reject("i == p", "i == q", "check failed: type mismatch")
            reject("i == q", "i == p", "check failed: type mismatch")
            reject("b.size = q", "break", "break needs evidence for the actual #exits state")
            reject("b.mark = Nat.Succ(q.toNat)", "", "establish the heap invariant")
        }
    }

    @Test fun anUnrelatedStrictInequalityCannotCertifyAnUnchangedCursor() {
        val file = root.resolve("custom").createDirectories().resolve("Stalled.lym")
        file.writeText("""
            package custom
            import lym.core.*
            import lym.math.nat.order.*
            import lym.program.iteration.*

            public inductive class Counter(initial: Size): Type
            public fun more(this: Counter, p: Size): Bool #transparent #total = true
            public fun advance(this: Counter, p: Size): Size #transparent #total = p
            public fun item(this: Counter, p: Size, q: Size): Size #transparent #total = p
            public fun rank(this: Counter, p: Size): Nat #transparent #total = p.toNat
            public fun descends(this: Counter, p: Size, live: this.more(p) == true):
                Lt<p.toNat, Nat.Succ(p.toNat)> #total = ltSucc(p.toNat)

            public fun stalled(n: Size): Unit #terminating #nothrow {
                for (_ in RankedTraversal<Counter>(Counter(n))) {}
            }
        """.trimIndent())
        CompilationSession().use { session ->
            val failure = assertFailsWith<IllegalArgumentException> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "loop back edge needs evidence that its actual state decreases")
        }
    }
}
