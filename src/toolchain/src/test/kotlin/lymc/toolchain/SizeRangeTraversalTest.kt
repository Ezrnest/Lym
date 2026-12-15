package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import org.junit.jupiter.api.io.TempDir

class SizeRangeTraversalTest {
    @TempDir lateinit var root: Path

    @Test fun exactCompletionRequiresAValidPositionAndNaturalExhaustion() {
        val file = root.resolve("sample").createDirectories().resolve("Run.lym")
        val source = """
            package sample

            import lym.core.*
            import lym.collections.SizeRange
            import lym.math.nat.plus
            import lym.math.nat.minus
            import lym.math.nat.order.*
            import lym.program.iteration.*

            public fun finish(r: SizeRange): Nat #terminating #nothrow {
                var reached = r.start.toNat
                check { SizeRangePosition(r, reached) } by proof { @exact(sizeRangeStart(r)) }
                for (i in r) progress (_, p) yield (q, edge) done (finished)
                    #invariant { SizeRangePosition(r, p) }
                    #invariant { reached == p }
                    #exits { reached == plus(r.start.toNat, minus(r.end.toNat, r.start.toNat)) } by proof {
                        @have(bounds, SizeRangePosition(r, p)) { @assumption() }
                        @have(same, reached == p) { @assumption() }
                        @rewrite(same)
                        @exact(sizeRangeFinished(bounds, finished))
                    } {
                    check { Lt<i.toNat, r.end.toNat> } by proof { @exact(sizeRangeUpper(edge)) }
                    check { natLe(r.start.toNat, i.toNat) } by proof { @exact(sizeRangeLower(edge)) }
                    check { i.toNat == p } by proof { @exact(sizeRangeItem(edge)) }
                    check { q == Nat.Succ(p) } by proof { @exact(sizeRangeNext(edge)) }
                    check { SizeRangePosition(r, q) } by proof { @exact(sizeRangeAdvance(edge)) }
                    reached = q
                }
                check { reached == plus(r.start.toNat, minus(r.end.toNat, r.start.toNat)) }
                return reached
            }

            public theorem noSteps(r: SizeRange, empty: natLe(r.end.toNat, r.start.toNat)):
                r.start.toNat == plus(r.start.toNat, minus(r.end.toNat, r.start.toNat)) by proof {
                @exact(sizeRangeFinished(sizeRangeStart(r), empty))
            }

            public theorem ordered(r: SizeRange, p: Nat, bounded: SizeRangePosition(r, p),
                done: natLe(r.end.toNat, p), valid: natLe(r.start.toNat, r.end.toNat)):
                p == r.end.toNat by proof {
                @exact(sizeRangeEnd(bounded, done, valid))
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            assertNotNull(checked.effectExecutionEntry("sample.finish"))

            fun reject(before: String, after: String, reason: String) {
                file.writeText(source.replace(before, after))
                val failure = assertFailsWith<IllegalArgumentException>(before) {
                    session.check(listOf(file), listOf(root))
                }
                assertContains(failure.message.orEmpty(), reason)
            }

            reject("Lt<i.toNat, r.end.toNat>", "Lt<i.toNat, r.start.toNat>", "check failed: type mismatch")
            reject("q == Nat.Succ(p)", "q == p", "check failed: type mismatch")
            reject("reached = q", "break", "break needs evidence for the actual #exits state")
            reject("sizeRangeFinished(bounds, finished)", "sizeRangeFinished(finished, finished)", "type mismatch")
            reject("sizeRangeFinished(bounds, finished)", "sizeRangeFinished(bounds, eqRefl(p))", "type mismatch")
            reject("sizeRangeEnd(bounded, done, valid)", "sizeRangeEnd(bounded, done, done)", "type mismatch")
        }
    }
}
