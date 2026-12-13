package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectInstruction
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class IndexedExceptionStateJvmTest {
    @TempDir lateinit var root: Path

    @Test fun failedCallsAndExplicitThrowsReachTheHandlerWithTheCleanedIndexedValues() {
        val source = root.resolve("indexed").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package indexed
            public inductive class Box<k: Nat>(value: Nat): Type
            public inductive class Flag<k: Nat>(enabled: Bool): Type
            public class Stop(): RuntimeException("stop")
            private fun fail(issue: Stop): Nat = throw issue
            public fun entry(first: Nat, second: Nat, direct: Bool): Pair<Nat,Pair<Nat,Nat>> {
                val issue = Stop()
                var left = Box<first>(first)
                var right = Box<second>(second)
                val observed = try {
                    try {
                        if (direct) {
                            left = Box<first>(17)
                            throw issue
                        } else {
                            left = Box<first>(29)
                            fail(issue)
                        }
                    } finally {
                        right = Box<second>(left.value)
                        left = Box<first>(Nat.Succ(left.value))
                    }
                } catch { case caught: Stop => {
                    val saved = left.value
                    right = Box<second>(Nat.Succ(Nat.Succ(right.value)))
                    saved
                } }
                val retained = try { right } finally {
                    right = Box<second>(Nat.Succ(right.value))
                    Flag<first>(direct)
                }
                return (observed, (retained.value, right.value))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("indexed.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)

        // Erasing the two indices must not permit transposing their actual values.
        val worker = mir.functions.first()
        val block = worker.blocks.single { it.instructions.any { instruction -> instruction is MirEffectInstruction.Call } }
        val call = block.instructions.filterIsInstance<MirEffectInstruction.Call>().single()
        val edge = assertNotNull(call.exceptional)
        assertEquals(2, edge.arguments.size)
        val swapped = MirEffectInstruction.Call(call.target, call.function, call.arguments,
            MirEffectEdge(edge.target, edge.arguments.reversed()), call.publicException)
        val changed = MirEffectBlock(block.id, block.parameters,
            block.instructions.map { if (it === call) swapped else it }, block.terminator)
        val wrong = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === block) changed else it }, worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType)
        val altered = MirProgram(listOf(wrong) + mir.functions.drop(1), mir.layouts)
        val failure = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, altered) }
        assertContains(failure.message.orEmpty(), "changed direct call exceptional state operand")

        val jar = root.resolve("indexed-exceptions.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(18, (19, 20))", executable.display(3, 5, true))
            assertEquals("(30, (31, 32))", executable.display(3, 5, false))
        }
    }
}
