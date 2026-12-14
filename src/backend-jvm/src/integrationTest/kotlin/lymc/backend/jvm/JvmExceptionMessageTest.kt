package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.lowering.lowerJvmEffect
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.erasure.lowerEffectToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectInstruction
import lymc.mir.MirProgram
import lymc.mir.MirFunction
import lymc.mir.MirValue
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class JvmExceptionMessageTest {
    @TempDir lateinit var root: Path

    @Test fun inheritedMessageAndTheSubclassFieldKeepDistinctOwnersAtSlotZero() {
        val source = Files.createDirectories(root.resolve("details")).resolve("Entry.lym")
        source.writeText("""
            package details
            import lym.core.*
            public class Issue(val tag: String, note: String): RuntimeException(note)
            private fun fromRoot(error: Exception): String #total = error.message
            public fun entry(note: String): Pair<String, Pair<String, String>> #nothrow {
                val issue = Issue("tag", note)
                return (issue.message, (issue.tag, fromRoot(issue)))
            }
        """.trimIndent())
        val entry = CompilationSession().use { session ->
            assertNotNull(session.check(listOf(source), listOf(root)).effectExecutionEntry("details.entry"))
        }
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val reads = worker.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.Bind>()
            .mapNotNull { it.value as? MirValue.ReadStableField }
        assertEquals(listOf("lym.core.Exception", "details.Issue"), reads.map { it.owner.owner })
        assertEquals(listOf(0, 0), reads.map { it.slot })
        val changedBlocks = worker.blocks.map { block ->
            val instructions = block.instructions.map { op ->
                if (op is MirEffectInstruction.Bind && op.value === reads.first()) {
                    op.copy(value = reads.first().copy(owner = reads.last().owner))
                } else op
            }
            MirEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val wrong = MirFunction(worker.name, worker.parameterTypes, worker.returnType, changedBlocks, worker.exceptionType,
            mayEscape = worker.mayEscape, publicExceptionType = worker.publicExceptionType)
        val rejected = assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(entry, MirProgram(listOf(wrong) + mir.functions.drop(1), mir.layouts))
        }
        assertContains(rejected.message.orEmpty(), "changed stable field read or receiver")
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val issue = target.layouts.indexOfFirst { it.owner == "details.Issue" }
        val original = target.entry
        val changed = original.blocks.map { block ->
            val instructions = block.instructions.map { op ->
                val projection = (op as? JvmEffectInstruction.Bind)?.value as? JvmValue.ReadStableField
                if (op is JvmEffectInstruction.Bind && projection != null && projection.layout != issue) {
                    op.copy(value = projection.copy(layout = issue))
                } else op
            }
            JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val altered = JvmFunction(original.sourceName, original.method, original.parameters, original.result,
            changed, original.exceptionLayout)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target.withBodies(listOf(altered) + target.functions.drop(1)), config)
        }.message.orEmpty(), "changes the projected stable field")

        val jar = root.resolve("message.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(\"dynamic\", (\"tag\", \"dynamic\"))", executable.display("dynamic"))
            assertEquals("(\"\", (\"tag\", \"\"))", executable.display(""))
        }
    }

    @Test fun aDynamicPreconditionReadsTheMessageFromTheRaisedArithmeticException() {
        val source = Files.createDirectories(root.resolve("division")).resolve("Entry.lym")
        source.writeText("""
            package division
            import lym.core.*

            public fun describe(divisor: Int32): String #nothrow =
                try {
                    val quotient = int32DivRem(25, divisor)
                    "ok"
                } catch {
                    case caught: ArithmeticException => caught.message
                    case other: RuntimeException => "wrong class"
                }
        """.trimIndent())
        val entry = CompilationSession().use { session ->
            assertNotNull(session.check(listOf(source), listOf(root)).effectExecutionEntry("division.describe"))
        }
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("division.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("ok", executable.call(5))
            assertEquals("division by zero", executable.call(0))
            assertEquals("ok", executable.call(-5))
        }
    }
}
