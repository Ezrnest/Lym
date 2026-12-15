package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.lowering.lowerJvmEffect
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.erasure.lowerEffectToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectTerminator
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class JvmIndexedCoverageTest {
    @TempDir lateinit var root: Path

    @Test fun omissionRequiresTheExactCheckedExclusionsAcrossBothLowerings() {
        val fixture = testResource("fixtures/proofs/worker-evidence/indexed-coverage/nested/Queue.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = assertNotNull(checked.effectExecutionEntry("nested.caller"))
        val mir = lowerEffectToMir(entry)
        val verified = CheckedEffectMir.verifyErasure(entry, mir)
        val main = verified.entry
        val block = main.blocks.single { it.terminator is MirEffectTerminator.Match }
        val selection = assertIs<MirEffectTerminator.Match>(block.terminator)
        assertEquals(listOf("nested.Queue.idle", "nested.Queue.paused", "nested.Queue.end"), selection.excluded)
        assertEquals(listOf("nested.Queue.next", "nested.Queue.retry"), selection.cases.map { it.constructor })
        fun changed(excluded: List<String>): MirProgram {
            val alternate = MirEffectTerminator.Match(selection.subjectType, selection.subject, selection.cases, selection.join, excluded)
            val rebuilt = MirEffectBlock(block.id, block.parameters, block.instructions, alternate)
            val worker = MirFunction(main.name, main.parameterTypes, main.returnType, main.blocks.map { if (it === block) rebuilt else it })
            return MirProgram(mir.functions.map { if (it === main) worker else it }, mir.layouts)
        }
        assertContains(assertFailsWith<IllegalArgumentException> { changed(selection.excluded.drop(1)) }
            .message.orEmpty(), "changes the constructor cases")
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(entry, changed(selection.excluded.reversed()))
        }.message.orEmpty(), "changed constructor match")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(verified, config)
        val worker = target.entry
        val emitted = worker.blocks.single { it.terminator is JvmEffectTerminator.Match }
        val match = assertIs<JvmEffectTerminator.Match>(emitted.terminator)
        assertEquals(selection.excluded, match.excluded)
        val altered = JvmEffectBlock(emitted.id, emitted.parameters, emitted.instructions,
            JvmEffectTerminator.Match(match.layout, match.subject, match.cases, match.join, match.excluded.reversed()))
        val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === emitted) altered else it }, worker.exceptionLayout)
        val wrongTarget = target.withBodies(target.functions.map { if (it === worker) wrongWorker else it })
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(verified, wrongTarget, config)
        }.message.orEmpty(), "changes the match layout")

        val jar = root.resolve("queue.jar")
        val application = generateJvmFixture(verified)
        assertContains(application.source, "unreachable indexed constructor")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            for ((n, x) in listOf(0 to 17, 7 to 0, 29 to 41)) {
                assertEquals("($n, ($x, $x))", runtime.display(n, x, false))
                assertEquals("(${n + 1}, (${x + 1}, ${x + 1}))", runtime.display(n, x, true))
            }
        }
    }
}
