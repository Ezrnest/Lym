package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.installation.RuntimeDataType
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLocalStateLayout
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class IndexedExceptionStateTest {
    @TempDir lateinit var root: Path

    private val source = """
        package indexed
        public inductive class Box<k: Nat>(value: Nat): Type
        public class Stop(): RuntimeException("stop")
        public fun update(first: Nat, second: Nat, stop: Stop, fail: Bool): Nat #nothrow {
            val key = Nat.Succ(first)
            var left = Box<key>(first)
            var right = Box<second>(second)
            try {
                left = Box<key>(right.value)
                if (fail) { throw stop }
            } catch { case caught: Stop => {
                left = Box<key>(Nat.Succ(left.value))
            } } finally {
                right = Box<second>(left.value)
            }
            return right.value
        }
    """.trimIndent()

    @Test fun replayKeepsEachSlotsIndexEvenWhenItsRuntimeRepresentationIsTheSame() {
        val file = root.resolve("indexed").createDirectories().resolve("State.lym")
        file.writeText(source)
        val snapshot = root.resolve("indexed.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot) }
        Files.delete(file)
        val input = LogicLibraryInput.localSnapshot(snapshot, digest)
        val name = "indexed.update"
        val target = CompilationSession(listOf(input)).use { compiler ->
            val checked = compiler.checkLibraryFor(name)
            val export = checked.selectExport(name)
            val proof = export.owner.replayDependencies(export.name)
            assertTrue(proof.axioms.isEmpty())
            assertContains(proof.certificates.keys, export.name.child("\$normalExits"))
            val entry = assertNotNull(checked.effectExecutionEntry(name))
            val sites = effectTerminators(entry.sir.blocks).filter {
                it is SirEffectTerminator.Handling || it is SirEffectTerminator.Cleanup
            }.toList()
            assertEquals(2, sites.size)
            for (site in sites) {
                val layout = if (site is SirEffectTerminator.Handling) site.state else
                    assertIs<SirEffectTerminator.Cleanup>(site).state
                val types = assertNotNull(layout).types
                assertEquals(2, types.distinct().size)
                for (slot in types.indices) {
                    assertTrue(types[slot].maxLooseBVarIndex >= 0)
                    assertIs<RuntimeDataType>(entry.runtimeLocalStateTypeOf(site, slot))
                }
            }
            export.name
        }

        // Change just the SIR layout. The independently checked Core term still uses the original indices.
        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("indexed")
        val altered = publication.steps.map { step ->
            if (step.candidate.replayName != target) return@map step
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            val blocks = sir.blocks.map change@{ block ->
                val end = block.end as? SirEffectTerminator.Cleanup ?: return@change block
                val wrong = SirLocalStateLayout(assertNotNull(end.state).types.reversed())
                block.copy(end = SirEffectTerminator.Cleanup(end.protected, end.cleanup, end.protectedResult,
                    end.cleanupResult, end.next, wrong, end.transfers))
            }
            step.copy(candidate = candidate.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes,
                sir.returnType, blocks, sir.errorType, coreErrorType = sir.coreErrorType)))
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("indexed" to publication.copy(steps = altered))))
        val invalid = Files.write(root.resolve("wrong-index.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            val forged = LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex)
            CompilationSession(listOf(forged)).use { it.checkLibraryFor(name) }
        }
        assertContains(failure.message.orEmpty(), "cleanup changes its normal result type")
    }

    @Test fun neitherRecoveryNorCleanupCanChangeADeclaredIndex() {
        val file = root.resolve("indexed").createDirectories().resolve("State.lym")
        for (invalid in listOf(
            source.replace("left = Box<key>(Nat.Succ", "left = Box<second>(Nat.Succ"),
            source.replace("right = Box<second>(left.value)", "right = Box<key>(left.value)"),
        )) {
            file.writeText(invalid)
            val diagnostic = assertFailsWith<IllegalArgumentException> {
                CompilationSession().use { it.check(listOf(file), listOf(root)) }
            }
            assertContains(diagnostic.message.orEmpty(), "type mismatch")
        }
    }
}
