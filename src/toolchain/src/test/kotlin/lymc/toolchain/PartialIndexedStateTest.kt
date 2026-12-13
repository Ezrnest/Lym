package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.LymTerm
import lymc.core.bound
import lymc.elab.DeclarationCandidate
import lymc.installation.RuntimeDataType
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class PartialIndexedStateTest {
    @TempDir lateinit var root: Path

    @Test fun anOutlinedLoopPreservesAFunctionIndexAndItsInvariant() {
        val source = root.resolve("indexed").createDirectories().resolve("Sum.lym")
        val program = """
            package indexed
            import lym.core.*
            public type Mapper = fun(n: Nat): Nat #total
            public inductive class Sum<map: Mapper>(value: Nat): Type
            public fun preserve(map: Mapper, other: Mapper, seed: Nat, run: Bool): Nat #nothrow {
                var active = run
                var current: Sum<map> = Sum<map>(seed)
                while (active) #invariant { current.value == seed } {
                    current = Sum<map>(seed)
                    active = false
                }
                return current.value
            }
        """.trimIndent()
        source.writeText(program)
        val snapshot = root.resolve("indexed.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val name = source.functionName("indexed.preserve")
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val checked = compiler.checkLibraryFor(name.value)
            assertTrue(checked.selectExport(name.value).owner.replayDependencies(name).axioms.isEmpty())
            val entry = assertNotNull(checked.effectExecutionEntry(name.value))
            val loop = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
            val control = assertIs<SirLoopControl.Partial>(loop.control)
            assertNotNull(control.refinement)
            val signature = entry.sir.partialLoopSignatures.getValue(control.ordinal)
            assertContains(signature.captures, SirValue.Local(entry.sir.firstValueSlot))
            val slot = loop.carriedTypes.indices.single { loop.carriedTypes[it].maxLooseBVarIndex >= 0 }
            assertIs<RuntimeDataType>(entry.runtimeLocalStateTypeOf(loop, slot))
        }
        source.writeText(program.replace("current = Sum<map>", "current = Sum<other>"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "type mismatch")
    }

    @Test fun replayRejectsAWorkerWhoseLastSlotTracksThePrecedingMutableValue() {
        val source = root.resolve("indexed").createDirectories().resolve("Box.lym")
        source.writeText("""
            package indexed
            import lym.core.*
            public inductive class Box<k: Nat>(value: Nat): Type
            public fun advance(k: Nat, enabled: Bool): Nat {
                var active = enabled
                var cursor = Nat.Succ(k)
                var item = Box<k>(k)
                while (active) {
                    cursor = Nat.Succ(cursor)
                    item = Box<k>(cursor)
                    active = false
                }
                return item.value
            }
        """.trimIndent())
        val snapshot = root.resolve("indexed.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val name = source.functionName("indexed.advance")
        val contents = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(snapshot, digest)).contents
        val module = contents.modules.getValue("indexed")
        fun changeLastDomain(term: LymTerm): LymTerm {
            val binder = assertIs<LymTerm.Lam>(term)
            if (binder.body is LymTerm.Lam) return binder.copy(body = changeLastDomain(binder.body))
            val box = assertIs<LymTerm.App>(binder.domain)
            return binder.copy(domain = box.copy(argument = bound(0)))
        }
        val steps = module.steps.map { step ->
            if (step.candidate.replayName != name) step else {
                val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val worker = candidate.loopWorkers.single()
                val changed = worker.copy(iteration = changeLastDomain(worker.iteration))
                step.copy(candidate = candidate.copy(loopWorkers = listOf(changed)))
            }
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("indexed" to module.copy(steps = steps))))
        val invalid = Files.write(root.resolve("drifting.lymlib"), bytes)
        Files.delete(source)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))).use {
                it.checkLibraryFor(name.value)
            }
        }
        assertContains(failure.message.orEmpty(), "partial loop state cannot depend on a preceding carried value")
    }
}
