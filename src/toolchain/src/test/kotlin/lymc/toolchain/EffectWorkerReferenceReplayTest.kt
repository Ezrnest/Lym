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
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.DeclarationCandidate
import org.junit.jupiter.api.io.TempDir

class EffectWorkerReferenceReplayTest {
    @TempDir lateinit var root: Path

    @Test fun archivedEffectWorkerNeedsItsCheckedInterface() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("api/Store.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package api
            import lym.program.computation.Computation

            public class Cell(var value: Nat)
            public fun store(first: Nat, second: Nat): Nat {
                val cell = Cell(first)
                cell.value = second
                return cell.value
            }

            public theorem witness(n: Nat): n == n by proof { @exact(refl) }
        """.trimIndent())
        val store = provider.functionName("api.store")
        val archive = root.resolve("api.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        val valid = LogicLibraryInput.localSnapshot(archive, identity)
        val contents = PublishedLogicLibrary.read(valid).contents
        val api = contents.modules.getValue("api")
        val worker = assertIs<DeclarationCandidate.EffectProgram>(
            api.steps.single { it.candidate.replayName == store }.candidate)
        val witnessStep = api.steps.single { it.candidate.replayName == LName("api.witness") }
        val witness = assertIs<DeclarationCandidate.Theorem>(witnessStep.candidate)
        val proof = assertNotNull(witness.declaration.value)
        // The public proposition stays the same. The unused Core let still requires that its worker be a visible logical value.
        val rawReference = LymTerm.Let(worker.definition.type, LymTerm.Const(worker.sir.name), proof)
        val altered = witnessStep.copy(candidate = witness.copy(declaration = witness.declaration.copy(value = rawReference)))
        val changed = api.copy(steps = api.steps.map { if (it === witnessStep) altered else it })
        fun variant(filename: String, module: PublishedLogicModule): LogicLibraryInput {
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to module)))
            return LogicLibraryInput.localSnapshot(Files.write(root.resolve(filename), bytes), ArtifactIdentity.content(bytes).hex)
        }
        val invalid = variant("raw-worker.lymlib", changed)
        val pkg = api.packages.getValue("api")
        val wrongLabels = pkg.files.map { file ->
            file.copy(declarations = file.declarations.map { slot -> slot.map { symbol ->
                if (symbol.name == worker.sir.name) symbol.copy(parameterNames = listOf("second", "first")) else symbol
            } })
        }
        val reordered = variant("wrong-labels.lymlib", api.copy(packages = mapOf("api" to pkg.copy(files = wrongLabels))))
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client/Api.lymx")
        consumer.parent.createDirectories()
        consumer.writeText("package client\npublic import api.witness")
        CompilationSession(listOf(valid)).use { session ->
            val witnessExport = session.check(listOf(consumer), listOf(consumerRoot)).selectExport("client.witness")
            witnessExport.owner.replay(witnessExport.name)
        }
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(invalid)).use { it.check(listOf(consumer), listOf(consumerRoot)) }
        }
        assertContains(failure.message.orEmpty(), "effectful declaration '${store}' needs a checked computation call")
        val wrongNames = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(reordered)).use { it.check(listOf(consumer), listOf(consumerRoot)) }
        }
        assertContains(wrongNames.message.orEmpty(), "parameter names of '${store}' differ from its checked effect signature")
    }
}
