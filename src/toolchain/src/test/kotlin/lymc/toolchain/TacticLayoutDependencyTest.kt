package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreInterfaceEntry
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.LogicDiagnostic
import lymc.installation.PublishedModuleInterface
import org.junit.jupiter.api.io.TempDir

class TacticLayoutDependencyTest {
    @TempDir lateinit var root: Path

    @Test fun textSupportIsPinnedButItsPrivateNamesCannotBeUsedAsOperands() {
        val producer = root.resolve("producer")
        val provider = producer.resolve("strategies").createDirectories().resolve("Report.lymx")
        provider.writeText("""
            package strategies
            import lym.core.*
            import lym.proof.plan.*

            private fun stop(_: Unit)(_: ProofGoal): ProofStep<Unit, ProofPlan> =
                ProofStep.fail<Unit, ProofPlan>("no matching rule")
            @tactic public fun report(): ProofPlan = proofStepping(unit, stop)
        """.trimIndent())
        val archive = root.resolve("strategies.lymlib")
        val input = CompilationSession().use { session ->
            val publication = session.publishInterface(listOf(provider), listOf(producer), archive, "strategies")
            LogicLibraryInput(archive, publication.sha256)
        }
        Files.delete(provider)
        val consumer = root.resolve("consumer")
        val client = consumer.resolve("client").createDirectories().resolve("Failure.lymx")
        client.writeText("""
            package client
            import strategies.report
            public theorem checkReport(x: Nat): x == x by proof { @report() }
        """.trimIndent())
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(failure.message.orEmpty(), "no matching rule")

        // A message needs the checked text layout. Naming the layout's private constructor
        // explicitly in the same implementation must still be rejected, even in a dead let.
        val contents = PublishedLogicLibrary.read(input).contents
        val published = contents.modules.getValue("strategies")
        val surface = checkNotNull(published.surface)
        val entry = LName("strategies.report")
        val hidden = LName("lym.core.UInt16.packed")
        val word = LymTerm.App(LymTerm.App(LymTerm.Const(hidden), CorePrelude.natLiteral(0.toBigInteger())),
            CorePrelude.eqRefl(CorePrelude.boolType(), LymTerm.Const(CorePrelude.BOOL.child("true"))))
        val changed = surface.tacticImplementations.getValue(entry).map { part ->
            if (part !is CoreInterfaceEntry.Definition || part.declaration.name != entry) part else {
                val body = LymTerm.Let(LymTerm.Const(LName("lym.core.UInt16")), word, checkNotNull(part.declaration.value))
                CoreInterfaceEntry.Definition(part.declaration.copy(value = body))
            }
        }
        val invalid = PublishedModuleInterface(surface.core, surface.effects, surface.signatures, surface.accessors,
            surface.ghostParameters, surface.nominalClasses, surface.pureNominalOwners, surface.purePostconditions,
            surface.constructorParameters, mapOf(entry to changed))
        val modified = root.resolve("modified.lymlib")
        Files.write(modified, LogicLibraryCodec.encode(contents.copy(modules = mapOf("strategies" to published.copy(surface = invalid)))))
        val illegal = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput(modified, ArtifactIdentity.file(modified).hex))).use {
                it.check(listOf(client), listOf(consumer))
            }
        }
        assertContains(illegal.message.orEmpty(), "declaration '$hidden' is not visible")
    }
}
