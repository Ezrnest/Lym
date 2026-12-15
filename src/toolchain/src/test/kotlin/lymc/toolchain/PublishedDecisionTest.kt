package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.installation.PublishedModuleInterface

internal class PublishedDecisionTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    private fun publish(files: List<Path>, groups: List<SourceModule> = emptyList()): LogicLibraryInput {
        val archive = root.resolve("provider.lymlib")
        val compiled = CompilationSession(emptyList(), groups).use { it.publishInterface(files, roots, archive) }
        files.forEach(Files::delete)
        return LogicLibraryInput(archive, compiled.sha256)
    }

    private fun variant(
        input: LogicLibraryInput, name: String, replace: (PublishedLogicModule) -> PublishedLogicModule,
    ): LogicLibraryInput {
        val contents = PublishedLogicLibrary.read(input).contents
        val claim = contents.modules.values.single()
        val path = root.resolve("$name.lymlib")
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf(claim.name to replace(claim))))
        Files.write(path, bytes)
        return LogicLibraryInput(path, ArtifactIdentity.content(bytes).hex)
    }

    private fun PublishedLogicModule.withDecisions(entries: Map<LName, LName>): PublishedLogicModule {
        val original = assertNotNull(surface)
        return copy(surface = PublishedModuleInterface(original.core, original.effects, original.signatures,
            original.accessors, original.ghostParameters, defaultDecisions = entries))
    }

    @Test fun requiresUsesTheVisiblePropositionAndRechecksWhenOnlyRegistrationsChange() {
        val input = publish(listOf(source("policy/Rule.lymx", """
            package policy
            import lym.core.*
            import lym.logic.*
            public inductive class Ready<n: Nat>(same: n == n): Prop
            @decisionFor(Ready)
            public fun checkReady(n: Nat): Decidable<Ready<n>> = Decidable.isTrue<Ready<n>>(Ready(eqRefl(n)))
            @decisionFor(Ready)
            public fun alternate(n: Nat): Decidable<Ready<n>> = checkReady(n)
            @decisionFor(Ready)
            private fun hidden(n: Nat): Decidable<Ready<n>> = checkReady(n)
            public fun plain(n: Nat): Decidable<Ready<n>> = checkReady(n)
        """)))
        val selected = LName("policy.checkReady")
        val decision = mapOf(selected to LName("policy.Ready"))
        val original = PublishedLogicLibrary.read(input)
        assertEquals(decision + (LName("policy.alternate") to LName("policy.Ready")),
            original.contents.modules.values.single().surface?.defaultDecisions)
        val one = variant(input, "one") { it.withDecisions(decision) }
        val none = variant(input, "none") { it.withDecisions(emptyMap()) }
        assertNotEquals(PublishedLogicLibrary.read(one).moduleIdentity("policy"), PublishedLogicLibrary.read(none).moduleIdentity("policy"))
        val client = source("use/Main.lym", """
            package use
            import policy.Ready as Allowed
            public fun accept(n: Nat): Nat #total #requires { ok: Allowed<n> } = n
        """)
        clientSession(listOf(one)).use { compiler ->
            fun chosen() = compiler.check(listOf(client), roots).program("use.accept")
                .sir.callSignature.requirements.single().runtime?.decision
            assertEquals(selected.value, chosen())
            assertEquals(selected.value, chosen())
            compiler.replaceLibraries(listOf(none))
            assertContains(assertFailsWith<LogicDiagnostic> { chosen() }.message.orEmpty(), "missing executable Decidable")
            compiler.replaceLibraries(listOf(input))
            assertContains(assertFailsWith<LogicDiagnostic> { chosen() }.message.orEmpty(), "ambiguous default Decidable")
            compiler.replaceLibraries(listOf(one))
            assertEquals(selected.value, chosen())
        }
        clientSession(listOf(one)).use { compiler ->
            assertContains(compiler.check(listOf(client), roots).restoredModules, "use")
        }
        clientSession(listOf(none)).use { compiler ->
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), roots) }
            assertContains(failure.message.orEmpty(), "missing executable Decidable")
        }
        val wrong = variant(input, "wrong") { it.withDecisions(mapOf(selected to LName("lym.core.Eq"))) }
        val forged = variant(input, "forged") { it.withDecisions(mapOf(LName("policy.absent") to LName("policy.Ready"))) }
        val unmarked = variant(input, "unmarked") { claim ->
            val plain = assertNotNull(claim.surface).signatures.keys.single { it.value.startsWith("policy.plain") }
            claim.withDecisions(mapOf(plain to LName("policy.Ready")))
        }
        for (invalid in listOf(wrong, forged, unmarked)) CompilationSession(listOf(invalid)).use { compiler ->
            val failure = assertFailsWith<LogicInputError> { compiler.check(listOf(client), roots) }
            assertContains(failure.message.orEmpty(), "default decision")
        }
    }

    @Test fun importingTheOperandTypeSelectsItsDecisionForAnExternalProposition() {
        val input = publish(listOf(source("tokens/Token.lymx", """
            package tokens
            import lym.logic.*
            public inductive class Token: Type { case only: Token }
            @decisionFor(Eq)
            public fun decision(left: Token, right: Token): Decidable<left == right> = when (left) {
                case Token.only => when (right) {
                    case Token.only => Decidable.isTrue<Token.only == Token.only>(Eq.refl<Token>(Token.only))
                }
            }
        """)))
        val client = source("use/Main.lym", """
            package use
            import tokens.Token
            public fun accept(x: Token, y: Token): Nat #total #requires { same: x == y } = 1
        """)
        clientSession(listOf(input)).use { compiler ->
            val program = compiler.check(listOf(client), roots).program("use.accept")
            val requirement = program.sir.callSignature.requirements.single()
            assertEquals("tokens.decision", requirement.runtime?.decision)
        }
    }

    @Test fun anUnrelatedPackageInTheSameModuleCannotClaimAuthorityWithoutTheReexport() {
        val policy = source("policy/Rule.lymx", """
            package policy
            public import implementation.checkReady
            public inductive class Ready: Prop { case ok: Ready }
        """)
        val program = source("implementation/Check.lymx", """
            package implementation
            import policy.Ready
            import lym.logic.*
            @decisionFor(Ready)
            public fun checkReady(): Decidable<Ready> #transparent = Decidable.isTrue<Ready>(Ready.ok)
        """)
        val input = publish(listOf(policy, program), listOf(SourceModule("rules", listOf("policy", "implementation"))))
        val client = source("use/Main.lymx", """
            package use
            import policy.Ready
            public fun entry(): Nat #transparent = if (Ready) 1 else 0
            public theorem stable: entry() == 1 by proof { @exact(refl) }
        """)
        val proof = root.resolve("stable.lymproof")
        val receipt = CompilationSession(listOf(input)).use { it.exportProof("use.stable", listOf(client), roots, proof) }
        val invalid = variant(input, "without-authority") { claim ->
            val revoked = claim.packages.getValue("policy").copy(aliases = emptyList())
            claim.copy(packages = claim.packages + ("policy" to revoked))
        }
        CompilationSession(listOf(invalid)).use { compiler ->
            val failure = assertFailsWith<LogicInputError> { compiler.check(listOf(client), roots) }
            assertContains(failure.message.orEmpty(), "requires authority")
        }
        Files.delete(client)
        Files.delete(input.file)
        verifyProof("use.stable", ProofInput(proof, receipt.sha256), emptyList(), complete = true, timings = null)
    }
}
