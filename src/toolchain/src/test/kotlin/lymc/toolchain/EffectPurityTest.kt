package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.CheckedExecutable
import lymc.installation.EffectProofs
import lymc.signature.preludeName
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectPurityTest {
    @TempDir lateinit var root: Path

    @Test fun replaysAPureEffectWorkerWithAnExceptionalExit() {
        val providerRoot = root.resolve("provider")
        val source = Files.createDirectories(providerRoot.resolve("api")).resolve("Worker.lym")
        source.writeText("""
            package api
            public class Signal(var marker: Nat): RuntimeException("stop")
            public class Token(var marker: Nat) {
                public fun echo(value: Nat): Nat #pure = value
            }
            public fun relay(issue: Signal, fail: Bool, value: Nat): Nat #pure {
                if (fail) { throw issue }
                return value
            }
            public fun stable(value: Nat): Nat #pure #nothrow = value
        """.trimIndent())
        val declared = source.functionNames()
        val archive = root.resolve("pure-workers.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Entry.lymx")
        client.writeText("package use\npublic import api.relay\npublic import api.stable")
        fun check(library: LogicLibraryInput) = CompilationSession(listOf(library)).use { it.check(listOf(client), listOf(clientRoot)) }
        val original = LogicLibraryInput.localSnapshot(archive, identity)
        val result = check(original)
        val relay = result.selectExport("use.relay")
        val relayProof = relay.owner.replayDependencies(relay.name)
        assertContains(relayProof.certificates.keys, relay.name.child("\$purity"))
        assertFalse(relay.name.child("\$normalExits") in relayProof.certificates)
        assertEquals(emptySet(), relayProof.axioms)
        val stable = result.selectExport("use.stable")
        val stableProof = stable.owner.replayDependencies(stable.name)
        assertContains(stableProof.certificates.keys, stable.name.child("\$purity"))
        assertContains(stableProof.certificates.keys, stable.name.child("\$normalExits"))
        val worker = CompilationSession(listOf(original)).use { it.libraryExecutable("api.relay") }
        assertTrue(assertIs<CheckedExecutable.Effect>(worker.executable).entry.mayEscape)

        val contents = PublishedLogicLibrary.read(original).contents
        val provider = contents.modules.getValue("api")
        val step = provider.steps.single { it.candidate.replayName == declared("api.relay") }
        val proofs = assertNotNull(step.effectProofs)
        assertTrue(assertIs<DeclarationCandidate.EffectProgram>(step.candidate).sir.pure)
        assertNotNull(proofs.purity)
        assertNull(proofs.normalExits)
        val token = provider.steps.single { it.candidate.replayName == LName("api.Token") }
        val member = assertIs<DeclarationCandidate.EffectProgram>(assertIs<DeclarationCandidate.NominalClass>(token.candidate).members.single().program)
        assertTrue(member.sir.pure)
        assertNotNull(token.memberProofs.single().purity)

        fun rejected(replacement: EffectProofs): String {
            val steps = provider.steps.map { if (it === step) step.copy(effectProofs = replacement) else it }
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to provider.copy(steps = steps))))
            val altered = Files.write(root.resolve("altered-purity.lymlib"), bytes)
            return assertFailsWith<LogicInputError> {
                check(LogicLibraryInput.localSnapshot(altered, ArtifactIdentity.content(bytes).hex))
            }.message.orEmpty()
        }
        assertContains(rejected(EffectProofs(null, proofs.dataAccess, proofs.postconditions)), "mismatched #pure evidence")
        val other = provider.steps.single { it.candidate.replayName == declared("api.stable") }
        val substituted = assertNotNull(assertNotNull(other.effectProofs).purity)
        assertContains(rejected(EffectProofs(null, proofs.dataAccess, proofs.postconditions, substituted)),
            "could not establish #pure")
    }

    @Test fun anExternalReadAndAFreshExceptionNeedMoreThanAPurityAnnotation() {
        val source = root.resolve("Worker.lym")
        val declarations = """
            package api
            public class Cell(var value: Nat)
            public class Signal(var marker: Nat): RuntimeException("stop")
        """.trimIndent()
        for (worker in listOf(
            "public fun inspect(cell: Cell): Nat #pure = cell.value",
            "public fun stop(value: Nat): Nat #pure #reads {} #modifies {} { throw Signal(value) }",
        )) {
            source.writeText("$declarations\n$worker")
            val rejected = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(listOf(source)) } }
            assertContains(rejected.message.orEmpty(), "could not establish #pure")
        }
    }

    @Test fun composesPublishedPurityOnlyForTheActualCallee() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Worker.lym")
        val providerSource = """
            package api
            public class Signal(var marker: Nat): RuntimeException("stop")
            public fun maybe(issue: Signal, fail: Bool, value: Nat): Nat #pure {
                if (fail) {
                    val error: RuntimeException = issue
                    throw error
                }
                return value
            }
            public fun peek(issue: Signal, fail: Bool, value: Nat): Nat {
                if (fail) { throw issue }
                return issue.marker
            }
        """.trimIndent()
        provider.writeText(providerSource)
        val providerName = provider.functionNames()
        val providerArchive = root.resolve("api.lymlib")
        val providerIdentity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), providerArchive) }
        val providerInput = LogicLibraryInput.localSnapshot(providerArchive, providerIdentity)
        Files.delete(provider)

        val bridgeRoot = root.resolve("bridge")
        val bridge = Files.createDirectories(bridgeRoot.resolve("bridge")).resolve("Relay.lym")
        val bridgeSource = """
            package bridge
            import api.Signal
            import api.maybe
            import api.peek
            public fun relay(issue: Signal, fail: Bool, value: Nat): Nat #pure {
                return maybe(issue, fail, value)
            }
        """.trimIndent()
        bridge.writeText(bridgeSource)
        val bridgeName = bridge.functionNames()
        val bridgeArchive = root.resolve("bridge.lymlib")
        val bridgeIdentity = CompilationSession(listOf(providerInput)).use {
            it.writeLocalBuildSnapshot(listOf(bridge), listOf(bridgeRoot), bridgeArchive)
        }
        val bridgeInput = LogicLibraryInput.localSnapshot(bridgeArchive, bridgeIdentity)

        bridge.writeText(bridgeSource.replace("return maybe", "return peek"))
        val wrongCallee = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(providerInput)).use { it.check(listOf(bridge), listOf(bridgeRoot)) }
        }
        assertContains(wrongCallee.message.orEmpty(), "#pure")
        assertContains(wrongCallee.message.orEmpty(), "api.peek")
        Files.delete(bridge)

        val consumerRoot = root.resolve("consumer")
        val consumer = Files.createDirectories(consumerRoot.resolve("client")).resolve("Forward.lym")
        val consumerSource = """
            package client
            import api.Signal
            import bridge.relay
            private fun keep(value: Nat): Nat #total = value
            public fun forward(issue: Signal, fail: Bool, value: Nat): Nat #pure {
                val current = keep(value)
                return try {
                    relay(issue, fail, current)
                } finally { relay(issue, false, current) }
            }
            public fun recover(issue: Signal, fail: Bool, value: Nat): Nat #pure #nothrow {
                return try { relay(issue, fail, value) } catch { case caught: RuntimeException => keep(value) }
            }
        """.trimIndent()
        fun check(library: LogicLibraryInput) = CompilationSession(listOf(library)).use {
            it.check(listOf(consumer), listOf(consumerRoot))
        }
        consumer.writeText(consumerSource)
        val compilation = check(bridgeInput)
        val selected = compilation.selectExport("client.forward")
        val forward = assertIs<CheckedExecutable.Effect>(selected.executable()).entry
        val relay = assertNotNull(forward.calleeOf(bridgeName("bridge.relay")))
        val leaf = assertNotNull(relay.calleeOf(providerName("api.maybe")))
        assertTrue(listOf(forward, relay, leaf).all { it.sir.pure && it.mayEscape })
        val replay = selected.owner.replayDependencies(selected.name)
        assertContains(replay.certificates.keys, selected.name.child("\$purity"))
        assertEquals(emptySet(), replay.axioms)
        val linked = selected.owner.linkedEffectPurityOf(selected.name)
        assertEquals(emptySet(), linked.axioms)
        val linkedDependencies = termDependencies(linked.proof, linked.proposition)
        assertContains(linkedDependencies, bridgeName("bridge.relay").child("\$purity"))
        assertContains(linkedDependencies, providerName("api.maybe").child("\$purity"))

        val recover = compilation.selectExport("client.recover")
        assertFalse(assertIs<CheckedExecutable.Effect>(recover.executable()).entry.mayEscape)
        assertEquals(emptySet(), recover.owner.linkedEffectPurityOf(recover.name).axioms)

        // The published pure relay still admits the whole RuntimeException subtree.
        consumer.writeText(consumerSource.replace("caught: RuntimeException", "caught: Signal"))
        val narrowHandler = assertFailsWith<LogicDiagnostic> { check(bridgeInput) }
        assertContains(narrowHandler.message.orEmpty(), "program '${recover.name}' could not establish #nothrow")
        consumer.writeText(consumerSource)

        // Keep the published relay unchanged while replacing the provider with a separately checked revision.
        provider.writeText(providerSource.replace("Nat #pure", "Nat").replace("return value", "return issue.marker"))
        val revisedArchive = root.resolve("revised-api.lymlib")
        val revisedIdentity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), revisedArchive) }
        Files.delete(provider)
        val revisedProvider = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(revisedArchive, revisedIdentity))
            .contents.modules.getValue("api")
        val contents = PublishedLogicLibrary.read(bridgeInput).contents
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to revisedProvider)))
        val substituted = Files.write(root.resolve("substituted-provider.lymlib"), bytes)
        val wrongProvider = assertFailsWith<LogicInputError> {
            check(LogicLibraryInput.localSnapshot(substituted, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(wrongProvider.message.orEmpty(), "#pure")
        assertContains(wrongProvider.message.orEmpty(), "api.maybe")
    }

    @Test fun replaysAPureMeasuredLoopWithAPublishedCallee() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Echo.lym")
        provider.writeText("""
            package api
            public fun echo(value: Nat): Nat #pure = value
        """.trimIndent())
        val echo = provider.functionName("api.echo")
        val providerArchive = root.resolve("api.lymlib")
        val providerIdentity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), providerArchive) }
        Files.delete(provider)

        val loopRoot = root.resolve("loops")
        val source = Files.createDirectories(loopRoot.resolve("loops")).resolve("Count.lym")
        fun worker(name: String, observation: String) = """
            public fun $name(rounds: Nat, stop: Bool): Pair<Nat, Nat> #pure {
                var remaining = rounds
                var next = prior(remaining)
                var last: Nat = 0
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val observed = $observation
                    last = observed
                    remaining = next
                    next = prior(remaining)
                    if (stop) { break }
                }
                return (remaining, last)
            }
        """.trimIndent()
        val header = """
            package loops
            import api.echo
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            private fun prior(value: Nat): Nat #total = natPredecessor(value)
        """.trimIndent()
        source.writeText(listOf(header, worker("count", "echo(remaining)"), worker("localCount", "remaining")).joinToString("\n"))
        val archive = root.resolve("loops.lymlib")
        val providerInput = LogicLibraryInput.localSnapshot(providerArchive, providerIdentity)
        val identity = CompilationSession(listOf(providerInput)).use {
            it.writeLocalBuildSnapshot(listOf(source), listOf(loopRoot), archive)
        }
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("verify")).resolve("Entry.lymx")
        client.writeText("package verify\npublic import loops.count\npublic import loops.localCount")
        val archiveInput = LogicLibraryInput.localSnapshot(archive, identity)
        val compilation = CompilationSession(listOf(archiveInput)).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val selected = compilation.selectExport("verify.count")
        val worker = assertIs<CheckedExecutable.Effect>(selected.executable()).entry
        val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertIs<SirLoopControl.Measured>(loop.control)
        assertEquals(3, loop.carriedTypes.size)
        val edges = effectTerminators(loop.iteration.blocks).toList()
        assertEquals(listOf(3, 3), edges.filterIsInstance<SirEffectTerminator.LoopExit>().map { it.values.size })
        assertEquals(3, edges.filterIsInstance<SirEffectTerminator.LoopBack>().single().values.size)
        assertEquals(echo, edges.filterIsInstance<SirEffectTerminator.Invoke>().single().target)

        val replay = selected.owner.replayDependencies(selected.name)
        assertContains(replay.certificates.keys, selected.name.child("\$purity"))
        assertEquals(emptySet(), replay.axioms)
        val linked = selected.owner.linkedEffectPurityOf(selected.name)
        assertEquals(emptySet(), linked.axioms)
        assertContains(termDependencies(linked.proof, linked.proposition), echo.child("\$purity"))

        val portable = compilation.selectExport("verify.localCount")
        assertEquals(emptySet(), portable.owner.linkedEffectPurityOf(portable.name).axioms)
        val declared = PublishedLogicLibrary.read(archiveInput).contents.modules.getValue("loops").steps
            .associateBy { it.candidate.replayName }
        fun proofReferences(name: LName) = termDependencies(assertNotNull(declared.getValue(name).effectProofs?.purity), null)
        assertContains(proofReferences(selected.name), preludeName("lym.program.loop.measuredComputationLinkedRequests"))
        assertContains(proofReferences(portable.name), preludeName("lym.program.loop.measuredComputationRequestCondition"))

        val writesOnBackEdge = worker("writesOnBackEdge", "echo(remaining)")
            .replace("stop: Bool)", "stop: Bool, cell: Counter)")
            .replace("if (stop) { break }", "if (stop) { break }\n        cell.value = last")
        source.writeText(listOf(header, "public class Counter(var value: Nat)", writesOnBackEdge).joinToString("\n"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(providerInput)).use { it.check(listOf(source), listOf(loopRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #pure")
        assertContains(rejected.message.orEmpty(), "issues a heap or registration request")
    }
}
