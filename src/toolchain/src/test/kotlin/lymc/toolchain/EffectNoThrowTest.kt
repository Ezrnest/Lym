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
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.signature.preludeName
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.effectPartialLoops
import lymc.sir.effectTargets
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectNoThrowTest {
    @TempDir lateinit var root: Path

    @Test fun publishesAndReplaysTheNormalExitProofForTheActualWorker() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Recover.lym", worker)
        val declared = source.functionNames()
        val archive = root.resolve("recovery.lymlib")
        val digest = CompilationSession().use { session ->
            val published = session.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive)
            val worker = session.check(listOf(source), listOf(providerRoot)).selectExport("api.recover")
            worker.owner.replay(worker.name)
            published
        }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val provider = PublishedLogicLibrary.read(original).contents.modules.getValue("api")
        val step = provider.steps.single { it.candidate.replayName == declared("api.recover") }
        assertNotNull(assertNotNull(step.effectProofs).normalExits)
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.recover")
        val restored = CompilationSession(listOf(original)).use { session ->
            session.check(listOf(client), listOf(root.resolve("consumer"))).selectExport("use.recover")
        }
        restored.owner.replay(restored.name)
        assertEquals(emptySet(), restored.owner.axiomsOf(restored.name))
        val resolved = restored.owner.linkedEffectNormalExitsOf(restored.name)
        assertContains(termDependencies(resolved.proposition, null), preludeName("lym.program.semantics.EntryNormalExits"))
        assertEquals(emptySet(), resolved.axioms)
    }

    @Test fun linksPortableNormalityWhenTheOnlyRegisteredCallIsProtected() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Recover.lym", """
            package api
            public class Signal(var marker: Nat): RuntimeException("signal")
            private fun fail(issue: Signal): Nat { throw issue }
            public fun recover(marker: Nat): Nat #nothrow {
                val issue = Signal(marker)
                val observed: Nat = try { fail(issue) } catch { case caught: Signal => caught.marker }
                return observed
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        val normal = checked.linkedNormalExits("api.recover")
        val dependencies = termDependencies(normal.proof, null)
        assertContains(dependencies, preludeName("lym.program.linking.entryNormalInstallLinkedName"))
        assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedWorkerExistingNormal"))
        assertEquals(emptySet(), normal.axioms)
    }

    @Test fun keepsTheAllocatedVirtualReceiverInTheReachedHandlerState() {
        val program = """
            package api
            public class Signal(): RuntimeException("signal")
            public open class Counter(val initial: Nat, var value: Nat) {
                public open fun read(): Nat #nothrow = this.value
            }
            public fun recover(issue: Signal, other: Counter): Nat #nothrow {
                val counter = Counter(0, 0)
                val observed: Nat = try {
                    counter.value = 37
                    throw issue
                } catch { case _ => {
                    val saved = counter.read
                    saved()
                } }
                return counter.read()
            }
        """.trimIndent()
        val source = file("provider/api/Recover.lym", program)
        val providerRoot = root.resolve("provider")
        CompilationSession().use { session ->
            val entry = session.check(listOf(source), listOf(providerRoot)).selectExport("api.recover")
            val replay = entry.owner.replayDependencies(entry.name)
            assertContains(replay.certificates.keys, entry.name.child("\$normalExits"))
            assertTrue(replay.axioms.isEmpty())

            source.writeText(program.replace("val saved = counter.read", "val saved = other.read"))
            val admitted = session.check(listOf(source), listOf(providerRoot)).selectExport("api.recover")
            admitted.owner.replay(admitted.name)
        }
    }

    @Test fun replaysVirtualNormalExitForTheReachedCleanupReceiver() {
        val program = """
            package api
            import lym.core.*

            public class Signal(): RuntimeException("pending")
            public open class Counter(val initial: Nat, var value: Nat) {
                public open fun read(): Nat #nothrow = this.value
            }
            public fun recover(first: Counter, second: Counter, outside: Pair<Counter,Nat>, issue: Signal): Nat #nothrow {
                val unadmitted = Pair.first(outside)
                val saved = first.read
                try {
                    first.value = 37
                    first.read()
                    throw issue
                } finally {
                    saved()
                    return second.read()
                }
            }
            public fun resume(first: Counter, second: Counter): Nat #nothrow {
                val saved = first.read
                var previous: Nat = 0
                try {
                    first.value = 37
                    previous = first.read()
                } finally {
                    second.value = previous
                    saved()
                    unit
                }
                return second.read()
            }
        """.trimIndent()
        val source = file("provider/api/VirtualCleanup.lym", program)
        val roots = listOf(root.resolve("provider"))
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), roots)
            val entry = assertNotNull(checked.effectExecutionEntry("api.recover"))
            val terms = effectTerminators(entry.sir.blocks).toList()
            val binding = terms.filterIsInstance<SirEffectTerminator.BindMethod>().single()
            val cleanup = terms.filterIsInstance<SirEffectTerminator.Cleanup>().single()
            assertNull(cleanup.cleanupResult)
            val protected = effectTerminators(cleanup.protected.blocks).toList()
            assertTrue(protected.any { it is SirEffectTerminator.Raise })
            val protectedCall = protected.filterIsInstance<SirEffectTerminator.InvokeVirtual>().single()
            val finalizer = effectTerminators(cleanup.cleanup.blocks).toList()
            val boundCall = finalizer.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            val directCall = finalizer.filterIsInstance<SirEffectTerminator.InvokeVirtual>().single()
            val before = assertNotNull(entry.virtualInvocationOf(protectedCall))
            val bound = assertNotNull(entry.virtualInvocationOf(boundCall))
            val direct = assertNotNull(entry.virtualInvocationOf(directCall))
            for (call in listOf(before, bound, direct)) assertEquals(LName("api.Counter.read"), call.slot)
            assertSame(binding, bound.binding)
            assertEquals(before.receiver, bound.receiver)
            assertNotEquals(before.receiver, direct.receiver)

            for (name in listOf("api.recover", "api.resume")) {
                val selected = checked.selectExport(name)
                val replay = selected.owner.replayDependencies(selected.name)
                assertContains(replay.certificates.keys, selected.name.child("\$normalExits"))
                assertTrue(replay.axioms.isEmpty())
            }

            source.writeText(program.replaceFirst("return second.read()", "return unadmitted.read()"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
            assertContains(rejected.message.orEmpty(), "receiver")

            source.writeText(program.replaceFirst("return second.read()", "throw issue"))
            val escaped = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            assertContains(escaped.message.orEmpty(), "could not establish #nothrow")
        }
    }

    @Test fun sharesTheCheckedVirtualReceiverReturnedByEitherArm() {
        val program = """
            package api
            public inductive class Choice: Type {
                case left: Choice
                case right(value: Nat): Choice
            }
            public open class Counter(val initial: Nat, var value: Nat) {
                public open fun read(): Nat #nothrow = this.value
            }
            private fun update(counter: Counter, value: Nat): Nat #nothrow {
                counter.value = value
                return value
            }
            public fun direct(flag: Bool): Nat #nothrow {
                val selected = if (flag) {
                    val counter = Counter(0, 0)
                    val write: fun(counter: Counter, value: Nat): Nat #nothrow = update
                    val written = write(counter, 11)
                    counter
                } else {
                    val counter = Counter(0, 0)
                    counter.value = 23
                    counter
                }
                return selected.read()
            }
            public fun bound(choice: Choice, other: Counter): Nat #nothrow {
                var marker: Nat = 0
                val selected = when (choice) {
                    case Choice.left => { marker = 17; Counter(0, 11) }
                    case Choice.right(value) => { marker = value; Counter(0, 23) }
                }
                val read = selected.read
                val write: fun(counter: Counter, value: Nat): Nat #nothrow = update
                val written = write(selected, marker)
                return read()
            }
            public fun returning(early: Bool, flag: Bool, left: Counter, right: Counter): Nat #nothrow {
                var selected = left
                if (early) { return 7 }
                else { selected = if (flag) left else right }
                return selected.read()
            }
        """.trimIndent()
        val source = file("provider/api/Counter.lym", program)
        val providerRoot = root.resolve("provider")
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(providerRoot))
            for (name in listOf("api.direct", "api.bound", "api.returning")) {
                val entry = checked.selectExport(name)
                val replay = entry.owner.replayDependencies(entry.name)
                assertContains(replay.certificates.keys, entry.name.child("\$normalExits"))
                assertTrue(replay.axioms.isEmpty())
            }

            source.writeText(program.replace("val read = selected.read", "val read = other.read"))
            val admitted = session.check(listOf(source), listOf(providerRoot)).selectExport("api.bound")
            admitted.owner.replay(admitted.name)
        }
    }

    @Test fun linksPrivateFunctionsUsingTheActualNominalArgument() {
        val program = """
            package api
            public open class Counter(val initial: Nat, var value: Nat) {
                public open fun read(): Nat #nothrow = this.value
            }
            private fun direct(counter: Counter): Nat #nothrow {
                val receiver = counter
                return receiver.read()
            }
            private fun bound(counter: Counter): Nat #nothrow {
                val receiver = counter
                val saved = receiver.read
                return saved()
            }
            private fun forward(counter: Counter): Nat #nothrow = bound(counter)
            public fun entry(flag: Bool, value: Nat): Nat #nothrow {
                val saved: fun(counter: Counter): Nat #nothrow = forward
                var stored: Nat = 0
                val counter = if (flag) {
                    stored = value
                    Counter(0, 0)
                } else {
                    stored = 23
                    Counter(0, 2)
                }
                val alias = counter
                val previous = stored
                val next: Nat = if (flag) {
                    stored = 17
                    previous
                } else {
                    stored = value
                    29
                }
                counter.value = stored
                val observed = direct(alias)
                counter.value = next
                return saved(alias)
            }
        """.trimIndent()
        val source = file("provider/api/Counter.lym", program)
        val providerRoot = root.resolve("provider")
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(providerRoot))
            val entry = checked.selectExport("api.entry")
            val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
            val branches = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Branch>().toList()
            assertEquals(listOf(1, 1), branches.map { it.state?.types?.size })
            assertTrue(effectTerminators(sir.blocks).any { it is SirEffectTerminator.InvokeCallback })
            val replay = checked.linkedNormalExits("api.entry")
            val used = termDependencies(replay.proof, null)
            val declared = source.functionNames()
            assertContains(used, declared("api.direct").child("\$normalExits"))
            assertContains(used, declared("api.bound").child("\$normalExits"))
            assertContains(used, declared("api.forward").child("\$normalExits"))
            assertTrue(replay.axioms.isEmpty())
            entry.owner.replay(entry.name)

            source.writeText(program.replace("return saved(alias)", "return apply(saved, alias)") +
                "\nprivate fun apply(f: fun(counter: Counter): Nat #nothrow, value: Counter): Nat #nothrow = f(value)\n")
            val escaped = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(providerRoot)) }
            assertContains(escaped.message.orEmpty(), "with checked nominal arguments may only be invoked locally")

            val withParameter = program.replace("entry(flag: Bool, value: Nat)", "entry(flag: Bool, value: Nat, unknown: Counter)")
            for (variant in listOf(
                withParameter.replace("return saved(alias)", "return saved(unknown)"),
                withParameter.replace("Counter(0, 2)", "unknown"),
            )) {
                source.writeText(variant)
                val admitted = session.check(listOf(source), listOf(providerRoot)).selectExport("api.entry")
                admitted.owner.replay(admitted.name)
            }

            source.writeText(program.replace("private fun direct", "public fun direct"))
            val exported = session.check(listOf(source), listOf(providerRoot)).selectExport("api.direct")
            exported.owner.replay(exported.name)
        }
    }

    @Test fun replaysTheCalleeCertificateAcrossMixedRegistrationStages() {
        val sourceText = """
            package api
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.natLe

            public class Signal(var marker: Nat): RuntimeException("signal")

            private fun descend(issue: Signal, remaining: Nat): Nat {
                if (natEqual(remaining, 0)) { throw issue }
                return descend(issue, natPredecessor(remaining))
            }

            private fun bridge(issue: Signal, remaining: Nat): Nat {
                var left = remaining
                while (natLe(1, left)) {
                    left = natPredecessor(left)
                    break
                }
                return descend(issue, left)
            }

            public fun recover(remaining: Nat): Nat #nothrow {
                val issue = Signal(37)
                val observed: Nat = try { bridge(issue, remaining) }
                    catch { case caught: Signal => caught.marker }
                return observed
            }

            public fun entry(remaining: Nat): Nat #nothrow = recover(remaining)
        """.trimIndent()
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Recover.lym", sourceText)
        val declared = source.functionNames()
        val archive = root.resolve("recursive-recovery.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        Files.delete(source)

        val receiver = file("consumer/use/Entry.lymx", "package use\npublic import api.entry")
        val published = LogicLibraryInput.localSnapshot(archive, identity)
        val selected = CompilationSession(listOf(published)).use {
            it.check(listOf(receiver), listOf(root.resolve("consumer"))).selectExport("use.entry")
        }
        selected.owner.replay(selected.name)
        val recover = declared("api.recover")
        val normal = selected.owner.linkedEffectNormalExitsOf(recover)
        val dependencies = termDependencies(normal.proof, null)
        for (rule in listOf("entryNormalInstallLinkedName", "entryNormalInstallGroupMembers")) {
            assertContains(dependencies, preludeName("lym.program.linking.$rule"))
        }
        assertContains(dependencies, recover.child("\$normalExits"))
        assertEquals(emptySet(), normal.axioms)

        val contents = PublishedLogicLibrary.read(published).contents
        val module = contents.modules.getValue("api")
        val altered = module.copy(steps = module.steps.map { step ->
            if (step.candidate.replayName != recover) step else {
                val unproved = assertIs<DeclarationCandidate.EffectProgram>(step.candidate).copy(noThrow = false)
                step.copy(candidate = unproved, effectProofs = EffectProofs(null, null, emptyList()))
            }
        })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to altered)))
        val missing = Files.write(root.resolve("missing-recover-law.lymlib"), bytes)
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(missing, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(receiver), listOf(root.resolve("consumer")))
            }
        }
        assertContains(rejected.message.orEmpty(), "program correspondence for '${selected.name}': checked parameter changes the SIR type")
    }

    @Test fun replaysTheNormalExitProofOfTheSecondRecursiveMember() {
        val sourceText = """
            package api
            public class Signal(var marker: Nat): RuntimeException("group")

            mutual {
                private fun descend(issue: Signal, again: Bool): Nat {
                    if (again) { return keep(false, issue) }
                    throw issue
                }

                public fun keep(again: Bool, issue: Signal): Nat #nothrow {
                    val value: Nat = try { descend(issue, again) } catch { case caught: Signal => caught.marker }
                    return value
                }
            }

            private fun stamp(issue: Signal): Nat #nothrow {
                issue.marker = 37
                return issue.marker
            }
            private fun observe(value: Nat): Nat #nothrow = Nat.Succ(value)

            public fun entry(again: Bool): Nat #nothrow {
                val issue = Signal(0)
                stamp(issue)
                val kept = keep(again, issue)
                return observe(kept)
            }
        """.trimIndent()
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Keep.lym", sourceText)
        val stamp = source.functionName("api.stamp")
        val archive = root.resolve("group.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.keep\npublic import api.entry")
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, identity))).use { session ->
            val checked = session.check(listOf(client), listOf(root.resolve("consumer")))
            val member = checked.selectExport("use.keep")
            val memberProof = member.owner.linkedEffectNormalExitsOf(member.name)
            assertContains(termDependencies(memberProof.proof, null), preludeName("lym.program.linking.entryNormalInstallGroupMembers"))
            assertEquals(emptySet(), memberProof.axioms)
            val entry = checked.selectExport("use.entry")
            assertTrue(assertNotNull(entry.owner.effectInterfaceOf(entry.name)).noThrow)
            val execution = assertNotNull(checked.effectExecutionEntry("use.entry"))
            assertContains(execution.sir.staticCalls, stamp)
            val stampCall = effectTerminators(execution.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>()
                .single { it.target == stamp }
            assertNull(assertNotNull(execution.invocationOf(stampCall)).exception)
            val replay = entry.owner.replayDependencies(entry.name)
            assertContains(replay.certificates.keys, entry.name.child("\$normalExits"))
            assertContains(replay.certificates.keys, member.name.child("\$normalExits"))
            assertEquals(emptySet(), replay.axioms)
        }

        source.writeText(sourceText.replace(
            "try { descend(issue, again) } catch { case caught: Signal => caught.marker }", "descend(issue, again)"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
    }

    @Test fun replaysBothNormalExitProofsOfADifferentlyTypedRecursiveGroup() {
        val providerRoot = root.resolve("provider")
        val outside = file("provider/foreign/Tick.lym", """
            package foreign
            public fun tick(value: Nat): Nat #nothrow = Nat.Succ(value)
        """.trimIndent())
        val source = file("provider/api/Peers.lym", """
            package api
            import foreign.tick

            mutual {
                public fun start(again: Bool, value: Nat): Nat #nothrow {
                    if (again) { return finish(value) }
                    return settle(value)
                }

                private fun finish(value: Nat): Nat #nothrow {
                    val next = tick(value)
                    return start(false, next)
                }

                private fun settle(value: Nat): Nat #nothrow = Nat.Succ(value)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val foreign = outside.functionNames()
        val archive = root.resolve("recursive-normal.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source, outside), listOf(providerRoot), archive) }
        Files.delete(source)
        Files.delete(outside)

        val input = LogicLibraryInput.localSnapshot(archive, identity)
        val contents = PublishedLogicLibrary.read(input).contents
        val provider = contents.modules.getValue("api")
        val start = declared("api.start")
        val startStep = provider.steps.single { it.candidate.replayName == start }
        val startCandidate = assertIs<DeclarationCandidate.EffectProgram>(startStep.candidate)
        val (finish, settle) = effectTargets(startCandidate.sir.blocks)
        val finishStep = provider.steps.single { it.candidate.replayName == finish }
        val finishCandidate = assertIs<DeclarationCandidate.EffectProgram>(finishStep.candidate)
        val tick = foreign("foreign.tick")
        assertEquals(listOf(tick, start), effectTargets(finishCandidate.sir.blocks))
        val startProof = assertNotNull(assertNotNull(startStep.effectProofs).normalExits)
        assertNotNull(assertNotNull(finishStep.effectProofs).normalExits)

        val consumerRoot = root.resolve("consumer")
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.start")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(consumerRoot))
            val checked = restored.linkedNormalExits("use.start")
            assertEquals(emptySet(), checked.axioms)
            val dependencies = termDependencies(checked.proposition, checked.proof)
            assertContains(dependencies, preludeName("lym.program.semantics.EntryNormalExits"))
            assertContains(dependencies, preludeName("lym.program.linking.entryNormalInstallGroupMembers"))
            val selected = restored.selectExport("use.start")
            val replay = selected.owner.replayDependencies(selected.name)
            assertEquals(emptySet(), replay.axioms)
            for (member in listOf(start, finish, settle, tick)) {
                assertContains(dependencies, member.child("\$normalExits"))
                assertContains(replay.certificates.keys, member.child("\$normalExits"))
            }
        }

        val altered = provider.copy(steps = provider.steps.map { step ->
            if (step === finishStep) step.copy(effectProofs = EffectProofs(startProof, null, emptyList())) else step
        })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to altered)))
        val wrong = Files.write(root.resolve("wrong-member-proof.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(wrong, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(client), listOf(consumerRoot))
            }
        }
        assertContains(failure.message.orEmpty(), "program '$finish' could not establish #nothrow")
    }

    @Test fun replaysNormalExitsForAnUnmeasuredLoopInsideAMutualGroup() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/LoopPeers.lym", normalLoopGroupSource)
        val declared = source.functionNames()
        val archive = root.resolve("recursive-loop-normal.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        Files.delete(source)

        val input = LogicLibraryInput.localSnapshot(archive, identity)
        val contents = PublishedLogicLibrary.read(input).contents
        val provider = contents.modules.getValue("api")
        val walk = declared("api.walk")
        val walkStep = provider.steps.single { it.candidate.replayName == walk }
        val walkCandidate = assertIs<DeclarationCandidate.EffectProgram>(walkStep.candidate)
        val (loop, control) = effectPartialLoops(walkCandidate.sir.blocks).single()
        val peer = effectTargets(loop.iteration.blocks).single()
        assertEquals(control.ordinal, walkCandidate.loopWorkers.single().ordinal)
        val back = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.LoopBack>().single()
        assertNull(back.proof)
        assertEquals(2, back.values.size)
        val peerStep = provider.steps.single { it.candidate.replayName == peer }
        val peerCandidate = assertIs<DeclarationCandidate.EffectProgram>(peerStep.candidate)
        assertEquals(listOf(walk), effectTargets(peerCandidate.sir.blocks))

        val consumerRoot = root.resolve("consumer")
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.walk")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(consumerRoot))
            val normal = restored.linkedNormalExits("use.walk")
            assertEquals(emptySet(), normal.axioms)
            val uses = termDependencies(normal.proof, null)
            assertContains(uses, preludeName("lym.program.linking.entryNormalInstallGroupMembers"))
            assertContains(uses, walk.child("\$normalExits"))
            assertContains(uses, peer.child("\$normalExits"))
            val iteration = walk.child("\$loop${control.ordinal}")
            assertContains(uses, iteration)
            assertContains(uses, iteration.child("\$normalExits"))
            val selected = restored.selectExport("use.walk")
            assertContains(selected.owner.replayDependencies(selected.name).certificates.keys, iteration.child("\$normalExits"))
        }

        val altered = provider.copy(steps = provider.steps.map { step ->
            if (step === peerStep) step.copy(candidate = peerCandidate.copy(noThrow = false),
                effectProofs = EffectProofs(null, null, emptyList())) else step
        })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to altered)))
        val wrong = Files.write(root.resolve("missing-loop-peer-proof.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(wrong, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(client), listOf(consumerRoot))
            }
        }
        assertContains(failure.message.orEmpty(), "call to recursive member '$peer' needs a checked #nothrow proof")
    }

    @Test fun provesOverridingCleanupWithoutARecursiveLoopNormalExit() {
        val sourceText = """
            package api

            public class Signal(var marker: Nat): RuntimeException("loop")

            mutual {
                public fun recover(again: Bool): Nat #nothrow {
                    val issue = Signal(7)
                    try {
                        while (again) {
                            fail(issue)
                            continue
                        }
                        return issue.marker
                    } finally {
                        return 73
                    }
                }

                private fun fail(issue: Signal): Nat { throw issue }
            }
        """.trimIndent()
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/OverrideLoop.lym", sourceText)
        val checked = CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        val entry = assertNotNull(checked.effectExecutionEntry("api.recover"))
        assertEquals(LymTerm.Const(LName("api.Signal")), entry.sir.errorType)
        val cleanup = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNull(cleanup.cleanupResult)
        val (loop, control) = effectPartialLoops(cleanup.protected.blocks).single()
        val call = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        val peer = assertNotNull(entry.calleeOf(call.target))
        assertTrue(effectTerminators(peer.sir.blocks).any { it is SirEffectTerminator.Raise })

        val exported = checked.selectExport("api.recover")
        val normal = exported.owner.linkedEffectNormalExitsOf(exported.name)
        val dependencies = termDependencies(normal.proof, null)
        assertTrue(exported.name.child("\$loop${control.ordinal}").child("\$normalExits") !in dependencies)
        assertTrue(call.target.child("\$normalExits") !in dependencies)
        assertEquals(emptySet(), normal.axioms)

        source.writeText(sourceText.replace("return 73", "Unit.unit"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "program '${exported.name}' could not establish #nothrow")
        assertContains(rejected.message.orEmpty(), "call to recursive member '${call.target}' needs a checked #nothrow proof")
    }

    @Test fun closesAGroupedLoopWhoseFailureCarriesStateIntoTheHandler() {
        val source = file("provider/api/RecoverLoop.lym", """
            package api
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.natLe

            public class Signal(var marker: Nat): RuntimeException("loop")

            mutual {
                public fun recover(limit: Nat): Pair<Nat, Nat> #nothrow {
                    val issue = Signal(7)
                    var remaining = limit
                    val observed: Nat = try {
                        while (natLe(1, remaining)) {
                            remaining = natPredecessor(remaining)
                            fail(issue)
                            continue
                        }
                        remaining
                    } catch { case caught: Signal => {
                        remaining = Nat.Succ(remaining)
                        caught.marker
                    } }
                    return (observed, remaining)
                }

                private fun fail(issue: Signal): Nat { throw issue }
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checked.selectExport("api.recover")
        val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
        val (loop, control) = effectPartialLoops(sir.blocks).single()
        val caught = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        assertTrue(caught.failureState.isNotEmpty())
        val normal = entry.owner.linkedEffectNormalExitsOf(entry.name)
        val dependencies = termDependencies(normal.proof, null)
        assertContains(dependencies, entry.name.child("\$loop${control.ordinal}").child("\$normalExits"))
        assertTrue(caught.target.child("\$normalExits") !in dependencies)
        assertEquals(emptySet(), normal.axioms)
    }

    @Test fun replaysNormalExitsForTheActualBoundMethodInCleanupBeforeARecursiveCall() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/BoundPeers.lym", """
            package api

            public class Cell(var value: Nat) {
                public fun increment(): Nat #nothrow {
                    this.value = Nat.Succ(this.value)
                    return this.value
                }
            }

            mutual {
                public fun start(again: Bool, value: Nat): Nat #nothrow {
                    if (again) {
                        val first = Cell(value)
                        val second = Cell(17)
                        var reached = value
                        val saved = try {
                            reached = Nat.Succ(reached)
                            peer(Nat.Succ(reached))
                        } finally {
                            first.value = reached
                            val chosen = first.increment
                            val other = second.increment
                            chosen()
                        }
                        return peer(saved)
                    }
                    return value
                }

                private fun peer(value: Nat): Nat #nothrow {
                    var pending = true
                    var next = value
                    while (pending) {
                        pending = false
                        next = Nat.Succ(next)
                    }
                    return start(false, next)
                }
            }
        """.trimIndent())
        val declared = source.functionNames()
        val archive = root.resolve("bound-recursion-normal.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        Files.delete(source)

        val input = LogicLibraryInput.localSnapshot(archive, identity)
        val contents = PublishedLogicLibrary.read(input).contents
        val provider = contents.modules.getValue("api")
        val cell = provider.steps.single { it.candidate.replayName == LName("api.Cell") }
        val owner = assertIs<DeclarationCandidate.NominalClass>(cell.candidate)
        val member = owner.members.single()
        val method = assertIs<DeclarationCandidate.EffectProgram>(member.program)
        assertNotNull(cell.memberProofs.single().normalExits)
        val start = provider.steps.single { it.candidate.replayName == declared("api.start") }
        val localProof = assertNotNull(assertNotNull(start.effectProofs).normalExits).term

        val consumerRoot = root.resolve("consumer")
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.start")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(consumerRoot))
            val entry = assertNotNull(restored.effectExecutionEntry("use.start"))
            val sites = effectTerminators(entry.sir.blocks).toList()
            val cleanup = sites.filterIsInstance<SirEffectTerminator.Cleanup>().single()
            assertNotNull(cleanup.state)
            val nat = LymTerm.Const(CorePrelude.NAT)
            assertEquals(nat, cleanup.protectedResult)
            assertEquals(nat, cleanup.cleanupResult)
            assertTrue(sites.none { it is SirEffectTerminator.Handling })
            val protectedCall = effectTerminators(cleanup.protected.blocks)
                .filterIsInstance<SirEffectTerminator.Invoke>().single()
            val finalizer = effectTerminators(cleanup.cleanup.blocks).toList()
            val bindings = finalizer.filterIsInstance<SirEffectTerminator.BindMethod>()
            assertEquals(2, bindings.size)
            assertNotEquals(bindings[0].receiver, bindings[1].receiver)
            assertEquals(List(2) { method.definition.name }, bindings.map { it.target })
            val invoke = finalizer.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            val bound = assertNotNull(entry.invocationOf(invoke))
            assertSame(bindings[0], bound.binding)
            val branch = sites.filterIsInstance<SirEffectTerminator.Match>().single()
            val chosen = branch.cases.single { it.constructor == CorePrelude.BOOL.child("true") }.region
            assertTrue(chosen.blocks.any { it.end === cleanup })
            val resume = assertNotNull(cleanup.next)
            val peer = assertIs<SirEffectTerminator.Invoke>(chosen.blocks[resume.target].end)
            assertEquals(protectedCall.target, peer.target)
            assertTrue(sites.indexOf(peer) > sites.indexOf(invoke))
            val callee = assertNotNull(entry.calleeOf(peer.target))
            assertSame(entry, callee.calleeOf(entry.sir.name))
            val (_, loop) = effectPartialLoops(callee.sir.blocks).single()

            val normal = restored.linkedNormalExits("use.start")
            assertEquals(emptySet(), normal.axioms)
            val dependencies = termDependencies(localProof, normal.proof)
            for (rule in listOf("linkedWorkerGroupStateMemberInvokeNormal", "linkedFactoryBindNormalCondition", "linkedWorkerInvokeNormal")) {
                assertContains(dependencies, preludeName("lym.program.semantics.callable.$rule"))
            }
            assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedConditionContinueAfterConditionalCleanupIndexed"))
            val methodProof = method.definition.name.child("\$normalExits")
            assertContains(dependencies, methodProof)
            assertContains(dependencies, protectedCall.target.child("\$normalExits"))
            assertContains(dependencies, callee.sir.name.child("\$loop${loop.ordinal}").child("\$normalExits"))
            assertContains(termDependencies(localProof, null), preludeName("lym.program.semantics.callable.selectedWorkerAfterGrowth"))
            val selected = restored.selectExport("use.start")
            assertContains(selected.owner.replayDependencies(selected.name).certificates.keys, methodProof)
        }

        val unproved = DeclarationCandidate.NominalClass(owner.name, owner.recipe, owner.exported,
            listOf(member.copy(program = method.copy(noThrow = false))))
        val changed = cell.copy(candidate = unproved, memberProofs = listOf(EffectProofs(null, null, emptyList())))
        val altered = provider.copy(steps = provider.steps.map { if (it === cell) changed else it })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to altered)))
        val wrong = Files.write(root.resolve("missing-bound-method-proof.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(wrong, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(client), listOf(consumerRoot))
            }
        }
        assertContains(failure.message.orEmpty(), "unknown core declaration ${method.definition.name.child("\$normalExits")}")
    }

    @Test fun provesADynamicCleanupThatReplacesThePendingFailure() {
        val sourceText = """
            package api

            public class Signal(var marker: Nat): RuntimeException("pending")
            public class Cell(var value: Nat) {
                public fun increment(): Nat #nothrow {
                    this.value = Nat.Succ(this.value)
                    return this.value
                }
            }

            mutual {
                public fun recover(again: Bool, value: Nat): Nat #nothrow {
                    val cell = Cell(value)
                    val issue = Signal(value)
                    try {
                        return peer(issue, again)
                    } finally {
                        val chosen = cell.increment
                        return chosen()
                    }
                }

                private fun peer(issue: Signal, escape: Bool): Nat {
                    if (escape) { throw issue }
                    return recover(true, issue.marker)
                }
            }
        """.trimIndent()
        val source = file("provider/api/Override.lym", sourceText)
        val provider = root.resolve("provider")
        val archive = root.resolve("overriding-cleanup.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(provider), archive) }
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.recover")
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, identity))).use {
            it.check(listOf(client), listOf(root.resolve("consumer")))
        }
        val entry = assertNotNull(checked.effectExecutionEntry("use.recover"))
        val cleanup = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNull(cleanup.cleanupResult)
        val finalizer = effectTerminators(cleanup.cleanup.blocks).toList()
        val binding = finalizer.filterIsInstance<SirEffectTerminator.BindMethod>().single()
        val invoke = finalizer.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
        assertSame(binding, assertNotNull(entry.invocationOf(invoke)).binding)
        assertIs<SirEffectTerminator.FunctionReturn>(finalizer.last())
        val call = effectTerminators(cleanup.protected.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        val peer = assertNotNull(entry.calleeOf(call.target))
        assertTrue(effectTerminators(peer.sir.blocks).any { it is SirEffectTerminator.Raise })
        val selected = checked.selectExport("use.recover")
        val proof = selected.owner.linkedEffectNormalExitsOf(selected.name)
        val replay = selected.owner.replayDependencies(selected.name)
        assertContains(termDependencies(proof.proof, null), preludeName("lym.program.semantics.callable.linkedWorkerGroupStateMemberInvokeNormal"))
        assertContains(replay.certificates.keys, LName("api.Cell.increment.\$normalExits"))
        assertContains(replay.certificates.keys, selected.name.child("\$normalExits"))
        assertTrue(call.target.child("\$normalExits") !in replay.certificates)
        assertEquals(emptySet(), proof.axioms)

        source.writeText(sourceText.replace("return chosen()", "chosen()"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(provider)) }
        }
        assertContains(rejected.message.orEmpty(), "program '${selected.name}' could not establish #nothrow")
        assertContains(rejected.message.orEmpty(), "call to recursive member '${call.target}' needs a checked #nothrow proof")
    }

    @Test fun replaysNormalExitsForAProtectedPeerAndARestoringCleanup() {
        val source = file("provider/api/PeerCleanup.lym", """
            package api

            public class Cell(var observed: Nat)
            mutual {
                public fun start(again: Bool, value: Nat): Nat #nothrow {
                    if (again) {
                        val cell = Cell(0)
                        val saved = try {
                            peer(value)
                        } finally {
                            cell.observed = 37
                            cell.observed
                        }
                        return saved
                    }
                    return value
                }

                private fun peer(value: Nat): Nat #nothrow = start(false, Nat.Succ(value))
            }
        """.trimIndent())
        val archive = root.resolve("peer-cleanup.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive) }
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.start")
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, identity))).use {
            it.check(listOf(client), listOf(root.resolve("consumer")))
        }
        val entry = assertNotNull(checked.effectExecutionEntry("use.start"))
        val cleanup = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        val call = effectTerminators(cleanup.protected.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        val peer = assertNotNull(entry.calleeOf(call.target))
        assertSame(entry, peer.calleeOf(entry.sir.name))
        val finalizer = effectTerminators(cleanup.cleanup.blocks).toList()
        assertTrue(finalizer.any { it is SirEffectTerminator.WriteField })
        assertIs<SirEffectTerminator.Return>(finalizer.last())
        assertNotNull(cleanup.next)

        val normal = checked.linkedNormalExits("use.start")
        assertEquals(emptySet(), normal.axioms)
        val inEntry = termDependencies(normal.proposition, normal.proof)
        assertContains(inEntry, preludeName("lym.program.semantics.EntryNormalExits"))
        assertContains(inEntry, preludeName("lym.program.semantics.callable.linkedWorkerGroupStateMemberInvokeNormal"))
        val selected = checked.selectExport("use.start")
        val replay = selected.owner.replayDependencies(selected.name)
        assertContains(replay.certificates.keys,
            preludeName("lym.program.semantics.callable.linkedConditionContinueAfterConditionalCleanupIndexed"))
        assertContains(replay.certificates.keys, call.target.child("\$normalExits"))
        assertEquals(emptySet(), replay.axioms)
    }

    @Test fun preservesTheProtectedPeersNormalExitAcrossCapturedLocals() {
        val sourceText = """
            package api

            public class Signal(var marker: Nat, var other: Nat): RuntimeException("captured")

            mutual {
                public fun start(again: Bool): Nat #nothrow {
                    val issue = Signal(13, 17)
                    if (again) {
                        var reached: Nat = 0
                        var second: Nat = 0
                        val saved = try {
                            reached = 23
                            second = 29
                            keep(issue)
                        } finally {
                            issue.marker = reached
                            issue.other = second
                        }
                        return saved
                    }
                    return issue.marker
                }

                private fun keep(issue: Signal): Nat #nothrow {
                    val saved = try { descend(issue, true) } catch { case caught: Signal => caught.marker }
                    return saved
                }

                private fun descend(issue: Signal, escape: Bool): Nat {
                    if (escape) { throw issue }
                    return start(false)
                }
            }

            public fun standalone(): Nat #nothrow {
                val issue = Signal(13, 17)
                var reached: Nat = 1
                return try {
                    reached = 23
                    keep(issue)
                } finally { issue.marker = reached }
            }
        """.trimIndent()
        val source = file("provider/api/CapturedCleanup.lym", sourceText)
        val providerRoot = root.resolve("provider")
        val checked = CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        val start = assertNotNull(checked.effectExecutionEntry("api.start"))
        assertEquals(LymTerm.Const(LName("api.Signal")), start.sir.errorType)
        val cleanup = effectTerminators(start.sir.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertEquals(2, assertNotNull(cleanup.state).types.size)
        assertNotNull(cleanup.transfers.failure)
        val protectedCall = effectTerminators(cleanup.protected.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        assertEquals(2, protectedCall.failureState.size)
        val keep = assertNotNull(start.calleeOf(protectedCall.target))
        val handler = effectTerminators(keep.sir.blocks).filterIsInstance<SirEffectTerminator.Handling>().single()
        val handledCall = effectTerminators(handler.protected.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        val descend = assertNotNull(keep.calleeOf(handledCall.target))
        assertSame(start, descend.calleeOf(start.sir.name))

        val normal = checked.linkedNormalExits("api.start")
        val dependencies = termDependencies(normal.proof, null)
        assertContains(dependencies, protectedCall.target.child("\$normalExits"))
        assertTrue(handledCall.target.child("\$normalExits") !in dependencies)
        assertEquals(emptySet(), normal.axioms)
        val standalone = checked.selectExport("api.standalone")
        val independent = standalone.owner.replayDependencies(standalone.name)
        assertContains(independent.certificates.keys, standalone.name.child("\$normalExits"))
        assertContains(independent.certificates.keys, protectedCall.target.child("\$normalExits"))
        assertEquals(emptySet(), independent.axioms)

        source.writeText(sourceText.replace(
            "try { descend(issue, true) } catch { case caught: Signal => caught.marker }", "descend(issue, true)"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
        assertContains(rejected.message.orEmpty(), "call to recursive member '${handledCall.target}' needs a checked #nothrow proof")
    }

    @Test fun linksNormalExitsForABoundMethodCreatedInEachRecursiveLoopIteration() {
        val cell = """
            public class Cell(var value: Nat) {
                public fun increment(): Nat #nothrow {
                    this.value = Nat.Succ(this.value)
                    return this.value
                }
            }
        """.trimIndent()
        val source = file("provider/api/LoopPeers.lym", normalLoopGroupSource
            .replace("mutual {", "$cell\n\nmutual {")
            .replace("var remaining = limit", "val cell = Cell(limit)\n        var remaining = limit")
            .replace("total = peer(revisit, total)", """
                val increment = cell.increment
                val updated = increment()
                total = peer(revisit, updated)
            """.trimIndent()))
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = assertNotNull(checked.effectExecutionEntry("api.walk"))
        val (loop, control) = effectPartialLoops(entry.sir.blocks).single()
        assertContains(entry.sir.partialLoopSignatures.getValue(control.ordinal).captureTypes, LymTerm.Const(LName("api.Cell")))
        val iteration = effectTerminators(loop.iteration.blocks).toList()
        val binding = iteration.filterIsInstance<SirEffectTerminator.BindMethod>().single()
        val invocation = iteration.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
        assertSame(binding, assertNotNull(entry.invocationOf(invocation)).binding)
        val peer = iteration.filterIsInstance<SirEffectTerminator.Invoke>().single()
        assertTrue(iteration.indexOf(invocation) < iteration.indexOf(peer))
        assertSame(entry, assertNotNull(entry.calleeOf(peer.target)).calleeOf(entry.sir.name))
        val back = iteration.filterIsInstance<SirEffectTerminator.LoopBack>().single()
        assertTrue(iteration.indexOf(peer) < iteration.indexOf(back))
        assertNull(back.proof)

        val normal = checked.linkedNormalExits("api.walk")
        assertEquals(emptySet(), normal.axioms)
        val iterationProof = entry.sir.name.child("\$loop${control.ordinal}").child("\$normalExits")
        val uses = termDependencies(normal.proof, null)
        assertContains(uses, preludeName("lym.program.semantics.callable.linkedWorkerGroupStateMemberInvokeNormal"))
        assertContains(uses, iterationProof)
        val selected = checked.selectExport("api.walk")
        val replay = selected.owner.replayDependencies(selected.name)
        assertContains(replay.certificates.keys, iterationProof)
        assertContains(replay.certificates.keys, binding.target.child("\$normalExits"))
        assertEquals(emptySet(), replay.axioms)
    }

    @Test fun linksNormalExitsAcrossAPureEvaluationBeforeARegisteredCall() {
        val provider = file("provider/store/Cell.lym", """
            package store
            import lym.core.*
            public class Cell(var value: Nat)

            public fun put(cell: Cell,value: Nat): Subtype<Nat, {selected: Nat -> selected == value}> #nothrow {
                cell.value = value
                val saved = cell.value
                return Subtype<Nat, {selected: Nat -> selected == value}>(value, eqRefl(value))
            }
        """.trimIndent())
        val source = file("provider/api/Entry.lym", """
            package api
            import lym.core.*
            import store.Cell
            import store.put
            private fun <A: Type> keep(value: A): A #total = value

            public fun entry(value: Nat): Subtype<Nat, {selected: Nat -> selected == value}> #nothrow {
                val initial = keep<Nat>(9)
                val cell = Cell(initial)
                return put(cell,value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source, provider), listOf(root.resolve("provider"))) }
        val entry = compilation.selectExport("api.entry")
        entry.owner.replay(entry.name)
        val normal = compilation.linkedNormalExits("api.entry")
        assertContains(termDependencies(normal.proposition, null), preludeName("lym.core.Subtype"))
        assertContains(termDependencies(normal.proof, null), provider.functionName("store.put").child("\$normalExits"))
        assertEquals(emptySet(), normal.axioms)
    }

    @Test fun linksTheActualReceiptForAForwardedCallback() {
        val source = file("provider/api/Entry.lym", """
            package api
            public type Observer = fun(input: Nat): Nat #nothrow
            public fun observe(value: Nat): Nat #nothrow = value
            public fun apply(f: fun(input: Nat): Nat #nothrow, value: Nat): Nat #nothrow = f(value)
            private fun forward(f: Observer, value: Nat): Nat #nothrow = apply(f, value)
            public fun entry(value: Nat): Nat #nothrow {
                val f: fun(input: Nat): Nat #nothrow = observe
                return forward(f, value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val linked = compilation.linkedNormalExits("api.entry")
        val used = termDependencies(linked.proof, null)
        assertContains(used, source.functionName("api.apply").child("\$normalExits"))
        assertContains(used, preludeName("lym.program.semantics.callable.selectedWorkerAfterGrowth"))
        assertEquals(emptySet(), linked.axioms)
    }

    @Test fun replaysStatefulBranchJoinsWithBothLocals() {
        val source = file("provider/api/Join.lym", """
            package api
            import lym.math.nat.order.*
            public class Cell(var value: Nat)
            public fun put(cell: Cell,value: Nat): Nat #nothrow {
                cell.value = value
                return cell.value
            }
            public fun entry(limit: Nat, stop: Bool): Pair<Nat,Nat> #nothrow {
                val cell = Cell(0)
                var left: Nat = 1
                var right: Nat = 2
                if (natLe(limit,left)) {
                    if (stop) { return (left,right) }
                    left = 11
                    right = 21
                } else { left = 12; right = 22 }
                val saved = put(cell,left)
                return (saved,right)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val archive = root.resolve("join.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(input).contents
        val provider = contents.modules.getValue("api")
        val step = provider.steps.single { it.candidate.replayName == declared("api.entry") }
        val program = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val branch = effectTerminators(program.sir.blocks).filterIsInstance<SirEffectTerminator.Decide>().single()
        assertEquals(List(2) { LymTerm.Const(CorePrelude.NAT) }, assertNotNull(branch.state).types)
        for (arm in listOf(branch.whenTrue, branch.whenFalse)) {
            val carried = assertIs<SirEffectTerminator.Return>(arm.blocks.last().end).state
            assertEquals(2, carried.size)
            assertEquals(2, carried.distinct().size)
        }
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.entry")
        CompilationSession(listOf(input)).use { session ->
            val compilation = session.check(listOf(client), listOf(root.resolve("consumer")))
            val restored = compilation.selectExport("use.entry")
            restored.owner.replay(restored.name)
            val deployed = restored.owner.linkedEffectNormalExitsOf(restored.name)
            val execution = assertNotNull(compilation.effectExecutionEntry("use.entry"))
            val put = declared("api.put")
            assertContains(execution.sir.staticCalls, put)
            val call = execution.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single { it.target == put }
            assertNull(assertNotNull(execution.invocationOf(call)).exception)
            assertContains(termDependencies(deployed.proof, null), restored.name.child("\$normalExits"))
            assertEquals(emptySet(), deployed.axioms)
        }

        val selected = branch.whenTrue.blocks
        val last = selected.last()
        val returned = assertIs<SirEffectTerminator.Return>(last.end)
        val swapped = last.copy(end = SirEffectTerminator.Return(returned.value, returned.state.reversed()))
        val wrongBranch = branch.copy(whenTrue = SirEffectRegion(selected.dropLast(1) + swapped))
        val sir = program.sir
        val wrongSir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType,
            sir.blocks.map { if (it.end === branch) it.copy(end = wrongBranch) else it }, sir.errorType,
            sir.arguments.requirements, sir.pure, coreErrorType = sir.coreErrorType, staticCalls = sir.staticCalls)
        val steps = provider.steps.map { if (it == step) it.copy(candidate = program.copy(sir = wrongSir)) else it }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to provider.copy(steps = steps))))
        val invalid = Files.write(root.resolve("wrong-join.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(client), listOf(root.resolve("consumer")))
            }
        }
        assertContains(failure.message.orEmpty(), "region exit changes carried local 1")
    }

    @Test fun replaysFinallyNormalityAfterAProtectedHandleAndARegisteredCleanupCall() {
        val source = file("provider/api/Cleanup.lym", """
            package api
            public class Cell(var value: Nat) {
                public fun replace(next: Nat): Nat #nothrow {
                    this.value = next
                    return this.value
                }
            }
            private fun read(cell: Cell): Nat #nothrow = cell.value
            public fun finish(cell: Cell): Nat #nothrow {
                cell.value = 73
                return read(cell)
            }
            public fun entry(value: Nat): Nat #nothrow {
                val cell = Cell(9)
                return try {
                    val replace = cell.replace
                    replace(value)
                } finally { finish(cell) }
            }
        """.trimIndent())
        val declared = source.functionNames()
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("cleanup.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val step = PublishedLogicLibrary.read(input).contents.modules.getValue("api").steps
            .single { it.candidate.replayName == declared("api.entry") }
        val proof = assertNotNull(assertNotNull(step.effectProofs).normalExits)
        val dependencies = termDependencies(proof.term, null)
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val cleanup = effectTerminators(candidate.sir.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNotNull(cleanup.next)
        assertEquals(listOf(declared("api.finish")), effectTargets(cleanup.cleanup.blocks))
        assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedWorkerBindFactoryNormal"))
        assertContains(dependencies, LName("api.Cell.replace.\$normalExits"))

        source.writeText(Files.readString(source).replace("fun finish(cell: Cell): Nat #nothrow", "fun finish(cell: Cell): Nat"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "call to '${declared("api.finish")}' needs a checked #nothrow proof")
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.entry")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(root.resolve("consumer"))).selectExport("use.entry")
            restored.owner.replay(restored.name)
            val normal = restored.owner.linkedEffectNormalExitsOf(restored.name)
            assertContains(termDependencies(normal.proof, null), declared("api.finish").child("\$normalExits"))
            assertEquals(emptySet(), normal.axioms)
        }
    }

    @Test fun replaysNormalExitsForAMeasuredLoopCallingAWorkerThatHandlesItsError() {
        val source = file("provider/api/Loop.lym", """
            package api
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var value: Nat)
            public class Signal(var marker: Nat): RuntimeException("signal")
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            private fun putAndThrow(cell: Cell, value: Nat): Nat {
                val issue = Signal(value)
                cell.value = value
                throw issue
            }

            public fun putAndRecover(cell: Cell, value: Nat): Nat #nothrow {
                return try { putAndThrow(cell,value) } catch { case caught: Signal => caught.marker }
            }

            public fun entry(rounds: Nat): Pair<Nat,Nat> #nothrow {
                val cell = Cell(99)
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next),remaining)) #decreases { remaining } {
                    val observed: Nat = try { putAndThrow(cell,remaining) } catch {
                        case caught: Signal => putAndRecover(cell,caught.marker)
                    }
                    remaining = next
                    next = prior(remaining)
                }
                return (remaining,cell.value)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("loop.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val entry = declared("api.entry")
        val step = PublishedLogicLibrary.read(input).contents.modules.getValue("api").steps
            .single { it.candidate.replayName == entry }
        val normal = assertNotNull(assertNotNull(step.effectProofs).normalExits)
        val dependencies = termDependencies(normal.term, null)
        assertContains(dependencies, preludeName("lym.program.loop.measuredComputationLinkedNormal"))
        assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedWorkerHandleNormal"))

        source.writeText(Files.readString(source).replace("putAndRecover(cell,caught.marker)", "putAndThrow(cell,caught.marker)"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "needs a checked #nothrow proof")
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.entry")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(root.resolve("consumer"))).selectExport("use.entry")
            restored.owner.replay(restored.name)
            val linked = restored.owner.linkedEffectNormalExitsOf(restored.name)
            assertEquals(emptySet(), linked.axioms)
            assertContains(termDependencies(linked.proof, null), declared("api.putAndRecover").child("\$normalExits"))
        }
    }

    @Test fun replaysNormalExitsForTheRegisteredWorkerOfAnUnmeasuredLoop() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Echo.lym", """
            package api
            public fun echo(value: Nat): Nat #nothrow = value
        """.trimIndent())
        val providerName = provider.functionNames()
        val providerArchive = root.resolve("api.lymlib")
        val providerIdentity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), providerArchive) }
        Files.delete(provider)

        val loopRoot = root.resolve("loop")
        val source = file("loop/walker/Walk.lym", """
            package walker
            import api.echo
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun walk(limit: Nat, floor: Nat): Pair<Nat, Nat> #nothrow {
                var remaining = echo(limit)
                var previous = floor
                while (natLe(Nat.Succ(floor), remaining)) {
                    val observed = echo(remaining)
                    previous = observed
                    remaining = prior(observed)
                }
                while (natLe(Nat.Succ(floor), previous)) {
                    previous = prior(previous)
                    break
                }
                return (previous, remaining)
            }

            public fun relay(limit: Nat, floor: Nat): Pair<Nat, Nat> #nothrow = walk(limit, floor)
        """.trimIndent())
        val declared = source.functionNames()
        val archive = root.resolve("walker.lymlib")
        val providerInput = LogicLibraryInput.localSnapshot(providerArchive, providerIdentity)
        val identity = CompilationSession(listOf(providerInput)).use { it.writeLocalBuildSnapshot(listOf(source), listOf(loopRoot), archive) }
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import walker.relay")
        val restored = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, identity))).use { session ->
            session.check(listOf(client), listOf(root.resolve("consumer"))).selectExport("use.relay")
        }
        val replay = restored.owner.replayDependencies(restored.name)
        assertContains(replay.certificates.keys, restored.name.child("\$normalExits"))
        assertEquals(emptySet(), replay.axioms)
        val normal = restored.owner.linkedEffectNormalExitsOf(restored.name)
        assertEquals(emptySet(), normal.axioms)
        assertContains(termDependencies(normal.proposition, null), preludeName("lym.program.semantics.EntryNormalExits"))
        val linkedDependencies = termDependencies(normal.proof, null)
        assertContains(linkedDependencies, providerName("api.echo").child("\$normalExits"))
        assertContains(linkedDependencies, declared("walker.walk").child("\$normalExits"))
        val walk = assertNotNull(restored.owner.effectProgramOf(declared("walker.walk")))
        assertEquals(listOf(0, 1), effectPartialLoops(walk.blocks).map { it.second.ordinal })
        val groupRule = preludeName("lym.program.linking.entryNormalInstallGroupMembers")
        assertEquals(1, normal.proof.fold(0) { count, term ->
            if ((term as? LymTerm.Const)?.name == groupRule) count + 1 else count
        })
    }

    @Test fun rejectsAnEscapingThrowFromAnUnmeasuredLoopUnderNoThrow() {
        val source = file("escaping/Walk.lym", """
            package escaping
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Signal(var marker: Nat): RuntimeException("stop")
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun walk(limit: Nat, issue: Signal): Nat {
                var remaining = limit
                while (natLe(1, remaining)) {
                    if (natEqual(remaining, 1)) { throw issue }
                    remaining = prior(remaining)
                }
                return remaining
            }
        """.trimIndent())
        val accepted = CompilationSession().use { it.check(listOf(source)) }
        assertTrue(assertNotNull(accepted.effectExecutionEntry("escaping.walk")).mayEscape)
        source.writeText(Files.readString(source).replace("issue: Signal): Nat {", "issue: Signal): Nat #nothrow {"))
        val rejected = assertFailsWith<LogicDiagnostic> { CompilationSession().use { it.check(listOf(source)) } }
        assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
    }

    @Test fun replaysCheckedProofsForBothTaggedLoopDestinations() {
        val source = file("provider/api/LoopReturn.lym", """
            package api
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var value: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)
            public fun put(cell: Cell,value: Nat): Nat #nothrow #reads {cell.value} #modifies {cell.value} {
                cell.value = value
                return cell.value
            }
            public fun read(cell: Cell): Nat #nothrow #reads {cell.value} #modifies {} = cell.value

            public fun entry(cell: Cell,rounds: Nat,stopEarly: Bool): Nat #nothrow
                #reads {cell.value} #modifies {cell.value} {
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next),remaining)) #decreases { remaining }
                    #exits { natLe(0, remaining) } by proof { @exact(leZero(remaining)) }
                    #exits { natLe(0, next) } by proof { @exact(leZero(next)) } {
                    val current = put(cell,remaining)
                    if (stopEarly) { return current }
                    remaining = next
                    next = prior(remaining)
                }
                check { natLe(0, remaining) }
                check { natLe(0, next) }
                return read(cell)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("loop-return.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val step = PublishedLogicLibrary.read(input).contents.modules.getValue("api").steps
            .single { it.candidate.replayName == declared("api.entry") }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val loop = effectTerminators(candidate.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertNotNull(loop.conclusion)
        val exit = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.LoopExit>().single()
        assertNotNull(exit.proof)
        val proof = assertNotNull(assertNotNull(step.effectProofs).normalExits)
        assertContains(termDependencies(proof.term, null), preludeName("lym.program.loop.measuredComputationNormal"))

        source.writeText(Files.readString(source).replace("fun read(cell: Cell): Nat #nothrow", "fun read(cell: Cell): Nat"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "call to '${declared("api.read")}' needs a checked #nothrow proof")
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.entry")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(root.resolve("consumer"))).selectExport("use.entry")
            restored.owner.replay(restored.name)
            val deployed = restored.owner.linkedEffectNormalExitsOf(restored.name)
            val sir = assertNotNull(restored.owner.effectProgramOf(restored.name))
            val restoredLoop = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
            val put = declared("api.put")
            val read = declared("api.read")
            assertEquals(setOf(put, read), sir.staticCalls)
            assertEquals(listOf(put), effectTargets(restoredLoop.iteration.blocks))
            val afterLoop = sir.blocks.drop(restoredLoop.normal.target)
            assertEquals(listOf(read), effectTargets(afterLoop))
            assertContains(termDependencies(deployed.proof, null), restored.name.child("\$normalExits"))
            assertEquals(emptySet(), deployed.axioms)
            val access = restored.owner.linkedEffectAccessOf(restored.name)
            assertContains(termDependencies(access.proposition, null), preludeName("lym.program.semantics.EntryDataBound"))
            assertContains(termDependencies(access.proof, null), restored.name.child("\$dataAccess"))
            assertEquals(emptySet(), access.axioms)
        }
    }

    @Test fun replaysPortableNormalExitsForAMeasuredLoopWithoutRegisteredCalls() {
        val source = file("provider/api/Loop.lym", """
            package api
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var value: Nat)
            public class Signal(var marker: Nat): RuntimeException("signal")
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(rounds: Nat, fail: Bool): Pair<Nat,Nat> #nothrow {
                val cell = Cell(99)
                val issue = Signal(rounds)
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next),remaining)) #decreases { remaining } {
                    cell.value = remaining
                    remaining = next
                    next = prior(remaining)
                }
                return (remaining,cell.value)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("loop.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val entry = declared("api.entry")
        val step = PublishedLogicLibrary.read(input).contents.modules.getValue("api").steps
            .single { it.candidate.replayName == entry }
        val normal = assertNotNull(assertNotNull(step.effectProofs).normalExits)
        val dependencies = termDependencies(normal.term, null)
        assertContains(dependencies, preludeName("lym.program.loop.measuredComputationNormal"))
        assertContains(dependencies, preludeName("lym.program.semantics.workerPerformNormal"))

        source.writeText(Files.readString(source).replace("cell.value = remaining",
            "cell.value = remaining\n        if (fail) { throw issue }"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
        assertContains(rejected.message.orEmpty(), "cannot prove that this computation has only normal exits")
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.entry")
        CompilationSession(listOf(input)).use { session ->
            val restored = session.check(listOf(client), listOf(root.resolve("consumer"))).selectExport("use.entry")
            restored.owner.replay(restored.name)
            val linked = restored.owner.linkedEffectNormalExitsOf(restored.name)
            assertContains(termDependencies(linked.proof, null), preludeName("lym.program.semantics.callable.linkedWorkerExistingNormal"))
            assertEquals(emptySet(), linked.axioms)
        }
    }

    @Test fun provesOnlyTheContinuationOfTheActualProtectedReply() {
        val source = file("provider/api/Entry.lym", """
            package api
            public class Signal(var marker: Nat): RuntimeException("signal")
            public class Cell(var value: Nat)
            public fun entry(issue: Signal): Nat #nothrow =
                try { 7 } catch { case _ => throw issue }
            public fun observe(cell: Cell, issue: Signal): Nat #nothrow =
                try { cell.value = 7; cell.value } catch { case _ => throw issue }
        """.trimIndent())
        val providerRoot = root.resolve("provider")
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(providerRoot))
            for (name in listOf("api.entry", "api.observe")) {
                val entry = checked.selectExport(name)
                assertEquals(emptySet(), checked.linkedNormalExits(name).axioms)
                entry.owner.replay(entry.name)
            }

            source.writeText(Files.readString(source).replace("cell.value = 7; cell.value", "cell.value = 7; throw issue"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(providerRoot)) }
            assertContains(rejected.message.orEmpty(), "could not establish #nothrow")
        }
    }

    @Test fun replaysWithoutPremisesFromAnUnreachableHandler() {
        val source = file("provider/api/Entry.lym", """
            package api
            public class Signal(): RuntimeException("signal")
            public class Cell(var value: Nat)
            public fun advance(cell: Cell): Nat #nothrow {
                cell.value = 7
                return cell.value
            }
            public fun raiseAgain(issue: Signal): Nat { throw issue }
            public fun entry(cell: Cell, issue: Signal, fail: Bool): Nat #nothrow =
                try { advance(cell) } catch { case _ => raiseAgain(issue) }
        """.trimIndent())
        val declared = source.functionNames()
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("client.lymlib")
        val input = CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive)
            source.writeText(Files.readString(source).replace("try { advance(cell) }",
                "try { if (fail) { throw issue }; advance(cell) }"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(providerRoot)) }
            assertContains(rejected.message.orEmpty(), "call to '${declared("api.raiseAgain")}' needs a checked #nothrow proof")
            LogicLibraryInput.localSnapshot(archive, digest)
        }
        Files.delete(source)

        CompilationSession(listOf(input)).use { session ->
            val restored = session.checkLibraryFor("api.entry").selectExport("api.entry")
            val callers = listOf(declared("api.advance"), declared("api.raiseAgain"))
            val worker = assertNotNull(restored.owner.effectProgramOf(restored.name))
            assertEquals(callers, effectTargets(worker.blocks))
            val replay = restored.owner.replayDependencies(restored.name)
            assertContains(replay.certificates.keys, restored.name.child("\$normalExits"))
            assertContains(worker.staticCalls, callers.first())
            assertNull(replay.certificates[callers.last().child("\$normalExits")])
            assertEquals(emptySet(), replay.axioms)
        }
    }

    @Test fun rejectsTheClaimWhenTheHandlerRethrowsIncludingAtArtifactInstallation() {
        val rethrow = worker.replace("=> caught.marker", "=> throw caught")
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Recover.lym", rethrow)
        val diagnostic = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(diagnostic.message.orEmpty(), "could not establish #nothrow")

        source.writeText(rethrow.replace(" #nothrow", ""))
        val declared = source.functionNames()
        val archive = root.resolve("throwing.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val original = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(archive, digest)).contents
        val provider = original.modules.getValue("api")
        val steps = provider.steps.map { step ->
            if (step.candidate.replayName != declared("api.recover")) step else {
                val work = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val proofs = assertNotNull(step.effectProofs)
                assertNull(proofs.normalExits)
                assertNull(proofs.dataAccess)
                assertEquals(emptyList(), proofs.postconditions)
                step.copy(candidate = work.copy(noThrow = true))
            }
        }
        val changed = LogicLibraryCodec.encode(original.copy(modules = mapOf("api" to provider.copy(steps = steps))))
        Files.write(archive, changed)
        Files.delete(source)
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.recover")
        val rejection = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, ArtifactIdentity.content(changed).hex))).use {
                it.check(listOf(client), listOf(root.resolve("consumer")))
            }
        }
        assertContains(rejection.message.orEmpty(), "has mismatched #nothrow evidence")
    }

    private fun CheckedCompilation.linkedNormalExits(entry: String) =
        selectExport(entry).let { it.owner.linkedEffectNormalExitsOf(it.name) }

    private fun file(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text)
    }

    private val normalLoopGroupSource = """
        package api
        import lym.math.nat.compare.natPredecessor
        import lym.math.nat.order.natLe

        mutual {
            public fun walk(limit: Nat, revisit: Bool): Nat #nothrow {
                var remaining = limit
                var total: Nat = 0
                while (natLe(1, remaining)) {
                    total = peer(revisit, total)
                    remaining = natPredecessor(remaining)
                }
                return total
            }

            private fun peer(revisit: Bool, value: Nat): Nat #nothrow {
                if (revisit) { return walk(Nat.Succ(value), false) }
                return Nat.Succ(value)
            }
        }
    """.trimIndent()

    private val worker = """
        package api
        public class Signal(var marker: Nat): RuntimeException("signal")

        public fun recover(fail: Bool): Nat #nothrow {
            val issue = Signal(9)
            val observed: Nat = if (fail) {
                val recovered: Nat = try {
                    issue.marker = 37
                    throw issue
                } catch { case caught: Signal => caught.marker }
                recovered
            } else {
                issue.marker = 73
                issue.marker
            }
            return observed
        }
    """.trimIndent()
}
