package lymc.reference

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.termDependencies
import lymc.installation.CheckedComputationPrefix
import lymc.installation.CheckedMachineStep
import lymc.installation.HeapRequest
import lymc.sir.effectTargets
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class EffectProgramReferenceTest {
    @TempDir lateinit var directory: Path

    @Test fun oneBatchRegistersThePeersAndBothLoopsBeforeAnExceptionalCleanup() {
        val source = Files.writeString(directory.resolve("Joint.lym"), """
            package joint
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.natLe

            public class Signal(var visits: Nat, var pendingRounds: Nat): RuntimeException("joint")

            mutual {
                private fun walk(signal: Signal, remaining: Nat): Nat {
                    if (natEqual(remaining, 0)) { throw signal }
                    var rounds: Nat = 2
                    var latest: Nat = 0
                    val value = try {
                        while (natLe(1, rounds)) {
                            rounds = natPredecessor(rounds)
                            if (natEqual(rounds, 1)) { continue }
                            var pending = true
                            while (pending) {
                                pending = false
                                signal.visits = Nat.Succ(signal.visits)
                                latest = peer(natPredecessor(remaining), signal)
                            }
                        }
                        latest
                    } finally {
                        signal.pendingRounds = rounds
                    }
                    return value
                }

                private fun peer(remaining: Nat, signal: Signal): Nat = walk(signal, remaining)
            }

            public fun observe(): Pair<Nat, Nat> {
                val signal = Signal(10, 99)
                val result = try { walk(signal, 2) }
                    catch { case caught: Signal => caught.visits }
                return (result, signal.pendingRounds)
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val execution = ComputationReference(checked.effectRun("joint.observe"))
        fun nat(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
        var groups = 0
        var writes = 0
        repeat(64) {
            val observation = execution.advance(32)
            val request = when (observation) {
                is ComputationObservation.StateTransition -> observation.step.request
                is ComputationObservation.HeapTransition -> observation.step.request
                is ComputationObservation.Returned -> {
                    assertEquals(1, groups)
                    assertEquals(4, writes)
                    assertEquals(listOf(nat(12), nat(0)), observation.value.argumentsFor("lym.core.Pair.intro").takeLast(2))
                    val certificate = assertNotNull(execution.certificate)
                    assertTrue(certificate.axioms.isEmpty())
                    val dependencies = termDependencies(certificate.proposition, certificate.proof)
                    for (rule in listOf("entryInstallGroup", "Step.invoke", "Step.catchError")) {
                        assertContains(dependencies, LName("lym.program.semantics.$rule"))
                    }
                    return
                }
                ComputationObservation.Yielded -> null
                else -> error("unexpected joint recursion observation $observation")
            }
            when (request) {
                is HeapRequest.InstallGroup -> {
                    groups++
                    var slots = request.batch.argumentsFor("lym.program.computation.ClosureBatch.intro")[1]
                    repeat(4) { ordinal ->
                        val (_, slot, rest) = slots.argumentsFor("lym.core.List.cons")
                        assertEquals(nat(ordinal.toLong()), slot)
                        slots = rest
                    }
                    slots.argumentsFor("lym.core.List.nil")
                }
                is HeapRequest.WriteField -> writes++
                else -> Unit
            }
        }
        error("joint recursive group did not finish in the observation budget")
    }

    @Test fun anAtomicPeerGroupCarriesTheActualExceptionThroughCleanup() {
        val source = Files.writeString(directory.resolve("Peers.lym"), """
            package recursive
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor

            public class Signal(var marker: Nat, var unwound: Nat): RuntimeException("recursive")

            private fun update(signal: Signal, marker: Nat): Unit {
                signal.marker = marker
            }

            mutual {
                private fun forward(signal: Signal, remaining: Nat): Nat =
                    try { peer(remaining, signal) } finally { Unit.unit }

                private fun peer(remaining: Nat, signal: Signal): Nat {
                    var saved: Nat = 0
                    val result = try {
                        saved = Nat.Succ(remaining)
                        descend(signal, remaining)
                    } finally {
                        signal.unwound = saved
                    }
                    return result
                }

                private fun descend(signal: Signal, remaining: Nat): Nat {
                    if (natEqual(remaining, 0)) { throw signal }
                    val marker = signal.marker
                    update(signal, Nat.Succ(marker))
                    return forward(signal, natPredecessor(remaining))
                }
            }

            public fun observe(): Pair<Nat, Nat> #nothrow {
                val signal = Signal(10, 0)
                val result = try { descend(signal, 3) }
                    catch { case caught: Signal => caught.marker }
                return (result, signal.unwound)
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val run = checked.effectRun("recursive.observe")
        val normal = assertNotNull(run.normalExits)
        assertTrue(normal.axioms.isEmpty())
        val execution = ComputationReference(run)
        var groups = 0
        var writes = 0
        repeat(64) {
            val observation = execution.advance(32)
            val request = when (observation) {
                is ComputationObservation.StateTransition -> observation.step.request
                is ComputationObservation.HeapTransition -> observation.step.request
                is ComputationObservation.Returned -> {
                    assertEquals(1, groups)
                    assertEquals(6, writes)
                    assertEquals(listOf(13L, 3L).map { CorePrelude.natLiteral(BigInteger.valueOf(it)) },
                        observation.value.argumentsFor("lym.core.Pair.intro").takeLast(2))
                    val certificate = assertNotNull(execution.certificate)
                    assertTrue(certificate.axioms.isEmpty())
                    val dependencies = termDependencies(certificate.proposition, certificate.proof)
                    for (rule in listOf("entryInstallGroup", "Step.invoke", "Step.catchError")) {
                        assertContains(dependencies, LName("lym.program.semantics.$rule"))
                    }
                    return
                }
                ComputationObservation.Yielded -> null
                else -> error("unexpected recursive observation $observation")
            }
            when (request) {
                is HeapRequest.InstallGroup -> groups++
                is HeapRequest.WriteField -> writes++
                else -> Unit
            }
        }
        error("recursive group did not finish in the observation budget")
    }

    @Test fun reusesTheNormalExitProofOfAnImportedWorkerThatCatchesItsRecursivePeers() {
        val sourceRoot = directory.resolve("producer")
        val peers = Files.writeString(Files.createDirectories(sourceRoot.resolve("peers")).resolve("Walk.lym"), """
            package peers
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor

            public class Signal(var marker: Nat): RuntimeException("peer")

            mutual {
                public fun walk(issue: Signal, remaining: Nat): Nat {
                    if (natEqual(remaining, 0)) { throw issue }
                    issue.marker = Nat.Succ(issue.marker)
                    return peer(remaining, issue)
                }

                private fun peer(remaining: Nat, issue: Signal): Nat =
                    walk(issue, natPredecessor(remaining))
            }
        """.trimIndent())
        val recovery = Files.writeString(Files.createDirectories(sourceRoot.resolve("recovery")).resolve("Recover.lym"), """
            package recovery
            import peers.Signal
            import peers.walk

            public fun recover(remaining: Nat): Pair<Nat, Nat> #nothrow {
                val issue = Signal(10)
                val observed = try {
                    walk(issue, remaining)
                } catch { case caught: Signal => {
                    val saved = caught.marker
                    caught.marker = Nat.Succ(saved)
                    saved
                } }
                return (observed, issue.marker)
            }
        """.trimIndent())
        val caller = Files.writeString(Files.createDirectories(sourceRoot.resolve("client")).resolve("Entry.lym"), """
            package client
            import peers.Signal
            import recovery.recover

            public fun entry(remaining: Nat): Pair<Nat, Nat> #nothrow = recover(remaining)
        """.trimIndent())
        val sources = listOf(peers, recovery, caller)
        val archive = directory.resolve("recursive-normal.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(sources, listOf(sourceRoot), archive) }
        sources.forEach { Files.delete(it) }

        val replayRoot = directory.resolve("consumer")
        val replay = Files.writeString(Files.createDirectories(replayRoot.resolve("use")).resolve("Entry.lymx"),
            "package use\npublic import client.entry")
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, identity))).use {
            it.check(listOf(replay), listOf(replayRoot))
        }
        fun nat(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
        val run = checked.effectRun("use.entry", listOf(nat(2)))
        val normal = assertNotNull(run.normalExits)
        val normalDependencies = termDependencies(normal.proposition, normal.proof)
        assertContains(normalDependencies, LName("lym.program.linking.entryNormalInstallGroupMembers"))
        assertContains(normalDependencies, LName("recovery.recover.\$normalExits"))
        assertTrue(normal.axioms.isEmpty())

        val reference = ComputationReference(run)
        val batch = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step
        assertIs<HeapRequest.InstallGroup>(batch.request)
        val named = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step
        assertIs<HeapRequest.Create>(named.request)
        assertSame(batch.after, named.before)
        val preparation = assertNotNull(reference.registrationPreparation())
        assertEquals(2, preparation.steps)
        assertSame(named.after, preparation.after)
        assertSame(named.continuation, preparation.continuation)
        assertTrue(preparation.axioms.isEmpty())

        var writes = 0
        repeat(32) {
            val request = when (val observation = reference.advance(32)) {
                is ComputationObservation.StateTransition -> observation.step.request
                is ComputationObservation.HeapTransition -> observation.step.request
                is ComputationObservation.Returned -> {
                    assertEquals(3, writes)
                    assertEquals(listOf(nat(12), nat(13)), observation.value.argumentsFor("lym.core.Pair.intro").takeLast(2))
                    val certificate = assertNotNull(reference.certificate)
                    val dependencies = termDependencies(certificate.proposition, certificate.proof)
                    assertContains(dependencies, LName("lym.program.semantics.Step.invoke"))
                    assertContains(dependencies, LName("lym.program.semantics.Step.catchError"))
                    assertTrue(certificate.axioms.isEmpty())
                    return
                }
                ComputationObservation.Yielded -> null
                else -> error("unexpected linked recursive observation $observation")
            }
            when (request) {
                is HeapRequest.WriteField -> writes++
                is HeapRequest.InstallGroup, is HeapRequest.Create -> error("a recursive call registered code again")
                else -> Unit
            }
        }
        error("linked recursive recovery did not finish in the observation budget")
    }

    @Test fun registersEachRecursiveWorkerOnceAndPreservesTheExceptionalHeap() {
        val source = Files.writeString(directory.resolve("Recursive.lym"), """
            package recursive
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor

            public class Signal(var marker: Nat): RuntimeException("recursive")

            private fun descend(signal: Signal, remaining: Nat): Nat {
                if (natEqual(remaining, 0)) { throw signal }
                val marker = signal.marker
                signal.marker = Nat.Succ(marker)
                return descend(signal, natPredecessor(remaining))
            }

            public fun observe(remaining: Nat): Nat {
                if (natEqual(remaining, 0)) {
                    val signal = Signal(10)
                    val result = try { descend(signal, 3) }
                        catch { case caught: Signal => caught.marker }
                    return result
                }
                return observe(natPredecessor(remaining))
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val rounds = CorePrelude.natLiteral(BigInteger.valueOf(3))
        val execution = ComputationReference(checked.effectRun("recursive.observe", listOf(rounds)))
        var groups = 0
        var allocations = 0
        var writes = 0
        repeat(40) {
            val observation = execution.advance(32)
            val request = when (observation) {
                is ComputationObservation.StateTransition -> observation.step.request
                is ComputationObservation.HeapTransition -> observation.step.request
                is ComputationObservation.Returned -> {
                    assertEquals(2, groups)
                    assertEquals(1, allocations)
                    assertEquals(3, writes)
                    assertEquals(CorePrelude.natLiteral(BigInteger.valueOf(13)), observation.value)
                    val certificate = assertNotNull(execution.certificate)
                    assertTrue(certificate.axioms.isEmpty())
                    val dependencies = termDependencies(certificate.proposition, certificate.proof)
                    for (rule in listOf("entryInstallGroup", "Step.invoke", "Step.catchError")) {
                        assertContains(dependencies, LName("lym.program.semantics.$rule"))
                    }
                    return
                }
                ComputationObservation.Yielded -> null
                else -> error("unexpected recursive observation $observation")
            }
            when (request) {
                is HeapRequest.InstallGroup -> groups++
                is HeapRequest.Allocate -> allocations++
                is HeapRequest.WriteField -> writes++
                else -> Unit
            }
        }
        error("reference recursion did not finish in the observation budget")
    }

    @Test fun followsTheActualLoopBackEdgesAndKeepsTheHeapOnAnEarlyException() {
        val repo = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
            .first { Files.isDirectory(it.resolve("examples")) }
        val fixture = repo.resolve("examples/modules/hybrid-computation/measured-linked-loop")
        val providerRoot = directory.resolve("provider")
        val provider = Files.copy(fixture.resolve("provider/model/Model.lym"),
            Files.createDirectories(providerRoot.resolve("model")).resolve("Model.lym"))
        val archive = directory.resolve("model.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val clientRoot = directory.resolve("client")
        val source = Files.copy(fixture.resolve("client/client/Main.lym"),
            Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym"))
        Files.writeString(source, Files.readString(source).replace("import model.*",
            "import model.*\nimport lym.math.nat.compare.natEqual") + "\n" + """
            private fun sameResult(actual: Pair<Nat, Pair<Nat, Nat>>, remaining: Nat, selected: Nat, untouched: Nat): Bool #total =
                natEqual(actual.first, remaining) && natEqual(actual.second.first, selected) && natEqual(actual.second.second, untouched)

            public fun observe(rounds: Nat, stop: Bool, fail: Bool, remaining: Nat, selected: Nat, untouched: Nat): Bool {
                val actual = main(rounds, stop, fail)
                return if (sameResult(actual, remaining, selected, untouched)) true else false
            }
        """.trimIndent())
        val providerLibrary = LogicLibraryInput.localSnapshot(archive, identity)
        val clientArchive = directory.resolve("client.lymlib")
        val clientIdentity = CompilationSession(listOf(providerLibrary)).use {
            it.writeLocalBuildSnapshot(listOf(source), listOf(clientRoot), clientArchive)
        }
        Files.delete(source)
        val replay = Files.createDirectories(clientRoot.resolve("replay")).resolve("Entry.lymx")
        Files.writeString(replay, "package replay\npublic import client.observe")
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(clientArchive, clientIdentity))).use {
            it.check(listOf(replay), listOf(clientRoot))
        }

        fun run(fail: Boolean, expectedWrites: Int, expectedResult: List<Long>) {
            fun nat(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
            fun bool(value: Boolean) = LymTerm.Const(CorePrelude.BOOL.child(value.toString()))
            val arguments = listOf(nat(4), bool(false), bool(fail)) + expectedResult.map(::nat)
            val execution = ComputationReference(checked.effectRun("replay.observe", arguments))
            var writes = 0
            repeat(80) {
                val observation = execution.advance(32)
                val request = when (observation) {
                    is ComputationObservation.StateTransition -> observation.step.request
                    is ComputationObservation.HeapTransition -> observation.step.request
                    is ComputationObservation.Returned -> {
                        assertEquals(expectedWrites, writes)
                        assertEquals(bool(true), observation.value)
                        assertTrue(assertNotNull(execution.certificate).axioms.isEmpty())
                        return
                    }
                    ComputationObservation.Yielded -> null
                    else -> error("unexpected loop observation $observation")
                }
                if (request is HeapRequest.WriteField) writes++
            }
            error("reference loop did not finish in the observation budget")
        }

        run(fail = false, expectedWrites = 4, expectedResult = listOf(0, 1, 5))
        run(fail = true, expectedWrites = 1, expectedResult = listOf(4, 4, 5))
    }

    @Test fun certifiesExitingAndContinuingPrefixesOfAnUnmeasuredSourceLoop() {
        val source = Files.writeString(directory.resolve("Walk.lym"), """
            package partialwalk
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun walk(limit: Nat, stalled: Bool): Pair<Nat, Nat> {
                var remaining = limit
                var visits: Nat = 0
                while (natLe(1, remaining)) {
                    if (stalled) {
                        continue
                    } else {
                        remaining = prior(remaining)
                        visits = Nat.Succ(visits)
                        if (natEqual(remaining, 1)) { break }
                    }
                }
                return (remaining, visits)
            }

            private fun bump(value: Nat): Nat = Nat.Succ(value)
            public class Counter(var value: Nat)

            private fun nested(cell: Counter, limit: Nat): Unit {
                var outer = limit
                var visits: Nat = 0
                while (natLe(1, outer)) {
                    var inner = outer
                    while (natLe(1, inner)) {
                        visits = bump(visits)
                        cell.value = visits
                        inner = prior(inner)
                    }
                    outer = prior(outer)
                }
                return
            }

            public fun countAll(limit: Nat): Pair<Nat, Nat> {
                val cell = Counter(0)
                val untouched = Counter(99)
                nested(cell, limit)
                return (cell.value, untouched.value)
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        fun nat(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
        fun walk(limit: Long, stalled: Boolean): ComputationReference {
            val flag = LymTerm.Const(CorePrelude.BOOL.child(stalled.toString()))
            val reference = ComputationReference(checked.effectRun("partialwalk.walk", listOf(nat(limit), flag)))
            val before = assertNotNull(reference.state)
            val installation = assertIs<ComputationObservation.StateTransition>(reference.advance(16)).step
            assertIs<HeapRequest.InstallGroup>(installation.request)
            assertSame(before, installation.before)
            assertSame(before.heap, installation.after.heap)
            return reference
        }

        fun finish(reference: ComputationReference, onRequest: (HeapRequest) -> Unit = { error("unexpected loop request $it") }): LymTerm {
            repeat(16) {
                when (val observation = reference.advance(16)) {
                    is ComputationObservation.Returned -> return observation.value
                    is ComputationObservation.StateTransition -> onRequest(observation.step.request)
                    ComputationObservation.Yielded -> Unit
                    else -> error("unexpected loop observation $observation")
                }
            }
            error("reference loop did not finish in the observation budget")
        }

        for ((limit, expected) in listOf(0L to listOf(nat(0), nat(0)), 4L to listOf(nat(1), nat(3)))) {
            val reference = walk(limit, stalled = false)
            assertEquals(expected, finish(reference).argumentsFor("lym.core.Pair.intro").takeLast(2))
            val certificate = assertNotNull(reference.certificate)
            assertTrue(certificate.axioms.isEmpty())
            val dependencies = termDependencies(certificate.proposition, certificate.proof)
            for (rule in listOf("EntryRuns", "entryInstallGroup", "Step.invoke")) {
                assertContains(dependencies, LName("lym.program.semantics.$rule"))
            }
        }

        val stalled = walk(4, stalled = true)
        val setup = assertNotNull(stalled.prefix())
        repeat(3) { assertEquals(ComputationObservation.Yielded, stalled.advance(12)) }
        val prefix = assertNotNull(stalled.prefix())
        assertTrue(prefix.steps > setup.steps)
        assertSame(setup.after, prefix.after)
        assertTrue(prefix.axioms.isEmpty())
        assertContains(termDependencies(prefix.proposition, prefix.proof), LName("lym.program.semantics.Step.invoke"))
        assertNull(stalled.certificate)

        val nested = ComputationReference(checked.effectRun("partialwalk.countAll", listOf(nat(2))))
        fun register(): HeapRequest = assertIs<ComputationObservation.StateTransition>(nested.advance(16)).step.request
        assertIs<HeapRequest.Create>(register())
        repeat(2) { assertIs<HeapRequest.InstallGroup>(register()) }
        assertIs<HeapRequest.Create>(register())
        assertEquals(4, assertNotNull(nested.registrationPreparation()).steps)
        val requests = mutableListOf<HeapRequest>()
        assertEquals(listOf(nat(3), nat(99)), finish(nested, requests::add).argumentsFor("lym.core.Pair.intro").takeLast(2))
        assertEquals(2, requests.filterIsInstance<HeapRequest.Allocate>().size)
        assertEquals(3, requests.filterIsInstance<HeapRequest.WriteField>().size)
        assertEquals(2, requests.filterIsInstance<HeapRequest.ReadField>().size)
        assertTrue(assertNotNull(nested.certificate).axioms.isEmpty())
    }

    @Test fun resumesNestedContinuesAfterBothCleanups() {
        val source = Files.writeString(directory.resolve("DeferredContinue.lym"), """
            package deferredcontinue
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var value: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(rounds: Nat): Pair<Nat, Nat> #nothrow {
                val cell = Cell(7)
                var remaining = rounds
                var next = prior(remaining)
                var carry: Nat = 7
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val lower = next
                    try {
                        try { continue } finally {
                            carry = Nat.Succ(carry)
                            cell.value = carry
                        }
                    } finally {
                        carry = Nat.Succ(carry)
                        cell.value = carry
                        remaining = lower
                        next = prior(remaining)
                    }
                }
                return (remaining, cell.value)
            }
        """.trimIndent())
        fun nat(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val run = checked.effectRun("deferredcontinue.entry", listOf(nat(2)))
        assertTrue(assertNotNull(run.normalExits).axioms.isEmpty())
        val reference = ComputationReference(run)
        val requests = mutableListOf<HeapRequest>()
        repeat(80) {
            when (val observation = reference.advance(32)) {
                is ComputationObservation.StateTransition -> requests += observation.step.request
                is ComputationObservation.HeapTransition -> requests += observation.step.request
                is ComputationObservation.Returned -> {
                    val read = requests.filterIsInstance<HeapRequest.ReadField>().single()
                    val writes = requests.filterIsInstance<HeapRequest.WriteField>()
                    assertEquals(1, requests.count { it is HeapRequest.Allocate })
                    assertEquals(List(4) { read.receiver to read.key }, writes.map { it.receiver to it.key })
                    assertEquals(listOf(nat(0), nat(11)), observation.value.argumentsFor("lym.core.Pair.intro").takeLast(2))
                    assertTrue(assertNotNull(reference.certificate).axioms.isEmpty())
                    return
                }
                ComputationObservation.Yielded -> Unit
                else -> error("unexpected loop observation $observation")
            }
        }
        error("reference loop did not finish in the observation budget")
    }

    @Test fun readsFieldsInListOrderFromAnExportedSourceWorker() {
        val source = Files.createDirectories(directory.resolve("provider")).resolve("Cell.lym")
        Files.writeString(source, """
            package provider
            public class Cell(var value: Nat, var spare: Nat)
            public fun writeAndRead(v: Nat): List<Nat> {
                val first = Cell(9,17)
                val second = Cell(5,73)
                first.value = v
                return [first.value, second.value]
            }
        """.trimIndent())
        val client = Files.createDirectories(directory.resolve("client")).resolve("Entry.lym")
        Files.writeString(client, "package client\npublic import provider.writeAndRead\n")
        val checked = CompilationSession().use { it.check(listOf(client), listOf(directory)) }
        val value = CorePrelude.natLiteral(BigInteger.valueOf(37))
        val untouched = CorePrelude.natLiteral(BigInteger.valueOf(5))
        val execution = ComputationReference(checked.effectRun("client.writeAndRead", listOf(value)))
        fun transition(): CheckedMachineStep {
            val before = assertNotNull(execution.state)
            val step = assertIs<ComputationObservation.StateTransition>(execution.advance(8)).step
            assertSame(before, step.before)
            assertSame(step.after, execution.state)
            return step
        }
        assertIs<HeapRequest.Allocate>(transition().request)
        assertIs<HeapRequest.Allocate>(transition().request)
        val write = assertIs<HeapRequest.WriteField>(transition().request)
        val first = transition()
        val second = transition()
        val firstRead = assertIs<HeapRequest.ReadField>(first.request)
        val secondRead = assertIs<HeapRequest.ReadField>(second.request)
        assertEquals(write.receiver, firstRead.receiver)
        assertNotEquals(firstRead.receiver, secondRead.receiver)
        assertEquals(write.key, firstRead.key)
        assertEquals(firstRead.key, secondRead.key)
        assertEquals(value, first.reply)
        assertEquals(untouched, second.reply)

        val list = natList(value, untouched)
        assertEquals(ComputationObservation.Returned(list), execution.advance(8))

        val certificate = assertNotNull(execution.certificate)
        val (exit, after) = certificate.proposition.argumentsFor("lym.program.semantics.EntryRuns").takeLast(2)
        assertEquals(list, exit.argumentsFor("lym.program.computation.Exit.ok").last())
        assertEquals(second.after.term, after)
        val dependencies = termDependencies(certificate.proposition, certificate.proof)
        assertContains(dependencies, LName("lym.program.semantics.emptyEntryState"))
        assertContains(dependencies, LName("lym.program.semantics.HeapStep.writeField"))
        assertContains(dependencies, LName("lym.program.semantics.HeapStep.readField"))
        assertContains(dependencies, LName("provider.writeAndRead"))
        assertTrue(certificate.axioms.isEmpty())
    }

    @Test fun allocatesAndReadsDistinctInstancesOfTheSameNominalClass() {
        val source = Files.writeString(directory.resolve("Instances.lym"), """
            package instances
            universe u
            public class Box<A: Type u, n: Size>(var payload: A)

            public fun entry(value: Nat, flag: Bool): Pair<Nat, Bool> #nothrow {
                val left = Box<Nat, 2>(0)
                val right = Box<Bool, 3>(flag)
                left.payload = value
                return (left.payload, right.payload)
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val value = CorePrelude.natLiteral(BigInteger.valueOf(37))
        val flag = LymTerm.Const(CorePrelude.BOOL.child("true"))
        val reference = ComputationReference(checked.effectRun("instances.entry", listOf(value, flag)))
        fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step

        val left = assertIs<HeapRequest.Allocate>(transition().request)
        val right = assertIs<HeapRequest.Allocate>(transition().request)
        val descriptor = "instances.Box.\$descriptor"
        fun instance(request: HeapRequest.Allocate) =
            request.cellType.argumentsFor("lym.program.places.ObjectValue").single().argumentsFor(descriptor)
        val (leftElement, leftLength) = instance(left)
        val (rightElement, rightLength) = instance(right)
        assertEquals(LymTerm.Const(CorePrelude.NAT), leftElement)
        assertEquals(CorePrelude.boolType(), rightElement)
        assertEquals(CorePrelude.natLiteral(BigInteger.TWO), leftLength.argumentsFor("lym.core.Size.intro").single())
        assertEquals(CorePrelude.natLiteral(BigInteger.valueOf(3)), rightLength.argumentsFor("lym.core.Size.intro").single())

        val write = assertIs<HeapRequest.WriteField>(transition().request)
        val leftStep = transition()
        val rightStep = transition()
        val leftRead = assertIs<HeapRequest.ReadField>(leftStep.request)
        val rightRead = assertIs<HeapRequest.ReadField>(rightStep.request)
        assertEquals(leftElement, write.fieldType)
        assertEquals(leftElement, leftRead.fieldType)
        assertEquals(rightElement, rightRead.fieldType)
        assertEquals(write.receiver, leftRead.receiver)
        assertNotEquals(leftRead.receiver, rightRead.receiver)
        assertEquals(leftRead.key, rightRead.key)
        assertEquals(value, leftStep.reply)
        assertEquals(flag, rightStep.reply)

        val result = assertIs<ComputationObservation.Returned>(reference.advance(32)).value
        assertEquals(listOf(value, flag), result.argumentsFor("lym.core.Pair.intro").takeLast(2))
        assertTrue(assertNotNull(reference.certificate).axioms.isEmpty())
    }

    @Test fun bindsTheSamePublishedMethodTwiceAndInvokesTheActualReplies() {
        val providerRoot = directory.resolve("provider")
        val provider = Files.writeString(Files.createDirectories(providerRoot.resolve("storage")).resolve("Cell.lym"), """
            package storage
            public class Cell(var value: Nat) {
                public fun put(n: Nat): Unit #nothrow { this.value = n }
            }
            private fun bump(n: Nat): Nat #total = Nat.Succ(n)
            public fun entry(addOne: Bool): Nat #nothrow {
                val left = Cell(1)
                val right = Cell(2)
                val first = left.put
                left.put(59);
                val second = right.put
                val alias = first
                if (addOne) { alias(bump(72)); } else { alias(63); }
                second(17);
                val leftValue = left.value
                return right.value
            }
            public fun throughEntry(addOne: Bool): Nat #nothrow { return entry(addOne) }
        """.trimIndent())
        val archive = directory.resolve("bound-methods.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)

        val consumer = Files.writeString(directory.resolve("Client.lymx"), """
            package client
            public import storage.entry
            public import storage.throughEntry
        """.trimIndent())
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, identity))).use { it.check(listOf(consumer)) }
        val flag = LymTerm.Const(CorePrelude.BOOL.child("true"))
        val run = checked.effectRun("client.entry", listOf(flag))
        val normal = assertNotNull(run.normalExits)
        assertTrue(normal.axioms.isEmpty())
        assertContains(termDependencies(normal.proof, normal.proposition),
            LName("lym.program.semantics.callable.linkedFactorySelectionsAtCode"))
        val reference = ComputationReference(run)
        fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step
        fun write() = assertIs<HeapRequest.WriteField>(transition().request)

        val direct = assertIs<HeapRequest.Create>(transition().request)
        repeat(2) { assertIs<HeapRequest.Allocate>(transition().request) }
        val first = transition()
        val firstBind = assertIs<HeapRequest.Create>(first.request)
        assertNotEquals(direct.site, firstBind.site)
        write()
        val second = transition()
        val secondBind = assertIs<HeapRequest.Create>(second.request)
        assertEquals(firstBind.site, secondBind.site)
        assertNotEquals(firstBind.capture, secondBind.capture)
        assertNotEquals(first.reply, second.reply)
        write()
        write()
        val leftRead = transition()
        assertIs<HeapRequest.ReadField>(leftRead.request)
        assertEquals(CorePrelude.natLiteral(73.toBigInteger()), leftRead.reply)
        assertIs<HeapRequest.ReadField>(transition().request)
        assertEquals(ComputationObservation.Returned(CorePrelude.natLiteral(17.toBigInteger())), reference.advance(32))
        assertTrue(assertNotNull(reference.certificate).axioms.isEmpty())
        val nested = assertNotNull(checked.effectRun("client.throughEntry", listOf(flag)).normalExits)
        assertTrue(nested.axioms.isEmpty())
        assertContains(termDependencies(nested.proof, nested.proposition), LName("storage.entry.\$normalExits"))
    }

    @Test fun linksTransitiveNamedCallsFromThePublishedProviderAndRegistersEachWorkerOnce() {
        val providerRoot = Files.createDirectories(directory.resolve("provider"))
        val provider = Files.createDirectories(providerRoot.resolve("storage")).resolve("Cell.lym")
        Files.writeString(provider, """
            package storage
            public class Cell(var value: Nat, var spare: Nat, val label: Nat)
            private fun store(cell: Cell,value: Nat): Nat {
                cell.value = value
                return cell.value
            }
            public fun set(cell: Cell,value: Nat): Nat {
                val changed = store(cell,value)
                return changed
            }
        """.trimIndent())
        val archive = directory.resolve("storage.lymlib")
        val target = LName("storage.set")
        val (digest, privateTarget) = CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val published = session.check(listOf(provider), listOf(providerRoot)).modules.single()
            val worker = assertNotNull(published.effectProgramOf(target))
            digest to effectTargets(worker.blocks).single()
        }
        Files.move(provider, directory.resolve("Cell.lym.disabled"))

        val caller = Files.writeString(directory.resolve("Main.lym"), """
            package user
            import storage.Cell
            import storage.set as store
            public fun main(first: Nat,second: Nat): Nat {
                val cell = Cell(first,17,second)
                store(cell,first)
                val finalValue = store(cell,second)
                return finalValue
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, digest))).use { it.check(listOf(caller)) }
        val first = CorePrelude.natLiteral(BigInteger.valueOf(37))
        val second = CorePrelude.natLiteral(BigInteger.valueOf(73))
        val reference = ComputationReference(checked.effectRun("user.main", listOf(first, second)))
        fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step

        assertIs<HeapRequest.Create>(transition().request)
        assertIs<HeapRequest.Create>(transition().request)
        assertIs<HeapRequest.Allocate>(transition().request)
        assertIs<HeapRequest.WriteField>(transition().request)
        val firstRead = transition()
        assertIs<HeapRequest.ReadField>(firstRead.request)
        assertEquals(first, firstRead.reply)
        assertIs<HeapRequest.WriteField>(transition().request)
        val secondRead = transition()
        assertIs<HeapRequest.ReadField>(secondRead.request)
        assertEquals(second, secondRead.reply)
        assertEquals(ComputationObservation.Returned(second), reference.advance(32))
        val certificate = assertNotNull(reference.certificate)
        val dependencies = termDependencies(certificate.proposition, certificate.proof)
        assertContains(dependencies, privateTarget)
        assertContains(dependencies, target)
        assertContains(dependencies, LName("lym.program.semantics.entryCreateStep"))
        assertContains(dependencies, LName("lym.program.semantics.Step.invoke"))
        assertContains(dependencies, LName("lym.program.semantics.prefixCompletion"))
        assertTrue(certificate.axioms.isEmpty())
    }

    @Test fun writesTheFrozenChildReceiverThroughARegisteredParent() {
        val providerRoot = directory.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("model")).resolve("Model.lym")
        Files.writeString(provider, """
            package model
            import lym.core.*
            public class Cell(var value: Nat)
            public class Head(var next: Cell)
            public fun child(head: Head): Unit #nothrow #reads { head.next } #modifies { head.next.value } {
                head.next.value = 9
            }
        """.trimIndent())
        val archive = directory.resolve("model.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)

        val clientRoot = directory.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("client")).resolve("Main.lym")
        Files.writeString(client, """
            package client
            import lym.core.*
            import model.*
            fun parent(head: Head, other: Cell): Unit #nothrow
                #reads { head.next }
                #modifies { head.next, head.next.value }
            {
                child(head)
            }
            public fun main(): List<Nat> #nothrow {
                val first = Cell(3)
                val second = Cell(5)
                val head = Head(first)
                parent(head, second)
                return [first.value, second.value]
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(archive, digest))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val run = checked.effectRun("client.main")
        val normal = assertNotNull(run.normalExits)
        assertTrue(normal.axioms.isEmpty())
        val linkedProofs = termDependencies(normal.proof, null)
        assertContains(linkedProofs, LName("model.child.\$normalExits"))
        assertContains(linkedProofs, LName("lym.program.linking.entryNormalInstallLinkedName"))
        val reference = ComputationReference(run)
        fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step

        repeat(2) { assertIs<HeapRequest.Create>(transition().request) }
        repeat(3) { assertIs<HeapRequest.Allocate>(transition().request) }
        assertIs<HeapRequest.ReadField>(transition().request)
        val write = assertIs<HeapRequest.WriteField>(transition().request)
        val first = transition()
        val second = transition()
        val firstRead = assertIs<HeapRequest.ReadField>(first.request)
        val secondRead = assertIs<HeapRequest.ReadField>(second.request)
        assertNotEquals(firstRead.receiver, secondRead.receiver)
        assertEquals(write.key, firstRead.key)
        assertEquals(write.key, secondRead.key)

        val nine = CorePrelude.natLiteral(BigInteger.valueOf(9))
        val five = CorePrelude.natLiteral(BigInteger.valueOf(5))
        assertEquals(nine, write.value)
        assertEquals(nine, first.reply)
        assertEquals(five, second.reply)
        val result = natList(nine, five)
        assertEquals(ComputationObservation.Returned(result), reference.advance(32))
        val certificate = assertNotNull(reference.certificate)
        val (exit, after) = certificate.proposition.argumentsFor("lym.program.semantics.EntryRuns").takeLast(2)
        assertEquals(result, exit.argumentsFor("lym.program.computation.Exit.ok").last())
        assertEquals(second.after.term, after)
        assertContains(termDependencies(certificate.proof, null), LName("lym.program.semantics.HeapStep.writeField"))
        assertTrue(certificate.axioms.isEmpty())
    }

    @Test fun catchesTheOriginalReferenceInTheHeapAtTheThrow() {
        val source = Files.writeString(directory.resolve("TypedCatch.lym"), """
            package handlers
            public class Signal(var marker: Nat): Exception("pending")

            fun update(issue: Signal,value: Nat): Nat {
                issue.marker = value
                return issue.marker
            }

            fun recover(issue: Signal,decoy: Signal,fail: Bool): Nat {
                val observed = try {
                    if (fail) {
                        issue.marker = 37
                        throw issue
                    }
                    update(issue,73)
                } catch { case caught: Signal => caught.marker }
                return observed
            }

            public fun entry(fail: Bool): Pair<Nat, Pair<Nat, Nat>> {
                val issue = Signal(9)
                val decoy = Signal(17)
                val observed = recover(issue,decoy,fail)
                return (observed, (issue.marker, decoy.marker))
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val bool = CorePrelude.BOOL
        val signal = assertNotNull(checked.modules.single().nominalClassOf(LName("handlers.Signal")))
        val pair = LName("lym.core.Pair")
        val levels = listOf(level(1), level(1))
        fun apply(name: LName, vararg arguments: LymTerm): LymTerm =
            arguments.fold(LymTerm.Const(name, levels) as LymTerm, LymTerm::App)
        val nat = LymTerm.Const(CorePrelude.NAT)
        val pairOfNats = apply(pair, nat, nat)
        val untouched = CorePrelude.natLiteral(BigInteger.valueOf(17))
        for ((flag, value) in listOf(false to 73L, true to 37L)) {
            val argument = LymTerm.Const(bool.child(if (flag) "true" else "false"))
            val reference = ComputationReference(checked.effectRun("handlers.entry", listOf(argument)))
            fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step

            assertIs<HeapRequest.Create>(transition().request)
            assertIs<HeapRequest.Create>(transition().request)
            val issue = transition()
            val decoy = transition()
            assertIs<HeapRequest.Allocate>(issue.request)
            assertIs<HeapRequest.Allocate>(decoy.request)
            val write = transition()
            val writeRequest = assertIs<HeapRequest.WriteField>(write.request)
            val written = assertNotNull(reference.prefix())
            assertSame(write.after, written.after)
            assertNull(reference.certificate)
            val read = transition()
            val readRequest = assertIs<HeapRequest.ReadField>(read.request)
            assertEquals(writeRequest.key, readRequest.key)
            val expected = CorePrelude.natLiteral(BigInteger.valueOf(value))
            assertEquals(expected, read.reply)
            assertSame(write.after, read.before)
            fun cursor(prefix: CheckedComputationPrefix) = prefix.proposition.argumentsFor("lym.program.semantics.Prefix").last()
            val readPrefix = assertNotNull(reference.prefix())
            val thrown = (written.steps + 1 until readPrefix.steps).asSequence().map { assertNotNull(reference.prefix(it)) }
                .firstOrNull { prefix ->
                    val exit = cursor(prefix).argumentsForOrNull("lym.program.semantics.Cursor.yielded")?.takeLast(3)?.first()
                    val packet = exit?.argumentsForOrNull("lym.program.computation.Exit.ok")?.lastOrNull()
                    packet?.argumentsForOrNull("lym.program.control.LoopStep.exit")?.lastOrNull()
                        ?.argumentsForOrNull(signal.referenceConstructor.name.value) != null
                }
            if (flag) {
                assertNotNull(thrown)
                val (exit, stack, state) = cursor(thrown).argumentsFor("lym.program.semantics.Cursor.yielded").takeLast(3)
                val packet = exit.argumentsFor("lym.program.computation.Exit.ok").last()
                val exception = packet.argumentsFor("lym.program.control.LoopStep.exit").last()
                val address = exception.argumentsFor(signal.referenceConstructor.name.value).first()
                assertEquals(assertIs<LymTerm.App>(issue.reply).argument, address)
                assertNotEquals(assertIs<LymTerm.App>(decoy.reply).argument, address)
                assertEquals(write.after.term, state)
                assertSame(write.after, thrown.after)

                val resumed = assertNotNull(reference.prefix(thrown.steps + 1))
                val (continuation, outerStack) = stack.argumentsFor("lym.program.semantics.Stack.bind").takeLast(2)
                assertEquals(listOf(LymTerm.App(continuation, packet), outerStack, state),
                    cursor(resumed).argumentsFor("lym.program.semantics.Cursor.active").takeLast(3))
                assertSame(write.after, resumed.after)
                assertTrue(thrown.axioms.isEmpty())
                assertTrue(resumed.axioms.isEmpty())
                assertNull(reference.certificate)
            } else assertNull(thrown)
            val finalIssue = transition()
            val finalDecoy = transition()
            assertIs<HeapRequest.ReadField>(finalIssue.request)
            assertIs<HeapRequest.ReadField>(finalDecoy.request)
            assertEquals(expected, finalIssue.reply)
            assertEquals(untouched, finalDecoy.reply)
            val fields = apply(pair.child("intro"), nat, nat, expected, untouched)
            val returned = apply(pair.child("intro"), nat, pairOfNats, expected, fields)
            assertEquals(ComputationObservation.Returned(returned), reference.advance(32))
            val certificate = assertNotNull(reference.certificate)
            val dependencies = termDependencies(certificate.proposition, certificate.proof)
            assertContains(dependencies, LName("lym.program.semantics.prefixCompletion"))
            assertTrue(certificate.axioms.isEmpty())
        }
    }

    @Test fun shortCircuitSkipsTheWriteAndRaiseOfAnUnselectedOperand() {
        val source = Files.writeString(directory.resolve("ShortCircuitCatch.lym"), """
            package guardcatch
            public class Failure(var marker: Nat): RuntimeException("pending")

            private fun mark(value: Nat): Nat #total = Nat.Succ(value)

            private fun changeThenFail(issue: Failure): Bool {
                issue.marker = mark(36)
                throw issue
            }

            public fun entry(take: Bool): Nat {
                val issue = Failure(9)
                val observed: Nat = try {
                    if (take && changeThenFail(issue)) 0 else issue.marker
                } catch { case caught: Failure => caught.marker }
                return observed
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source)) }
        val failure = assertNotNull(checked.modules.single().nominalClassOf(LName("guardcatch.Failure")))
        val raised = LName("lym.program.semantics.Step.raise")
        val caught = LName("lym.program.semantics.Step.catchError")
        val initial = CorePrelude.natLiteral(BigInteger.valueOf(9))
        val changed = CorePrelude.natLiteral(BigInteger.valueOf(37))
        for (take in listOf(false, true)) {
            val argument = LymTerm.Const(CorePrelude.BOOL.child(if (take) "true" else "false"))
            val reference = ComputationReference(checked.effectRun("guardcatch.entry", listOf(argument)))
            fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step

            assertIs<HeapRequest.Create>(transition().request)
            val issue = transition()
            assertIs<HeapRequest.Allocate>(issue.request)
            val write = if (take) transition() else null
            val beforeRead = assertNotNull(reference.prefix())
            val read = transition()
            val readRequest = assertIs<HeapRequest.ReadField>(read.request)
            assertSame((write ?: issue).after, read.before)
            if (write != null) {
                val written = assertIs<HeapRequest.WriteField>(write.request)
                assertEquals(changed, written.value)
                assertEquals(written.key, readRequest.key)

                val thrown = firstPrefixThrough(reference, beforeRead.steps, assertNotNull(reference.prefix()).steps, raised)
                val cursor = thrown.proposition.argumentsFor("lym.program.semantics.Prefix").last()
                val (exit, _, state) = cursor.argumentsFor("lym.program.semantics.Cursor.yielded").takeLast(3)
                val error = exit.argumentsFor("lym.program.computation.Exit.failed").last()
                assertEquals(assertIs<LymTerm.App>(issue.reply).argument,
                    error.argumentsFor(failure.referenceConstructor.name.value).first())
                assertEquals(write.after.term, state)
            }
            val expected = if (take) changed else initial
            assertEquals(expected, read.reply)
            assertEquals(ComputationObservation.Returned(expected), reference.advance(32))
            val certificate = assertNotNull(reference.certificate)
            val dependencies = termDependencies(certificate.proposition, certificate.proof)
            assertEquals(take, raised in dependencies)
            assertEquals(take, caught in dependencies)
            assertTrue(certificate.axioms.isEmpty())
        }
    }

    private fun firstPrefixThrough(reference: ComputationReference, after: Int, before: Int, step: LName): CheckedComputationPrefix =
        (after + 1 until before).asSequence().map { assertNotNull(reference.prefix(it)) }.first {
            step in termDependencies(it.proposition, it.proof)
        }

    private fun natList(first: LymTerm, second: LymTerm): LymTerm = lccTerm {
        val nat = const(CorePrelude.NAT)
        val cons = const("lym.core.List.cons", level(0))
        val nil = const("lym.core.List.nil", level(0))(nat)
        cons(nat, first, cons(nat, second, nil))
    }
}
