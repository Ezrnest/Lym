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
import kotlin.test.assertNull
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.SirCleanupTransfers
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.SirNormalEdge
import lymc.sir.SirStateProjection
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectExceptionReplayTest {
    @TempDir lateinit var root: Path

    @Test fun publishedCleanupRetainsTheFunctionReturnDestination() {
        val provider = source("producer/api/Return.lym", """
            package api
            universe u
            public class Cell(var value: Nat, var spare: Nat)
            public class Issue(var marker: Nat): RuntimeException("issue")
            public fun save(cell: Cell, replace: Bool): Nat #nothrow
                #reads {cell.value} #modifies {cell.value}
                #ensures {cell.spare == old(cell.spare)} {
                try { { return cell.value } } finally {
                    cell.value = 11
                    if (replace) { return 11 }
                }
            }
            public fun replaceThrown(issue: Issue): Nat #nothrow =
                try { throw issue } finally { return 31 }
            public fun saveLocals(cell: Cell, initial: Nat, early: Bool): Nat #nothrow
                #modifies {cell.value} {
                var local = initial
                try {
                    local = Nat.Succ(local)
                    if (early) { return local }
                    Nat.Succ(local)
                } finally {
                    cell.value = local
                    local = 41
                }
            }
            public fun <A: Sort u> saveOpen(cell: Cell, initial: Nat, early: Bool, first: A, second: A): A
                #nothrow #modifies {cell.value} {
                var local = initial
                return try {
                    local = Nat.Succ(local)
                    if (early) { return first }
                    second
                } finally {
                    cell.value = local
                    local = 41
                }
            }
        """)
        val artifact = root.resolve("return.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(root.resolve("producer")), artifact) }
        Files.delete(provider)
        val consumer = source("consumer/use/Main.lymx", """
            package use
            public import api.save
            public import api.replaceThrown
            public import api.saveLocals
            public import api.saveOpen
        """)
        val original = LogicLibraryInput.localSnapshot(artifact, digest)
        val verified = check(consumer, original)
        val export = verified.selectExport("use.save")
        val program = assertNotNull(export.owner.effectProgramOf(export.name))
        val cleanup = assertIs<SirEffectTerminator.Cleanup>(program.blocks.single().end)
        val read = assertIs<SirEffectTerminator.ReadField>(cleanup.protected.blocks.first().end)
        assertEquals(SirValue.Local(2), read.receiver)
        val returnExit = assertIs<SirEffectTerminator.FunctionReturn>(cleanup.protected.blocks.last().end)
        assertEquals(SirValue.Local(4), returnExit.value)
        val proof = export.owner.replayDependencies(export.name)
        assertContains(proof.certificates.keys, export.name.child("\$normalExits"))
        assertContains(proof.certificates.keys, export.name.child("\$dataAccess"))
        assertContains(proof.certificates.keys, export.name.child("\$ensures\$0"))
        assertEquals(emptySet(), proof.axioms)
        val replaced = verified.selectExport("use.replaceThrown")
        val normal = replaced.owner.replayDependencies(replaced.name)
        assertContains(normal.certificates.keys, replaced.name.child("\$normalExits"))
        assertEquals(emptySet(), normal.axioms)
        val savedLocals = verified.selectExport("use.saveLocals")
        val savedProgram = assertNotNull(savedLocals.owner.effectProgramOf(savedLocals.name))
        val stateful = savedProgram.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNotNull(stateful.state)
        val savedProof = savedLocals.owner.replayDependencies(savedLocals.name)
        assertContains(savedProof.certificates.keys, savedLocals.name.child("\$normalExits"))
        assertContains(savedProof.certificates.keys, savedLocals.name.child("\$dataAccess"))
        assertEquals(emptySet(), savedProof.axioms)
        val savedOpen = verified.selectExport("use.saveOpen")
        val openProgram = assertNotNull(savedOpen.owner.effectProgramOf(savedOpen.name))
        val openCleanup = openProgram.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertEquals(1, assertNotNull(openCleanup.state).types.size)
        assertNotNull(openCleanup.next)
        val openReturn = effectTerminators(openCleanup.protected.blocks).filterIsInstance<SirEffectTerminator.FunctionReturn>().single()
        assertEquals(1, openReturn.state.size)
        val openProof = savedOpen.owner.replayDependencies(savedOpen.name)
        assertContains(openProof.certificates.keys, savedOpen.name.child("\$normalExits"))
        assertContains(openProof.certificates.keys, savedOpen.name.child("\$dataAccess"))
        assertEquals(emptySet(), openProof.axioms)

        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val altered = publication.steps.map { step ->
            if (step.candidate.replayName != export.name) step else {
                val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val protected = cleanup.protected.blocks
                val wrongExit = protected.last().copy(end = SirEffectTerminator.Return(returnExit.value))
                val wrongCleanup = SirEffectTerminator.Cleanup(SirEffectRegion(protected.dropLast(1) + wrongExit),
                    cleanup.cleanup, cleanup.protectedResult, cleanup.cleanupResult, cleanup.next)
                step.copy(candidate = replaceBlock(candidate, 0, wrongCleanup))
            }
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = altered))))
        val invalid = Files.write(root.resolve("wrong-return.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            check(consumer, LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "cleanup changes the computation's system, error or region result types")
    }

    @Test fun replayKeepsTheCompletedStateOfABreakThroughCleanup() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/api/LoopCleanup.lym", """
            package api
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var value: Nat)
            public class Signal(): RuntimeException("signal")
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun leaveLoop(cell: Cell, rounds: Nat, leave: Bool, restart: Bool, atBreak: Nat): Nat #nothrow #modifies {cell.value} {
                var remaining = rounds
                var next = prior(remaining)
                var carry = rounds
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val smaller = next
                    try {
                        if (leave) {
                            carry = atBreak
                            break
                        }
                    } catch { case caught: Signal => { carry = atBreak } } finally {
                        carry = Nat.Succ(carry)
                        cell.value = carry
                        if (restart) {
                            remaining = smaller
                            next = prior(remaining)
                            continue
                        }
                    }
                    remaining = next
                    next = prior(remaining)
                }
                return carry
            }
        """)
        val archive = root.resolve("loop-cleanup.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        Files.delete(provider)
        val receiver = source("consumer/use/Main.lymx", """
            package use
            public import api.leaveLoop
        """)
        val export = check(receiver, original).selectExport("use.leaveLoop")
        val proof = export.owner.replayDependencies(export.name)
        assertContains(proof.certificates.keys, export.name.child("\$normalExits"))
        assertContains(proof.certificates.keys, export.name.child("\$dataAccess"))
        assertEquals(emptySet(), proof.axioms)

        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single { it.candidate.replayName == export.name }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val loopIndex = candidate.sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Loop }
        val loop = assertIs<SirEffectTerminator.Loop>(candidate.sir.blocks[loopIndex].end)
        assertIs<SirLoopControl.Measured>(loop.control)
        val guard = assertIs<SirEffectTerminator.TerminalDecide>(loop.iteration.blocks.last().end)
        val body = guard.whenTrue.blocks
        val cleanupBlock = body.single { it.end is SirEffectTerminator.Cleanup }
        val cleanup = assertIs<SirEffectTerminator.Cleanup>(cleanupBlock.end)
        val state = assertNotNull(cleanup.state)
        val transfers = cleanup.transfers
        assertEquals(loop.carriedTypes, state.types)
        val projection = assertNotNull(transfers.loopExit).outerState
        assertEquals(listOf(0, 1, 2), projection)
        val protected = effectTerminators(cleanup.protected.blocks).toList()
        assertIs<SirEffectTerminator.Handle>(protected.first())
        val leave = protected.filterIsInstance<SirEffectTerminator.LoopExit>().single()
        assertEquals(SirValue.Local(EffectCore.ambientBinders + 4), leave.values.last())
        val back = effectTerminators(cleanup.cleanup.blocks).filterIsInstance<SirEffectTerminator.LoopBack>().single()
        assertEquals(loop.carriedTypes.size, back.values.size)
        assertNotNull(back.proof)

        val swappedTransfers = SirCleanupTransfers(transfers.outerReturn, transfers.failure,
            SirStateProjection(listOf(2, 1, 0)), transfers.loopBack)
        val wrongCleanup = SirEffectTerminator.Cleanup(cleanup.protected, cleanup.cleanup, cleanup.protectedResult,
            cleanup.cleanupResult, cleanup.next, state, swappedTransfers)
        val wrongBody = SirEffectRegion(body.map { if (it === cleanupBlock) it.copy(end = wrongCleanup) else it })
        val wrongIteration = SirEffectRegion(loop.iteration.blocks.dropLast(1) +
            loop.iteration.blocks.last().copy(end = guard.copy(whenTrue = wrongBody)))
        val wrongLoop = SirEffectTerminator.Loop(loop.carriedTypes, loop.initial, loop.control, wrongIteration, loop.normal)
        val steps = publication.steps.map {
            if (it === step) it.copy(candidate = replaceBlock(candidate, loopIndex, wrongLoop)) else it
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
        val altered = Files.write(root.resolve("wrong-break-state.lymlib"), bytes)
        val rejected = assertFailsWith<LogicInputError> {
            check(receiver, LogicLibraryInput.localSnapshot(altered, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(rejected.message.orEmpty(), "loop exit changes the actual destination or carried state")
    }

    @Test fun replaysLoopDestinationsThroughCleanupWithoutCarriedLocals() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/api/StatelessCleanup.lym", """
            package api

            public class Cell(var running: Bool)
            public fun stop(cell: Cell, restart: Bool): Bool {
                while (cell.running) {
                    try {
                        if (restart) { continue } else { break }
                    } finally {
                        cell.running = false
                    }
                }
                return cell.running
            }
        """)
        val archive = root.resolve("stateless-cleanup.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val consumer = source("consumer/use/Main.lymx", """
            package use
            public import api.stop
        """)
        val exported = check(consumer, LogicLibraryInput.localSnapshot(archive, digest)).selectExport("use.stop")
        val program = assertNotNull(exported.owner.effectProgramOf(exported.name))
        val loop = effectTerminators(program.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertIs<SirLoopControl.Partial>(loop.control)
        assertEquals(emptyList(), loop.carriedTypes)
        val cleanup = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNull(cleanup.state)
        assertEquals(emptyList(), assertNotNull(cleanup.transfers.loopExit).outerState)
        assertEquals(emptyList(), assertNotNull(cleanup.transfers.loopBack).outerState)
        val protected = effectTerminators(cleanup.protected.blocks).toList()
        assertEquals(emptyList(), protected.filterIsInstance<SirEffectTerminator.LoopExit>().single().values)
        assertEquals(emptyList(), protected.filterIsInstance<SirEffectTerminator.PendingLoopBack>().single().values)
        val write = effectTerminators(cleanup.cleanup.blocks).filterIsInstance<SirEffectTerminator.WriteField>().single()
        assertEquals("running", write.field.spelling)
    }

    @Test fun replayRequiresTheDecreaseProofFromTheCompletedCleanupState() {
        val producerRoot = root.resolve("producer")
        val provider = source("producer/api/ContinueCleanup.lym", """
            package api
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            universe u

            public class Cell(var value: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun loop(cell: Cell, rounds: Nat, restart: Bool): Nat #nothrow #modifies {cell.value} {
                var remaining = rounds
                var next = prior(remaining)
                var carry = rounds
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val lower = next
                    try {
                        if (restart) { continue }
                    } finally {
                        remaining = lower
                        next = prior(remaining)
                        carry = when (carry) {
                            case Nat.Zero => Nat.Succ(carry)
                            case Nat.Succ(previous) => Nat.Succ(Nat.Succ(previous))
                        }
                        cell.value = carry
                    }
                    break
                }
                return carry
            }

            public fun <A: Sort u> loopOpen(rounds: Nat, leave: Bool, restart: Bool, exhausted: A, stopped: A): A
                #nothrow #terminating {
                var remaining = rounds
                var next = prior(remaining)
                var broke = false
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val lower = next
                    if (leave || restart) {
                        try {
                            if (leave) {
                                broke = true
                                break
                            }
                            continue
                        } finally {
                            remaining = lower
                            next = prior(remaining)
                        }
                    }
                    remaining = lower
                    next = prior(remaining)
                }
                return if (broke) stopped else exhausted
            }
        """)
        val archive = root.resolve("continue-cleanup.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        Files.delete(provider)
        val receiver = source("consumer/use/Main.lymx", """
            package use
            public import api.loop
            public import api.loopOpen
        """)
        val verified = check(receiver, original)
        val export = verified.selectExport("use.loop")
        val proof = export.owner.replayDependencies(export.name)
        assertContains(proof.certificates.keys, export.name.child("\$normalExits"))
        assertContains(proof.certificates.keys, export.name.child("\$dataAccess"))
        assertEquals(emptySet(), proof.axioms)

        val open = verified.selectExport("use.loopOpen")
        val openProgram = assertNotNull(open.owner.effectProgramOf(open.name))
        val openLoop = effectTerminators(openProgram.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertIs<SirLoopControl.Measured>(openLoop.control)
        val openCleanup = effectTerminators(openLoop.iteration.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNotNull(openCleanup.transfers.loopExit)
        assertNotNull(openCleanup.transfers.loopBack)
        assertNotNull(assertIs<SirEffectTerminator.Return>(openCleanup.cleanup.blocks.last().end).cleanupProof)
        val openProof = open.owner.replayDependencies(open.name)
        assertContains(openProof.certificates.keys, open.name.child("\$normalExits"))
        assertContains(openProof.certificates.keys, open.name.child("\$termination"))
        assertEquals(emptySet(), openProof.axioms)

        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single { it.candidate.replayName == export.name }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val loopIndex = candidate.sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Loop }
        val loop = assertIs<SirEffectTerminator.Loop>(candidate.sir.blocks[loopIndex].end)
        assertIs<SirLoopControl.Measured>(loop.control)
        val guard = assertIs<SirEffectTerminator.TerminalDecide>(loop.iteration.blocks.last().end)
        val body = guard.whenTrue.blocks
        val cleanupBlock = body.single { it.end is SirEffectTerminator.Cleanup }
        val cleanup = assertIs<SirEffectTerminator.Cleanup>(cleanupBlock.end)
        val state = assertNotNull(cleanup.state)
        assertEquals(loop.carriedTypes, state.types)
        assertEquals(listOf(0, 1, 2), assertNotNull(cleanup.transfers.loopBack).outerState)
        val pending = effectTerminators(cleanup.protected.blocks).filterIsInstance<SirEffectTerminator.PendingLoopBack>().single()
        assertEquals(loop.carriedTypes.size, pending.values.size)
        val selection = cleanup.cleanup.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Match>().single()
        assertNotNull(selection.join)
        selection.cases.forEach { case ->
            assertEquals(null, assertIs<SirEffectTerminator.Return>(case.region.blocks.last().end).cleanupProof)
        }
        val completed = cleanup.cleanup.blocks.last()
        val normal = assertIs<SirEffectTerminator.Return>(completed.end)
        assertNotNull(normal.cleanupProof)
        assertEquals(loop.carriedTypes.size, normal.state.size)

        val wrongProof = SirValue.Proof(LymTerm.Const(preludeName("lym.core.Unit.unit")))
        val unproved = completed.copy(end = SirEffectTerminator.Return(normal.value, normal.state, wrongProof))
        val wrongCleanup = SirEffectTerminator.Cleanup(cleanup.protected,
            SirEffectRegion(cleanup.cleanup.blocks.dropLast(1) + unproved), cleanup.protectedResult, cleanup.cleanupResult,
            cleanup.next, state, cleanup.transfers)
        val wrongBody = SirEffectRegion(body.map { if (it === cleanupBlock) it.copy(end = wrongCleanup) else it })
        val wrongIteration = SirEffectRegion(loop.iteration.blocks.dropLast(1) +
            loop.iteration.blocks.last().copy(end = guard.copy(whenTrue = wrongBody)))
        val wrongLoop = SirEffectTerminator.Loop(loop.carriedTypes, loop.initial, loop.control, wrongIteration, loop.normal)
        val steps = publication.steps.map {
            if (it === step) it.copy(candidate = replaceBlock(candidate, loopIndex, wrongLoop)) else it
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
        val altered = Files.write(root.resolve("wrong-continue-proof.lymlib"), bytes)
        val rejected = assertFailsWith<LogicInputError> {
            check(receiver, LogicLibraryInput.localSnapshot(altered, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(rejected.message.orEmpty(), "cleanup completion changes its back-edge evidence")
    }

    @Test fun replayKeepsReachedLocalsForBothThrownAndCalledFailuresThroughCleanup() {
        val producerRoot = root.resolve("producer")
        val provider = source("producer/api/FailureState.lym", """
            package api
            public class Cell(var saved: Nat, var written: Nat)
            public class Signal(): RuntimeException("signal")

            private fun writeThenThrow(cell: Cell, issue: Signal, value: Nat): Nat
                #reads {} #modifies {cell.written} {
                cell.written = value
                throw issue
            }

            public fun recover(cell: Cell, issue: Signal, direct: Bool, initial: Nat, atThrow: Nat, atCall: Nat): Nat #nothrow
                #reads {cell.saved} #modifies {cell.saved, cell.written} {
                try {
                    var local = initial
                    try {
                        if (direct) {
                            local = atThrow
                            throw issue
                        } else {
                            local = atCall
                            writeThenThrow(cell, issue, local)
                        }
                    } finally {
                        cell.saved = local
                    }
                } catch { case caught: Signal => cell.saved }
            }
        """)
        val archive = root.resolve("failure-state.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val writeThenThrow = provider.functionName("api.writeThenThrow")
        Files.delete(provider)
        val receiver = source("consumer/use/Main.lymx", """
            package use
            public import api.recover
        """)
        val export = check(receiver, original).selectExport("use.recover")
        val proof = export.owner.replayDependencies(export.name)
        assertContains(proof.certificates.keys, export.name.child("\$normalExits"))
        assertContains(proof.certificates.keys, export.name.child("\$dataAccess"))
        assertEquals(emptySet(), proof.axioms)

        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single { it.candidate.replayName == export.name }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val handlerIndex = candidate.sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Handle }
        val handler = assertIs<SirEffectTerminator.Handle>(candidate.sir.blocks[handlerIndex].end)
        val cleanupBlock = handler.protected.blocks.single { it.end is SirEffectTerminator.Cleanup }
        val cleanup = assertIs<SirEffectTerminator.Cleanup>(cleanupBlock.end)
        val state = assertNotNull(cleanup.state)
        assertEquals(emptyList(), assertNotNull(cleanup.transfers.failure).outerState)
        val finalizer = cleanup.cleanup.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.WriteField>().single()
        assertEquals(SirValue.Local(EffectCore.ambientBinders + candidate.sir.parameterTypes.size), finalizer.value)

        val branchBlock = cleanup.protected.blocks.single { it.end is SirEffectTerminator.Branch }
        val branch = assertIs<SirEffectTerminator.Branch>(branchBlock.end)
        val throwBlock = branch.whenTrue.blocks.single { it.end is SirEffectTerminator.Raise }
        val raise = assertIs<SirEffectTerminator.Raise>(throwBlock.end)
        val callBlock = branch.whenFalse.blocks.single { it.end is SirEffectTerminator.Invoke }
        val call = assertIs<SirEffectTerminator.Invoke>(callBlock.end)
        val atThrow = SirValue.Local(EffectCore.ambientBinders + 4)
        val atCall = SirValue.Local(EffectCore.ambientBinders + 5)
        assertEquals(listOf(atThrow), raise.failureState)
        assertEquals(writeThenThrow, call.target)
        assertEquals(atCall, call.arguments.last())
        assertEquals(listOf(atCall), call.failureState)

        fun replacing(region: SirEffectRegion, block: SirEffectBlock, end: SirEffectTerminator): SirEffectRegion =
            SirEffectRegion(region.blocks.map { if (it === block) it.copy(end = end) else it })

        val wrongThrow = branch.copy(whenTrue = replacing(
            branch.whenTrue, throwBlock, raise.copy(failureState = listOf(atCall))))
        val wrongCall = branch.copy(whenFalse = replacing(branch.whenFalse, callBlock,
            SirEffectTerminator.Invoke(call.target, call.arguments, call.next, listOf(atThrow))))
        for (replacement in listOf(wrongThrow, wrongCall)) {
            val wrongCleanup = SirEffectTerminator.Cleanup(replacing(cleanup.protected, branchBlock, replacement),
                cleanup.cleanup, cleanup.protectedResult, cleanup.cleanupResult, cleanup.next, state, cleanup.transfers)
            val wrongHandler = handler.copy(protected = replacing(handler.protected, cleanupBlock, wrongCleanup))
            val steps = publication.steps.map {
                if (it === step) it.copy(candidate = replaceBlock(candidate, handlerIndex, wrongHandler)) else it
            }
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
            val altered = Files.write(Files.createTempFile(root, "bad-failure-state-", ".lymlib"), bytes)
            val rejected = assertFailsWith<LogicInputError> {
                check(receiver, LogicLibraryInput.localSnapshot(altered, ArtifactIdentity.content(bytes).hex))
            }
            assertContains(rejected.message.orEmpty(), "failure changes the actual exception or carried local state")
        }
    }

    @Test fun replayKeepsTheRecoveredLocalVersionFromAStatefulCatch() {
        val provider = source("producer/api/HandlerState.lym", """
            package api
            universe u
            public class Cell(var input: Nat, var afterwards: Nat)
            public class Signal(): RuntimeException("signal")
            private fun failWithIssue(issue: Signal): Nat #reads {} #modifies {} {
                throw issue
            }

            public fun recover(cell: Cell, issue: Signal, fail: Bool, initial: Nat,
                atThrow: Nat, onNormal: Nat, afterCatch: Nat): Pair<Nat,Nat> #nothrow
                #reads {cell.input} #modifies {cell.afterwards} {
                var local = initial
                val selected: Nat = try {
                    if (fail) {
                        local = atThrow
                        val ignored = failWithIssue(issue)
                    }
                    local = onNormal
                    cell.input
                } catch { case caught: Signal => {
                    val reached = local
                    local = afterCatch
                    reached
                } }
                cell.afterwards = local
                return (selected, local)
            }

            public fun finish(issue: Signal, initial: Nat, atThrow: Nat): Nat #nothrow {
                var local = initial
                try {
                    local = atThrow
                    throw issue
                } catch { case caught: Signal => { return local } }
            }

            public fun <A: Sort u> recoverOpen(cell: Cell, issue: RuntimeException, abort: Bool, initial: Nat, first: A, second: A): A
                #nothrow #modifies {cell.afterwards} {
                var local = initial
                return try {
                    if (abort) {
                        local = Nat.Succ(local)
                        throw issue
                    }
                    first
                } catch {
                    case specific: Signal => {
                        local = Nat.Succ(local)
                        second
                    }
                    case remaining: RuntimeException => first
                } finally {
                    cell.afterwards = local
                }
            }
        """)
        val archive = root.resolve("handler-state.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(root.resolve("producer")), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        Files.delete(provider)
        val receiver = source("consumer/use/Main.lymx", """
            package use
            public import api.recover
            public import api.finish
            public import api.recoverOpen
        """)
        val verified = check(receiver, original)
        val export = verified.selectExport("use.recover")
        val proof = export.owner.replayDependencies(export.name)
        assertContains(proof.certificates.keys, export.name.child("\$normalExits"))
        assertContains(proof.certificates.keys, export.name.child("\$dataAccess"))
        assertEquals(emptySet(), proof.axioms)

        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single { it.candidate.replayName == export.name }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val handlerIndex = candidate.sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Handle }
        val handler = assertIs<SirEffectTerminator.Handle>(candidate.sir.blocks[handlerIndex].end)
        assertEquals(1, assertNotNull(handler.state).types.size)
        val protectedExit = assertIs<SirEffectTerminator.Return>(handler.protected.blocks.last().end)
        assertEquals(listOf(SirValue.Local(EffectCore.ambientBinders + 5)), protectedExit.state)
        val caught = EffectCore.ambientBinders + candidate.sir.parameterTypes.size
        val reached = SirValue.Local(caught + 1)
        val recoveredBlocks = handler.handler.blocks
        val recovered = assertIs<SirEffectTerminator.Return>(recoveredBlocks.last().end)
        assertEquals(reached, recovered.value)
        assertEquals(listOf(SirValue.Local(EffectCore.ambientBinders + 6)), recovered.state)
        val after = assertIs<SirEffectTerminator.WriteField>(candidate.sir.blocks[handlerIndex + 1].end)
        assertEquals(SirValue.Local(caught + 1), after.value)
        val terminal = verified.selectExport("use.finish")
        val terminalProgram = assertNotNull(terminal.owner.effectProgramOf(terminal.name))
        val terminalHandler = assertIs<SirEffectTerminator.TerminalHandle>(terminalProgram.blocks.single().end)
        assertEquals(1, assertNotNull(terminalHandler.state).types.size)
        val terminalProof = terminal.owner.replayDependencies(terminal.name)
        assertContains(terminalProof.certificates.keys, terminal.name.child("\$normalExits"))
        assertEquals(emptySet(), terminalProof.axioms)
        val open = verified.selectExport("use.recoverOpen")
        val opened = assertNotNull(open.owner.effectProgramOf(open.name))
        val cleanup = effectTerminators(opened.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        val openCatch = effectTerminators(cleanup.protected.blocks).filterIsInstance<SirEffectTerminator.Handle>().single()
        assertEquals(1, assertNotNull(openCatch.state).types.size)
        assertEquals(LymTerm.Const(preludeName("lym.core.RuntimeException")), openCatch.caughtType)
        val view = effectTerminators(openCatch.handler.blocks).filterIsInstance<SirEffectTerminator.MatchException>().single()
        assertEquals(LymTerm.Const(LName("api.Signal")), view.targetType)
        val openProof = open.owner.replayDependencies(open.name)
        assertContains(openProof.certificates.keys, open.name.child("\$normalExits"))
        assertContains(openProof.certificates.keys, open.name.child("\$dataAccess"))
        assertEquals(emptySet(), openProof.axioms)

        val staleExit = recoveredBlocks.last().copy(end = SirEffectTerminator.Return(recovered.value, listOf(reached)))
        val staleHandler = handler.copy(handler = SirEffectRegion(recoveredBlocks.dropLast(1) + staleExit))
        val steps = publication.steps.map {
            if (it === step) it.copy(candidate = replaceBlock(candidate, handlerIndex, staleHandler)) else it
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
        val altered = Files.write(root.resolve("stale-handler-state.lymlib"), bytes)
        val rejected = assertFailsWith<LogicInputError> {
            check(receiver, LogicLibraryInput.localSnapshot(altered, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(rejected.message.orEmpty(), "region exit changes carried local")
    }

    @Test fun replayKeepsTheOriginalThrowOperandAndTheActualCaughtBinder() {
        val producerRoot = root.resolve("producer")
        val producer = source("producer/api/Signal.lym", """
            package api
            public class Signal(var marker: Nat): Exception("signal")
            private fun prepare(value: Nat): Nat {
                val issue = Signal(value)
                return issue.marker
            }
            public fun recover(value: Nat, alternate: Nat): Nat {
                val prepared = prepare(value)
                val first = Signal(prepared)
                val second = Signal(alternate)
                val observed: Nat = try { throw first } catch { case caught: Signal => caught.marker }
                return observed
            }
            public fun recoverSelected(flag: Bool, first: Signal, second: Signal): Nat {
                val observed = try {
                    if (flag) { throw first } else { throw second }
                } catch { case caught: Signal => caught.marker }
                return observed
            }
            public fun recoverRedirected(first: Signal, second: Signal): Nat #nothrow {
                val observed: Nat = try {
                    try { throw first } catch {
                        case caught: Signal => {
                            val saved = caught.marker
                            second.marker = saved
                            throw second
                        }
                    }
                } catch { case received: Signal => received.marker }
                return observed
            }
            public fun cleanNormally(first: Signal, second: Signal): Nat #nothrow =
                try { first.marker } finally { second.marker = first.marker }
        """)
        val declared = producer.functionNames()
        val archive = root.resolve("signal.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(producer), listOf(producerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single { it.candidate.replayName == declared("api.recover") }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val sir = candidate.sir
        val carrier = LymTerm.Const(LName("api.Signal"))
        assertEquals(carrier, sir.errorType)
        assertIs<SirEffectTerminator.Invoke>(sir.blocks.first().end)
        val handlerIndex = sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Handle }
        val handler = assertIs<SirEffectTerminator.Handle>(sir.blocks[handlerIndex].end)
        val raise = assertIs<SirEffectTerminator.Raise>(handler.protected.blocks.single().end)
        assertEquals(SirValue.Local(6), raise.value)
        val firstHandlerBlock = handler.handler.blocks.first()
        val read = assertIs<SirEffectTerminator.ReadField>(firstHandlerBlock.end)
        assertEquals(SirValue.Local(9), read.receiver)

        val selectedStep = publication.steps.single { it.candidate.replayName == declared("api.recoverSelected") }
        val selected = assertIs<DeclarationCandidate.EffectProgram>(selectedStep.candidate)
        val selectedHandler = assertIs<SirEffectTerminator.Handle>(selected.sir.blocks.first().end)
        val branchBlock = selectedHandler.protected.blocks.single()
        val branch = assertTerminalThrowOperands(selected.sir)
        val swapped = branch.copy(whenTrue = branch.whenFalse, whenFalse = branch.whenTrue)
        val wrongSelection = selectedHandler.copy(protected = SirEffectRegion(listOf(branchBlock.copy(end = swapped))))

        val redirectedStep = publication.steps.single { it.candidate.replayName == declared("api.recoverRedirected") }
        val redirected = assertIs<DeclarationCandidate.EffectProgram>(redirectedStep.candidate)
        val outer = assertIs<SirEffectTerminator.Handle>(redirected.sir.blocks.first().end)
        val terminalBlock = outer.protected.blocks.single()
        val terminal = assertTerminalRethrowOperands(redirected.sir)
        val innerBlocks = terminal.handler.blocks
        val innerRead = assertIs<SirEffectTerminator.ReadField>(innerBlocks.first().end)
        val rethrow = assertIs<SirEffectTerminator.Raise>(innerBlocks.last().end)
        fun corruptInnerHandler(index: Int, end: SirEffectTerminator): DeclarationCandidate.EffectProgram {
            val changed = innerBlocks.mapIndexed { position, block ->
                if (position == index) block.copy(end = end) else block
            }
            val wrongTerminal = terminal.copy(handler = SirEffectRegion(changed))
            return replaceBlock(redirected, 0,
                outer.copy(protected = SirEffectRegion(listOf(terminalBlock.copy(end = wrongTerminal)))))
        }

        val cleanupStep = publication.steps.single { it.candidate.replayName == declared("api.cleanNormally") }
        val cleaned = assertIs<DeclarationCandidate.EffectProgram>(cleanupStep.candidate)
        assertNotNull(assertNotNull(cleanupStep.effectProofs).normalExits)
        val cleanup = assertCleanupOperands(cleaned.sir)
        val protectedBlocks = cleanup.protected.blocks
        val cleanupBlocks = cleanup.cleanup.blocks
        val protectedRead = assertIs<SirEffectTerminator.ReadField>(protectedBlocks.first().end)
        val cleanupWrite = assertIs<SirEffectTerminator.WriteField>(cleanupBlocks[1].end)
        val movedRead = protectedBlocks.first().copy(end = protectedRead.copy(receiver = SirValue.Local(3)))
        val movedWrite = cleanupBlocks[1].copy(end = cleanupWrite.copy(receiver = SirValue.Local(2)))
        fun corruptCleanup(
            protected: List<SirEffectBlock> = protectedBlocks,
            finalizer: List<SirEffectBlock> = cleanupBlocks,
            next: SirNormalEdge? = cleanup.next,
        ): DeclarationCandidate.EffectProgram = replaceBlock(cleaned, 0,
            SirEffectTerminator.Cleanup(SirEffectRegion(protected), SirEffectRegion(finalizer),
                cleanup.protectedResult, cleanup.cleanupResult, next))

        val other = SirValue.Local(8)
        val protected = handler.protected.blocks.single().copy(end = raise.copy(value = other))
        val wrongRead = firstHandlerBlock.copy(end = read.copy(receiver = other))
        val wrongProtected = handler.copy(protected = SirEffectRegion(listOf(protected)))
        val wrongHandler = handler.copy(handler = SirEffectRegion(listOf(wrongRead) + handler.handler.blocks.drop(1)))
        val substitutions = listOf(
            Triple(step, replaceBlock(candidate, handlerIndex, wrongProtected), "changes the actual exception"),
            Triple(step, replaceBlock(candidate, handlerIndex, wrongHandler),
                "changes the checked receiver or its nominal instance at 'marker'"),
            Triple(selectedStep, replaceBlock(selected, 0, wrongSelection),
                "changes the actual exception"),
            Triple(redirectedStep, corruptInnerHandler(innerBlocks.lastIndex, rethrow.copy(value = SirValue.Local(4))),
                "changes the actual exception"),
            Triple(redirectedStep, corruptInnerHandler(0, innerRead.copy(receiver = SirValue.Local(3))),
                "changes the checked receiver or its nominal instance at 'marker'"),
            Triple(cleanupStep, corruptCleanup(protected = listOf(movedRead) + protectedBlocks.drop(1)),
                "changes the checked receiver or its nominal instance at 'marker'"),
            Triple(cleanupStep, corruptCleanup(finalizer = listOf(cleanupBlocks.first(), movedWrite) + cleanupBlocks.drop(2)),
                "changes the checked receiver or its nominal instance at 'marker'"),
            Triple(cleanupStep, corruptCleanup(next = SirNormalEdge(0)), "invalid cleanup continuation"),
        )
        Files.delete(producer)
        val receiver = source("consumer/use/Main.lymx", """
            package use
            public import api.recover
            public import api.recoverSelected
            public import api.recoverRedirected
            public import api.cleanNormally
        """)
        for ((originalStep, replacement, diagnostic) in substitutions) {
            val steps = publication.steps.map { if (it == originalStep) it.copy(candidate = replacement) else it }
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to publication.copy(steps = steps))))
            val file = Files.createTempFile(root, "bad-exception-", ".lymlib")
            Files.write(file, bytes)
            val rejected = assertFailsWith<LogicInputError> {
                check(receiver, LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex))
            }
            assertContains(rejected.message.orEmpty(), diagnostic)
        }
        val compilation = check(receiver, original)
        val reopened = compilation.selectExport("use.recover")
        assertEquals(carrier, assertNotNull(reopened.owner.effectProgramOf(reopened.name)).errorType)
        val reopenedSelection = compilation.selectExport("use.recoverSelected")
        assertTerminalThrowOperands(assertNotNull(reopenedSelection.owner.effectProgramOf(reopenedSelection.name)))
        val reopenedRedirected = compilation.selectExport("use.recoverRedirected")
        assertTerminalRethrowOperands(assertNotNull(reopenedRedirected.owner.effectProgramOf(reopenedRedirected.name)))
        val reopenedCleaned = compilation.selectExport("use.cleanNormally")
        assertCleanupOperands(assertNotNull(reopenedCleaned.owner.effectProgramOf(reopenedCleaned.name)))
        val normal = reopenedCleaned.owner.replayDependencies(reopenedCleaned.name)
        assertContains(normal.certificates.keys, reopenedCleaned.name.child("\$normalExits"))
        assertEquals(emptySet(), normal.axioms)
    }

    @Test fun anUnannotatedFunctionCannotLetAnExceptionOutsideRuntimeExceptionEscape() {
        val file = source("producer/api/Signal.lym", """
            package api
            public class Signal(): Exception("signal")
            public fun escape(issue: Signal): Nat { throw issue }
        """)
        val diagnostic = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(file), listOf(root.resolve("producer"))) }
        }
        assertContains(diagnostic.message.orEmpty(), "RuntimeException")
    }

    private fun check(client: Path, input: LogicLibraryInput): CheckedCompilation =
        CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(root.resolve("consumer"))) }

    private fun assertTerminalThrowOperands(sir: SirEffectFunction): SirEffectTerminator.TerminalBranch {
        val handler = assertIs<SirEffectTerminator.Handle>(sir.blocks.first().end)
        val branch = assertIs<SirEffectTerminator.TerminalBranch>(handler.protected.blocks.single().end)
        assertEquals(SirValue.Local(2), branch.guard)
        assertEquals(SirValue.Local(3), assertIs<SirEffectTerminator.Raise>(branch.whenTrue.blocks.single().end).value)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.Raise>(branch.whenFalse.blocks.single().end).value)
        return branch
    }

    private fun assertTerminalRethrowOperands(sir: SirEffectFunction): SirEffectTerminator.TerminalHandle {
        val outer = assertIs<SirEffectTerminator.Handle>(sir.blocks.first().end)
        val terminal = assertIs<SirEffectTerminator.TerminalHandle>(outer.protected.blocks.single().end)
        assertEquals(SirValue.Local(2), assertIs<SirEffectTerminator.Raise>(terminal.protected.blocks.single().end).value)
        assertEquals(3, terminal.handler.blocks.size)
        val (read, write, rethrow) = terminal.handler.blocks.map { it.end }
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.ReadField>(read).receiver)
        val update = assertIs<SirEffectTerminator.WriteField>(write)
        assertEquals(SirValue.Local(3), update.receiver)
        assertEquals(SirValue.Local(5), update.value)
        assertEquals(SirValue.Local(3), assertIs<SirEffectTerminator.Raise>(rethrow).value)
        assertEquals(SirValue.Local(4), assertIs<SirEffectTerminator.ReadField>(outer.handler.blocks.first().end).receiver)
        return terminal
    }

    private fun assertCleanupOperands(sir: SirEffectFunction): SirEffectTerminator.Cleanup {
        val cleanup = assertIs<SirEffectTerminator.Cleanup>(sir.blocks.first().end)
        assertEquals(1, assertNotNull(cleanup.next).target)
        val protectedRead = assertIs<SirEffectTerminator.ReadField>(cleanup.protected.blocks.first().end)
        assertEquals(SirValue.Local(2), protectedRead.receiver)
        val cleanupRead = assertIs<SirEffectTerminator.ReadField>(cleanup.cleanup.blocks.first().end)
        assertEquals(SirValue.Local(2), cleanupRead.receiver)
        val cleanupWrite = assertIs<SirEffectTerminator.WriteField>(cleanup.cleanup.blocks[1].end)
        assertEquals(SirValue.Local(3), cleanupWrite.receiver)
        assertEquals(SirValue.Local(4), cleanupWrite.value)
        return cleanup
    }

    private fun replaceBlock(
        candidate: DeclarationCandidate.EffectProgram, index: Int, replacement: SirEffectTerminator,
    ): DeclarationCandidate.EffectProgram {
        val sir = candidate.sir
        val blocks = sir.blocks.mapIndexed { position, block ->
            if (position == index) block.copy(end = replacement) else block
        }
        return candidate.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks,
            sir.errorType, sir.arguments.requirements, sir.pure, coreErrorType = sir.coreErrorType,
            partialLoopSignatures = sir.partialLoopSignatures))
    }

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }
}
