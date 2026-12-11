package lymc.reference

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.termDependencies
import lymc.installation.HeapRequest
import lymc.toolchain.CompilationSession
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class HeapReferenceTest {
    @TempDir lateinit var directory: Path

    @Test fun certifiesProjectedArraySlotsAndRejectsAnUnissuedLens() {
        val source = Files.writeString(directory.resolve("ProjectedArray.lymx"), """
            package testslots
            import lym.collections.array.*
            import lym.core.*
            import lym.program.computation.*
            import lym.program.identity.Ref
            import lym.program.linking.*
            import lym.program.places.Projection
            import lym.program.places.Projection.slot
            import lym.program.places.rawProjection

            private type Values = Array<Nat,2>
            private type Answer = Pair<Nat,Pair<Nat,Nat>>
            private fun sample(): Values #transparent = tabulate<Nat>(2,{ i: Index<2> -> when (i.value.toNat) {
                case Nat.Zero => 9
                case Nat.Succ(_) => 17
            } })
            private fun zero(): Index<2> #transparent = Index<2>(0,True.intro)
            private fun one(): Index<2> #transparent = Index<2>(1,True.intro)
            private ghost fun at(i: Index<2>): RawProjection<Values,Nat> #transparent =
                rawProjection(Projection.slot<Values,Nat,2>(Projection.whole<Values>,i))

            public ghost fun entry(): LinkedComputation<Unit,Bool,Pair<Nat,Pair<Nat,Nat>>> #transparent = linkEntry([],
                Computation.perform<Unit,Bool,Ref<Unit,Values>,Answer>(plainAllocation<Unit,Values>(sample()),{ cell: Ref<Unit,Values> ->
                    Computation.perform<Unit,Bool,Values,Answer>(HeapOp.read<Unit,Values>(cell),{ saved: Values ->
                        Computation.perform<Unit,Bool,Unit,Answer>(HeapOp.update<Unit,Values,Nat>(cell,at(zero()),37),{ _: Unit ->
                            Computation.perform<Unit,Bool,Nat,Answer>(HeapOp.inspect<Unit,Values,Nat>(cell,at(zero())),{ first: Nat ->
                                Computation.perform<Unit,Bool,Nat,Answer>(HeapOp.inspect<Unit,Values,Nat>(cell,at(one())),{ second: Nat ->
                                    Computation.done<Unit,Bool,Answer>((first,(second,saved.getIndexed(zero())))) }) }) }) }) }))

            private ghost fun forgedLens(): RawProjection<Values,Nat> #transparent =
                RawProjection<Values,Nat>(ProjectionPath.slot(ProjectionPath.whole,0),
                    { xs: Values -> xs.getIndexed(one()) },{ xs: Values,v: Nat -> xs.updatedIndexed(one(),v) })
            public ghost fun forged(): LinkedComputation<Unit,Bool,Nat> #transparent = linkEntry([],
                Computation.perform<Unit,Bool,Ref<Unit,Values>,Nat>(plainAllocation<Unit,Values>(sample()),{ cell: Ref<Unit,Values> ->
                    Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.inspect<Unit,Values,Nat>(cell,forgedLens()),{ reply: Nat ->
                        Computation.done<Unit,Bool,Nat>(reply) }) }))
        """.trimIndent())
        val entry = LName("testslots.entry")
        val module = CompilationSession().use { it.check(listOf(source)).modules.single { module -> module.typeOf(entry) != null } }
        fun run(name: LName) = ComputationReference(module.linkedComputationOf(name))
        val reference = run(entry)
        fun transition(driver: ComputationReference = reference) = assertIs<ComputationObservation.StateTransition>(driver.advance(8)).step

        val allocation = transition()
        assertIs<HeapRequest.Allocate>(allocation.request)
        val saved = transition()
        assertEquals(allocation.reply, assertIs<HeapRequest.Read>(saved.request).reference)
        val written = transition()
        val update = assertIs<HeapRequest.Update>(written.request)
        assertEquals(allocation.reply, update.reference)
        assertEquals(number(37), update.value)
        assertSame(saved.after, written.before)
        val prefix = assertNotNull(reference.prefix())
        assertEquals(written.after.term, prefix.after.term)
        assertContains(termDependencies(prefix.proposition, prefix.proof), LName("lym.program.semantics.HeapStep.update"))
        assertEquals(emptySet(), prefix.axioms)

        val first = transition()
        val second = transition()
        val firstRequest = assertIs<HeapRequest.Inspect>(first.request)
        val secondRequest = assertIs<HeapRequest.Inspect>(second.request)
        assertEquals(allocation.reply, firstRequest.reference)
        assertEquals(allocation.reply, secondRequest.reference)
        assertEquals(update.projection, firstRequest.projection)
        assertNotEquals(firstRequest.projection, secondRequest.projection)
        assertEquals(number(37), first.reply)
        assertEquals(number(17), second.reply)
        assertEquals(written.after.heap.term, second.after.heap.term)

        val answer = lccTerm {
            val nat = const(CorePrelude.NAT)
            val pair = const("lym.core.Pair", level(1), level(1))
            val intro = const("lym.core.Pair.intro", level(1), level(1))
            intro(nat,pair(nat,nat),number(37),intro(nat,nat,number(17),number(9)))
        }
        assertEquals(ComputationObservation.Returned(answer), reference.advance(8))
        val certificate = assertNotNull(reference.certificate)
        val (exit, after) = certificate.proposition.argumentsFor("lym.program.semantics.EntryRuns").takeLast(2)
        assertEquals(answer, exit.argumentsFor("lym.program.computation.Exit.ok").last())
        assertEquals(assertNotNull(reference.state).term, after)
        val dependencies = termDependencies(certificate.proposition, certificate.proof)
        for (rule in listOf("HeapStep.update", "HeapStep.inspect", "prefixCompletion")) {
            assertContains(dependencies, LName("lym.program.semantics.$rule"))
        }
        assertEquals(emptySet(), certificate.axioms)

        val forged = run(LName("testslots.forged"))
        assertIs<HeapRequest.Allocate>(transition(forged).request)
        val before = assertNotNull(forged.prefix())
        val failure = assertFailsWith<CoreKernelException> { forged.advance(8) }
        assertContains(failure.message.orEmpty(), "needs a checked Projection operand")
        val rejected = assertNotNull(forged.prefix())
        assertEquals(before.proposition, rejected.proposition)
        assertSame(before.after, forged.state)
        assertNull(forged.certificate)
    }

    @Test fun installedHeapRulesProvideRepliesAndRetainTheWriteAcrossACatch() {
        val source = Files.writeString(directory.resolve("HeapReference.lymx"), """
            package testheap
            import lym.core.True
            import lym.program.computation.Computation
            import lym.program.computation.HeapOp
            import lym.program.computation.plainAllocation
            import lym.program.heap.Store
            import lym.program.semantics.*
            import lym.logic.And

            public ghost fun initial(): Heap.{0}<Unit> #transparent =
                Heap.{0}<Unit>(RefWorld.{0,0}<Unit>([]), emptyAllocationOrigins.{0}(), Store.empty<Type,{ T: Type -> T }>)

            public fun shape(_: Unit): CodeSpec.{0} #transparent =
                CodeSpec.{0}(Unit, { _: Unit -> Signature.{0}(Nat, { _: Nat -> Nat }) })
            private ghost fun table(): Registry<Unit,Unit,shape> #transparent = Registry<Unit,Unit,shape>([])
            private ghost fun code(key: Unit,env: shape(key).Env,x: shape(key).sig(env).Arg):
                Program<Unit,Bool,shape(key).sig(env).Ret(x)> #transparent = Program.done<Unit,Bool,Nat>(x)
            public ghost fun machine(): Machine<Unit,Unit,shape,Bool,Heap.{0}<Unit>> #transparent =
                heapMachine<Unit,Unit,shape,Bool>(table(),code)
            public ghost fun restrictedMachine(): Machine<Unit,Unit,shape,Bool,Heap.{0}<Unit>> #transparent =
                Machine<Unit,Unit,shape,Bool,Heap.{0}<Unit>>(
                    { _ -> table() }, code,
                    { X,op,before,reply,after -> And<HeapStep<Unit,X,op,before,reply,after>,True> },
                    { _: Nat -> Option.none<Unit> },
                    { X,op,before,reply,after,step ->
                        heapRegistryEffect<Unit,Unit,shape,X,op,before,reply,after>(
                            table(),{ _: Nat -> Option.none<Unit> },step.left) })

            public fun body(): Computation<Unit,Bool,Nat> #transparent =
                Computation.perform<Unit,Bool,Ref<Unit,Nat>,Nat>(plainAllocation<Unit,Nat>(9), { cell: Ref<Unit,Nat> ->
                    Computation.perform<Unit,Bool,Ref<Unit,Bool>,Nat>(plainAllocation<Unit,Bool>(false), { _: Ref<Unit,Bool> ->
                        Computation.handle<Unit,Bool,Nat>(
                            Computation.perform<Unit,Bool,Unit,Nat>(HeapOp.write<Unit,Nat>(cell,37),
                                { _: Unit -> Computation.raise<Unit,Bool,Nat>(true) }),
                            { issue: Bool -> Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.read<Unit,Nat>(cell),
                                { selected: Nat -> Computation.done<Unit,Bool,Nat>(if (issue) selected else 0) }) })
                    })
                })

            public fun wrongCellType(): Computation<Unit,Bool,Nat> #transparent =
                Computation.perform<Unit,Bool,Ref<Unit,Bool>,Nat>(plainAllocation<Unit,Bool>(true), { _: Ref<Unit,Bool> ->
                    Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.read<Unit,Nat>(Ref<Unit,Nat>(0)),
                        { value: Nat -> Computation.done<Unit,Bool,Nat>(value) })
                })

            private inductive class Token: Type {
                case marker: Token
            }

            public fun privateReply(): Computation<Unit,Bool,Nat> #transparent =
                Computation.perform<Unit,Bool,Ref<Unit,Token>,Nat>(plainAllocation<Unit,Token>(Token.marker), { cell: Ref<Unit,Token> ->
                    Computation.perform<Unit,Bool,Token,Nat>(HeapOp.read<Unit,Token>(cell),
                        { _: Token -> Computation.done<Unit,Bool,Nat>(5) })
                })

            public fun bound(flag: Bool): Computation<Unit,Bool,Nat> #transparent =
                Computation.handle<Unit,Bool,Nat>(
                    Computation.bind<Unit,Bool,Nat,Nat>(
                        if (flag) Computation.raise<Unit,Bool,Nat>(flag) else Computation.done<Unit,Bool,Nat>(9),
                        { n: Nat -> Computation.done<Unit,Bool,Nat>(n) }),
                    { _: Bool -> Computation.done<Unit,Bool,Nat>(37) })

            public fun escaping(): Computation<Unit,Bool,Nat> #transparent = Computation.raise<Unit,Bool,Nat>(false)
        """.trimIndent())
        val name = LName("testheap.body")
        val module = CompilationSession().use { session ->
            session.check(listOf(source)).modules.single { it.typeOf(name) != null }
        }
        val initial = LymTerm.Const(LName("testheap.initial"))
        val machine = LymTerm.Const(LName("testheap.machine"))
        val body = module.computationOf(name)
        val execution = ComputationReference(body, initial, machine)
        fun transition(driver: ComputationReference = execution) = assertIs<ComputationObservation.HeapTransition>(driver.advance(8)).step

        val initialPrefix = assertNotNull(execution.prefix())
        val (entryCursor, initialLength, initialCursor) = initialPrefix.proposition.argumentsFor("lym.program.semantics.Prefix").takeLast(3)
        assertEquals(0, initialPrefix.steps)
        assertEquals(number(0), initialLength)
        assertEquals(entryCursor, initialCursor)
        val (entered, emptyStack, enteredState) = entryCursor.argumentsFor("lym.program.semantics.Cursor.active").takeLast(3)
        assertEquals(body.term, entered)
        emptyStack.argumentsFor("lym.program.semantics.Stack.empty")
        assertEquals(initial, enteredState)
        assertEquals(initial, initialPrefix.after.term)
        val allocated = transition()
        val secondAllocation = transition()
        val write = transition()
        val written = assertNotNull(execution.prefix())
        val writtenArguments = written.proposition.argumentsFor("lym.program.semantics.Prefix")
        val writeCursor = writtenArguments.last().argumentsFor("lym.program.semantics.Cursor.active")
        assertEquals(listOf(machine, body.resultType, entryCursor, number(written.steps.toLong())), writtenArguments.dropLast(1).takeLast(4))
        assertEquals(write.after.term, writeCursor.last())
        assertSame(write.after, written.after.heap)
        assertEquals(emptySet(), written.axioms)
        assertContains(termDependencies(written.proposition, written.proof), LName("lym.program.semantics.HeapStep.write"))
        assertFailsWith<IllegalArgumentException> { execution.prefix(written.steps + 1) }
        val unchanged = assertNotNull(execution.prefix())
        assertEquals(written.steps, unchanged.steps)
        assertSame(written.after, unchanged.after)
        assertNull(execution.certificate)
        val read = transition()
        assertEquals(number(9), assertIs<HeapRequest.Allocate>(allocated.request).value)
        assertSame(allocated.after, secondAllocation.before)
        assertSame(secondAllocation.after, write.before)
        assertSame(write.after, read.before)
        assertEquals(allocated.reply, assertIs<HeapRequest.Write>(write.request).reference)
        assertEquals(allocated.reply, assertIs<HeapRequest.Read>(read.request).reference)
        assertEquals(number(37), read.reply)
        assertEquals(null, execution.certificate)
        assertEquals(ComputationObservation.Returned(number(37)), execution.advance(8))
        assertSame(read.after, execution.heap)
        val certificate = checkNotNull(execution.certificate)
        assertEquals(emptySet(), certificate.axioms)
        assertEquals(listOf(machine, body.resultType, body.term, initial, exit("ok", number(37)), read.after.term),
            certificate.proposition.argumentsFor("lym.program.semantics.Runs").takeLast(6))
        val dependencies = termDependencies(certificate.proposition, certificate.proof)
        assertContains(dependencies, LName("lym.program.semantics.prefixCompletion"))
        assertContains(dependencies, LName("lym.program.semantics.HeapStep.read"))
        var rule = read.witness
        while (rule is LymTerm.App) rule = rule.function
        assertEquals(LName("lym.program.semantics.HeapStep.read"), assertIs<LymTerm.Const>(rule).name)

        val wrongCell = ComputationReference(module.computationOf(LName("testheap.wrongCellType")), initial, machine)
        val lastValid = transition(wrongCell)
        val validPrefix = assertNotNull(wrongCell.prefix())
        assertContains(assertFailsWith<CoreKernelException> { wrongCell.advance(8) }.message.orEmpty(),
            "wrong cell type")
        assertSame(lastValid.after, wrongCell.heap)
        val rejectedPrefix = assertNotNull(wrongCell.prefix())
        assertSame(validPrefix.after, rejectedPrefix.after)
        assertEquals(validPrefix.proposition, rejectedPrefix.proposition)
        assertEquals(validPrefix.steps, rejectedPrefix.steps)
        assertNull(wrongCell.certificate)

        val privateEntry = module.computationOf(LName("testheap.privateReply"))
        val privateHeap = ComputationReference(privateEntry, initial)
        val privateAllocation = transition(privateHeap)
        assertNull(privateHeap.prefix())
        val privateRead = transition(privateHeap)
        assertEquals(assertIs<HeapRequest.Allocate>(privateAllocation.request).value, privateRead.reply)
        assertEquals(ComputationObservation.Returned(number(5)), privateHeap.advance(8))
        val external = ComputationReference(privateEntry)
        assertIs<ComputationObservation.AwaitingReply>(external.advance(8))
        assertNull(external.prefix())
        assertContains(assertFailsWith<CoreKernelException> { external.reply(privateAllocation.reply) }.message.orEmpty(),
            "unavailable declaration")

        assertContains(assertFailsWith<CoreKernelException> { ComputationReference(body, initial, initial) }.message.orEmpty(),
            "expected a Machine")
        val restricted = LymTerm.Const(LName("testheap.restrictedMachine"))
        assertContains(assertFailsWith<CoreKernelException> { ComputationReference(body, initial, restricted) }.message.orEmpty(),
            "expected the canonical HeapStep relation")
        for ((flag, answer) in listOf("true" to 37L, "false" to 9L)) {
            val tested = module.computationOf(LName("testheap.bound"), arguments = listOf(LymTerm.Const(CorePrelude.BOOL.child(flag))))
            val run = ComputationReference(tested, initial, machine)
            assertEquals(ComputationObservation.Returned(number(answer)), run.advance(8))
            assertEquals(emptySet(), checkNotNull(run.certificate).axioms)
        }
        val escaping = ComputationReference(module.computationOf(LName("testheap.escaping")), initial, machine)
        val error = LymTerm.Const(CorePrelude.BOOL.child("false"))
        assertEquals(ComputationObservation.Raised(error), escaping.advance(8))
        assertEquals(exit("failed", error), checkNotNull(escaping.certificate).proposition.argumentsFor("lym.program.semantics.Runs")[9])
    }

    @Test fun cleanupUsesTheReachedHeapAndPreservesOrReplacesTheActualExit() {
        val source = Files.writeString(directory.resolve("Cleanup.lymx"), """
            package testcleanup
            import lym.core.*
            import lym.program.computation.*
            import lym.program.identity.Ref
            import lym.program.linking.linkEntry
            import lym.program.linking.LinkedComputation

            private type CleanupReply = Pair<Bool,Nat>
            private type Answer = Pair<Nat,Nat>

            private ghost fun <R: Type> scenario(abort: Bool, cleanupFails: Bool, replace: Bool,
                finish: Computation<Unit,Nat,Nat> -> Computation<Unit,Nat,CleanupReply> -> Computation<Unit,Nat,R>):
                LinkedComputation<Unit,Nat,R> #transparent = linkEntry([],
                Computation.perform<Unit,Nat,Ref<Unit,Nat>,R>(plainAllocation<Unit,Nat>(9), { cell: Ref<Unit,Nat> ->
                    val first = Computation.perform<Unit,Nat,Unit,Nat>(HeapOp.write<Unit,Nat>(cell,37), { _: Unit ->
                        Computation.perform<Unit,Nat,Nat,Nat>(HeapOp.read<Unit,Nat>(cell), { value: Nat ->
                            if (abort) Computation.raise<Unit,Nat,Nat>(19) else Computation.done<Unit,Nat,Nat>(value) }) })
                    val cleanup = Computation.perform<Unit,Nat,Nat,CleanupReply>(HeapOp.read<Unit,Nat>(cell), { observed: Nat ->
                        Computation.bind<Unit,Nat,Nat,CleanupReply>(Computation.done<Unit,Nat,Nat>(Nat.Succ(observed)),
                            { updated: Nat ->
                                Computation.perform<Unit,Nat,Unit,CleanupReply>(HeapOp.write<Unit,Nat>(cell,updated), { _: Unit ->
                                    if (cleanupFails) Computation.raise<Unit,Nat,CleanupReply>(73)
                                    else Computation.done<Unit,Nat,CleanupReply>((replace,updated)) }) }) })
                    finish(first,cleanup)
                }))

            public ghost fun entry(abort: Bool, cleanupFails: Bool): LinkedComputation<Unit,Nat,Nat> #transparent =
                scenario<Nat>(abort,cleanupFails,false,
                    { first: Computation<Unit,Nat,Nat>,cleanup: Computation<Unit,Nat,CleanupReply> ->
                        withCleanup<Unit,Nat,Nat,CleanupReply>(first,cleanup) })

            public ghost fun resumingEntry(abort: Bool, cleanupFails: Bool, replace: Bool):
                LinkedComputation<Unit,Nat,Pair<Nat,Nat>> #transparent =
                scenario<Answer>(abort,cleanupFails,replace,
                    { first: Computation<Unit,Nat,Nat>,cleanup: Computation<Unit,Nat,CleanupReply> ->
                        continueAfterCleanup<Unit,Nat,Nat,CleanupReply,Answer>(first,cleanup,
                            { pending: Exit<Nat,Nat>,reply: CleanupReply ->
                                if (reply.first) Computation.done<Unit,Nat,Answer>((41,reply.second))
                                else resumeCallValue<Unit,Nat,Nat,Answer>(
                                    { value: Nat -> Computation.done<Unit,Nat,Answer>((value,reply.second)) },
                                    { error: Nat -> Computation.raise<Unit,Nat,Answer>(error) },pending) }) })
        """.trimIndent())
        val name = LName("testcleanup.entry")
        val resuming = LName("testcleanup.resumingEntry")
        val module = CompilationSession().use { it.check(listOf(source)).modules.single { module -> module.typeOf(name) != null } }
        fun flag(value: Boolean) = LymTerm.Const(CorePrelude.BOOL.child(if (value) "true" else "false"))
        fun pair(first: Long, second: Long) = lccTerm {
            val nat = const(CorePrelude.NAT)
            const("lym.core.Pair.intro", level(1), level(1))(nat, nat, number(first), number(second))
        }
        data class Case(val entry: LName, val flags: List<Boolean>, val value: LymTerm, val raised: Boolean = false)
        val cases = listOf(
            Case(name, listOf(false, false), number(37)),
            Case(name, listOf(true, false), number(19), raised = true),
            Case(name, listOf(false, true), number(73), raised = true),
            Case(name, listOf(true, true), number(73), raised = true),
            Case(resuming, listOf(false, false, false), pair(37, 38)),
            Case(resuming, listOf(true, false, false), number(19), raised = true),
            Case(resuming, listOf(false, false, true), pair(41, 38)),
            Case(resuming, listOf(true, false, true), pair(41, 38)),
            Case(resuming, listOf(true, true, true), number(73), raised = true),
        )
        for ((entry, flags, value, raised) in cases) {
            val reference = ComputationReference(module.linkedComputationOf(entry, arguments = flags.map(::flag)))
            fun transition() = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step

            val allocation = transition()
            assertEquals(number(9), assertIs<HeapRequest.Allocate>(allocation.request).value)
            val cell = allocation.reply
            val write = transition()
            val firstWrite = assertIs<HeapRequest.Write>(write.request)
            assertEquals(cell, firstWrite.reference)
            assertEquals(number(37), firstWrite.value)
            val read = transition()
            assertEquals(cell, assertIs<HeapRequest.Read>(read.request).reference)
            assertEquals(number(37), read.reply)
            assertSame(write.after, read.before)
            val cleanupRead = transition()
            assertEquals(cell, assertIs<HeapRequest.Read>(cleanupRead.request).reference)
            assertEquals(number(37), cleanupRead.reply)
            assertSame(read.after, cleanupRead.before)
            val cleanupWrite = transition()
            val update = assertIs<HeapRequest.Write>(cleanupWrite.request)
            assertEquals(cell, update.reference)
            assertEquals(number(38), update.value)
            assertSame(cleanupRead.after, cleanupWrite.before)

            val prefix = assertNotNull(reference.prefix())
            assertEquals(cleanupWrite.after.term, prefix.after.term)
            assertEquals(emptySet(), prefix.axioms)
            assertEquals(if (raised) ComputationObservation.Raised(value) else ComputationObservation.Returned(value), reference.advance(32))
            assertSame(cleanupWrite.after, reference.state)
            val certificate = assertNotNull(reference.certificate)
            val (outcome, after) = certificate.proposition.argumentsFor("lym.program.semantics.EntryRuns").takeLast(2)
            val constructor = if (raised) "failed" else "ok"
            assertEquals(value, outcome.argumentsFor("lym.program.computation.Exit.$constructor").last())
            assertEquals(cleanupWrite.after.term, after)
            val dependencies = termDependencies(certificate.proposition, certificate.proof)
            assertContains(dependencies, LName("lym.program.semantics.HeapStep.write"))
            assertContains(dependencies, LName("lym.program.semantics.prefixCompletion"))
            assertEquals(emptySet(), certificate.axioms)
        }
    }

    @Test fun cleanupCanUseTheActualPendingExit() {
        val source = Files.writeString(directory.resolve("PendingCleanup.lymx"), """
            package testpendingcleanup
            import lym.core.*
            import lym.program.computation.*
            import lym.program.identity.Ref
            import lym.program.linking.linkEntry
            import lym.program.linking.LinkedComputation

            private type Saved = Pair<Nat,Nat>

            public ghost fun entry(left: Bool, fails: Bool): LinkedComputation<Unit,Nat,Pair<Nat,Nat>> #transparent =
                linkEntry([],Computation.perform<Unit,Nat,Ref<Unit,Nat>,Saved>(plainAllocation<Unit,Nat>(0),
                    { cell: Ref<Unit,Nat> ->
                        val local: Nat = if (left) 13 else 27
                        val first: Computation<Unit,Nat,Saved> = if (fails) Computation.raise<Unit,Nat,Saved>(19)
                            else Computation.done<Unit,Nat,Saved>((41,local))
                        continueAfterCleanupWith<Unit,Nat,Saved,Nat,Saved>(first,
                            { pending: Exit<Nat,Saved> ->
                                val live: Nat = when (pending) {
                                    case Exit.ok(value) => value.second
                                    case Exit.failed(error) => error
                                }
                                Computation.bind<Unit,Nat,Nat,Nat>(Computation.done<Unit,Nat,Nat>(live),
                                    { observed: Nat ->
                                        Computation.perform<Unit,Nat,Unit,Nat>(HeapOp.write<Unit,Nat>(cell,observed),
                                            { _: Unit -> Computation.done<Unit,Nat,Nat>(Nat.Succ(observed)) }) }) },
                            { pending: Exit<Nat,Saved>,updated: Nat ->
                                when (pending) {
                                    case Exit.ok(value) =>
                                        Computation.bind<Unit,Nat,Nat,Saved>(Computation.done<Unit,Nat,Nat>(value.first),
                                            { saved: Nat -> Computation.done<Unit,Nat,Saved>((saved,updated)) })
                                    case Exit.failed(error) => Computation.raise<Unit,Nat,Saved>(error)
                                } })
                    }))
        """.trimIndent())
        val name = LName("testpendingcleanup.entry")
        val module = CompilationSession().use { it.check(listOf(source)).modules.single { module -> module.typeOf(name) != null } }
        fun flag(value: Boolean) = LymTerm.Const(CorePrelude.BOOL.child(if (value) "true" else "false"))
        data class Case(val left: Boolean, val fails: Boolean, val live: Long)
        for ((left, fails, live) in listOf(Case(true, false, 13), Case(false, false, 27), Case(true, true, 19))) {
            val reference = ComputationReference(module.linkedComputationOf(name, arguments = listOf(flag(left), flag(fails))))
            val allocation = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step
            val cleanup = assertIs<ComputationObservation.StateTransition>(reference.advance(32)).step
            val write = assertIs<HeapRequest.Write>(cleanup.request)
            assertEquals(allocation.reply, write.reference)
            assertEquals(number(live), write.value)
            assertSame(allocation.after, cleanup.before)
            assertEquals(cleanup.after.term, assertNotNull(reference.prefix()).after.term)
            val value = if (fails) number(live) else lccTerm {
                val nat = const(CorePrelude.NAT)
                const("lym.core.Pair.intro", level(1), level(1))(nat, nat, number(41), number(live + 1))
            }
            assertEquals(if (fails) ComputationObservation.Raised(value) else ComputationObservation.Returned(value), reference.advance(32))
            val certificate = assertNotNull(reference.certificate)
            val (outcome, after) = certificate.proposition.argumentsFor("lym.program.semantics.EntryRuns").takeLast(2)
            val constructor = if (fails) "failed" else "ok"
            assertEquals(value, outcome.argumentsFor("lym.program.computation.Exit.$constructor").last())
            assertEquals(cleanup.after.term, after)
            assertEquals(emptySet(), certificate.axioms)
        }
    }

    private fun exit(case: String, value: LymTerm): LymTerm = lccTerm {
        const("lym.program.computation.Exit.$case", level(0))(const(CorePrelude.BOOL), const(CorePrelude.NAT), value)
    }

    private fun number(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
}

internal fun LymTerm.argumentsFor(constant: String): List<LymTerm> =
    assertNotNull(argumentsForOrNull(constant), "expected a term headed by '$constant'")

internal fun LymTerm.argumentsForOrNull(constant: String): List<LymTerm>? {
    val arguments = mutableListOf<LymTerm>()
    var head = this
    while (head is LymTerm.App) {
        arguments += head.argument
        head = head.function
    }
    return arguments.asReversed().takeIf { (head as? LymTerm.Const)?.name == LName(constant) }
}
