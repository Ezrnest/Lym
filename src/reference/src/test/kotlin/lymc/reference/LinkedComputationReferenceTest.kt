package lymc.reference

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.termDependencies
import lymc.installation.HeapRequest
import lymc.toolchain.CompilationSession
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinkedComputationReferenceTest {
    @TempDir lateinit var directory: Path

    @Test fun publishesBothRecursivePeerHandlesBeforeSelectingEitherWorker() {
        val source = Files.writeString(directory.resolve("Peers.lymx"), """
            package testpeers
            import lym.core.*
            import lym.collections.listGet
            import lym.collections.listInBounds
            import lym.math.nat.compare.natEqual
            import lym.program.computation.*
            import lym.program.identity.Fn
            import lym.program.linking.*
            import lym.program.semantics.*

            private type FlagReply(_: Bool) = Nat
            private type NatReply(_: Nat) = Nat
            private type FlagWorker = Fn<Unit,Bool,FlagReply>
            private type NatWorker = Fn<Unit,Nat,NatReply>
            private inductive class Peers(flag: FlagWorker, number: NatWorker, seed: Nat)
            private fun reserve(base: Nat): Peers #transparent =
                Peers(Fn<Unit,Bool,FlagReply>(base),Fn<Unit,Nat,NatReply>(Nat.Succ(base)),if (natEqual(base,1)) 37 else 0)
            private fun select(env: Peers,active: Bool): Computation<Unit,Unit,Nat> #transparent =
                if (active) Computation.invoke<Unit,Unit,Nat,NatReply>(env.number,7)
                else Computation.done<Unit,Unit,Nat>(env.seed)
            private fun finish(env: Peers,value: Nat): Computation<Unit,Unit,Nat> #transparent =
                if (natEqual(value,7)) Computation.invoke<Unit,Unit,Bool,FlagReply>(env.flag,false)
                else if (natEqual(value,8)) Computation.invoke<Unit,Unit,Nat,NatReply>(env.number,value)
                else Computation.done<Unit,Unit,Nat>(0)
            private ghost fun left(): RecursiveMember<Unit,Unit,Peers> #transparent =
                RecursiveMember<Unit,Unit,Peers>("select",Bool,FlagReply,select)
            private ghost fun right(): RecursiveMember<Unit,Unit,Peers> #transparent =
                RecursiveMember<Unit,Unit,Peers>("finish",Nat,NatReply,finish)
            private ghost fun peers(): RecursiveGroup<Unit,Unit,Peers> #transparent = RecursiveGroup([left(),right()],reserve)
            private ghost fun originalCode(): PublishedCode.{0}<Unit,Unit> #transparent =
                PublishedCode<Unit,Unit>("original",0,CodeSpec(Unit,{ _: Unit -> Signature(Nat,NatReply) }),
                    { _,_ -> Computation.done<Unit,Unit,Nat>(93) })
            public ghost fun table(): List<PublishedCode.{0}<Unit,Unit>> #transparent =
                [originalCode(),memberCode(left()),memberCode(right())]
            private type Key = CodeKey<Unit,Unit,table()>
            private ghost fun spec(key: Key): CodeSpec.{0} #transparent = tableShape<Unit,Unit>(table(),key)
            private fun slots(): List<Nat> #transparent = [1,2]
            private ghost fun bindings(): GroupBindings<Unit,Unit,Key,tableEntry<Unit,Unit>(table()),tableSite<Unit,Unit>(table()),
                Peers,peers().members,slots()> #transparent =
                GroupBindings.cons(left(),[right()],1,[2],boundTableEntry(table(),1,True.intro),
                    GroupBindings.cons(right(),[],2,[],boundTableEntry(table(),2,True.intro),GroupBindings.empty))

            public ghost fun initial(): EntryState<Unit,Unit,table()> #transparent =
                LiveState<Unit,Key,spec>(
                    Registry<Unit,Key,spec>([ClosureEntry<Key,spec>(Subtype<Nat,{ n: Nat -> listInBounds(table(),n) }>(0,True.intro),unit)]),
                    emptyEntryState<Unit,Unit>(table()).heap)
            private ghost fun install(next: RegisteredGroup<Unit,Unit,Peers,peers()> -> Computation<Unit,Unit,Nat>):
                LinkedComputation<Unit,Unit,Nat> #transparent = linkEntry(table(),
                installGroupMembers<Unit,Unit,Key,tableEntry<Unit,Unit>(table()),tableSite<Unit,Unit>(table()),Peers,Nat>(
                    peers(),slots(),bindings(),next))
            public ghost fun entry(): LinkedComputation<Unit,Unit,Nat> #transparent = install({ registered ->
                val member = registeredMemberName(registeredGroupMember(registered,0,True.intro))
                Computation.bind<Unit,Unit,Nat,Nat>(callRegistered(member,true),{ result: Nat ->
                    Computation.bind<Unit,Unit,Nat,Nat>(Computation.invoke<Unit,Unit,Nat,NatReply>(Fn<Unit,Nat,NatReply>(0),0),
                        { original: Nat -> Computation.done<Unit,Unit,Nat>(if (natEqual(original,93)) result else 0) })
                })
            })
            public ghost fun repeatMember(): LinkedComputation<Unit,Unit,Nat> #transparent = install({ registered ->
                invokeMember(registeredGroupMember(registered,1,True.intro),8)
            })
        """.trimIndent())
        val module = CompilationSession().use { it.check(listOf(source)).modules.single() }
        val reference = ComputationReference(module.linkedComputationOf(
            LName("testpeers.entry"), LymTerm.Const(LName("testpeers.initial")),
        ))
        val before = assertNotNull(reference.state)
        val installed = assertIs<ComputationObservation.StateTransition>(reference.advance(8)).step
        assertIs<HeapRequest.InstallGroup>(installed.request)
        assertSame(before, installed.before)
        assertSame(before.heap, installed.after.heap)
        val preparation = assertNotNull(reference.registrationPreparation())
        assertEquals(1, preparation.steps)
        assertSame(installed.after, preparation.after)
        assertSame(installed.continuation, preparation.continuation)
        assertSame(reference.state, preparation.after)
        assertEquals(emptySet(), preparation.axioms)
        val setupDependencies = termDependencies(preparation.proposition, preparation.proof)
        assertContains(setupDependencies, LName("lym.program.semantics.RegistrationPreparation.publish"))
        assertContains(setupDependencies, LName("lym.program.semantics.entryInstallGroup"))
        assertNull(reference.certificate)

        assertEquals(ComputationObservation.Returned(number(37)), reference.advance(24))
        assertNull(reference.registrationPreparation())
        assertSame(installed.after, reference.state)
        val certificate = assertNotNull(reference.certificate)
        assertContains(termDependencies(certificate.proposition, certificate.proof), LName("lym.program.semantics.entryInstallGroup"))
        assertEquals(emptySet(), certificate.axioms)

        val repeating = ComputationReference(module.linkedComputationOf(
            LName("testpeers.repeatMember"), LymTerm.Const(LName("testpeers.initial")),
        ))
        val issued = assertIs<ComputationObservation.StateTransition>(repeating.advance(8)).step
        assertIs<HeapRequest.InstallGroup>(issued.request)
        assertEquals(ComputationObservation.Yielded, repeating.advance(6))
        val firstPrefix = assertNotNull(repeating.prefix())
        assertEquals(ComputationObservation.Yielded, repeating.advance(6))
        val laterPrefix = assertNotNull(repeating.prefix())
        assertTrue(laterPrefix.steps > firstPrefix.steps)
        assertSame(issued.after, laterPrefix.after)
        assertContains(termDependencies(laterPrefix.proposition, laterPrefix.proof), LName("lym.program.semantics.Step.invoke"))
        assertTrue(laterPrefix.axioms.isEmpty())
        assertNull(repeating.certificate)

        Files.writeString(source, Files.readString(source).replace(
            "boundTableEntry(table(),1,True.intro)", "boundTableEntry(table(),2,True.intro)",
        ))
        val wrongSlot = assertFailsWith<IllegalArgumentException> { CompilationSession().use { it.check(listOf(source)) } }
        assertContains(wrongSlot.message.orEmpty(), "type mismatch")
    }

    @Test fun preparesTheOriginalEntryAndCertifiesRegistrationAndDispatchInItsState() {
        val source = Files.writeString(directory.resolve("Linked.lymx"), """
            package testlinked
            import lym.core.*
            import lym.collections.listInBounds
            import lym.collections.listSize
            import lym.logic.And
            import lym.math.nat.compare.natEqual
            import lym.program.computation.*
            import lym.program.heap.Store
            import lym.program.identity.Fn
            import lym.program.linking.*
            import lym.program.semantics.*
            import lym.program.semantics.callable.SelectedWorkerFrom
            import lym.program.semantics.callable.installedBatchMemberSelection

            public fun returnsNat(_: Nat): Type #transparent = Nat
            private ghost fun shape(): CodeSpec.{0} #transparent = CodeSpec.{0}(Nat, { _: Nat -> Signature.{0}(Nat,returnsNat) })
            private ghost fun left(): PublishedCode.{0}<Unit,Bool> #transparent =
                PublishedCode.{0}<Unit,Bool>("left",0,shape(),{ _,arg -> Computation.done<Unit,Bool,Nat>(arg) })
            private ghost fun captured(capture: Nat): Computation<Unit,Bool,Nat> #transparent =
                Computation.perform<Unit,Bool,Ref<Unit,Nat>,Nat>(plainAllocation<Unit,Nat>(9),{ ref: Ref<Unit,Nat> ->
                    Computation.handle<Unit,Bool,Nat>(
                        Computation.perform<Unit,Bool,Unit,Nat>(HeapOp.write<Unit,Nat>(ref,capture),
                            { _: Unit -> Computation.raise<Unit,Bool,Nat>(true) }),
                        { issue: Bool -> Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.read<Unit,Nat>(ref),
                            { result: Nat -> Computation.done<Unit,Bool,Nat>(if (issue) result else 0) }) }) })
            private ghost fun right(): PublishedCode.{0}<Unit,Bool> #transparent =
                PublishedCode.{0}<Unit,Bool>("right",0,shape(),{ capture,_ -> captured(capture) })
            private ghost fun flag(): PublishedCode.{0}<Unit,Bool> #transparent =
                PublishedCode.{0}<Unit,Bool>("flag",0,CodeSpec.{0}(Bool,{ _: Bool -> Signature.{0}(Nat,returnsNat) }),
                    { _,arg -> Computation.done<Unit,Bool,Nat>(arg) })
            public ghost fun table(): List<PublishedCode.{0}<Unit,Bool>> #transparent = [left(),right(),flag()]
            private type Key = CodeKey<Unit,Bool,table()>
            private ghost fun zero(): Key #transparent = Subtype<Nat,{ n: Nat -> listInBounds(table(),n) }>(0,True.intro)
            private ghost fun spec(key: Key): CodeSpec.{0} #transparent = tableShape<Unit,Bool>(table(),key)

            public ghost fun heap(): Heap.{0}<Unit> #transparent =
                Heap.{0}<Unit>(RefWorld.{0,0}<Unit>([]), emptyAllocationOrigins.{0}(), Store.empty<Type,{ T: Type -> T }>)
            public ghost fun initial(): EntryState<Unit,Bool,table()> #transparent =
                LiveState<Unit,Key,spec>(Registry<Unit,Key,spec>([ClosureEntry<Key,spec>(zero(),9)]),heap())

            private fun dispatch(site: Nat): Computation<Unit,Bool,Nat> #transparent =
                Computation.perform<Unit,Bool,Fn<Unit,Nat,returnsNat>,Nat>(HeapOp.create<Unit,Nat,Nat,returnsNat>(site,37),
                    { fn: Fn<Unit,Nat,returnsNat> -> Computation.invoke<Unit,Bool,Nat,returnsNat>(fn,12) })
            private fun dispatchRight(): Computation<Unit,Bool,Nat> #transparent =
                installLinkedName<Unit,Bool,Key,tableEntry<Unit,Bool>(table()),tableSite<Unit,Bool>(table()),right(),Nat>(
                    1,boundTableEntry<Unit,Bool>(table(),1,True.intro),37,
                    { ready: RegisteredName<Unit,Bool,Nat,returnsNat,right()> ->
                        callRegistered<Unit,Bool,Nat,returnsNat,right()>(ready,12) })
            public ghost fun linked(): LinkedComputation<Unit,Bool,Nat> #transparent =
                prepareEntry(table(),{ size: Nat -> if (natEqual(size,1)) dispatchRight() else Computation.done<Unit,Bool,Nat>(0) })
            public ghost fun missing(): LinkedComputation<Unit,Bool,Nat> #transparent = linkEntry(table(),dispatch(3))
            public ghost fun wrongCapture(): LinkedComputation<Unit,Bool,Nat> #transparent = linkEntry(table(),
                Computation.perform<Unit,Bool,Fn<Unit,Nat,returnsNat>,Nat>(HeapOp.create<Unit,Bool,Nat,returnsNat>(1,true),
                    { fn: Fn<Unit,Nat,returnsNat> -> Computation.invoke<Unit,Bool,Nat,returnsNat>(fn,12) }))
            public ghost fun issue(): LinkedComputation<Unit,Bool,Fn<Unit,Nat,returnsNat>> #transparent = linkEntry(table(),
                Computation.perform<Unit,Bool,Fn<Unit,Nat,returnsNat>,Fn<Unit,Nat,returnsNat>>(HeapOp.create<Unit,Nat,Nat,returnsNat>(1,37),
                    { fn: Fn<Unit,Nat,returnsNat> -> Computation.done<Unit,Bool,Fn<Unit,Nat,returnsNat>>(fn) }))

            private fun callAddress(address: Nat,arg: Nat): Computation<Unit,Bool,Nat> #transparent =
                Computation.invoke<Unit,Bool,Nat,returnsNat>(Fn<Unit,Nat,returnsNat>(address),arg)
            private ghost fun batchRequest(slots: List<Nat>): ClosureBatch.{0} #transparent =
                ClosureBatch({ _: Nat -> Nat },slots,{ base: Nat,_: Nat -> base })
            private ghost fun batch(slots: List<Nat>): LinkedComputation<Unit,Bool,Nat> #transparent = linkEntry(table(),
                Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.installGroup<Unit>(batchRequest(slots)),{ base: Nat ->
                    Computation.bind<Unit,Bool,Nat,Nat>(callAddress(base,51),{ first: Nat ->
                        if (natEqual(first,base)) callAddress(Nat.Succ(base),52) else Computation.done<Unit,Bool,Nat>(0)
                    })
                }))
            private fun reversedSlots(): List<Nat> #transparent = [1,0]
            private ghost fun reversedBinding(): LinkedBatch<Key,spec,tableSite<Unit,Bool>(table()),batchRequest(reversedSlots())> #transparent =
                And(eqRefl(Nat),And(eqRefl(Nat),True.intro))
            private theorem selectsReversedHead(before: EntryState<Unit,Bool,table()>):
                SelectedWorkerFrom<Unit,Bool,table(),Nat,returnsNat,Fn<Unit,Nat,returnsNat>(listSize(before.table.entries)),
                    right().worker(listSize(before.table.entries)),
                    publishedBatch<Unit,Key,spec>(tableSite<Unit,Bool>(table()),batchRequest(reversedSlots()),before,reversedBinding()).table> by proof {
                @exact({
                    val key = Subtype<Nat,{ n: Nat -> listInBounds(table(),n) }>(1,True.intro)
                    val capture = listSize(before.table.entries)
                    val tail = [ClosureEntry<Key,spec>(zero(),capture)]
                    installedBatchMemberSelection<Unit,Bool,table()>(batchRequest(reversedSlots()),before,reversedBinding(),[],key,capture,
                        tail,eqRefl(List.cons(ClosureEntry<Key,spec>(key,capture),tail)))
                })
            }
            private theorem selectsReversedSecond():
                SelectedWorkerFrom<Unit,Bool,table(),Nat,returnsNat,Fn<Unit,Nat,returnsNat>(2),left().worker(1),
                    publishedBatch<Unit,Key,spec>(tableSite<Unit,Bool>(table()),batchRequest(reversedSlots()),initial(),reversedBinding()).table> by proof {
                @exact({
                    val priorKey = Subtype<Nat,{ n: Nat -> listInBounds(table(),n) }>(1,True.intro)
                    val prior = [ClosureEntry<Key,spec>(priorKey,1)]
                    val ordered = [ClosureEntry<Key,spec>(priorKey,1),ClosureEntry<Key,spec>(zero(),1)]
                    installedBatchMemberSelection<Unit,Bool,table()>(batchRequest(reversedSlots()),initial(),reversedBinding(),prior,zero(),1,[],eqRefl(ordered))
                })
            }
            public ghost fun reversedBatch(): LinkedComputation<Unit,Bool,Nat> #transparent = batch([1,0])
            public ghost fun missingBatchSite(): LinkedComputation<Unit,Bool,Nat> #transparent = batch([1,3])
            public ghost fun wrongBatchCapture(): LinkedComputation<Unit,Bool,Nat> #transparent = batch([1,2])
            public ghost fun emptyBatch(): LinkedComputation<Unit,Bool,Nat> #transparent = linkEntry(table(),
                Computation.perform<Unit,Bool,Nat,Nat>(HeapOp.installGroup<Unit>(
                    ClosureBatch({ _: Nat -> Nat },[],{ base: Nat,_: Nat -> base })),
                    { base: Nat -> Computation.done<Unit,Bool,Nat>(base) }))
        """.trimIndent())
        fun name(local: String) = LName("testlinked.$local")
        fun constant(local: String) = LymTerm.Const(name(local))
        val module = CompilationSession().use { session ->
            session.check(listOf(source)).modules.single { it.typeOf(name("linked")) != null }
        }
        fun run(entry: String, state: String = "initial") = ComputationReference(module.linkedComputationOf(name(entry), constant(state)))
        fun transition(driver: ComputationReference) = assertIs<ComputationObservation.StateTransition>(driver.advance(8)).step

        val execution = run("linked")
        val before = assertNotNull(execution.state)
        val creation = transition(execution)
        assertIs<HeapRequest.Create>(creation.request)
        assertSame(before, creation.before)
        assertSame(before.heap, creation.after.heap)
        val preparation = assertNotNull(execution.registrationPreparation())
        assertEquals(1, preparation.steps)
        assertSame(creation.after, preparation.after)
        assertSame(creation.continuation, preparation.continuation)
        assertContains(termDependencies(preparation.proposition, preparation.proof),
            LName("lym.program.semantics.RegistrationPreparation.register"))
        assertTrue(preparation.axioms.isEmpty())
        val allocation = transition(execution)
        assertIs<HeapRequest.Allocate>(allocation.request)
        assertSame(creation.after, allocation.before)
        assertNull(execution.registrationPreparation())
        val write = transition(execution)
        assertIs<HeapRequest.Write>(write.request)
        assertSame(allocation.after, write.before)
        val read = transition(execution)
        assertSame(write.after, read.before)
        assertEquals(number(37), read.reply)
        assertEquals(ComputationObservation.Returned(number(37)), execution.advance(8))
        assertSame(read.after, execution.state)
        val certificate = assertNotNull(execution.certificate)
        val dependencies = termDependencies(certificate.proposition, certificate.proof)
        for (rule in listOf("EntryRuns", "LiveStep.heap", "entryCreateStep", "Step.invoke", "Step.catchError", "prefixCompletion")) {
            assertContains(dependencies, LName("lym.program.semantics.$rule"))
        }
        assertTrue(certificate.axioms.isEmpty())

        val unseeded = ComputationReference(module.linkedComputationOf(name("linked")))
        assertEquals(ComputationObservation.Returned(number(0)), unseeded.advance(8))
        assertNotNull(unseeded.certificate)
        assertFailsWith<CoreKernelException> { run("linked", "heap") }
        for (entry in listOf("missing", "wrongCapture")) {
            val invalid = run(entry)
            val unchanged = invalid.state
            val error = assertFailsWith<CoreKernelException> { invalid.advance(8) }
            assertContains(error.message.orEmpty(), if (entry == "missing") "absent from" else "type mismatch")
            assertSame(unchanged, invalid.state)
            assertNull(invalid.certificate)
        }
        val issued = run("issue")
        assertIs<HeapRequest.Create>(transition(issued).request)
        assertIs<ComputationObservation.Returned>(issued.advance(8))
        assertNotNull(issued.certificate)

        val group = run("reversedBatch")
        val groupBefore = assertNotNull(group.state)
        val installation = transition(group)
        assertIs<HeapRequest.InstallGroup>(installation.request)
        assertSame(groupBefore, installation.before)
        assertSame(groupBefore.heap, installation.after.heap)
        val firstMember = transition(group)
        assertIs<HeapRequest.Allocate>(firstMember.request)
        assertSame(installation.after, firstMember.before)
        val firstWrite = transition(group)
        assertIs<HeapRequest.Write>(firstWrite.request)
        assertSame(firstMember.after, firstWrite.before)
        val capturedBase = transition(group)
        assertSame(firstWrite.after, capturedBase.before)
        assertEquals(number(1), capturedBase.reply)
        assertEquals(ComputationObservation.Returned(number(52)), group.advance(8))
        val groupCertificate = assertNotNull(group.certificate)
        val batchDependencies = termDependencies(groupCertificate.proposition, groupCertificate.proof)
        for (rule in listOf("EntryRuns", "entryInstallGroup", "Step.invoke", "prefixCompletion")) {
            assertContains(batchDependencies, LName("lym.program.semantics.$rule"))
        }
        assertTrue(groupCertificate.axioms.isEmpty())

        val emptyBatch = run("emptyBatch")
        assertIs<HeapRequest.InstallGroup>(transition(emptyBatch).request)
        assertEquals(ComputationObservation.Returned(number(1)), emptyBatch.advance(8))
        assertNotNull(emptyBatch.certificate)

        for ((entry, message) in listOf("missingBatchSite" to "absent from", "wrongBatchCapture" to "capture type")) {
            val invalid = run(entry)
            val unchanged = invalid.state
            val error = assertFailsWith<CoreKernelException> { invalid.advance(8) }
            assertContains(error.message.orEmpty(), message)
            assertSame(unchanged, invalid.state)
            assertNull(invalid.certificate)
        }

        val actualKey = "val key = Subtype<Nat,{ n: Nat -> listInBounds(table(),n) }>(1,True.intro)"
        val switched = actualKey.replace("(1,True.intro)", "(0,True.intro)")
        val original = Files.readString(source)
        assertContains(original, actualKey)
        Files.writeString(source, original.replace(actualKey, switched))
        assertFailsWith<IllegalArgumentException> { CompilationSession().use { it.check(listOf(source)) } }
    }

    @Test fun rejectsBindingAnotherPublishedWorkerWithTheSameSignature() {
        val source = Files.writeString(directory.resolve("WrongBinding.lymx"), """
            package testbinding
            import lym.core.*
            import lym.program.computation.*
            import lym.program.linking.*

            private fun returnsNat(_: Nat): Type #transparent = Nat
            private ghost fun shape(): CodeSpec.{0} #transparent =
                CodeSpec.{0}(Unit,{ _: Unit -> Signature.{0}(Nat,returnsNat) })
            private ghost fun code(owner: String): PublishedCode.{0}<Unit,Bool> #transparent =
                PublishedCode.{0}<Unit,Bool>(owner,0,shape(),{ _,arg -> Computation.done<Unit,Bool,Nat>(arg) })
            private ghost fun left(): PublishedCode.{0}<Unit,Bool> #transparent = code("left")
            private ghost fun right(): PublishedCode.{0}<Unit,Bool> #transparent = code("right")
            private ghost fun table(): List<PublishedCode.{0}<Unit,Bool>> #transparent = [left(),right()]
            private type Key = CodeKey<Unit,Bool,table()>
            public ghost fun wrong(): Computation<Unit,Bool,Nat> #transparent =
                installLinkedName<Unit,Bool,Key,tableEntry<Unit,Bool>(table()),tableSite<Unit,Bool>(table()),right(),Nat>(
                    0,boundTableEntry<Unit,Bool>(table(),0,True.intro),unit,
                    { ready: RegisteredName<Unit,Bool,Nat,returnsNat,right()> ->
                        callRegistered<Unit,Bool,Nat,returnsNat,right()>(ready,12) })
        """.trimIndent())
        val error = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source)) }
        }
        assertContains(error.message.orEmpty(), "type mismatch")
        assertContains(error.message.orEmpty(), "CodeBinding")
    }

    private fun number(value: Long) = CorePrelude.natLiteral(BigInteger.valueOf(value))
}
