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
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.signature.preludeName
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFieldPost
import lymc.sir.SirValue
import lymc.sir.SirFieldPostKind
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectFieldPostTest {
    @TempDir lateinit var root: Path

    @Test fun pureResultsRemainBoundToTheReadsAtTheirEvaluationPoint() {
        val provider = file("source/next/Step.lymx", """
            package next
            import lym.core.*
            import lym.math.nat.*

            public fun inc(a: Nat): Nat #total
                #ensures { result == Nat.Succ(a) } by proof { @exact(plusComm(a,1)) } = plus(a,1)
        """.trimIndent())
        val archive = root.resolve("step.lymlib")
        val published = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publish(listOf(provider), listOf(root.resolve("source")), archive))
        }
        Files.delete(provider)
        val source = """
            package customer
            import lym.core.*
            import next.inc

            public class Count(var n: Nat)

            public fun swap(c: Count,a: Nat): Nat #nothrow #terminating
                #ensures { result == Nat.Succ(old(c.n)) }
                #ensures { c.n == Nat.Succ(a) } {
                val saved = inc(c.n)
                c.n = inc(a)
                return saved
            }

            public fun direct(c: Count): Nat #nothrow #terminating
                #ensures { result == Nat.Succ(old(c.n)) } = inc(c.n)
        """.trimIndent()
        val path = file("client/customer/Use.lym", source)
        CompilationSession(listOf(published)).use { session ->
            fun checked() = session.check(listOf(path), listOf(root.resolve("client")))
            val module = checked()
            for (name in listOf("customer.swap", "customer.direct")) {
                val entry = module.selectExport(name)
                entry.owner.replay(entry.name)
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            }
            for (bad in listOf(
                source.replaceFirst("old(c.n)", "c.n"),
                source.replace("c.n = inc(a)", "c.n = inc(c.n)"),
                source.replace("return saved", "return inc(c.n)"),
            )) {
                path.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { checked() }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
        }
    }

    @Test fun anExitCanUseTheSamePremiseAtSeveralApplicationSteps() {
        val path = root.resolve("conditions").createDirectories().resolve("Nested.lym")
        val program = """
            package conditions
            import lym.core.*

            public class Cell(var n: Nat)

            public fun infer(x: Cell,y: Cell,z: Cell): Unit #nothrow #terminating
                #ensures { (x.n == 1 -> y.n == 2 -> x.n == 1 -> z.n == 3) -> y.n == 2 -> x.n == 1 -> z.n == 3 } {
                Unit.unit
            }
        """.trimIndent()
        CompilationSession().use { session ->
            path.writeText(program)
            val checked = session.check(listOf(path), listOf(root)).selectExport("conditions.infer")
            checked.owner.replay(checked.name)
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf(
                program.replace(" -> y.n == 2 -> x.n == 1 -> z.n == 3 }", " -> x.n == 1 -> z.n == 3 }"),
                program.replace("x.n == 1 -> z.n == 3)", "x.n == 2 -> z.n == 3)"),
                program.replace("x.n == 1 -> z.n == 3 }", "x.n == 1 -> y.n == 3 }"),
            )) {
                path.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(path), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
        }
    }

    @Test fun anEntryAndExitCanSelectDifferentCellsButCannotAssumeTheyAreApart() {
        val source = """
            package api
            import lym.core.*
            public class Cell(var n: Nat)
            public class Owner(var ref: Cell)
            public fun redirect(p: Owner,next: Cell,x: Nat): Unit #nothrow #terminating
                #ensures { old(p.ref).n == Nat.Succ(old(p.ref.n)) }
                #ensures { p.ref.n == x }
                #requires static { apart: sameRef(p.ref,next) == false } {
                val past = p.ref
                past.n = Nat.Succ(past.n)
                next.n = x
                p.ref = next
            }
        """.trimIndent()
        val path = file("library/api/Link.lym", source)
        CompilationSession().use { session ->
            fun checked() = session.check(listOf(path), listOf(root.resolve("library")))
            val entry = checked().selectExport("api.redirect")
            assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
            for (bad in listOf(
                source.replace("#requires static { apart: sameRef(p.ref,next) == false }", ""),
                source.replace("old(p.ref).n", "p.ref.n"),
                source.replace("p.ref.n == x", "old(p.ref).n == x"),
            )) {
                path.writeText(bad)
                assertContains(assertFailsWith<LogicDiagnostic> { checked() }.message.orEmpty(), "#ensures")
            }
        }
    }

    @Test fun theSavedArrayAndItsLengthHaveTheSameSourceBehindAPublicProperty() {
        val source = """
            package api
            import lym.core.*
            import lym.collections.array.*
            public inductive class Storage<A: Type>(n: Size,data: MutableArray<A,n>)
            public inductive class Image<A: Type>(n: Size,data: Array<A,n>)
            public class Container<A: Type>(private var backing: Storage<A>) {
                public ghost val store: Storage<A> = this.backing
                public fun touch(): Unit #nothrow #terminating
                    #ensures { Image<A>(this.store.n,this.store.data.snapshot()) == old(Image<A>(this.store.n,this.store.data.snapshot())) } {
                    val oldStore = this.backing
                    val xs = oldStore.data.snapshot()
                }
            }
        """.trimIndent()
        val path = file("library/api/Store.lym", source)
        CompilationSession().use { session ->
            fun checked() = session.check(listOf(path), listOf(root.resolve("library")))
            val entry = checked().selectExport("api.Container.touch")
            assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
            val swapped = source.replace("fun touch()", "fun touch(other: Storage<A>)")
                .replace("val oldStore = this.backing", "this.backing = other\n        val oldStore = this.backing")
            path.writeText(swapped)
            assertContains(assertFailsWith<LogicDiagnostic> { checked() }.message.orEmpty(), "no witnessed allocation")
            // Give the second array its own position. Reading it is now
            // justified, but it need not contain the original elements.
            path.writeText(swapped.replace("#ensures { Image",
                "#ensures { other.data.snapshot() == old(other.data.snapshot()) }\n        #ensures { Image"))
            assertContains(assertFailsWith<LogicDiagnostic> { checked() }.message.orEmpty(), "#ensures")
        }
    }

    @Test fun reflectsTheActualWorkerAndRetainsItsIdentityInAThinInterface() {
        val source = file("library/api/Worker.lym", """
            package api
            import lym.core.*
            import lym.program.computation.Computation
            import lym.program.linking.LinkedComputation
            public fun leave(v: Nat): Nat #nothrow = v
            public fun step(v: Nat): Nat #nothrow = Nat.Succ(v)
            public ghost fun entry(v: Nat): LinkedComputation<Unit,Nothing,Nat> #transparent = leave(v)
            public ghost fun other(v: Nat): LinkedComputation<Unit,Nothing,Nat> #transparent = step(v)
            public theorem reply(v: Nat): (entry(v).prepare)(0) == Computation.done<Unit,Nothing,Nat>(v) by proof { @exact(refl) }
        """.trimIndent())
        val archive = root.resolve("entries.lymi")
        val hash = CompilationSession().use { it.publish(listOf(source), listOf(root.resolve("library")), archive) }
        Files.delete(source)
        val authored = """
            package customer
            import api.*
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public ghost fun observed(v: Nat): LinkedComputation<Unit,Nothing,Nat> #transparent = leave(v)
            public theorem same(v: Nat): observed(v) == entry(v) by proof { @exact(refl) }
        """.trimIndent()
        val client = file("client/customer/Use.lymx", authored)
        fun check() = CompilationSession(listOf(LogicLibraryInput(archive, hash))).use {
            it.check(listOf(client), listOf(root.resolve("client")))
        }
        val theorem = check().selectExport("customer.same")
        assertEquals(emptySet(), theorem.owner.replayDependencies(theorem.name).axioms)
        client.writeText(authored.replace("= leave(v)", "= step(v)"))
        assertEquals(authored.lines().size, assertFailsWith<LogicDiagnostic> { check() }.span.start.line)
    }

    @Test fun linkedRootRetainsTheErasedPrefixAndOrderedPremisesInThePublishedComputation() {
        val provider = file("library/api/Checked.lym", """
            package api
            import lym.core.*
            import lym.program.computation.Computation
            import lym.program.linking.LinkedComputation
            public fun select<A: Type,k: Nat>(x: A, y: A, n: Nat): A #nothrow #terminating #reads {} #modifies {}
                #requires static { same: x == y }
                #requires static { index: n == k } = x
            public ghost fun entry<A: Type,k: Nat>(x: A, y: A, n: Nat, eq: x == y, slot: n == k):
                LinkedComputation<Unit,Nothing,A> #transparent =
                select<A,k>(n = n, y = y, x = x) using (index = slot, same = eq)
            public theorem reply<A: Type>(x: A, n: Nat):
                (entry<A,n>(x,x,n,eqRefl(x),eqRefl(n)).prepare)(0) == Computation.done<Unit,Nothing,A>(x) by proof {
                @exact(refl)
            }
        """.trimIndent())
        val archive = root.resolve("entries.lymlib")
        val sources = listOf(provider)
        val roots = listOf(root.resolve("library"))
        val hash = CompilationSession().use { session ->
            val selected = session.check(sources, roots).selectExport("api.select")
            assertEquals(emptySet(), selected.owner.linkedEffectAccessOf(selected.name).axioms)
            session.publish(sources, roots, archive)
        }
        Files.delete(provider)
        val client = file("client/customer/Use.lymx", """
            package customer
            import api.*
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public ghost fun selected(x: Nat,n: Nat): LinkedComputation<Unit,Nothing,Nat> #transparent =
                select<Nat,n>(x,x,n) using (same = eqRefl(x), index = eqRefl(n))
            public theorem sameCall(x: Nat,n: Nat): selected(x,n) == entry<Nat,n>(x,x,n,eqRefl(x),eqRefl(n)) by proof {
                @exact(refl)
            }
        """.trimIndent())
        fun check() = CompilationSession(listOf(LogicLibraryInput(archive, hash))).use {
            it.check(listOf(client), listOf(root.resolve("client")))
        }
        val claim = check().selectExport("customer.sameCall")
        assertEquals(emptySet(), claim.owner.replayDependencies(claim.name).axioms)
        val text = Files.readString(client)
        for ((operand, changed) in listOf(
            "select<Nat,n>(x,x,n)" to "select<Nat,n>(x,0,n)",
            "select<Nat,n>" to "select<Nat,0>",
            "index = eqRefl(n)" to "other = eqRefl(n)",
            "entry<Nat,n>(x,x,n,eqRefl(x),eqRefl(n))" to "entry<Nat,n>(0,0,n,eqRefl(0),eqRefl(n))",
        )) {
            client.writeText(text.replace(operand, changed))
            assertFailsWith<LogicDiagnostic>(changed) { check() }
        }
    }

    @Test fun linkedEntryRequiresTheActualObservedReceiversBeforeAcceptingAnOrderedPremise() {
        val provider = file("library/api/Move.lym", """
            package api
            import lym.core.*
            import lym.program.computation.*
            import lym.program.linking.LinkedComputation
            import lym.program.semantics.NominalSlot
            public class Box<A: Type>(var value: A)
            public fun move<A: Type>(dst: Box<A>,src: Box<A>,prior: A,next: A): A
                #nothrow #terminating #reads {dst.value,src.value} #modifies {dst.value}
                #requires static { before: dst.value == prior }
                #requires static { input: src.value == next } {
                dst.value = next
                return prior
            }
            public ghost fun location<A: Type>(b: Box<A>): NominalSlot<A> #transparent = b.value
            public ghost fun written<A: Type>(p: LinkedComputation<Unit,Nothing,A>,b: Box<A>,x: A,r: A): Prop #transparent =
                (p.prepare)(0) == Computation.perform<Unit,Nothing,Unit,A>(
                    HeapOp.writeField<Unit,location(b).Packet>(location(b).number,location(b).key,location(b).encode(x)),
                    { _: Unit -> Computation.done<Unit,Nothing,A>(r) })
            public fun previous<A: Type>(dst: Box<A>,src: Box<A>,a: A,b: A): A #total
                #requires static { before: dst.value == a }
                #requires static { input: src.value == b }
                #ensures { written<A>(move<A>(dst,src,a,b),dst,b,result) } by proof { @exact(refl) } = a
        """.trimIndent())
        val sources = listOf(provider)
        val roots = listOf(root.resolve("library"))
        val archive = root.resolve("move.lymlib")
        val hash = CompilationSession().use { session ->
            val selected = session.check(sources, roots).selectExport("api.move")
            assertEquals(emptySet(), selected.owner.linkedEffectAccessOf(selected.name).axioms)
            assertEquals(emptySet(), selected.owner.linkedEffectNormalExitsOf(selected.name).axioms)
            session.publish(sources, roots, archive)
        }
        Files.delete(provider)
        val text = """
            package customer
            import api.*
            import lym.core.*
            public fun witness<A: Type>(left: Box<A>,right: Box<A>,a: A,b: A): A #total
                #requires static { y: right.value == b }
                #requires static { x: left.value == a }
                #ensures { written<A>(move<A>(left,right,a,b) using (input = y, before = x),left,b,result) } by proof {
                    @exact(refl)
                } = a
        """.trimIndent()
        val path = file("client/customer/Witness.lym", text)
        fun check() = CompilationSession(listOf(LogicLibraryInput(archive, hash))).use {
            it.check(listOf(path), listOf(root.resolve("client")))
        }
        val claim = check().selectExport("customer.witness")
        assertEquals(emptySet(), claim.owner.replayDependencies(claim.name).axioms)
        for ((operand, replacement) in listOf(
            "move<A>(left,right,a,b)" to "move<A>(right,left,a,b)",
            "left,right,a,b" to "left,right,b,a",
            "left,right,a,b" to "left,right,a,b,a,b",
            "input = y" to "input = x",
            "left,b,result" to "right,b,result",
            "left,b,result" to "left,a,result",
        )) {
            path.writeText(text.replace(operand, replacement))
            assertFailsWith<LogicDiagnostic>(replacement) { check() }
        }
        path.writeText(text.replace("right.value == b", "b == b"))
        assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "no current observation")
    }

    @Test fun linkedRootDeploysItsCalleeBetweenTheGenericPrefixAndTheCheckedOperands() {
        val path = file("library/api/Notify.lym", """
            package api
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public class Meter(var count: Nat)
            private fun mark(m: Meter,n: Nat): Unit #nothrow #reads {} #modifies {m.count} { m.count = n }
            public fun send<A: Type,k: Nat>(m: Meter,x: A,n: Nat): A #nothrow #reads {} #modifies {m.count}
                #requires static { same: n == k } {
                mark(m,n)
                return x
            }
            public ghost fun entry<A: Type>(m: Meter,x: A,n: Nat): LinkedComputation<Unit,Nothing,A> #transparent =
                send<A,n>(m,x,n) using (same = eqRefl(n))
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(path), listOf(root.resolve("library"))) }.selectExport("api.send")
        assertEquals(emptySet(), entry.owner.linkedEffectAccessOf(entry.name).axioms)
        assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
    }

    @Test fun linkedCallsNeedEvidenceEvenWhenSourceCallsCanPerformARuntimeTest() {
        val text = """
            package api
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public fun restricted(x: Nat): Nat #throws RuntimeException #requires { zero: x == 0 } = x
            public ghost fun checked(x: Nat,valid: x == 0): LinkedComputation<Unit,Nothing,Nat> #transparent =
                restricted(x) using (zero = valid)
        """.trimIndent()
        val path = file("library/api/Test.lym", text)
        fun check() = CompilationSession().use { it.check(listOf(path), listOf(root.resolve("library"))) }
        check().selectExport("api.checked")
        path.writeText(text.replace("Unit,Nothing,Nat", "Unit,RuntimeException,Nat"))
        assertFailsWith<LogicDiagnostic> { check() }
        path.writeText(text.replace("restricted(x) using (zero = valid)", "restricted(1)"))
        assertFailsWith<LogicDiagnostic> { check() }
    }

    @Test fun linkedMethodKeepsItsReceiverAndInfersTheOwnerTypeBeforeCheckingThePremise() {
        val source = """
            package api
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public class Box<A: Type>(var value: A,var other: A) {
                public fun replace(x: A,n: Nat): A #nothrow #requires static { enabled: n == 1 }
                    #reads {} #modifies {this.value} #ensures { this.value == result }
                    #ensures { this.other == old(this.other) } {
                    this.value = x
                    return x
                }
            }
            public ghost fun update<A: Type>(b: Box<A>,x: A): LinkedComputation<Unit,Nothing,A> #transparent =
                b.replace(x,1) using (enabled = eqRefl(1))
            public theorem receiver(b: Box<Nat>, other: Box<Nat>, x: Nat):
                update(b,x) == update(b,x) by proof { @exact(refl) }
        """.trimIndent()
        val path = file("library/api/Box.lym", source)
        fun check() = CompilationSession().use { it.check(listOf(path), listOf(root.resolve("library"))) }
        val method = check().selectExport("api.Box.replace")
        assertEquals(emptySet(), method.owner.linkedEffectAccessOf(method.name).axioms)
        val posts = method.owner.linkedEffectFieldPostconditionsOf(method.name)
        assertEquals(2, posts.size)
        assertTrue(posts.all { it.axioms.isEmpty() })
        path.writeText(source.replace("== update(b,x)", "== update(other,x)"))
        assertFailsWith<LogicDiagnostic> { check() }
        path.writeText(source.replace("replace(x,1) using (enabled = eqRefl(1))", "replace(x,0)"))
        assertFailsWith<LogicDiagnostic> { check() }
    }

    @Test fun directLeafCallKeepsTheActualHeapPrefixAndRechecksTheOperand() {
        val sourceRoot = root.resolve("source")
        val source = """
            package readers
            import lym.core.*
            import lym.program.computation.Computation
            import lym.program.linking.LinkedComputation
            public class Cell(var value: Nat)
            public fun leaf(cell: Cell): Nat #nothrow = cell.value
            public fun caller(cell: Cell, other: Cell): Nat #nothrow = leaf(cell)
            public fun throughHandle(cell: Cell, other: Cell): Nat #nothrow {
                val handle: fun(Cell): Nat #nothrow = leaf
                return handle(cell)
            }
            public fun guarded(cell: Cell, other: Cell): Nat #nothrow {
                if (sameRef(cell,other)) { return 0 }
                return leaf(cell)
            }
            public ghost fun heldLeaf(cell: Cell): LinkedComputation<Unit,Nothing,Nat> #transparent = leaf(cell)
            public ghost fun heldCaller(cell: Cell, other: Cell): LinkedComputation<Unit,Nothing,Nat> #transparent = caller(cell,other)
            public theorem prefix(cell: Cell, other: Cell, size: Nat):
                (heldCaller(cell,other).prepare)(size) == Computation.bind<Unit,Nothing,Nat,Nat>(
                    (heldLeaf(cell).prepare)(size),{ v -> Computation.done<Unit,Nothing,Nat>(v) }) by proof { @exact(refl) }
        """.trimIndent()
        val provider = file("source/readers/Entry.lym", source)
        val declared = provider.functionNames()
        val caller = declared("readers.caller")
        val leaf = declared("readers.leaf")
        val archive = root.resolve("readers.lymlib")
        val snapshot = root.resolve("readers.snapshot")
        val (published, local) = CompilationSession().use { session ->
            val checked = session.check(listOf(provider), listOf(sourceRoot))
            val entry = assertNotNull(checked.effectExecutionEntry(caller.value))
            assertEquals(setOf(leaf), entry.sir.staticCalls)
            assertEquals(listOf(leaf), entry.executionTargets)
            assertNotNull(entry.targetOf(leaf))
            val guarded = assertNotNull(checked.effectExecutionEntry("readers.guarded"))
            assertEquals(setOf(leaf), guarded.sir.staticCalls)
            val handle = assertNotNull(checked.effectExecutionEntry("readers.throughHandle"))
            assertTrue(handle.sir.staticCalls.isEmpty())
            provider.writeText(source.replace("= caller(cell,other)", "= throughHandle(cell,other)"))
            val prefixLine = source.lines().indexOfFirst { it.startsWith("public theorem prefix") } + 1
            assertEquals(prefixLine, assertFailsWith<LogicDiagnostic> {
                session.check(listOf(provider), listOf(sourceRoot))
            }.span.start.line)
            provider.writeText(source)
            LogicLibraryInput(archive, session.publish(listOf(provider), listOf(sourceRoot), archive)) to
                LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(provider), listOf(sourceRoot), snapshot))
        }
        Files.delete(provider)
        val consumer = file("client/customer/Use.lymx", """
            package customer
            import readers.*
            import lym.core.*
            import lym.program.computation.Computation
            import lym.program.linking.LinkedComputation
            public theorem replay(cell: Cell, other: Cell, size: Nat):
                (heldCaller(cell,other).prepare)(size) == Computation.bind<Unit,Nothing,Nat,Nat>(
                    (heldLeaf(cell).prepare)(size),{ v -> Computation.done<Unit,Nothing,Nat>(v) }) by proof { @exact(prefix(cell,other,size)) }
        """.trimIndent())
        fun check(input: LogicLibraryInput) = CompilationSession(listOf(input)).use {
            it.check(listOf(consumer), listOf(root.resolve("client"))).selectExport("customer.replay")
        }
        for (input in listOf(published, local)) {
            val theorem = check(input)
            assertEquals(emptySet(), theorem.owner.replayDependencies(theorem.name).axioms)
        }

        val contents = PublishedLogicLibrary.read(local).contents
        val module = contents.modules.getValue("readers")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != caller) step else {
                val original = worker.sir
                val blocks = original.blocks.map { block ->
                    val end = block.end
                    if (end !is SirEffectTerminator.Invoke) block else {
                        block.copy(end = SirEffectTerminator.Invoke(end.target,
                            listOf(SirValue.Local(original.firstValueSlot + 1)), end.next))
                    }
                }
                step.copy(candidate = worker.copy(sir = SirEffectFunction(caller, original.parameterTypes,
                    original.returnType, blocks, staticCalls = original.staticCalls)))
            }
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("readers" to module.copy(steps = changed))))
        val bad = Files.write(root.resolve("changed-argument.snapshot"), bytes)
        assertContains(assertFailsWith<LogicInputError> {
            check(LogicLibraryInput.localSnapshot(bad, ArtifactIdentity.content(bytes).hex))
        }.message.orEmpty(), "call changes authored argument 1")
    }

    @Test fun physicalSlotUsesThePublishedFieldKeyAndPayload() {
        val provider = file("library/api/Cell.lym", """
            package api
            import lym.program.semantics.NominalSlot
            public class Cell(var value: Nat,var other: Nat)
            public ghost fun observe(c: Cell): NominalSlot<Nat> #transparent = c.value
            public theorem payload(c: Cell,x: Nat): observe(c).decode(observe(c).encode(x)) == x by proof { @exact(refl) }
        """.trimIndent())
        val artifact = root.resolve("slots.lymi")
        val hash = CompilationSession().use { it.publish(listOf(provider), listOf(root.resolve("library")), artifact) }
        Files.delete(provider)
        val text = """
            package client
            import api.*
            import lym.program.semantics.NominalSlot
            public ghost fun field(c: Cell): NominalSlot<Nat> #transparent = c.value
            public theorem sameKey(c: Cell): field(c).key == observe(c).key by proof { @exact(refl) }
        """.trimIndent()
        val client = file("customer/client/Slot.lymx", text)
        fun checkClient() = CompilationSession(listOf(LogicLibraryInput(artifact, hash))).use {
            it.check(listOf(client), listOf(root.resolve("customer")))
        }
        val proof = checkClient().selectExport("client.sameKey")
        assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
        client.writeText(text.replace("= c.value", "= c.other"))
        val error = assertFailsWith<LogicDiagnostic> { checkClient() }
        assertEquals(text.lines().size, error.span.start.line)
    }

    @Test fun certifiesTheActualConstructorLayoutAndPublishesTheFactWithoutSource() {
        val source = """
            package api
            import lym.core.*
            import lym.program.computation.*
            import lym.program.heap.*
            import lym.program.linking.*
            import lym.program.places.*
            import lym.program.semantics.*
            public type Description() = ObjectDescription.{0,0}
            public class Cell(var value: Nat,var spare: Nat)
            public fun make(value: Nat): Cell #nothrow = Cell(value,0)
            public ghost fun entry(value: Nat): LinkedComputation<Unit,Nothing,Cell> #transparent = make(value)
            private ghost fun allocated<T: Type>(origin: AllocationOrigin<T>,fallback: Description()): Description() #transparent =
                when (origin) {
                    case AllocationOrigin.plain(_) => fallback
                    case AllocationOrigin.nominal(d) => d
                }
            private ghost fun requested<T: Type>(op: HeapOp<Unit,T>,fallback: Description()): Description() #transparent =
                when (op) {
                    case HeapOp.allocate(X,origin,initial) => allocated<X>(origin,fallback)
                    case _ => fallback
                }
            public ghost fun description(value: Nat,fallback: Description()): Description() #transparent =
                Computation.rec.{0,2}(Unit,Nothing,{ T: Type,_: Computation<Unit,Nothing,T> -> Description() },
                    { _,_ -> fallback },{ T,X,op,_,_ -> requested<T>(op,fallback) },{ _,_,_,_ -> fallback },
                    { _,_,_,first,_,_ -> first },{ _,_ -> fallback },{ _,_,first,_,_ -> first },Cell,(entry(value).prepare)(0))
            private ghost fun known(d: Description()): SeparatedObjectFieldLayout<d>
                #requires static { layout : SeparatedObjectFieldLayout<d> } = layout
            public ghost fun certify(value: Nat,d: Description()): SeparatedObjectFieldLayout<description(value,d)> =
                known(description(value,d))
        """.trimIndent()
        val provider = file("library/api/Cell.lym", source)
        val library = root.resolve("library")
        val archive = root.resolve("cell.lymi")
        val hash = CompilationSession().use { it.publish(listOf(provider), listOf(library), archive) }
        provider.writeText(source.replace("known(description(value,d))", "known(d)"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(provider), listOf(library)) }
        }
        assertContains(rejected.message.orEmpty(), "missing static evidence for precondition 'layout'")
        Files.delete(provider)
        val client = file("customer/customer/Layout.lymx", """
            package customer
            import api.*
            import lym.program.heap.*
            private ghost fun known(d: Description()): SeparatedObjectFieldLayout<d>
                #requires static { layout : SeparatedObjectFieldLayout<d> } = layout
            public theorem useCert(value: Nat,d: Description()): SeparatedObjectFieldLayout<description(value,d)> by proof {
                @exact(certify(value,d))
            }
            public theorem recover(value: Nat,d: Description()): SeparatedObjectFieldLayout<description(value,d)> by proof {
                @exact(known(description(value,d)))
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(LogicLibraryInput(archive, hash))).use {
            it.check(listOf(client), listOf(root.resolve("customer")))
        }
        for (export in listOf("customer.useCert", "customer.recover")) {
            val proof = checked.selectExport(export)
            assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
        }
    }

    @Test fun ordinaryStaticFieldPremisesUseTheCurrentValueFromThePublishedReceiver() {
        val provider = file("library/api/Box.lym", """
            package api
            public class Box<A: Type>(var value: A)
            public fun admit<A: Type>(box: Box<A>, expected: A): A #total
                #requires static { coherent: box.value == expected } = expected
            public fun relay<A: Type>(box: Box<A>, expected: A): A #total
                #requires static { coherent: box.value == expected } = admit<A>(box,expected)
        """.trimIndent())
        val artifact = root.resolve("boxes.lymi")
        val hash = CompilationSession().use { it.publish(listOf(provider), listOf(root.resolve("library")), artifact) }
        Files.delete(provider)
        val authored = """
            package use
            import api.*
            import lym.core.*
            public fun publish<A: Type>(box: Box<A>, other: Box<A>, a: A, b: A): A #nothrow
                #reads {} #modifies { box.value } {
                box.value = a
                admit<A>(box,a)
                box.value = b
                return relay<A>(box,b)
            }
            public fun install<A: Type>(box: Box<Option<A>>, a: A): Option<A> #nothrow {
                box.value = Option.some<A>(a)
                return relay<Option<A>>(box,Option.some<A>(a))
            }
        """.trimIndent()
        val client = file("customer/use/Publish.lym", authored)
        fun checkClient() = CompilationSession(listOf(LogicLibraryInput(artifact, hash))).use {
            it.check(listOf(client), listOf(root.resolve("customer")))
        }
        assertEquals(emptySet(), checkClient().selectExport("use.publish").let { it.owner.replayDependencies(it.name).axioms })
        for (replacement in listOf("relay<A>(box,a)", "relay<A>(other,b)")) {
            client.writeText(authored.replace("relay<A>(box,b)", replacement))
            val failure = assertFailsWith<LogicDiagnostic> { checkClient() }
            assertContains(failure.message.orEmpty(), "relay")
        }
        client.writeText(authored.replace("(box,Option.some<A>(a))", "(box,Option.none<A>)"))
        assertContains(assertFailsWith<LogicDiagnostic> { checkClient() }.message.orEmpty(), "relay")
    }

    @Test fun aMatchedFieldReadSuppliesTheCurrentObservationToAnEffectfulCall() {
        val providerRoot = root.resolve("library")
        val provider = file("library/api/Link.lym", """
            package api
            import lym.core.*
            public class Link(var next: Option<Link>)
            public fun admit(x: Link,y: Link): Bool #nothrow
                #requires static { adjacent : x.next == Option.some<Link>(y) }
                #reads {} #modifies {} = true
        """.trimIndent())
        val archive = root.resolve("links.lymi")
        val digest = CompilationSession().use { it.publish(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)

        val source = """
            package use
            import lym.core.*
            import api.*
            public fun actual(x: Link,other: Link): Bool #nothrow #reads {x.next} {
                val next = x.next
                when (next) {
                    case Option.none => { return false }
                    case Option.some(y) => { return admit(x,y) }
                }
            }
        """.trimIndent()
        val clientRoot = root.resolve("customer")
        val client = file("customer/use/Call.lym", source)
        CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { compiler ->
            fun checkClient() = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.actual")
            val accepted = checkClient()
            val body = assertNotNull(accepted.owner.effectProgramOf(accepted.name))
            assertEquals(1, effectTerminators(body.blocks).count { it is SirEffectTerminator.ReadField })
            assertEquals(emptySet(), accepted.owner.replayDependencies(accepted.name).axioms)

            for (replacement in listOf("admit(other,y)", "admit(x,other)", "{ x.next = Option.none<Link>; admit(x,y) }")) {
                client.writeText(source.replace("admit(x,y)", replacement))
                val rejected = assertFailsWith<LogicDiagnostic> { checkClient() }
                assertContains(rejected.message.orEmpty(), "precondition 'adjacent'")
            }
        }
    }

    @Test fun preservesAnExistingFieldAcrossASeparateAllocation() {
        val program = """
            package api
            import lym.core.*
            import lym.logic.And
            public class Cell(val tag: Nat, var value: Nat)
            private inductive class Model(value: Nat): Type

            public fun observe(cell: Cell): Nat
                #ensures {And<cell.value == result, cell.value == old(cell.value)>} {
                check {true == true} by proof {
                    @exact({
                        val cell = Model(10)
                        val localProof: Eq<Nat, cell.value, 10> = eqRefl(10)
                        eqRefl(true)
                    })
                }
                val fresh = Cell(10, 99)
                return cell.value
            }
        """.trimIndent()
        val source = file("provider/api/Cell.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checkSource().selectExport("api.observe")
        val proofs = entry.owner.replayDependencies(entry.name)
        assertContains(proofs.certificates.keys, entry.name.child("\$heapPost\$0"))
        assertEquals(emptySet(), proofs.axioms)

        source.writeText(program.replace("return cell.value", "cell.value = 99\n    return cell.value"))
        val error = assertFailsWith<LogicDiagnostic> { checkSource() }
        assertContains(error.message.orEmpty(), "could not establish #ensures")
        assertEquals(program.lines().indexOfFirst { "old(cell.value)" in it } + 1, error.span.start.line)
    }

    @Test fun preservesAnObservedFieldAcrossADistinctKeyOnAPossibleAlias() {
        val program = """
            package api
            import lym.logic.And
            public class Cell(var value: Nat,var spare: Nat)
            public fun keep(cell: Cell,other: Cell,value: Nat): Nat #nothrow
                #ensures {cell.value == result && cell.value == old(cell.value)} {
                val saved = cell.value
                other.spare = value
                return saved
            }
        """.trimIndent()
        val source = file("provider/api/Cell.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checkSource().selectExport("api.keep")
        val proof = entry.owner.replayDependencies(entry.name)
        assertContains(proof.certificates.keys, entry.name.child("\$heapPost\$0"))
        assertEquals(emptySet(), proof.axioms)

        source.writeText(program.replace("other.spare = value", "other.value = value"))
        val failure = assertFailsWith<LogicDiagnostic> { checkSource() }
        assertContains(failure.message.orEmpty(), "could not establish #ensures")
    }

    @Test fun cleanupPostconditionsUseTheActualPendingExitAndTheCleanedHeap() {
        val text = """
            package api
            public class Signal(): RuntimeException("cleanup")
            public class Cell(var value: Nat, var spare: Nat)
            public fun setCleaned(cell: Cell, issue: Signal, n: Nat, alternate: Nat, fail: Bool): Nat #nothrow
                #ensures {cell.value == result}
                #ensures {cell.spare == old(cell.spare)} =
                try {
                    try {
                        if (fail) { throw issue }
                        n
                    } finally {
                        cell.value = n
                        fail
                    }
                } catch { case caught: Signal => n }
            public fun replaceExit(cell: Cell, issue: Signal, n: Nat): Nat #nothrow
                #ensures {cell.value == result} =
                try {
                    try { false } finally {
                        cell.value = n
                        throw issue
                    }
                } catch { case caught: Signal => n }
        """.trimIndent()
        val source = file("provider/api/Cleanup.lym", text)
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("cleanup-post.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }

        source.writeText(text.replaceFirst("cell.value = n", "cell.value = alternate"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(rejected.message.orEmpty(), "no established nominal field observation matches this normal exit")
        Files.delete(source)

        val client = file("consumer/use/Cleanup.lymx", """
            package use
            public import api.setCleaned
            public import api.replaceExit
        """.trimIndent())
        val restored = check(client, LogicLibraryInput.localSnapshot(archive, digest))
        for ((name, count) in listOf("setCleaned" to 2, "replaceExit" to 1)) {
            val selected = restored.selectExport("use.$name")
            val replay = selected.owner.replayDependencies(selected.name)
            repeat(count) { index -> assertContains(replay.certificates.keys, selected.name.child("\$ensures\$$index")) }
            assertEquals(emptySet(), replay.axioms)
        }
    }

    @Test fun cleanupComposesTheActualResultAndPreservationProofsOfLinkedCalls() {
        val text = """
            package api
            import lym.logic.And
            public class Cell(var value: Nat, var spare: Nat)
            private fun put(cell: Cell, n: Nat): Nat #nothrow #ensures {cell.value == result && result == n} {
                cell.value = n
                return n
            }
            private fun log(cell: Cell, n: Nat): Nat #nothrow #ensures {cell.value == old(cell.value) && cell.spare == n} {
                cell.spare = n
                return n
            }
            public fun setAndLog(cell: Cell, n: Nat, alternate: Nat): Nat #ensures {cell.value == result && result == n} =
                try { put(cell,n) } finally { log(cell,n) }
        """.trimIndent()
        val source = file("provider/api/LinkedCleanup.lym", text)
        val providerRoot = root.resolve("provider")
        val archive = root.resolve("linked-cleanup-post.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        source.writeText(text.replace("finally { log(cell,n) }", "finally { put(cell,alternate) }"))
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(failure.message.orEmpty(), "could not establish #ensures")
        Files.delete(source)

        val client = file("consumer/use/LinkedCleanup.lymx", "package use\npublic import api.setAndLog")
        val restored = check(client, input).selectExport("use.setAndLog")
        val replay = restored.owner.replayDependencies(restored.name)
        assertContains(replay.certificates.keys, restored.name.child("\$heapPost\$0"))
        assertEquals(emptySet(), replay.axioms)
    }

    @Test fun replaysBothFieldClaimsAgainstThePublishedWorker() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Caught.lym", worker)
        val declared = source.functionNames()
        val archive = root.resolve("caught.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(original).contents
        val provider = contents.modules.getValue("api")
        val caught = provider.steps.single { it.candidate.replayName == declared("api.setCaught") }
        val work = assertIs<DeclarationCandidate.EffectProgram>(caught.candidate)
        val (returned, preserved) = work.postconditions.map { assertIs<SirFieldPost>(it) }
        assertEquals(SirFieldPostKind.RESULT, returned.kind)
        assertEquals(SirFieldPostKind.OLD, preserved.kind)
        val proofs = assertNotNull(caught.effectProofs)
        assertEquals(2, proofs.postconditions.size)
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.setCaught")
        val restored = check(client, original).selectExport("use.setCaught")
        restored.owner.replay(restored.name)
        assertEquals(emptySet(), restored.owner.axiomsOf(restored.name))

        fun assertRejected(fileName: String, replacement: ModuleReplayStep) {
            val steps = provider.steps.map { if (it === caught) replacement else it }
            val changed = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to provider.copy(steps = steps))))
            val wrongArchive = root.resolve(fileName)
            Files.write(wrongArchive, changed)
            val rejected = assertFailsWith<LogicInputError> {
                check(client, LogicLibraryInput.localSnapshot(wrongArchive, ArtifactIdentity.content(changed).hex))
            }.message.orEmpty()
            assertContains(rejected, "could not establish #ensures")
            assertContains(rejected, "type mismatch")
        }
        val changedClaim = work.copy(postconditions = listOf(returned, preserved.copy(kind = SirFieldPostKind.RESULT)))
        assertRejected("wrong-post.lymlib", caught.copy(candidate = changedClaim))

        val otherProof = proofs.postconditions.first()
        val substituted = EffectProofs(proofs.normalExits, proofs.dataAccess, listOf(otherProof, otherProof))
        assertRejected("wrong-proof.lymlib", caught.copy(effectProofs = substituted))
    }

    @Test fun rejectsAnIncorrectReturnAndAnUnpreservedFieldAtTheirOwnClauses() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Caught.lym", worker.replace("=> cell.value", "=> 0"))
        fun diagnostic() = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        fun clauseLine(field: String) = worker.lines().indexOfFirst { "#ensures {cell.$field" in it } + 1

        val wrongResult = diagnostic()
        assertContains(wrongResult.message.orEmpty(), "could not establish #ensures")
        assertEquals(clauseLine("value"), wrongResult.span.start.line)

        source.writeText(worker.replace("#modifies {cell.value}", "#modifies {cell.value, cell.spare}")
            .replace("cell.value = 37", "cell.spare = 0\n                cell.value = 37"))
        val wrongOld = diagnostic()
        assertContains(wrongOld.message.orEmpty(), "could not establish #ensures")
        assertEquals(clauseLine("spare"), wrongOld.span.start.line)
    }

    @Test fun replaysFieldClaimsFromTheActualBoundMethod() {
        val source = file("provider/api/Cell.lym", """
            package api
            public class Cell(var value: Nat,var spare: Nat) {
                public fun put(n: Nat): Nat #nothrow #reads {} #modifies {this.value}
                    #ensures {this.value == result}
                    #ensures {this.spare == old(this.spare)} {
                    this.value = n
                    return n
                }
                public fun putOrRaise(n: Nat,issue: RuntimeException,fail: Bool): Nat #ensures {this.value == result} {
                    this.value = n
                    if (fail) { throw issue }
                    return n
                }
            }
        """.trimIndent())
        val archive = root.resolve("cell.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive) }
        Files.delete(source)

        val caller = """
            package use
            import api.Cell
            public fun forward(cell: Cell,other: Cell,n: Nat): Nat
                #ensures {cell.value == result}
                #ensures {cell.spare == old(cell.spare)} {
                val first = cell.put
                val second = other.put
                val saved = first
                val written = saved(n)
                return cell.value
            }
            public fun recover(cell: Cell,issue: RuntimeException,n: Nat,fail: Bool): Nat #ensures {cell.value == result} {
                return try {
                    val save = cell.putOrRaise
                    save(n,issue,fail)
                } catch { case caught: RuntimeException => cell.value }
            }
        """.trimIndent()
        val client = file("consumer/use/Forward.lym", caller)
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val callerArchive = root.resolve("forward.lymlib")
        val callerDigest = CompilationSession(listOf(input)).use {
            it.writeLocalBuildSnapshot(listOf(client), listOf(root.resolve("consumer")), callerArchive)
        }

        val changedReceiver = caller.replace("val saved = first", "val saved = second")
            .replace("return cell.value", "return written")
        val changedOld = caller.replace("val written = saved(n)", "cell.spare = 0\n    val written = saved(n)")
        for ((changed, detail) in listOf(
            changedReceiver to "without a checked postcondition for this actual field",
            caller.replace("return cell.value", "return 0") to "no established nominal field observation matches this normal exit",
            changedOld to "no established nominal field observation matches this normal exit",
        )) {
            client.writeText(changed)
            val failure = assertFailsWith<LogicDiagnostic> { check(client, input) }
            assertContains(failure.message.orEmpty(), detail)
        }

        Files.delete(client)
        val consumer = file("consumer/verify/Entry.lymx", """
            package verify
            public import use.forward
            public import use.recover
        """.trimIndent())
        val replay = check(consumer, LogicLibraryInput.localSnapshot(callerArchive, callerDigest))
        val restored = replay.selectExport("verify.forward")
        restored.owner.replay(restored.name)
        assertEquals(emptySet(), restored.owner.axiomsOf(restored.name))
        val linked = restored.owner.linkedEffectFieldPostconditionsOf(restored.name)
        assertEquals(listOf(SirFieldPostKind.RESULT, SirFieldPostKind.OLD), linked.map { it.claim.kind })
        for (claim in linked) {
            assertEquals(emptySet(), claim.axioms)
            assertContains(termDependencies(claim.proof, null), preludeName("lym.program.semantics.callable.linkedFactorySelectionsAtCode"))
        }
        val recover = replay.selectExport("verify.recover")
        assertEquals(emptySet(), recover.owner.linkedEffectFieldPostconditionsOf(recover.name).single().axioms)
    }

    @Test fun deploysNamedFieldClaimsWithStaticEvidenceAndBoundDependencies() {
        val source = file("provider/api/Cell.lym", """
            package api
            public class Cell(var value: Nat,var spare: Nat) {
                public fun put(n: Nat): Nat #ensures {this.value == result} #ensures {this.spare == old(this.spare)} {
                    this.value = n
                    return n
                }
            }
            public fun inspect(cell: Cell,n: Nat): Nat #requires static { valid: n == 7 }
                #ensures {cell.value == result}
                #ensures {cell.value == old(cell.value)}
                #ensures {cell.spare == old(cell.spare)} { return cell.value }
            public fun bridge(cell: Cell,n: Nat): Nat #ensures {cell.value == result} #ensures {cell.spare == old(cell.spare)} {
                val save = cell.put
                return save(n)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val archive = root.resolve("cell.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive) }
        Files.delete(source)

        val caller = """
            package use
            import api.Cell
            import api.inspect
            import api.bridge
            public fun relay(cell: Cell,other: Cell,n: Nat): Nat #requires static { valid: n == 7 }
                #ensures {cell.value == result} #ensures {cell.spare == old(cell.spare)} {
                val local = cell.put
                val read = inspect(cell,n) using (valid = valid)
                return bridge(cell,read)
            }
            public fun preserve(cell: Cell,n: Nat): Nat #requires static { valid: n == 7 }
                #ensures {cell.value == old(cell.value)} {
                return inspect(cell,n) using (valid = valid)
            }
        """.trimIndent()
        val client = file("consumer/use/Relay.lym", caller)
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val callerArchive = root.resolve("relay.lymlib")
        val callerDigest = CompilationSession(listOf(input)).use {
            it.writeLocalBuildSnapshot(listOf(client), listOf(root.resolve("consumer")), callerArchive)
        }
        client.writeText(caller.replace("return bridge(cell,read)", "return bridge(other,read)"))
        val failure = assertFailsWith<LogicDiagnostic> { check(client, input) }
        assertContains(failure.message.orEmpty(), "call to '${declared("api.bridge")}' without a checked postcondition for this actual field")

        Files.delete(client)
        val consumer = file("consumer/verify/Entry.lymx", """
            package verify
            public import use.relay
            public import use.preserve
        """.trimIndent())
        val published = LogicLibraryInput.localSnapshot(callerArchive, callerDigest)
        val replay = check(consumer, published)
        val relay = replay.selectExport("verify.relay")
        val posts = relay.owner.linkedEffectFieldPostconditionsOf(relay.name)
        assertEquals(listOf(SirFieldPostKind.RESULT, SirFieldPostKind.OLD), posts.map { it.claim.kind })
        for ((index, post) in posts.withIndex()) {
            assertEquals(emptySet(), post.axioms)
            val dependencies = termDependencies(post.proof, null)
            assertContains(dependencies, preludeName("lym.program.linking.entryExitInstallLinkedName"))
            assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedFactorySelectionsAtCode"))
            assertContains(dependencies, declared("api.bridge").child("\$ensures\$$index"))
        }
        val preserve = replay.selectExport("verify.preserve")
        val old = preserve.owner.linkedEffectFieldPostconditionsOf(preserve.name).single()
        assertEquals(emptySet(), old.axioms)
        assertContains(termDependencies(old.proof, null), declared("api.inspect").child("\$ensures\$1"))

        val contents = PublishedLogicLibrary.read(published).contents
        val provider = contents.modules.getValue("api")
        val withoutOld = provider.steps.map { step ->
            if (step.candidate.replayName != declared("api.inspect")) step else {
                val work = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val proofs = assertNotNull(step.effectProofs)
                step.copy(candidate = work.copy(postconditions = work.postconditions.filterIndexed { index, _ -> index != 1 }),
                    effectProofs = EffectProofs(proofs.normalExits, proofs.dataAccess,
                        proofs.postconditions.filterIndexed { index, _ -> index != 1 }))
            }
        }
        val modified = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to provider.copy(steps = withoutOld))))
        val revised = root.resolve("missing-old.lymlib")
        Files.write(revised, modified)
        val rejected = assertFailsWith<LogicInputError> { check(consumer, LogicLibraryInput.localSnapshot(revised, ArtifactIdentity.content(modified).hex)) }
        assertContains(rejected.message.orEmpty(), "could not establish #ensures")
    }

    private fun check(client: Path, input: LogicLibraryInput) = CompilationSession(listOf(input)).use {
        it.check(listOf(client), listOf(root.resolve("consumer")))
    }

    private fun file(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text)
    }

    private val worker = """
        package api
        public class Cell(var value: Nat,var spare: Nat)
        public class Failure(): Exception("caught")

        public fun setCaught(cell: Cell,issue: Failure,fail: Bool): Nat #nothrow
            #reads {cell.value} #modifies {cell.value}
            #ensures {cell.value == result}
            #ensures {cell.spare == old(cell.spare)} {
            val observed = try {
                if (fail) {
                    cell.value = 37
                    throw issue
                }
                cell.value = 73
                cell.value
            } catch { case caught: Failure => cell.value }
            return observed
        }
    """.trimIndent()
}
