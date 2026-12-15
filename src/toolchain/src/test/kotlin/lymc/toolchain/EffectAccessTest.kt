package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.signature.preludeName
import lymc.sir.SirAccessPath
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTargets
import lymc.sir.effectTerminators
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class EffectAccessTest {
    @TempDir lateinit var root: Path

    @Test fun accessOfPeersUsesTheRegisteredOrderAndAllActualArguments() {
        for ((path, pkg, entries) in listOf(
            Triple("fixtures/proofs/worker-evidence/relay/nested/Relay.lym", "nested", listOf("left")),
            Triple("fixtures/program-contracts/surface/MeasuredHeapPeers.lym", "ranked", listOf("left", "right")),
        )) {
            val source = file("provider/$pkg/Group.lym", testResource(path).readText())
            val snapshot = root.resolve("$pkg.snapshot")
            val digest = CompilationSession().use { session ->
                session.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), snapshot)
            }
            Files.delete(source)
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
                val checked = session.checkLibraryFor("$pkg.left")
                for (member in entries) {
                    val entry = checked.selectExport("$pkg.$member")
                    val access = entry.owner.linkedEffectAccessOf(entry.name)
                    assertTrue(access.axioms.isEmpty())
                    assertContains(termDependencies(access.proof, null), entry.name.child("\$dataAccess"))
                    assertTrue(entry.owner.linkedEffectNormalExitsOf(entry.name).axioms.isEmpty())
                }
            }
        }
    }

    @Test fun aRegisteredAccessLawAcceptsEachSourceArgumentAndItsProof() {
        val fixture = testResource("fixtures/proofs/worker-evidence/relations/nested/Route.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = checked.selectExport("nested.walk")
        val access = entry.owner.linkedEffectAccessOf(entry.name)
        assertTrue(access.axioms.isEmpty())
        assertContains(termDependencies(access.proof, null), entry.name.child("\$dataAccess"))
        assertTrue(entry.owner.linkedEffectNormalExitsOf(entry.name).axioms.isEmpty())
    }

    @Test fun groupAccessBindsNoPacketForANullaryWorkerAndFreezesSelectorsAfterValues() {
        val source = file("provider/api/Group.lym", """
            package api
            public class Cell(var value: Nat)
            public class Head(var next: Cell, var value: Nat)
            mutual {
                public fun empty(): Nat #terminating #nothrow #decreases { 0 }
                    #reads {} #modifies {} = 0
                public fun set(head: Head, value: Nat): Nat #terminating #nothrow #decreases { value }
                    #reads { head.next } #modifies { head.value, head.next.value } {
                    head.value = value
                    return value
                }
            }
        """.trimIndent())
        val snapshot = root.resolve("group.snapshot")
        val digest = CompilationSession().use { session ->
            val providers = listOf(root.resolve("provider"))
            val simple = source.readText()
            session.check(listOf(source), providers)
            // The frozen selector supplies a location for the actual nested receiver.
            val nested = simple.replace("head.value = value", "head.next.value = value")
            source.writeText(nested)
            val pin = session.writeLocalBuildSnapshot(listOf(source), providers, snapshot)
            source.writeText(nested.replace("head.value, head.next.value", "head.value"))
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), providers) }
            assertContains(missing.message.orEmpty(), "no witnessed allocation")
            pin
        }
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
            val checked = session.checkLibraryFor("api.empty")
            for (method in listOf("api.empty", "api.set")) {
                val entry = checked.selectExport(method)
                val access = entry.owner.linkedEffectAccessOf(entry.name)
                assertTrue(access.axioms.isEmpty())
                assertContains(termDependencies(access.proof, null), entry.name.child("\$dataAccess"))
            }
        }
    }

    @Test fun projectedEffectChecksEveryEntryPathAndBothExitKinds() {
        val src = root.resolve("bounds").createDirectories().resolve("Library.lym")
        val source = Files.readString(testResource("fixtures/program-contracts/surface/EffectBounds.lym"))
        val snapshot = root.resolve("bounds.snapshot")
        CompilationSession().use { session ->
            src.writeText(source)
            val digest = session.writeLocalBuildSnapshot(listOf(src), listOf(root), snapshot)
            Files.delete(src)
            val valid = LogicLibraryInput.localSnapshot(snapshot, digest)
            CompilationSession(listOf(valid)).use { restored ->
                restored.checkLibraryFor("bounds.transferCell")
                val module = PublishedLogicLibrary.read(valid).contents.modules.getValue("bounds")
                fun policy(name: String): SirDeclaredAccess {
                    val function = module.functionName("bounds.$name")
                    val step = module.steps.single { it.candidate.replayName == function }
                    return assertNotNull(assertIs<DeclarationCandidate.EffectProgram>(step.candidate).access)
                }
                val manual = policy("same")
                val selected = policy("transferCell")
                assertEquals(manual.reads, selected.reads)
                assertEquals(manual.modifies, selected.modifies)
                assertEquals(emptyList(), policy("nothing").reads)
                assertEquals(emptyList(), policy("nothing").modifies)
                assertNull(policy("observe").reads)
                assertEquals(emptyList(), policy("observe").modifies)
            }
            for (bad in listOf(
                source.replaceFirst("c.right = n", "c.left = n"),
                source.replaceFirst("val n = c.left", "val n = c.right"),
                source.replace("c.right = 5", "c.left = 5"),
                source.replace("editEffect([c])", "readEffect([c])"),
                source.replace("editEffect([c])", "editEffect(footprintDifference([c],[c.right]))"),
                source.replace("transfer([c.left],[c.right])", "transfer([c.missing],[c.right])"),
                source.replace("readEffect(a),transfer(a,b)", "readEffect(b),transfer(a,b)"),
            )) {
                src.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(src), listOf(root)) }
            }
        }
    }

    @Test fun combinedEffectsResolveIndexedPlacesInTheSameFrozenRecord() {
        val source = """
            package slots
            import lym.collections.array.*
            import lym.program.semantics.*

            public inductive class Buffers(xs: MutableArray<Nat,3>,ys: MutableArray<Nat,3>)
            public class Container(var store: Buffers)
            public fun set(box: Container,i: Index<3>,x: Nat): Unit #nothrow
                #effects(joinEffects(readEffect([box.store]),editEffect([box.store.xs[i]]))) {
                box.store.xs.setIndexed(i,x)
            }
            public fun use(box: Container,i: Index<3>,x: Nat): Unit #nothrow
                #effects(Effect([box.store,box.store.xs[0..<3]],[box.store.xs[0..<3]])) {
                set(box,i,x)
            }
        """.trimIndent()
        val src = file("slots/Set.lym", source)
        CompilationSession().use { session ->
            fun checkSource() = session.check(listOf(src), listOf(root))
            checkSource()
            for (bad in listOf(
                source.replace("xs[0..<3]", "ys[0..<3]"),
                source.replace("[box.store,box.store.xs", "[box.store.xs"),
                source.replace("xs[0..<3]", "xs[0..<2]"),
            )) {
                src.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { checkSource() }
            }
        }
    }

    @Test fun theArraySelectedFromAFrozenRecordRetainsItsAddressAtCallbackBinding() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Apply.lym", """
            package api
            import lym.collections.array.*
            public inductive class Buffers(xs: MutableArray<Nat,3>,ys: MutableArray<Nat,3>)
            public inductive class Bundle(b: Buffers)
            public class Container(var store: Bundle)
            public fun apply(box: Container,i: Index<3>,x: Nat,
                action: (fun(p: Container,j: Index<3>,n: Nat): Unit #nothrow
                    #reads {p.store,p.store.b.xs[j]} #modifies {p.store.b.xs[j]})): Unit
                #nothrow #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]} { action(box,i,x) }
        """.trimIndent())
        val api = root.resolve("api.lymi")
        val issued = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), api) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = """
            package client
            import api.*
            import lym.collections.array.*
            public fun set(box: Container,i: Index<3>,x: Nat): Unit #nothrow
                #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]} {
                box.store.b.xs.setIndexed(i,x)
            }
            public fun use(box: Container,i: Index<3>,x: Nat): Unit #nothrow
                #reads {box.store,box.store.b.xs[0..<3]} #modifies {box.store.b.xs[0..<3]} { apply(box,i,x,set) }
        """.trimIndent()
        val client = file("client/client/Use.lym", source)
        CompilationSession(listOf(LogicLibraryInput(api, issued.sha256))).use { session ->
            fun checkSource() = session.check(listOf(client), listOf(clientRoot))
            assertNotNull(checkSource().selectExport("client.use"))
            for (bad in listOf(
                source.replaceBefore("public fun use", source.substringBefore("public fun use").replace("b.xs", "b.ys")),
                source.replace("b.xs[0..<3]", "b.ys[0..<3]"),
                source.replace("box.store,box.store.b.xs[i]", "box.store.b.xs[i]"),
            )) {
                client.writeText(bad)
                assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#modifies")
            }
            client.writeText(source.replace("[0..<3]", "[0..<4]"))
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "range")
        }
    }

    @Test fun replacingTheRecordCannotRetargetTheFrozenArray() {
        val source = """
            package api
            import lym.collections.array.*
            public inductive class Storage<A: Type>(n: Size,data: MutableArray<A,n>)
            public inductive class Image<A: Type>(n: Size,data: Array<A,n>)
            public class Container<A: Type>(private var backing: Storage<A>) {
                public ghost val store: Storage<A> = this.backing
                public fun touch(): Unit #nothrow #terminating #reads {this.store,this.store.data} #modifies {}
                    #ensures { Image<A>(this.store.n,this.store.data.snapshot()) == old(Image<A>(this.store.n,this.store.data.snapshot())) } {
                    val oldStore = this.backing
                    val xs = oldStore.data.snapshot()
                }
                public fun swap(next: Storage<A>): Unit #nothrow
                    #reads {this.store,next.data} #modifies {this.store} {
                    this.backing = next
                    val xs = this.backing.data.snapshot()
                }
            }
        """.trimIndent()
        val provider = file("provider/api/Swap.lym", source)
        CompilationSession().use { session ->
            fun checkSource() = session.check(listOf(provider), listOf(root.resolve("provider")))
            val entry = checkSource().selectExport("api.Container.touch")
            assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
            provider.writeText(source.replace("next.data}", "this.store.data}"))
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#reads")
        }
    }

    @Test fun qualifyingAReferenceDoesNotAdmitEveryFieldOfTheSameType() {
        val source = """
            package api
            import lym.core.*
            public class Cell(var n: Nat)
            public class Owner(var ref: Cell,var other: Cell)
            public fun set(p: Owner,n: Nat): Unit #nothrow #terminating #reads {p.ref} #modifies {p.ref.n}
                #ensures { p.ref.n == n } {
                p.ref.n = n
            }
            public fun relay(p: Owner,n: Nat): Nat #nothrow #terminating #reads {p.ref,p.ref.n} #modifies {p.ref.n}
                #ensures { result == n } {
                val c = p.ref
                set(p,n)
                return c.n
            }
        """.trimIndent()
        val provider = file("provider/api/Cell.lym", source)
        CompilationSession().use { session ->
            fun checkSource() = session.check(listOf(provider), listOf(root.resolve("provider")))
            val entry = checkSource().selectExport("api.relay")
            assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
            provider.writeText(source.replace("#reads {p.ref,p.ref.n} #modifies {p.ref.n}", "#modifies {p.other.n}"))
            val unavailable = assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty()
            assertContains(unavailable, "no witnessed allocation")
            assertContains(unavailable, "could not establish #reads/#modifies")
            provider.writeText(source.replace("#reads {p.ref,p.ref.n} #modifies {p.ref.n}", "#reads {p.ref,p.ref.n} #modifies {p.other.n}"))
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#modifies")
            provider.writeText(source + """
                public fun read(p: Owner): Nat #nothrow #terminating #modifies {p.other.n} = p.ref.n
            """)
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#terminating")
        }
    }

    @Test fun theSamePositionsAreAvailableToAllPartialExitProofs() {
        val source = """
            package api
            import lym.core.*
            public class Cell(var n: Nat)
            public inductive class Box(left: Cell,right: Cell)
            public fun set(box: Box,x: Nat): Unit #nothrow #reads {box.right.n} #modifies {box.left.n}
                #ensures { box.left.n == x } #ensures { box.right.n == old(box.right.n) }
                #requires static { apart: sameRef(box.left,box.right) == false } {
                box.left.n = x
            }
        """.trimIndent()
        val provider = file("provider/api/Write.lym", source)
        CompilationSession().use { session ->
            fun checkSource() = session.check(listOf(provider), listOf(root.resolve("provider")))
            val entry = checkSource().selectExport("api.set")
            val dependencies = entry.owner.replayDependencies(entry.name)
            assertTrue(dependencies.axioms.isEmpty())
            for (index in 0..1) assertTrue(entry.name.child("\$heapPost\$$index") in dependencies.certificates)
            provider.writeText(source.replace("#requires static { apart: sameRef(box.left,box.right) == false }", ""))
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#ensures")
        }
    }

    @Test fun projectedPermissionsSurviveCallbackBindingAndIndependentImport() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Apply.lym", """
            package api
            import lym.core.*
            public class Cell(var n: Nat)
            public inductive class PairOf(left: Cell,right: Cell)
            public fun apply(box: PairOf,x: Nat,action: (fun(p: PairOf,n: Nat): Unit #terminating #nothrow #reads {p.left.n,p.right.n} #modifies {p.left.n})): Unit
                #terminating #nothrow #reads {box.left.n,box.right.n} #modifies {box.left.n} { action(box,x) }
        """.trimIndent())
        val api = root.resolve("api.lymi")
        val issued = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), api) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = """
            package client
            import api.*
            public fun set(box: PairOf,x: Nat): Unit #terminating #nothrow #reads {} #modifies {box.left.n} { box.left.n = x }
            public fun use(box: PairOf,x: Nat): Unit #terminating #nothrow #reads {box.left.n,box.right.n} #modifies {box.left.n} { apply(box,x,set) }
        """.trimIndent()
        val client = file("client/client/Use.lym", source)
        CompilationSession(listOf(LogicLibraryInput(api, issued.sha256))).use { session ->
            fun checkSource() = session.check(listOf(client), listOf(clientRoot))
            assertNotNull(checkSource().effectExecutionEntry("client.use"))
            for (bad in listOf(
                source.replace("box.left.n} { box.left.n", "box.right.n} { box.right.n"),
                source.replace("box.left.n} { apply", "box.right.n} { apply"),
            )) {
                client.writeText(bad)
                assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#modifies")
            }
        }
    }

    @Test fun recordSelectionIsPartOfEveryFrozenQualifier() {
        val source = """
            package api
            import lym.core.*
            public class Cell(var n: Nat)
            public class Owner(var ref: Cell)
            public inductive class Box(left: Owner,right: Owner)
            public fun set(box: Box,x: Nat): Unit #nothrow #reads {box.left.ref} #modifies {box.left.ref.n} { box.left.ref.n = x }
            public fun forward(box: Box,x: Nat): Unit #nothrow #reads {box.left.ref} #modifies {box.left.ref.n} {
                val current = box.left.ref
                set(box,x)
            }
        """.trimIndent()
        val provider = file("provider/api/Link.lym", source)
        CompilationSession().use { session ->
            fun checkSource() = session.check(listOf(provider), listOf(root.resolve("provider")))
            assertNotNull(checkSource().effectExecutionEntry("api.forward"))
            provider.writeText(source.replace("box.left.ref.n} { box.left", "box.right.ref.n} { box.left"))
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "#modifies")
        }
    }

    @Test fun footprintLawsDistinguishAliasesFromRemovingTheOldSlot() {
        val logic = """
            package verify
            import lym.core.*
            import lym.program.computation.PlaceAddress
            import lym.program.semantics.*

            public theorem writesCannotIncludeOldSlot<S: Type>(a: Footprint<S>,p: PlaceAddress<S>):
                Disjoint<S,footprintDifference(a,singlePlace(p)),singlePlace(p)> by proof {
                @exact(differenceDisjoint(a,singlePlace(p)))
            }

            public theorem equalRefsCannotBeDisjoint<S: Type>(p: PlaceAddress<S>,q: PlaceAddress<S>,same: p == q):
                Disjoint<S,singlePlace(p),singlePlace(q)> -> False by proof {
                @exact(aliasesOverlap(singlePlace(p),singlePlace(q),p,q,same,eqRefl(p),eqRefl(q)))
            }
        """.trimIndent()
        val path = file("client/verify/Places.lymx", logic)
        fun check() = CompilationSession().use { it.check(listOf(path), listOf(root.resolve("client"))) }
        val theorem = check().selectExport("verify.equalRefsCannotBeDisjoint")
        assertTrue(theorem.owner.replayDependencies(theorem.name).axioms.isEmpty())
        path.writeText(logic.replace("footprintDifference(a,singlePlace(p)),singlePlace", "a,singlePlace"))
        assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "type mismatch")
    }

    @Test fun replaysDirectAndLinkedContractsAcrossPropositionArms() {
        // The helper keeps choose on the registered call path so the deployed callee certificates are observable.
        val source = file("provider/api/Decision.lym", """
            package api
            import lym.core.*
            public class Cell(var value: Nat,var spare: Nat)
            private fun readSpare(cell: Cell): Nat #nothrow #reads {cell.spare} #modifies {} = cell.spare

            public fun choose(cell: Cell,left: Bool,right: Bool): Nat #nothrow
                #reads {cell.value, cell.spare} #modifies {cell.value}
                #ensures {cell.value == result} {
                val observed: Nat = if (Eq<Bool>(left,right)) {
                    cell.value = 37
                    cell.value
                } else {
                    val replacement = readSpare(cell)
                    cell.value = replacement
                    cell.value
                }
                return observed
            }

            public fun callChoice(cell: Cell,left: Bool,right: Bool): Nat #nothrow
                #reads {cell.value, cell.spare} #modifies {cell.value, cell.spare} {
                val observed: Nat = if (Eq<Bool>(left,right)) {
                    choose(cell,left,right)
                } else {
                    cell.spare = 19
                    cell.spare
                }
                return observed
            }
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val direct = checked.selectExport("api.choose")
        val directProofs = direct.owner.replayDependencies(direct.name)
        assertContains(directProofs.certificates.keys, direct.name.child("\$ensures\$0"))
        assertTrue(directProofs.axioms.isEmpty())

        val caller = checked.selectExport("api.callChoice")
        caller.owner.replay(caller.name)
        val access = caller.owner.linkedEffectAccessOf(caller.name)
        val normal = caller.owner.linkedEffectNormalExitsOf(caller.name)
        assertContains(termDependencies(access.proof, null), direct.name.child("\$dataAccess"))
        assertContains(termDependencies(normal.proof, null), direct.name.child("\$normalExits"))
        assertTrue(access.axioms.isEmpty())
        assertTrue(normal.axioms.isEmpty())
    }

    @Test fun checksPortableAccessAcrossAUserDefinedSelection() {
        val program = """
            package api
            public class Cell(var value: Nat, var spare: Nat)
            public inductive class Update: Type {
                case reset: Update
                case replace(value: Nat): Update
            }

            public fun apply(cell: Cell, selected: Update): Unit #reads {} #modifies {cell.value} {
                when (selected) {
                    case Update.reset => { cell.value = 0 }
                    case Update.replace(value) => { cell.value = value }
                }
            }
        """.trimIndent()
        val source = file("provider/api/Update.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checkSource().selectExport("api.apply")
        val proof = entry.owner.replayDependencies(entry.name)
        assertContains(proof.certificates.keys, entry.name.child("\$dataAccess"))
        assertTrue(proof.axioms.isEmpty())

        source.writeText(program.replace("cell.value = value", "cell.spare = value"))
        val error = assertFailsWith<LogicDiagnostic> { checkSource() }
        assertContains(error.message.orEmpty(), "cannot prove the requested read/write permission")
    }

    @Test fun anIntermediateSnapshotNeedsAPreservingCallEvenWithoutAnExitClaim() {
        val program = """
            package api
            import lym.collections.array.*
            import lym.core.*

            public fun visit(xs: MutableArray<Nat,3>): Unit #nothrow #terminating #reads {} #modifies {} { val ys = MutableArray<Nat,3>(fill(3,0)) }

            public fun observe(xs: MutableArray<Nat,3>): Unit #nothrow #terminating {
                ghost val before = xs.snapshot()
                visit(xs)
                ghost val after = xs.snapshot()
                check { after == before } by proof { @assumption() }
            }
        """.trimIndent()
        val source = file("provider/api/Freeze.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checkSource().selectExport("api.observe")
        assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
        for (invalid in listOf(
            program.replace("#modifies {}", "#modifies {xs}"),
            program.replace("#modifies {}", "#modifies {xs}").replace(
                "val ys = MutableArray<Nat,3>(fill(3,0))", "xs.setIndexed(Index<3>(1,True.intro),19)"),
        )) {
            source.writeText(invalid)
            val failure = assertFailsWith<LogicDiagnostic> { checkSource() }
            assertContains(failure.message.orEmpty(), "prove the heap assertion")
        }
    }

    @Test fun onlyAnActualAllocationCanExtendTheCallersPermissions() {
        val program = """
            package api

            public class Box(private var value: Nat, private var copy: Nat) {
                public #invariant aligned { this.value == this.copy }
                public ghost val current: Nat = this.value
                public fun put(v: Nat): Unit #reads {} #modifies {this} #nothrow { this.value = v; this.copy = v }
            }
            public fun reuse(src: Box): Box #reads {} #modifies {} #nothrow { return src }

            public fun create(src: Box, x: Nat): Box #reads {} #modifies {} #nothrow {
                val dst = Box(x,x)
                dst.put(7)
                return dst
            }

            public class Slot(var n: Nat)
            public fun update(dst: Slot): Unit #reads {dst.n} #modifies {dst.n} { dst.n = Nat.Succ(dst.n) }
            public fun simple(src: Slot): Slot #reads {} #modifies {} {
                val slot = Slot(7)
                slot.n = Nat.Succ(slot.n)
                return slot
            }
            public fun direct(src: Slot): Slot #reads {} #modifies {} {
                val slot = Slot(7)
                update(slot)
                return slot
            }
        """.trimIndent()
        val source = file("provider/api/Box.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val checked = checkSource()
        for (name in listOf("create", "direct", "simple")) {
            val entry = checked.selectExport("api.$name")
            val access = entry.owner.linkedEffectAccessOf(entry.name)
            assertTrue(access.axioms.isEmpty())
            assertContains(termDependencies(access.proposition, null), preludeName("lym.program.semantics.callable.entryPlaces"))
            if (name == "create") {
                assertContains(termDependencies(access.proof, null), preludeName("lym.program.semantics.callable.linkedInvokeFreshReply"))
            }
        }
        for (bad in listOf(
            program.replace("dst.put(7)", "src.put(7)"),
            program.replace("val dst = Box(x,x)", "val dst = reuse(src)"),
            program.replace("update(slot)", "update(src)"),
            program.replace("slot.n = Nat.Succ(slot.n)", "slot.n = Nat.Succ(src.n)"),
        )) {
            source.writeText(bad)
            val failure = assertFailsWith<LogicDiagnostic> { checkSource() }
            assertContains(failure.message.orEmpty(), "could not establish #reads/#modifies")
        }
    }

    @Test fun allocatingAnObjectWithVirtualSlotsUsesTheOrdinaryAccessRules() {
        val program = """
            package api
            public class Cell(var value: Nat, var spare: Nat)
            public open class Counter(val initial: Nat) {
                public open fun choose(value: Nat): Nat #nothrow = value
            }

            public fun allocate(cell: Cell): Counter #nothrow
                #reads {cell.value} #modifies {cell.value} {
                val counter = Counter(cell.value)
                cell.value = 37
                return counter
            }
        """.trimIndent()
        val source = file("provider/api/Counter.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checkSource().selectExport("api.allocate")
        val proof = entry.owner.replayDependencies(entry.name)
        assertContains(proof.certificates.keys, entry.name.child("\$dataAccess"))
        assertTrue(proof.axioms.isEmpty())

        source.writeText(program.replace("cell.value = 37", "cell.spare = 37"))
        val error = assertFailsWith<LogicDiagnostic> { checkSource() }
        assertContains(error.message.orEmpty(), "cannot prove the requested read/write permission")
    }

    @Test fun replaysBothContractsAndRejectsReplacingTheEntryReceiver() {
        val providerRoot = root.resolve("provider")
        val source = file("provider/api/Recover.lym", worker)
        val declared = source.functionNames()
        val archive = root.resolve("access.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(original).contents
        val provider = contents.modules.getValue("api")
        val altered = provider.steps.map { step ->
            if (step.candidate.replayName != declared("api.recover")) step else {
                val work = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val bound = assertNotNull(work.access)
                val wrongWrites = assertNotNull(bound.modifies).map { SirAccessPath(1, it.fields) }
                step.copy(candidate = work.copy(access = SirDeclaredAccess(bound.reads, wrongWrites)))
            }
        }
        val changed = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to provider.copy(steps = altered))))
        val wrongArchive = root.resolve("wrong-access.lymlib")
        Files.write(wrongArchive, changed)
        Files.delete(source)

        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.recover")
        val restored = check(client, original).selectExport("use.recover")
        restored.owner.replay(restored.name)
        assertEquals(emptySet(), restored.owner.axiomsOf(restored.name))

        val error = assertFailsWith<LogicInputError> {
            check(client, LogicLibraryInput.localSnapshot(wrongArchive, ArtifactIdentity.content(changed).hex))
        }
        assertContains(error.message.orEmpty(), "could not establish #reads/#modifies")
        assertContains(error.message.orEmpty(), "type mismatch")
    }

    @Test fun deniesAnUnlistedHandlerReadAndATemporaryWriteEvenWhenRestored() {
        val source = file("provider/api/Recover.lym", worker.replace("=> cell.value", "=> cell.spare"))
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "could not establish #reads/#modifies")

        val temporaryWrite = worker.replace("#reads {cell.value}", "#reads {cell.value, cell.spare}")
            .replace("cell.value = 37", """
                val saved = cell.spare
                cell.spare = 0
                cell.spare = saved
                cell.value = 37
            """.trimIndent())
        source.writeText(temporaryWrite)
        assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "could not establish #reads/#modifies")

        source.writeText(temporaryWrite.replace("#modifies {cell.value}", "#modifies {cell.value, cell.spare}"))
        val allowed = checkSource().selectExport("api.recover")
        allowed.owner.replay(allowed.name)
    }

    @Test fun checksProtectedAndCleanupRequestsBeforeEitherExit() {
        val program = """
            package api
            public class Cell(var value: Nat)
            public class Failure(): RuntimeException("stop")

            public fun cleanup(first: Cell, second: Cell, issue: Failure, abort: Bool): Nat
                #reads {first.value} #modifies {second.value} {
                return try {
                    if (abort) { throw issue } else { first.value }
                } finally {
                    second.value = 19
                }
            }

            public fun terminal(first: Cell, second: Cell, issue: Failure): Bool
                #reads {first.value} #modifies {second.value} {
                return try { first.value } finally {
                    second.value = 17
                    throw issue
                }
            }

            private fun inspect(cell: Cell): Nat #reads {cell.value} #modifies {} = cell.value
            private fun repair(cell: Cell): Unit #reads {} #modifies {cell.value} {
                cell.value = 31
            }

            public fun cleanupLinked(first: Cell, second: Cell, issue: Failure, abort: Bool): Nat
                #reads {first.value} #modifies {second.value} {
                return try {
                    if (abort) { throw issue } else { inspect(first) }
                } finally {
                    repair(second)
                }
            }
        """.trimIndent()
        val source = file("provider/api/Cleanup.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }

        val checked = checkSource()
        for (name in listOf("api.cleanup", "api.terminal")) {
            val selected = checked.selectExport(name)
            val replay = selected.owner.replayDependencies(selected.name)
            assertContains(replay.certificates.keys, selected.name.child("\$dataAccess"))
            assertEquals(emptySet(), replay.axioms)
            assertEquals(emptySet(), selected.owner.linkedEffectAccessOf(selected.name).axioms)
        }
        val linked = checked.selectExport("api.cleanupLinked")
        val deployed = linked.owner.linkedEffectAccessOf(linked.name)
        val dependencies = termDependencies(deployed.proof, null)
        val workers = effectTargets(assertNotNull(linked.owner.effectProgramOf(linked.name)).blocks)
        val declared = source.functionNames()
        assertEquals(listOf(declared("api.inspect"), declared("api.repair")), workers)
        for (worker in workers) assertContains(dependencies, worker.child("\$dataAccess"))
        assertEquals(emptySet(), deployed.axioms)

        for (invalid in listOf(
            program.replace("throw issue", "first.value = 73; throw issue"),
            program.replace("second.value = 19", "first.value = 19"),
        )) {
            source.writeText(invalid)
            val diagnostic = assertFailsWith<LogicDiagnostic> { checkSource() }
            assertContains(diagnostic.message.orEmpty(), "could not establish #reads/#modifies")
            assertContains(diagnostic.message.orEmpty(), "cannot prove the requested read/write permission")
        }
        source.writeText(program.replace("repair(second)", "repair(first)"))
        val wrongReceiver = assertFailsWith<LogicDiagnostic> { checkSource() }
        assertContains(wrongReceiver.message.orEmpty(), "callee #modifies is not contained")
    }

    @Test fun keepsWildcardBoundsUnrestrictedAndAnEmptyBoundEmpty() {
        val source = file("provider/api/Bounds.lym", """
            package api
            public fun identity(value: Nat): Nat #total #reads * #modifies * = value
            public class Cell(var value: Nat)
            public fun untouched(cell: Cell,value: Nat): Nat #reads {} #modifies {} = value
        """.trimIndent())
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        checked.program("api.identity")
        val untouched = checked.selectExport("api.untouched")
        untouched.owner.replay(untouched.name)
        val linked = untouched.owner.linkedEffectAccessOf(untouched.name)
        assertContains(termDependencies(linked.proposition, null), preludeName("lym.program.semantics.EntryDataBound"))
        assertContains(termDependencies(linked.proof, null), preludeName("lym.program.semantics.workerDataAccessWithEntry"))
        assertEquals(emptySet(), linked.axioms)

        source.writeText("""
            package api
            public class Cell(var value: Nat)
            public fun get(cell: Cell): Nat #reads {} = cell.value
        """.trimIndent())
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #reads/#modifies")
    }

    @Test fun keepsNestedPermissionsOnTheObjectObservedAtEntry() {
        val providerRoot = root.resolve("provider")
        val worker = """
            package api
            public class Cell(var value: Nat)
            public class Head(var next: Cell)
            private fun keep(value: Nat): Nat #total = value
            public fun child(head: Head,other: Head): Nat #nothrow
                #reads {head.next} #modifies {head.next.value} {
                val saved = head.next
                val value = keep(9)
                head.next.value = value
                return value
            }
        """.trimIndent()
        val source = file("provider/api/Child.lym", worker)
        val declared = source.functionNames()
        val archive = root.resolve("frozen.lymlib")
        val digest = CompilationSession().use { session ->
            // Source variants share the checked Prelude. The detached archive consumers below start fresh.
            val digest = session.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive)
            fun checkSource() = session.check(listOf(source), listOf(providerRoot))
            fun replaySource() {
                val entry = checkSource().selectExport("api.child")
                entry.owner.replay(entry.name)
            }

            // A separate physical read does not invalidate the original heap observation.
            val extraRead = worker.replace("val saved = head.next", "val prior = other.next\n    val saved = head.next")
            source.writeText(extraRead)
            assertContains(assertFailsWith<LogicDiagnostic> { checkSource() }.message.orEmpty(), "cannot prove the requested read/write permission")
            source.writeText(extraRead.replace("#reads {head.next}", "#reads {other.next, head.next}"))
            replaySource()

            val writable = worker.replace("#modifies {head.next.value}", "#modifies {head.next, head.next.value}")
            source.writeText(writable.replace("head.next.value = value", "head.next = saved\n    head.next.value = value"))
            replaySource()

            val rewritten = writable.replace("#reads {head.next}", "#reads {head.next, other.next}")
                .replace("head.next.value = value", "head.next = other.next\n    head.next.value = value")
            source.writeText(rewritten)
            val wrongReceiver = assertFailsWith<LogicDiagnostic> { checkSource() }
            assertContains(wrongReceiver.message.orEmpty(), "cannot prove the requested read/write permission")

            source.writeText(rewritten.replace("head.next.value = value", "saved.value = value"))
            replaySource()

            source.writeText(rewritten.replace(
                "head.next.value = value",
                "head.next = saved\n    val restored = head.next\n    restored.value = value",
            ))
            replaySource()

            source.writeText(worker.replace("#reads {head.next}", "#reads {}"))
            val ungrantedRead = assertFailsWith<LogicDiagnostic> { checkSource() }
            assertContains(ungrantedRead.message.orEmpty(), "cannot prove the requested read/write permission")
            digest
        }

        Files.delete(source)
        val client = file("consumer/use/Entry.lymx", "package use\npublic import api.child")
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        val restored = check(client, original)
        assertEquals(listOf("api"), restored.importedPackages)
        assertEquals(listOf("use"), restored.rebuiltModules.filterNot { it == "<prelude>" })
        val entry = restored.selectExport("use.child")
        entry.owner.replay(entry.name)
        assertEquals(emptySet(), entry.owner.axiomsOf(entry.name))
        val linked = entry.owner.linkedEffectAccessOf(entry.name)
        assertContains(termDependencies(linked.proposition, null), preludeName("lym.program.semantics.nominalFieldHolds"))
        assertEquals(emptySet(), linked.axioms)

        val contents = PublishedLogicLibrary.read(original).contents
        val provider = contents.modules.getValue("api")
        val child = provider.steps.single { it.candidate.replayName == declared("api.child") }
        val proofs = assertNotNull(child.effectProofs)
        assertNotNull(proofs.normalExits)
        assertNotNull(proofs.dataAccess)
        fun rejectedArchive(fileName: String, replacement: ModuleReplayStep): String {
            val steps = provider.steps.map { if (it === child) replacement else it }
            val altered = LogicLibraryCodec.encode(contents.copy(modules = mapOf("api" to provider.copy(steps = steps))))
            val wrongArchive = root.resolve(fileName)
            Files.write(wrongArchive, altered)
            return assertFailsWith<LogicInputError> {
                check(client, LogicLibraryInput.localSnapshot(wrongArchive, ArtifactIdentity.content(altered).hex))
            }.message.orEmpty()
        }
        val missing = child.copy(effectProofs = EffectProofs(proofs.normalExits, null, proofs.postconditions))
        assertContains(rejectedArchive("missing-frozen.lymlib", missing), "has mismatched #reads/#modifies evidence")

        val candidate = assertIs<DeclarationCandidate.EffectProgram>(child.candidate)
        val access = assertNotNull(candidate.access)
        val writes = assertNotNull(access.modifies).map { place ->
            if (place.fields.size > 1) SirAccessPath(1, place.fields) else place
        }
        val changed = child.copy(candidate = candidate.copy(access = SirDeclaredAccess(access.reads, writes)))
        val rejected = rejectedArchive("wrong-frozen.lymlib", changed)
        assertContains(rejected, "could not establish #reads/#modifies")
        assertContains(rejected, "type mismatch")
    }

    @Test fun usesTheCurrentHeapForAPublishedBoundMethod() {
        val source = file("provider/api/Head.lym", """
            package api
            public class Cell(var value: Nat)
            public class Head(var next: Cell) {
                public fun put(value: Nat): Nat #reads {this.next} #modifies {this.next.value} {
                    this.next.value = value
                    return value
                }
            }
        """.trimIndent())
        val archive = root.resolve("head.lymlib")

        val caller = """
            package use
            import api.Cell
            import api.Head
            public fun preserve(head: Head, value: Nat): Nat #reads {head.next} #modifies {head.next.value} {
                val set = head.put
                return set(value)
            }
            public fun parent(head: Head, other: Cell, value: Nat): Nat
                #reads {head.next} #modifies {head.next, other.value} {
                val set = head.put
                head.next = other
                return set(value)
            }
            public fun relay(head: Head, other: Cell, value: Nat): Nat
                #reads {head.next} #modifies {head.next, other.value} {
                val set = head.put
                return parent(head, other, value)
            }
        """.trimIndent()
        val client = file("consumer/use/Parent.lym", caller)
        val callerArchive = root.resolve("parent.lymlib")
        val callerDigest = CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive)
            Files.delete(source)
            session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(archive, digest)))
            val roots = listOf(root.resolve("consumer"))
            val published = session.writeLocalBuildSnapshot(listOf(client), roots, callerArchive)
            assertContains(session.checkLibraryFor("api.Head").reusedModules, "api")
            client.writeText(caller.replace("head.next, other.value", "head.next, head.next.value"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertContains(rejected.message.orEmpty(), "call to 'api.Head.put'")
            assertContains(rejected.message.orEmpty(), "callee #modifies is not contained")
            published
        }

        Files.delete(client)
        val consumer = file("consumer/verify/Entry.lymx", """
            package verify
            public import use.preserve
            public import use.parent
            public import use.relay
        """.trimIndent())
        val verified = check(consumer, LogicLibraryInput.localSnapshot(callerArchive, callerDigest))
        for (symbol in listOf("verify.preserve", "verify.parent", "verify.relay")) {
            val entry = verified.selectExport(symbol)
            val linked = entry.owner.linkedEffectAccessOf(entry.name)
            assertEquals(emptySet(), linked.axioms)
            assertTrue(preludeName("lym.program.semantics.callable.SelectedWorkerFrom") !in termDependencies(linked.proposition, null))
            assertContains(termDependencies(linked.proof, null), preludeName("lym.program.semantics.callable.linkedFactorySelectionsAtCode"))
        }
    }

    @Test fun requiresWritePermissionBeforeAThrowAndInTheHandler() {
        val source = file("provider/api/Cell.lym", """
            package api
            public class Signal(var amount: Nat): RuntimeException("interrupted")
            public class Cell(var value: Nat, var recovered: Nat) {
                public fun fail(n: Nat): Nat #reads {} #modifies {this.value} {
                    this.value = n
                    throw Signal(n)
                }
                public fun repair(n: Nat): Nat #nothrow #reads {} #modifies {this.recovered} {
                    this.recovered = n
                    return n
                }
            }
        """.trimIndent())
        val archive = root.resolve("cell.lymlib")
        val providerInterface = root.resolve("cell.lymi")
        val providerRoots = listOf(root.resolve("provider"))
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), providerRoots, archive) }
        source.writeText(source.readText().replace("public class Signal", "private class Signal"))
        val interfaceDigest = CompilationSession().use { session ->
            session.publishInterface(listOf(source), providerRoots, providerInterface).sha256
        }
        Files.delete(source)

        val caller = """
            package use
            import api.Cell
            import api.Signal
            public fun run(cell: Cell,n: Nat): Nat #nothrow
                #reads {cell.value} #modifies {cell.value, cell.recovered} {
                val repair = cell.repair
                return try {
                    val fail = cell.fail
                    fail(n)
                } catch {
                    case caught: Signal => {
                        val observed = cell.value
                        repair(observed)
                    }
                    case other: RuntimeException => 0
                }
            }
        """.trimIndent()
        val client = file("consumer/use/Entry.lym", caller)
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val callerArchive = root.resolve("caught.lymlib")
        val callerDigest = CompilationSession(listOf(input)).use {
            it.writeLocalBuildSnapshot(listOf(client), listOf(root.resolve("consumer")), callerArchive)
        }
        for ((allowed, method) in listOf("cell.recovered" to "fail", "cell.value" to "repair")) {
            client.writeText(caller.replace("cell.value, cell.recovered", allowed))
            val failure = assertFailsWith<LogicDiagnostic> { check(client, input) }
            assertContains(failure.message.orEmpty(), "call to 'api.Cell.$method'")
            assertContains(failure.message.orEmpty(), "callee #modifies is not contained")
        }

        client.writeText(caller.replace("import api.Signal\n", "")
            .replace("caught: Signal", "caught: RuntimeException").replace("case other: RuntimeException => 0", ""))
        val answer = root.resolve("caught.lymi")
        val provider = LogicLibraryInput(providerInterface, interfaceDigest)
        val published = CompilationSession(listOf(provider)).use { session ->
            session.publishInterface(listOf(client), listOf(root.resolve("consumer")), answer)
        }
        Files.delete(client)
        val consumer = file("consumer/verify/Entry.lymx", "package verify\npublic import use.run")
        val restored = check(consumer, LogicLibraryInput.localSnapshot(callerArchive, callerDigest)).selectExport("verify.run")
        val replay = restored.owner.replayDependencies(restored.name)
        assertContains(replay.certificates.keys, restored.name.child("\$dataAccess"))
        assertTrue(replay.axioms.isEmpty())
        val program = assertNotNull(restored.owner.effectProgramOf(restored.name))
        val handler = effectTerminators(program.blocks).filterIsInstance<SirEffectTerminator.Handling>().single()
        val match = assertIs<SirEffectTerminator.MatchException>(handler.handler.blocks.single().end)
        val read = assertIs<SirEffectTerminator.ReadField>(match.matched.blocks.first().end)
        assertEquals("value", read.field.spelling)
        val repair = assertIs<SirEffectTerminator.InvokeBound>(match.matched.blocks[read.next.target].end)
        assertEquals(LName("api.Cell.repair"), repair.target)
        // The caught value, its carried locals and the narrowed value are in scope before this read.
        val readReply = SirValue.Local(match.subject.index + 2 + handler.state?.types.orEmpty().size)
        assertEquals(listOf(readReply), repair.arguments)

        CompilationSession(listOf(provider, LogicLibraryInput(answer, published.sha256))).use { session ->
            val selected = session.check(listOf(consumer), listOf(root.resolve("consumer"))).selectExport("verify.run")
            val signature = assertNotNull(selected.owner.effectInterfaceOf(selected.name))
            assertTrue(signature.noThrow)
            val limits = assertNotNull(signature.access)
            assertEquals(listOf("value"), limits.reads?.map { it.fields.single().spelling })
            assertEquals(listOf("value", "recovered"), limits.modifies?.map { it.fields.single().spelling })
            assertNull(selected.owner.effectProgramOf(selected.name))
        }
    }

    @Test fun checksTheHandlersQualifierAfterTheProtectedWrite() {
        val source = """
            package handlers
            public class Signal(var amount: Nat): RuntimeException("interrupted")
            public class Cell(var value: Nat)
            public class Head(var next: Cell, var backup: Cell) {
                public fun replaceThenFail(n: Nat): Nat #reads {this.backup} #modifies {this.next} {
                    this.next = this.backup
                    throw Signal(n)
                }
                public fun write(n: Nat): Nat #reads {this.next} #modifies {this.next.value} {
                    this.next.value = n
                    return n
                }
                public fun stop(n: Nat): Nat #reads {} #modifies {} { throw Signal(n) }
                public fun read(): Nat #reads {this.next, this.next.value} #modifies {} { return this.next.value }
            }
            public fun run(head: Head, selected: Cell, n: Nat): Nat
                #reads {head.backup, head.next} #modifies {head.next, selected.value} {
                val write = head.write
                return try {
                    head.replaceThenFail(n)
                } catch { case caught: Signal => {
                    head.next = selected
                    write(n)
                } }
            }
            public fun preserve(head: Head, n: Nat): Nat #reads {head.next, head.next.value} #modifies {} {
                val read = head.read
                return try { head.stop(n) } catch { case caught: Signal => read() }
            }
        """.trimIndent()
        val path = file("provider/handlers/Entry.lym", source)
        val checked = CompilationSession().use { it.check(listOf(path), listOf(root.resolve("provider"))) }
        val preserved = checked.selectExport("handlers.preserve")
        assertTrue(preserved.owner.linkedEffectAccessOf(preserved.name).axioms.isEmpty())

        path.writeText(source.replace("selected.value", "head.next.value").replace("head.next = selected\n", "\n"))
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(path), listOf(root.resolve("provider"))) }
        }
        assertContains(failure.message.orEmpty(), "call to 'handlers.Head.write'")
        assertContains(failure.message.orEmpty(), "cannot establish the current value of qualifier 'handlers.Head.next'")
    }

    @Test fun keepsBothActualCalleeQualifiersAcrossAllocation() {
        val provider = file("provider/api/Update.lym", """
            package api
            public class Cell(var value: Nat)
            public class Head(var next: Cell)
            public fun update(first: Head,second: Head,value: Nat): Nat #nothrow
                #reads {first.next, second.next} #modifies {first.next.value, second.next.value} {
                val a = first.next
                val b = second.next
                a.value = value
                b.value = value
                return value
            }
        """.trimIndent())
        val program = """
            package consumer
            import api.Cell
            import api.Head
            import api.update
            public fun observe(first: Head,second: Head,value: Nat): Nat #nothrow
                #reads {first.next, second.next} #modifies * {
                val seenFirst = first.next
                val seenSecond = second.next
                val scratch = Cell(value)
                return update(first,second,value)
            }
        """.trimIndent()
        val source = file("provider/consumer/Observe.lym", program)
        fun checkSource() = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = checkSource().selectExport("consumer.observe")
        val proof = entry.owner.replayDependencies(entry.name)
        assertContains(proof.certificates.keys, entry.name.child("\$dataAccess"))
        assertTrue(proof.axioms.isEmpty())

        source.writeText(program.replace("val seenSecond = second.next", "val seenSecond = first.next"))
        val failure = assertFailsWith<LogicDiagnostic> { checkSource() }
        assertContains(failure.message.orEmpty(), "call to '${provider.functionName("api.update")}': cannot establish the current value of qualifier 'api.Head.next'")
    }

    @Test fun appliesPublishedChildAccessToTheCurrentReceiver() {
        val source = file("provider/api/Child.lym", """
            package api
            public class Cell(var value: Nat)
            public class Head(var next: Cell)
            public fun child(head: Head,value: Nat): Nat #nothrow #reads {head.next} #modifies {head.next.value} {
                head.next.value = value
                return value
            }
        """.trimIndent())
        val childName = source.functionName("api.child")
        val archive = root.resolve("child.lymlib")
        val providerText = source.readText()
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive) }
        Files.delete(source)

        val caller = """
            package use
            import api.Cell
            import api.Head
            import api.child
            private fun keep(value: Nat): Nat #total = value
            public fun parent(head: Head,other: Cell): Nat #nothrow #reads {head.next} #modifies {head.next, head.next.value} {
                val value = keep(9)
                return child(head,value)
            }
            public fun relay(head: Head,other: Cell): Nat #nothrow #reads {head.next} #modifies {head.next, head.next.value} {
                return parent(head,other)
            }
        """.trimIndent()
        val client = file("consumer/use/Parent.lym", caller)
        val parentName = client.functionName("use.parent")
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val callerArchive = root.resolve("parent.lymlib")
        val callerDigest = CompilationSession(listOf(input)).use {
            it.writeLocalBuildSnapshot(listOf(client), listOf(root.resolve("consumer")), callerArchive)
        }

        client.writeText(caller.replace("return child(head,value)", "head.next = other\n    return child(head,value)"))
        val rejected = assertFailsWith<LogicDiagnostic> { check(client, input) }
        assertContains(rejected.message.orEmpty(), "call to '${childName}'")
        assertContains(rejected.message.orEmpty(), "#modifies")

        Files.delete(client)
        val consumer = file("consumer/verify/Entry.lymx", "package verify\npublic import use.parent\npublic import use.relay")
        val published = LogicLibraryInput.localSnapshot(callerArchive, callerDigest)
        val verified = check(consumer, published)
        val entry = verified.selectExport("verify.parent")
        entry.owner.replay(entry.name)
        assertEquals(emptySet(), entry.owner.axiomsOf(entry.name))
        val linked = entry.owner.linkedEffectAccessOf(entry.name)
        assertEquals(emptySet(), linked.axioms)
        val premises = termDependencies(linked.proposition, null)
        assertTrue(preludeName("lym.program.semantics.nominalFieldHolds") in premises)
        assertTrue(preludeName("lym.program.semantics.callable.SelectedWorkerFrom") !in premises)
        val normal = entry.owner.linkedEffectNormalExitsOf(entry.name)
        assertEquals(emptySet(), normal.axioms)
        val normalClaim = termDependencies(normal.proposition, null)
        assertTrue(preludeName("lym.program.semantics.EntryNormalExits") in normalClaim)
        assertTrue(preludeName("lym.program.semantics.callable.SelectedWorkerFrom") !in normalClaim)
        val relay = verified.selectExport("verify.relay")
        relay.owner.replay(relay.name)
        val nestedAccess = relay.owner.linkedEffectAccessOf(relay.name)
        val nestedProofs = termDependencies(nestedAccess.proof, null)
        assertTrue(parentName.child("\$dataAccess") in nestedProofs)
        assertTrue(childName.child("\$dataAccess") in nestedProofs)

        val contents = PublishedLogicLibrary.read(published).contents
        val parent = contents.modules.getValue("use")
        source.writeText(providerText.replace("head.next.value = value", "val seen = head.next\n    head.next.value = value"))
        val revisedDigest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive) }
        Files.delete(source)
        val revisedPublication = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(archive, revisedDigest)).contents
        val revisedProvider = revisedPublication.modules.getValue("api")
        val revised = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to revisedProvider)))
        val revisedArchive = root.resolve("revised-provider.lymlib")
        Files.write(revisedArchive, revised)
        val updated = LogicLibraryInput.localSnapshot(revisedArchive, ArtifactIdentity.content(revised).hex)
        val rebound = check(consumer, updated).selectExport("verify.relay")
        rebound.owner.replay(rebound.name)
        assertEquals(emptySet(), rebound.owner.linkedEffectAccessOf(rebound.name).axioms)

        val altered = parent.steps.map { step ->
            if (step.candidate.replayName != parentName) step else {
                val work = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val bounds = assertNotNull(work.access)
                val otherRange = assertNotNull(bounds.modifies).filter { it.fields.size == 1 }
                step.copy(candidate = work.copy(access = SirDeclaredAccess(bounds.reads, otherRange)))
            }
        }
        val changed = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("use" to parent.copy(steps = altered))))
        Files.write(callerArchive, changed)
        val malformed = LogicLibraryInput.localSnapshot(callerArchive, ArtifactIdentity.content(changed).hex)
        val failedReplay = assertFailsWith<LogicInputError> { check(consumer, malformed) }
        assertContains(failedReplay.message.orEmpty(), "could not establish #reads/#modifies")
        assertContains(failedReplay.message.orEmpty(), "type mismatch")
    }

    @Test fun replaysFrozenAccessThroughMeasuredLoopsAndRejectsAnIntermediateRewire() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Cell.lym", """
            package api
            public class Cell(var value: Nat)
            public fun put(cell: Cell,value: Nat): Nat #reads {} #modifies {cell.value} {
                cell.value = value
                return value
            }
            public fun peek(cell: Cell): Nat #reads {cell.value} #modifies {} = cell.value
        """.trimIndent())
        val put = provider.functionName("api.put")
        val providerArchive = root.resolve("cells.lymlib")
        val providerDigest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), providerArchive) }
        val imported = LogicLibraryInput.localSnapshot(providerArchive, providerDigest)
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val clientText = """
            package use
            import api.Cell
            import api.put
            import api.peek
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Head(var next: Cell)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun linked(head: Head,alternate: Cell,rounds: Nat): Nat
                #reads {head.next,head.next.value} #modifies {head.next,head.next.value} {
                val saved = head.next
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next),remaining)) #decreases { remaining } {
                    val spare = Cell(99)
                    val observed = put(saved,remaining)
                    remaining = next
                    next = prior(remaining)
                }
                return saved.value
            }

            public fun reread(head: Head,rounds: Nat): Nat #reads {head.next,head.next.value} #modifies {} {
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next),remaining)) #decreases { remaining } {
                    val first = head.next
                    val observed = peek(first)
                    val current = head.next
                    val checked = peek(current)
                    remaining = next
                    next = prior(remaining)
                }
                return head.next.value
            }

            public fun portable(cell: Cell,rounds: Nat): Nat #reads {cell.value} #modifies {cell.value} {
                val spare = Cell(99)
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next),remaining)) #decreases { remaining } {
                    cell.value = remaining
                    remaining = next
                    next = prior(remaining)
                }
                return cell.value
            }
        """.trimIndent()
        val client = file("consumer/use/Loop.lym", clientText)
        val declared = client.functionNames()
        val clientArchive = root.resolve("loops.lymlib")
        val digest = CompilationSession(listOf(imported)).use { it.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), clientArchive) }
        val published = LogicLibraryInput.localSnapshot(clientArchive, digest)
        val steps = PublishedLogicLibrary.read(published).contents.modules.getValue("use").steps
        for ((name, law) in listOf("linked" to "measuredComputationLinkedAccess", "portable" to "measuredComputationAccess")) {
            val step = steps.single { it.candidate.replayName == declared("use.$name") }
            val access = assertNotNull(assertNotNull(step.effectProofs).dataAccess)
            val references = termDependencies(access, null)
            assertContains(references, preludeName("lym.program.loop.$law"))
            assertContains(references, preludeName("lym.program.semantics.atomicReplyForget"))
        }

        val reread = steps.single { it.candidate.replayName == declared("use.reread") }
        val framedAccess = assertNotNull(assertNotNull(reread.effectProofs).dataAccess)
        val references = termDependencies(framedAccess, null)
        assertContains(references, preludeName("lym.program.loop.measuredComputationLinkedAccessFramed"))
        assertContains(references, preludeName("lym.program.semantics.callable.linkedWorkerBindAccessWithPost"))

        client.writeText(clientText.replace("val observed = put(saved,remaining)", """
            head.next = alternate
            val selected = head.next
            val observed = put(selected,remaining)
            head.next = saved
        """.trimIndent().prependIndent("        ").trimStart()))
        val rejected = assertFailsWith<LogicDiagnostic> { check(client, imported) }
        assertContains(rejected.message.orEmpty(), "call to '${put}'")
        assertContains(rejected.message.orEmpty(), "#modifies")

        Files.delete(client)
        val consumer = file("consumer/verify/Loops.lymx", "package verify\npublic import use.linked\npublic import use.portable\npublic import use.reread")
        val restored = check(consumer, published)
        val linked = restored.selectExport("verify.linked")
        linked.owner.replay(linked.name)
        assertEquals(emptySet(), linked.owner.linkedEffectAccessOf(linked.name).axioms)
        val framed = restored.selectExport("verify.reread")
        framed.owner.replay(framed.name)
        assertEquals(emptySet(), framed.owner.linkedEffectAccessOf(framed.name).axioms)
        val portable = restored.selectExport("verify.portable")
        portable.owner.replay(portable.name)
        assertEquals(emptySet(), portable.owner.axiomsOf(portable.name))
    }

    @Test fun anOpaqueAllocationHasAnEmptyFootprintEvenAcrossAnInstalledInterface() {
        val provider = file("provider/fresh/Box.lym", """
            package fresh
            import lym.collections.array.*

            public class Box<A: Type>(private var data: A) {
                public ghost val value: A = this.data
                public fun replace(item: A): Unit #nothrow #terminating #reads {} #modifies {this.value} {
                    this.data = item
                }
            }

            public fun newArray<A: Type>(n: Size, item: A): MutableArray<A,n>
                #nothrow #terminating #reads {} #modifies {} = makeMutableArray<A>(n,item)
        """.trimIndent())
        val header = root.resolve("fresh.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root.resolve("provider")), header) }
        Files.delete(provider)
        val library = LogicLibraryInput(header, publication.sha256)
        val source = """
            package use
            import fresh.*
            import lym.collections.array.MutableArray
            public fun take<A: Type>(a: Box<A>,item: A): Box<A> #nothrow
                #reads {} #modifies {}
                #ensures { a.value == old(a.value) } {
                val fresh = newArray<A>(3,item)
                return Box<A>(item)
            }
        """.trimIndent()
        val consumer = file("consumer/use/Factory.lym", source)
        val compiled = check(consumer, library)
        val name = compiled.declarationName("use.take")
        assertContains(compiled.modules.single().replayDependencies(name).certificates.keys, name.child("\$dataAccess"))
        consumer.writeText(source.replace("return Box<A>", "a.replace(item)\n    return Box<A>"))
        val failure = assertFailsWith<LogicDiagnostic> { check(consumer, library) }
        assertContains(failure.message.orEmpty(), "callee #modifies is not contained")
    }

    @Test fun resolvesEachInstalledNameInTheActualDispatchImage() {
        val workers = file("provider/workers/Ops.lym", """
            package workers
            public fun first(value: Nat): Nat #nothrow #reads {} #modifies {} = value
            public fun second(value: Nat): Nat #nothrow #reads {} #modifies {} = 43
        """.trimIndent())
        val source = file("provider/api/Entry.lym", """
            package api
            import workers.first
            import workers.second
            public fun entry(value: Nat): Nat #nothrow #reads {} #modifies {} {
                val reply = first(value)
                return second(reply)
            }
        """.trimIndent())
        val compiled = CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        val entry = compiled.selectExport("api.entry")
        val linked = entry.owner.linkedEffectAccessOf(entry.name)
        assertEquals(emptySet(), linked.axioms)
        val normal = entry.owner.linkedEffectNormalExitsOf(entry.name)
        assertEquals(emptySet(), normal.axioms)
        assertTrue(preludeName("lym.program.linking.entryNormalInstallLinkedName") in termDependencies(normal.proof, null))
        val proofs = termDependencies(linked.proof, null)
        assertTrue(preludeName("lym.program.linking.entryDataInstallLinkedName") in proofs)
        assertTrue(preludeName("lym.program.semantics.callable.selectedWorkerAfterGrowth") in proofs)

        workers.writeText(workers.readText().replace("second(value: Nat): Nat #nothrow", "second(value: Nat): Nat"))
        val rejected = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(root.resolve("provider"))) }
        }
        assertContains(rejected.message.orEmpty(), "call to '${workers.functionName("workers.second")}' needs a checked #nothrow proof")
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

        public fun recover(cell: Cell,alternate: Cell,issue: Failure,fail: Bool): Nat #nothrow
            #reads {cell.value} #modifies {cell.value} {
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
