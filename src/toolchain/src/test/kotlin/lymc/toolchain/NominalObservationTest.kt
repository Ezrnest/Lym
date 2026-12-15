package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalObservation
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectProofDirective
import lymc.sir.SirEffectTerminator
import lymc.sir.SirHeapReceiver
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class NominalObservationTest {
    @TempDir lateinit var root: Path

    private val source = """
        package observations
        import lym.core.*

        public class Counter(var calls: Nat, val tag: Nat) {
            public ghost val next: Nat = Nat.Succ(this.calls)
            public ghost val current: Nat = calls
            private ghost val again: Nat = Nat.Succ(calls)
            public ghost val mark: Nat = this.tag
            public fun tick(): Nat #nothrow #ensures { this.current == old(this.next) }
                #ensures { result == this.current } {
                this.calls = Nat.Succ(this.calls)
                return this.calls
            }
        }
        public class Box<A: Type>(var value: A, var version: Nat) {
            public ghost val current: A = this.value
            public ghost val next: Nat = Nat.Succ(this.version)
        }
        public fun put<A: Type>(b: Box<A>, v: A): Unit #nothrow #ensures { b.current == v } {
            b.value = v
        }
        public fun read(c: Box<Nat>): Nat #nothrow #ensures { result == c.current } = c.value
    """.trimIndent()
    private val use = """
        package use
        import lym.core.*
        import observations.*
        public fun count(c: Counter): Nat #nothrow
            #ensures { c.current == old(c.next) } #ensures { result == c.current } = c.tick()
        public fun alias(c: Counter): Nat #nothrow #ensures { result == c.next }
            #ensures { c.current == old(c.next) } {
            ghost val before = c.current
            val other = c
            other.calls = Nat.Succ(c.calls)
            check { c.current == Nat.Succ(before) } by proof { @exact(refl) }
            return Nat.Succ(c.calls)
        }
        public fun tag(c: Counter): Nat #nothrow #ensures { result == c.mark } = c.tag
        public fun stored(c: Box<Nat>,value: Nat): Unit #nothrow #ensures { c.current == value } = put(c,value)
    """.trimIndent()

    @Test fun anUnwitnessedSelectionProvidesNoCompletionOrExitFacts() {
        val file = root.resolve("views").createDirectories().resolve("Packet.lym")
        val program = """
            package views
            import lym.core.*
            import lym.collections.array.*
            public class Packet(var data: MutableArray<Nat,3>,var count: Nat) {
                public ghost val values: Array<Nat,3> = this.data.snapshot()
                public fun touch(): Unit #nothrow #terminating
                    #ensures { this.values == old(this.values) }
                    #ensures { this.count == 1 } {
                    this.count = 1
                }
            }
            public fun set(c: Packet): Unit #nothrow
                #ensures { c.count == Nat.Succ(old(c.count)) } {
                val n = c.count
                c.touch()
                c.count = Nat.Succ(n)
            }

            public fun established(c: Packet): Unit #nothrow #terminating
                #ensures { c.values == old(c.values) }
                #ensures { c.count == 1 } = c.touch()
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(program)
            val checked = session.check(listOf(file), listOf(root)).selectExport("views.set")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for ((bad, reason) in listOf(
                program.replace("c.count == Nat.Succ(old(c.count))", "c.count == 1")
                    .replace("c.count = Nat.Succ(n)", "") to "#ensures",
                program.replaceFirst("fun set(c: Packet): Unit #nothrow", "fun set(c: Packet): Unit #nothrow #terminating") to
                    "current heap position",
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), reason)
            }
        }
    }

    @Test fun genericIntervalWritesPreserveTheOwningObjectButNotTheSelectedSlot() {
        val file = root.resolve("ranges").createDirectories().resolve("Call.lym")
        val program = """
            package ranges
            import lym.core.*
            import lym.collections.array.*
            import lym.math.nat.order.*

            public inductive class Buffers(xs: MutableArray<Nat,3>)
            public class Box(var data: Buffers,var count: Nat)

            public fun change<n: Size>(xs: MutableArray<Nat,n>,i: Index<n>,x: Nat,end: Nat,b: Box): Unit #nothrow #terminating
                #requires static { fits: natLe(end,n.toNat) }
                #requires static { live: Lt<i.value.toNat,end> }
                #reads {xs[0 ..< end]} #modifies {xs[0 ..< end]}
                #ensures { xs.snapshot() == old(xs.snapshot()).updatedIndexed(i,x) } {
                xs.setIndexed(i,x)
            }

            public fun touch(box: Box,i: Index<3>,x: Nat): Unit #nothrow #terminating
                #reads {box.data,box.data.xs} #modifies {box.data.xs,box.count}
                #ensures { box.count == old(box.count) }
                #ensures { box.data.xs == old(box.data.xs) }
                #ensures { box.data.xs.snapshot() == old(box.data.xs.snapshot()).updatedIndexed(i,x) } {
                val xs = box.data.xs
                val fits = check { natLe(3,3) } by proof { @exact(natLeReflexive(3)) }
                val live = check { Lt<i.value.toNat,3> } by proof { @exact(i.valid) }
                change<3>(xs,i,x,3,box) using (fits = fits, live = live)
            }
        """.trimIndent()
        val snapshot = root.resolve("ranges.snapshot")
        val input = CompilationSession().use { session ->
            file.writeText(program)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                program.replace("#modifies {xs[0 ..< end]}", "#modifies {xs[0 ..< end],b.count}")
                    .replace("xs.setIndexed(i,x)", "b.count = x\n    xs.setIndexed(i,x)"),
                program.replace("old(box.data.xs.snapshot()).updatedIndexed(i,x)", "old(box.data.xs.snapshot())"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { restored ->
            restored.checkLibraryFor("ranges.touch").selectExport("ranges.touch")
        }
    }

    @Test fun directFieldEqualitiesUseTheCalledHeapClaimOrItsFrame() {
        val file = root.resolve("direct").createDirectories().resolve("Call.lym")
        val program = """
            package direct
            import lym.core.*

            public class Box(var value: Nat) { public ghost val content: Nat = this.value }
            public fun replace(x: Box,n: Nat): Unit #nothrow #terminating
                #reads {} #modifies {x.value} #ensures {x.content == n} {
                x.value = n
            }
            public fun set(x: Box,n: Nat): Nat #nothrow #terminating
                #reads {} #modifies {x.value} #ensures {result == x.value} {
                replace(x,n)
                return n
            }

            public class Owner(var count: Nat)
            public class State(var value: Nat)
            public fun call(s: State,f: fun(x: Nat): Unit #nothrow #terminating #reads {s.value} #modifies {s.value}): Unit
                #nothrow #terminating #reads {s.value} #modifies {s.value} = f(5)
            public fun via(o: Owner,s: State,user: fun(x: Nat): Unit #nothrow #terminating #reads {s.value} #modifies {s.value}): Unit
                #nothrow #terminating #reads {s.value} #modifies {s.value}
                #ensures { o.count == old(o.count) } = call(s,user)
        """.trimIndent()
        val snapshot = root.resolve("direct.snapshot")
        val input = CompilationSession().use { session ->
            file.writeText(program)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                program.replace("return n", "return 0"),
                program.replace("o: Owner", "o: State").replace("o.count", "o.value"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { restored ->
            restored.checkLibraryFor("direct.via").selectExport("direct.via")
            restored.checkLibraryFor("direct.set").selectExport("direct.set")
        }
    }

    @Test fun matchingAddressesTransportTheReadButNotItsHeapOrField() {
        val file = root.resolve("store").createDirectories().resolve("Source.lym")
        val program = """
            package store
            import lym.core.*
            import lym.collections.array.*

            public inductive class Record<A: Type>(n: Size, data: MutableArray<A,n>): Type
            public class Source<A: Type>(var record: Record<A>,var revision: Nat,var previous: Nat) {
                public ghost val first: Option<A> = this.record.data.snapshot().getOrNone(0)
            }
            public fun observe<A: Type>(x: Source<A>,y: Source<A>): Nat #terminating
                #ensures { x.first == old(x.first) }
                #ensures { y.first == old(y.first) }
                #ensures { result == old(y.revision) } {
                if (sameRef(x,y)) {
                    check { x.record == y.record } by proof { @assumption() }
                    val a = x.record
                    val b = y.record
                    val first = a.data
                    val second = b.data
                    ghost val before = first.snapshot()
                    ghost val after = second.snapshot()
                    check { before.getOrNone(0) == after.getOrNone(0) } by proof { @assumption() }
                    return x.revision
                }
                throw RuntimeException("apart")
            }
        """.trimIndent()
        val snapshot = root.resolve("store.snapshot")
        val input = CompilationSession().use { session ->
            file.writeText(program)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for ((bad, required) in listOf(
                program.replace("sameRef(x,y)", "sameRef(x,x)") to "heap assertion",
                program.replace("after.getOrNone(0)", "after.getOrNone(1)") to "heap assertion",
                program.replace("return x.revision", "return x.previous") to "#ensures",
                program.replace("return x.revision", "y.revision = 0\n        return x.revision") to "#ensures",
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), required)
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { compiler ->
            val observe = compiler.checkLibraryFor("store.observe").selectExport("store.observe")
            observe.owner.replay(observe.name)
            assertEquals(emptySet(), observe.owner.replayDependencies(observe.name).axioms)
        }
    }

    @Test fun anActualNormalReceiptDischargesOnlyTheCalleeFailurePath() {
        val file = root.resolve("store").createDirectories().resolve("Box.lym")
        val program = """
            package store
            import lym.core.*
            import lym.math.nat.order.*
            public class Box(var value: Nat) {
                public fun put(x: Nat): Unit #nothrow #terminating
                    #modifies {this.value} #ensures { this.value == x } {
                    this.value = x
                }
            }
            public fun change(b: Box,v: Nat,refuse: Bool): Unit #terminating
                #ensures { b.value == v }
                #ensures throws { b.value == old(b.value) } {
                if (refuse) { throw RuntimeException("stop") }
                b.value = v
                b.put(v)
            }
        """.trimIndent()
        val snapshot = root.resolve("store.snapshot")
        val input = CompilationSession().use { session ->
            file.writeText(program)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            val partial = program.replace(" #terminating", "").replace(" #ensures { this.value == x }", "")
                .replace("#ensures { b.value == v }", "")
            file.writeText(partial)
            val observed = session.check(listOf(file), listOf(root)).selectExport("store.change")
            observed.owner.replay(observed.name)
            val guard = """#requires { good: Lt(Nat.Zero,x) } else throw RuntimeException("zero")"""
            for (bad in listOf(
                program.replace(" #nothrow", ""),
                partial.replace(" #nothrow", ""),
                program.replace("#modifies", "$guard\n        #modifies"),
                program.replace("b.put(v)", "b.put(0)"),
                program.replace("b.put(v)", "b.put(v)\n    throw RuntimeException(\"after\")"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { compiler ->
            val change = compiler.checkLibraryFor("store.change").selectExport("store.change")
            change.owner.replay(change.name)
            assertEquals(emptySet(), change.owner.replayDependencies(change.name).axioms)
        }
    }

    @Test fun anExitPremiseCanSeparateWritesOnlyWithinItsOwnConclusion() {
        val file = root.resolve("guarded").createDirectories().resolve("Set.lym")
        val program = """
            package guarded
            import lym.core.*
            public class Slot<A: Type>(var cell: A)
            public fun set<A: Type>(x: Slot<A>, y: Slot<A>, z: Slot<A>, a: A, b: A, c: A): Unit
                #terminating #nothrow #reads {} #modifies {x.cell,y.cell,z.cell}
                #ensures { sameRef(y,x) == false -> sameRef(x,z) == false -> x.cell == a }
                #ensures { sameRef(y,z) == false -> y.cell == b }
                #ensures { z.cell == c } {
                x.cell = a
                y.cell = b
                z.cell = c
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(program)
            val set = session.check(listOf(file), listOf(root)).selectExport("guarded.set")
            set.owner.replay(set.name)
            assertEquals(emptySet(), set.owner.replayDependencies(set.name).axioms)
            for (bad in listOf(
                program.replace("sameRef(y,x) == false -> ", ""),
                program.replace("sameRef(x,z) == false", "sameRef(x,z) == true"),
                program.replace("sameRef(y,z) == false -> ", ""),
                program.replace("y.cell = b", "y.cell = c"),
                program.replace("z.cell == c", "x.cell == a"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
        }
    }

    @Test fun anAllocationFrameNeedsTheActualReceiverApartEvenForAProjectedWrite() {
        val file = root.resolve("separate").createDirectories().resolve("Change.lym")
        val program = """
            package separate
            import lym.core.*
            import lym.collections.array.*
            public fun change<A: Type,n: Size>(dst: MutableArray<A,n>,j: Index<n>,x: A): Unit
                #terminating #nothrow #modifies {dst} { dst.setIndexed(j,x) }
            public fun keep<A: Type,n: Size,m: Size>(src: MutableArray<A,m>,dst: MutableArray<A,n>,j: Index<n>,x: A): Unit
                #terminating
                #ensures { src.snapshot() == old(src.snapshot()) } {
                ghost val before = src.snapshot()
                if (sameRef(src,dst)) { throw RuntimeException("alias") }
                change(dst,j,x)
                check { src.snapshot() == before } by proof { @assumption() }
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(program)
            val keep = session.check(listOf(file), listOf(root)).selectExport("separate.keep")
            keep.owner.replay(keep.name)
            assertEquals(emptySet(), keep.owner.replayDependencies(keep.name).axioms)
            for (bad in listOf(
                program.replace("if (sameRef(src,dst))", "if (false)"),
                program.replace("if (sameRef(src,dst))", "if (sameRef(src,dst)) { } else"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "heap assertion")
            }
        }
    }

    @Test fun aReadOnlyViewKeepsTheImageEstablishedByAPreviousWriteOnBothExits() {
        val file = root.resolve("views").createDirectories().resolve("Window.lym")
        val program = """
            package views
            import lym.core.*
            import lym.collections.array.*
            public inductive class Buffer(xs: MutableArray<Nat,3>)
            public class Packet(var store: Buffer) {
                public ghost val image: Array<Nat,3> = this.store.xs.snapshot()
                public fun put(i: Index<3>,v: Nat): Unit #nothrow #terminating
                    #reads {this.image} #modifies {this.store.xs}
                    #ensures { this.image == old(this.image).updatedIndexed(i,v) } {
                    this.store.xs.setIndexed(i,v)
                }
            }
            public class Window(val owner: Packet) {
                public fun read(i: Index<3>,fail: Bool): Nat #terminating
                    #reads {this.owner.image} #modifies {}
                    #ensures { this.owner.image.getIndexed(i) == result } {
                    if (fail) { throw RuntimeException("stop") }
                    return this.owner.store.xs.getIndexed(i)
                }
            }
            public fun round(w: Window,i: Index<3>,v: Nat,fail: Bool): Nat #terminating
                #ensures { w.owner.image == old(w.owner.image).updatedIndexed(i,v) }
                #ensures throws { w.owner.image == old(w.owner.image).updatedIndexed(i,v) } {
                val p = w.owner
                p.put(i,v)
                ghost val written = p.image
                val actual = w.read(i,fail)
                check { written == p.image } by proof { @assumption() }
                return actual
            }
        """.trimIndent()
        val snapshot = root.resolve("window.snapshot")
        val input = CompilationSession().use { compiler ->
            file.writeText(program)
            val digest = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                program.replace("#modifies {}", "#modifies {this.owner.store.xs}"),
                program.replace("throws { w.owner.image == old(w.owner.image).updatedIndexed(i,v)", "throws { w.owner.image == old(w.owner.image)"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
                assertTrue(failure.message.orEmpty().let { "#ensures" in it || "heap assertion" in it }, failure.message)
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { compiler ->
            val entry = compiler.checkLibraryFor("views.round").selectExport("views.round")
            entry.owner.replay(entry.name)
            assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
        }
    }

    @Test fun anAccessFramePreservesTheCurrentProjectionOnBothExits() {
        val file = root.resolve("kept").createDirectories().resolve("Box.lym")
        val program = """
            package kept
            import lym.core.*
            import lym.collections.array.*
            public fun inspect<A: Type,n: Size>(src: MutableArray<A,n>,fail: Bool): Unit #terminating
                #ensures { src.snapshot() == old(src.snapshot()) }
                #ensures throws { src.snapshot() == old(src.snapshot()) } {
                val first = makeMutableArray<Nat>(2,0)
                if (fail) { throw RuntimeException("stop") }
                val second = makeMutableArray<Nat>(3,1)
            }
            public class Box<A: Type>(private var data: MutableArray<A,3>) {
                public ghost val contents: Array<A,3> = this.data.snapshot()
                public fun hold(i: Index<3>,v: A,fail: Bool): Unit #terminating
                    #ensures { this.contents == old(this.contents).updatedIndexed(i,v) }
                    #ensures throws { this.contents == old(this.contents).updatedIndexed(i,v) } {
                    this.data.setIndexed(i,v)
                    val first = makeMutableArray<Nat>(2,0)
                    if (fail) { throw RuntimeException("stop") }
                    val second = makeMutableArray<Nat>(3,1)
                }
            }
        """.trimIndent()
        val snapshot = root.resolve("kept.snapshot")
        val published = CompilationSession().use { session ->
            file.writeText(program)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                program.replace("val second = makeMutableArray<Nat>(3,1)\n    }", "this.data.setIndexed(i,other)\n    }")
                    .replace("v: A,fail", "v: A,other: A,fail"),
                program.replace("throws { this.contents == old(this.contents).updatedIndexed(i,v)", "throws { this.contents == old(this.contents)"),
                program.replace("src: MutableArray<A,n>,fail", "src: MutableArray<A,n>,i: Index<n>,x: A,fail")
                    .replaceFirst("val first = makeMutableArray<Nat>(2,0)", "src.setIndexed(i,x)"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(published)).use { compiler ->
            val hold = compiler.checkLibraryFor("kept.Box").selectExport("kept.Box.hold")
            hold.owner.replay(hold.name)
            val proof = hold.owner.replayDependencies(hold.name)
            assertEquals(emptySet(), proof.axioms)
            assertTrue(proof.certificates.keys.any { it.value.endsWith(".returnedPart") })
        }
    }

    @Test fun selectedSnapshotsFollowTheCapturedFieldAcrossWritesAndLoopRounds() {
        val file = root.resolve("images").createDirectories().resolve("Images.lym")
        val program = """
            package images
            import lym.core.*
            import lym.math.nat.order.*
            import lym.program.loop.*
            import lym.collections.array.*
            public inductive class Storage<A: Type>: Type {
                private case store(n: Size,data: MutableArray<A,n>,spare: MutableArray<A,n>): Storage<A>
            }
            public ghost fun capacityOf<A: Type>(s: Storage<A>): Size = s.n
            public ghost fun items<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)> = s.data
            public ghost fun other<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)> = s.spare
            public inductive class Image<A: Type>(n: Size,data: Array<A,n>)
            public class Container<A: Type>(private var backing: Storage<A>) {
                public ghost val store: Storage<A> = this.backing
                public ghost val contents: Image<A> = Image<A>(capacityOf<A>(this.store),items<A>(this.store).snapshot())
                public fun touch(n: Nat): Unit #nothrow #terminating
                    #reads {this.contents} #modifies {}
                    #ensures { this.contents == old(this.contents) } {
                    ghost val initial = this.contents
                    check { this.contents == initial } by proof { @assumption() }
                    var k = n
                    while (true)
                        #invariant { this.contents == initial }
                        #decreases { k } {
                        ghost val before = k
                        when (k) {
                            case Zero => { break }
                            case Succ(previous) => {
                                check { this.contents == initial } by proof { @assumption() }
                                k = previous
                                check { Lt<k,before> } by proof { @exact(ltSucc(previous)) }
                                continue
                            }
                        }
                    }
                }
            }

            public class Box(var data: MutableArray<Nat,3>) {
                public ghost val contents: Array<Nat,3> = this.data.snapshot()
            }
            public fun update(b: Box,i: Index<3>,v: Nat): Unit #nothrow #terminating
                #ensures { b.contents == old(b.contents).updatedIndexed(i,v) } {
                ghost val initial = b.contents
                b.data.setIndexed(i,v)
                ghost val current = b.contents
                check { current == initial.updatedIndexed(i,v) } by proof { @assumption() }
            }
        """.trimIndent()
        val snapshot = root.resolve("images.snapshot")
        val original = CompilationSession().use { compiler ->
            file.writeText(program)
            val digest = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            file.writeText(program.replace("current == initial.updatedIndexed(i,v)", "current == initial"))
            assertContains(assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }.message.orEmpty(),
                "prove the heap assertion")
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(original)).use { compiler ->
            for (name in listOf("images.update", "images.Container.touch")) {
                val entry = compiler.checkLibraryFor(name).selectExport(name)
                assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
            }
        }
        val library = PublishedLogicLibrary.read(original).contents
        val module = library.modules.getValue("images")
        val name = module.functionName("images.update")
        val step = module.steps.single { (it.candidate as? DeclarationCandidate.EffectProgram)?.sir?.name == name }
        val worker = step.candidate as DeclarationCandidate.EffectProgram
        val sir = worker.sir
        val freezes = sir.blocks.flatMap { it.proofDirectives }.filterIsInstance<SirEffectProofDirective.Freeze>()
        assertEquals(2, freezes.size)
        val first = freezes.first()
        for ((tamper, reason) in listOf(
            first.copy(images = emptyList()) to "changes its selected image",
            first.copy(images = first.images + first.images) to "distinct paths",
            first.copy(id = freezes.last().id) to "frozen observation",
        )) {
            val blocks = sir.blocks.map { block ->
                block.copy(proofDirectives = block.proofDirectives.map { if (it === first) tamper else it })
            }
            val altered = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks, sir.errorType,
                sir.arguments.requirements, sir.pure, sir.coreErrorType, entryObservations = sir.arguments.entryObservations)
            val steps = module.steps.map { if (it === step) step.copy(candidate = worker.copy(sir = altered)) else it }
            val bytes = LogicLibraryCodec.encode(library.copy(modules = mapOf("images" to module.copy(steps = steps))))
            val forged = LogicLibraryInput.localSnapshot(Files.write(root.resolve("wrong.snapshot"), bytes), ArtifactIdentity.content(bytes).hex)
            assertContains(assertFailsWith<LogicInputError> {
                CompilationSession(listOf(forged)).use { it.checkLibraryFor("images.update") }
            }.message.orEmpty(), reason)
        }
    }

    @Test fun anImageOfAnOpaqueRecordUsesTheSelectedArrayAtEachHeap() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val program = """
            package cells
            import lym.core.*
            import lym.collections.array.*
            public inductive class Storage<A: Type>: Type {
                private case store(n: Size,data: MutableArray<A,n>,spare: MutableArray<A,n>): Storage<A>
            }
            public ghost fun capacityOf<A: Type>(s: Storage<A>): Size = s.n
            public ghost fun items<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)> = s.data
            public ghost fun other<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)> = s.spare
            public inductive class Image<A: Type>(n: Size,data: Array<A,n>)
            public class Container<A: Type>(private var backing: Storage<A>) {
                public ghost val store: Storage<A> = this.backing
                public ghost val contents: Image<A> = Image<A>(capacityOf<A>(this.store),items<A>(this.store).snapshot())
                public fun touch(): Unit #nothrow #terminating
                    #reads {this.contents} #modifies {}
                    #ensures { this.contents == old(this.contents) } {
                    val oldStore = this.backing
                    val xs = oldStore.data.snapshot()
                }
                public fun switchTo(next: Storage<A>): Unit #nothrow #terminating
                    #reads {} #modifies {this.store}
                    #ensures { this.contents == Image<A>(capacityOf<A>(next),old(items<A>(next).snapshot())) } {
                    this.backing = next
                }
            }
            public fun pack<A: Type>(n: Size,src: MutableArray<A,n>,spare: MutableArray<A,n>): Container<A> #nothrow #terminating
                #ensures { result.contents == Image<A>(n,old(src.snapshot())) } = Container<A>(Storage.store<A>(n,src,spare))
        """.trimIndent()
        val snapshot = root.resolve("implementation.snapshot")
        val header = root.resolve("image.lymi")
        val (implementation, surface) = CompilationSession().use { session ->
            provider.writeText(program)
            val replay = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val abi = session.publishInterface(listOf(provider), listOf(providerRoot), header)
            for (bad in listOf(
                program.replace("Storage.store<A>(n,src,spare)", "Storage.store<A>(n,spare,src)"),
                program.replace("result.contents", "old(result.contents)"),
            )) {
                provider.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(provider), listOf(providerRoot)) }
            }
            provider.writeText(program.replace("Image<A>(capacityOf<A>(next),old(items<A>(next).snapshot()))",
                "old(this.contents)").replace("#reads {}", "#reads {items<A>(next)}"))
            assertContains(assertFailsWith<LogicDiagnostic> {
                session.check(listOf(provider), listOf(providerRoot))
            }.message.orEmpty(), "#ensures")
            LogicLibraryInput.localSnapshot(snapshot, replay) to LogicLibraryInput(header, abi.sha256)
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        val use = """
            package use
            import cells.*
            import lym.core.*
            import lym.collections.array.*
            public fun independent<A: Type>(c: Container<A>): Unit #nothrow #terminating
                #reads {c.contents} #modifies {}
                #ensures { c.contents == old(c.contents) } {
                ghost val initial = c.contents
                c.touch()
                check { c.contents == initial } by proof { @assumption() }
            }
            public fun install<A: Type>(c: Container<A>, next: Storage<A>): Unit #nothrow #terminating
                #ensures { c.contents == Image<A>(capacityOf<A>(next),old(items<A>(next).snapshot())) } = c.switchTo(next)
            public class Window<A: Type>(val owner: Container<A>)
            public fun observe<A: Type>(w: Window<A>): Unit #nothrow #terminating
                #reads {w.owner.contents} #modifies {}
                #ensures { w.owner.contents == old(w.owner.contents) } = w.owner.touch()
            public fun again<A: Type>(n: Size,src: MutableArray<A,n>,spare: MutableArray<A,n>): Container<A> #nothrow #terminating
                #ensures { result.contents == Image<A>(n,old(src.snapshot())) } = pack<A>(n,src,spare)
            public class Tracker(var value: Nat)
            public fun holder<A: Type>(c: Container<A>,t: Tracker,visit: (fun(x: Container<A>,history: Tracker): Unit #throws Exception
                #reads {x.contents,history.value} #modifies {history.value}
                #ensures { history.value == Nat.Succ(old(history.value)) }
                #ensures throws { history.value == Nat.Succ(old(history.value)) })): Unit #throws Exception
                #ensures { t.value == Nat.Succ(Nat.Succ(old(t.value))) }
                #ensures throws { c.contents == old(c.contents) }
                #ensures { c.contents == old(c.contents) } {
                visit(c,t)
                visit(c,t)
            }
            public fun hold<A: Type>(c: Container<A>,fail: Bool): Unit #terminating
                #ensures { c.contents == old(c.contents) }
                #ensures throws { c.contents == old(c.contents) } {
                val first = makeMutableArray<Nat>(1,2)
                if (fail) { throw RuntimeException("stop") }
                c.touch()
                val second = makeMutableArray<Nat>(2,3)
            }
        """.trimIndent()
        for (input in listOf(implementation, surface)) CompilationSession(listOf(input)).use { compiler ->
            // The public image is usable without importing the backing module.
            val opaque = use.substringBefore("public fun install").replace("import lym.collections.array.*", "")
            client.writeText(opaque)
            val independent = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.independent")
            independent.owner.replay(independent.name)
            for (illegal in listOf(
                "public fun hidden<A: Type>(c: Container<A>): Storage<A> #nothrow = c.backing",
                "public fun raw(x: MutableArray<Nat,3>): Unit #nothrow {}",
            )) {
                client.writeText(opaque + "\n" + illegal)
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            client.writeText(use)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val install = checked.selectExport("use.install")
            assertEquals(emptySet(), install.owner.replayDependencies(install.name).axioms)
            val again = checked.selectExport("use.again")
            assertEquals(emptySet(), again.owner.replayDependencies(again.name).axioms)
            val observation = checked.selectExport("use.observe")
            observation.owner.replay(observation.name)
            client.writeText(use.replace("w.owner.contents == old(w.owner.contents)",
                "w.owner.contents == Image<A>(capacityOf<A>(old(w.owner.store)),old(other<A>(w.owner.store).snapshot()))"))
            assertContains(assertFailsWith<LogicDiagnostic> {
                compiler.check(listOf(client), listOf(clientRoot))
            }.message.orEmpty(), "#ensures")
            for (bad in listOf(use.replace("items<A>(next)", "other<A>(next)"),
                use.replace("pack<A>(n,src,spare)", "pack<A>(n,spare,src)"),
                use.replace("#reads {c.contents}", "#reads {c.store}"),
                use.replace("#modifies {history.value}", "#modifies {history.value,x.contents}"),
                use.replace("Nat.Succ(Nat.Succ(old(t.value)))", "Nat.Succ(old(t.value))"))) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
        }
        val contents = PublishedLogicLibrary.read(implementation).contents
        val module = contents.modules.getValue("cells")
        val step = module.steps.single { it.candidate is DeclarationCandidate.NominalClass }
        val box = step.candidate as DeclarationCandidate.NominalClass
        val model = box.recipe.observations.last()
        val path = model.snapshots.single()
        for (wrong in listOf(SirHeapReceiver.Parameter(1, path.projections), SirHeapReceiver.Parameter(0))) {
            val altered = NominalObservation(model.spelling, false, model.inputs, model.type, model.body, snapshots = listOf(wrong))
            val recipe = NominalClassRecipe(box.recipe.parameters, typeParameters = box.recipe.typeParameters,
                universeParameters = box.recipe.universeParameters, observations = box.recipe.observations.dropLast(1) + altered)
            val replacement = step.copy(candidate = DeclarationCandidate.NominalClass(box.name, recipe, true, box.members))
            val steps = module.steps.map { if (it === step) replacement else it }
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("cells" to module.copy(steps = steps))))
            val file = Files.write(root.resolve("wrong-image-${wrong.index}.snapshot"), bytes)
            val forged = LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)
            val failure = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(forged)).use { it.checkLibraryFor("cells.Container") }
            }
            val reason = if (wrong.index == 1) "unknown snapshot input" else "a snapshot property needs a checked indexed object"
            assertContains(failure.message.orEmpty(), reason)
        }
    }

    @Test fun anOpaqueSelectorCanDescribeAnArrayWithoutExportingRuntimeAccess() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val definitions = """
            package cells
            import lym.core.*
            import lym.collections.array.*
            public inductive class Storage<A: Type>: Type {
                private case store(n: Size,data: MutableArray<A,n>,spare: MutableArray<A,n>): Storage<A>
            }
            public ghost fun capacityOf<A: Type>(s: Storage<A>): Size = s.n
            public ghost fun items<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)> = s.data
            public ghost fun other<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)> = s.spare
            public inductive class Image<A: Type>(n: Size,data: Array<A,n>)
            public class Container<A: Type>(private var backing: Storage<A>) {
                public ghost val store: Storage<A> = this.backing
                public fun touch(): Unit #nothrow #terminating #reads {this.store,items<A>(this.store)} #modifies {}
                    #ensures { Image<A>(capacityOf<A>(this.store),items<A>(this.store).snapshot()) == old(Image<A>(capacityOf<A>(this.store),items<A>(this.store).snapshot())) } {
                    val oldStore = this.backing
                    val xs = oldStore.data.snapshot()
                }
            }
            public fun put<A: Type>(s: Storage<A>,x: A,i: Index<capacityOf<A>(s)>): Unit #nothrow #terminating #reads {items<A>(s)[i]} #modifies {items<A>(s)[i]}
                #ensures { items<A>(s).snapshot() == old(items<A>(s).snapshot()).updatedIndexed(i,x) } {
                s.data.setIndexed(i,x)
            }
            public fun inspect<A: Type>(s: Storage<A>, f: (fun(p: Storage<A>): Unit #nothrow #reads {items<A>(p)} #modifies {})): Unit
                #nothrow #reads {items<A>(s)} #modifies {} { f(s) }
        """.trimIndent()
        val snapshot = root.resolve("implementation.snapshot")
        val header = root.resolve("items.lymlib")
        val (implementation, surface) = CompilationSession().use { session ->
            provider.writeText(definitions)
            val replay = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val abi = session.publishInterface(listOf(provider), listOf(providerRoot), header)
            provider.writeText(definitions.replace("#modifies {items<A>(s)[i]}", "#modifies {other<A>(s)[i]}"))
            assertContains(assertFailsWith<LogicDiagnostic> {
                session.check(listOf(provider), listOf(providerRoot))
            }.message.orEmpty(), "#modifies")
            provider.writeText(definitions.replace("items<A>(this.store)", "this.store.data"))
            assertContains(assertFailsWith<CoreKernelException> {
                session.check(listOf(provider), listOf(providerRoot))
            }.message.orEmpty(), "private")
            LogicLibraryInput.localSnapshot(snapshot, replay) to LogicLibraryInput(header, abi.sha256)
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        val program = """
            package use
            import cells.*
            import lym.core.*
            import lym.collections.array.*
            public fun relay<A: Type>(c: Container<A>): Unit #nothrow #terminating
                #reads {c.store,items<A>(c.store)} #modifies {}
                #ensures { Image<A>(capacityOf<A>(c.store),items<A>(c.store).snapshot()) == old(Image<A>(capacityOf<A>(c.store),items<A>(c.store).snapshot())) } = c.touch()
            public fun update<A: Type>(s: Storage<A>,x: A,i: Index<capacityOf<A>(s)>): Unit #nothrow #terminating
                #reads {items<A>(s)[i]} #modifies {items<A>(s)[i]}
                #ensures { items<A>(s).snapshot() == old(items<A>(s).snapshot()).updatedIndexed(i,x) } = put<A>(s,x,i)
        """.trimIndent()
        for (input in listOf(implementation, surface)) CompilationSession(listOf(input)).use { compiler ->
            fun checkSource(text: String) = compiler.check(listOf(client.also { it.writeText(text) }), listOf(clientRoot))
            val entry = checkSource(program).selectExport("use.update")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            for (bad in listOf(
                program.replace("#modifies {items<A>(s)[i]}", "#modifies {other<A>(s)[i]}"),
                program.replace("items<A>(s).snapshot()", "other<A>(s).snapshot()"),
                program.replace("= put<A>(s,x,i)", "= items<A>(s).setIndexed(i,x)"),
                program.replace("= put<A>(s,x,i)", "= s.data.setIndexed(i,x)"),
            )) assertFailsWith<LogicDiagnostic>(bad) { checkSource(bad) }
        }
    }

    @Test fun eachUseReadsTheSelectedHeapAndOnlyLocalSnapshotsFreezeTheOldValue() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("observations").createDirectories().resolve("Counter.lym")
        provider.writeText(source)
        val snapshot = root.resolve("implementation.snapshot")
        val header = root.resolve("observations.lymlib")
        val (implementation, surface) = CompilationSession().use { session ->
            val replay = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val abi = session.publishInterface(listOf(provider), listOf(providerRoot), header)
            LogicLibraryInput.localSnapshot(snapshot, replay) to LogicLibraryInput(header, abi.sha256)
        }
        Files.delete(provider)
        val module = assertNotNull(PublishedLogicLibrary.read(surface).contents.modules.getValue("observations").surface)
        val counter = module.nominalClasses.single { it.name.value == "observations.Counter" }
        assertEquals(listOf("calls", "tag"), counter.fields.map { it.spelling })
        assertEquals(listOf("next", "current", "mark"), counter.observations.map { it.spelling })
        assertEquals(listOf(listOf(0), listOf(0), listOf(1)), counter.observations.map { it.inputs })

        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        for (input in listOf(implementation, surface)) CompilationSession(listOf(input)).use { compiler ->
            client.writeText(use)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val alias = checked.selectExport("use.alias")
            assertEquals(emptySet(), alias.owner.replayDependencies(alias.name).axioms)
            for (bad in listOf(
                use.replace("old(c.next)", "old(c.current)"),
                use.replace("c.current == Nat.Succ(before)", "c.current == before"),
                use.replace("c.current == Nat.Succ(before)", "before == c.current"),
                use.replace("result == c.next", "result == c.again"),
                use.replace("return Nat.Succ(c.calls)", "return c.next"),
                use.replace("c.current == value", "c.current == 0"),
                use.replace("other.calls =", "other.current ="),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(client), listOf(clientRoot)) }
            }
        }
    }

    @Test fun anEntryObservationIsAboutTheInvokedReceiverAtTheTimeOfEachCall() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Counter.lym")
        val source = """
            package cells
            import lym.core.*
            import lym.math.nat.order.*
            public class Counter(var stored: Nat, var other: Nat) {
                public ghost val current: Nat = this.stored
                public fun tick(): Nat #terminating #nothrow #ensures { this.current == Nat.Succ(old(this.current)) }
                    #ensures { result == this.current } {
                    this.stored = Nat.Succ(this.stored)
                    return this.stored
                }
            }
            public fun guarded(c: Counter,n: Nat): Nat #nothrow #terminating #requires { c.current == n }
                #ensures { c.current == Nat.Succ(n) } = c.tick()
            public fun checked(c: Counter,n: Nat): Nat #nothrow #requires static { c.current == n }
                #ensures { c.current == Nat.Succ(n) } = c.tick()
        """.trimIndent()
        val snapshot = root.resolve("counter.snapshot")
        val header = root.resolve("counter.lymlib")
        val inputs = CompilationSession().use { compiler ->
            for (bad in listOf(
                source.replace("c.current == n", "c.other == n"),
                source.replace("= c.tick()", "{ c.tick(); return c.tick() }"),
            )) {
                provider.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(providerRoot)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
            provider.writeText(source)
            val digest = compiler.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val abi = compiler.publishInterface(listOf(provider), listOf(providerRoot), header)
            listOf(LogicLibraryInput.localSnapshot(snapshot, digest), LogicLibraryInput(header, abi.sha256))
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Calls.lym")
        val use = """
            package use
            import cells.*
            import lym.core.*
            public fun advance(c: Counter,n: Nat): Nat #terminating #ensures { c.current == Nat.Succ(n) } = guarded(c,n)
            public fun forward(c: Counter,n: Nat): Nat #nothrow #requires static { c.current == n }
                #ensures { c.current == Nat.Succ(n) } = guarded(c,n)
            public fun write(c: Counter,n: Nat): Nat #nothrow #ensures { c.current == Nat.Succ(n) } {
                c.stored = n
                return guarded(c,n)
            }
            public fun initialize(c: Counter,n: Nat): Nat #nothrow #ensures { c.current == Nat.Succ(n) } {
                c.stored = n
                return checked(c,n)
            }
        """.trimIndent()
        for (input in inputs) CompilationSession(listOf(input)).use { compiler ->
            client.writeText(use)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (name in listOf("use.advance", "use.forward", "use.write", "use.initialize")) {
                val entry = checked.selectExport(name)
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
                val program = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val steps = effectTerminators(program.blocks).toList()
                val expected = if (name == "use.advance") 1 else 0
                assertEquals(expected, steps.count { it is SirEffectTerminator.ReadField })
                assertEquals(expected, steps.count { it is SirEffectTerminator.Decide })
            }
            for (bad in listOf(
                use.replace("guarded(c,n)", "guarded(c,Nat.Succ(n))"),
                use.replace("c.stored = n", "c.stored = n; c.stored = 0"),
                use.replace("= guarded(c,n)", "{ c.tick(); return guarded(c,n) }"),
                use.replace("c.stored = n", "c.other = n"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
        }
    }

    @Test fun checkingAnEntryBoundBetweenCallsPreservesTheCurrentObservation() {
        val file = root.resolve("steps").createDirectories().resolve("Box.lym")
        val source = """
            package steps
            import lym.core.*
            import lym.math.nat.order.*
            public class Box(private var count: Size) {
                public ghost val length: Size = this.count
                public fun step(): Unit #nothrow #ensures { this.length == old(this.length) + 1 } {
                    this.count = this.count + 1
                }
                public fun insert(i: Size): Unit
                    #requires { valid: natLe(i.toNat,this.length.toNat) }
                    #ensures { this.length == old(this.length) + 1 } {
                    this.count = this.count + 1
                }
                public fun reset(): Unit #nothrow #ensures { this.length == 0 } { this.count = 0 }
            }
            public fun grow(xs: Box): Unit #ensures { xs.length == (old(xs.length) + 1) + 1 } {
                val alias = xs
                xs.step()
                alias.insert(0)
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(source)
            val entry = compiler.check(listOf(file), listOf(root)).selectExport("steps.grow")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            for (bad in listOf(
                source.replace("xs.step()", "xs.step(); alias.reset()"),
                source.replace("(old(xs.length) + 1) + 1", "old(xs.length) + 1"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
        }
    }

    @Test fun aPublishedValueGuaranteeCanDetermineTheInitialFieldOfANewObject() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        for (total in listOf("", "#terminating")) {
            val source = """
                package cells
                public class Box<A: Type>(private var stored: A) {
                    public ghost val current: A = this.stored
                }
                public fun keep<A: Type>(value: A): A #nothrow $total #ensures { result == value } = value
                public fun put<A: Type>(value: A): Box<A> #nothrow $total
                    #ensures { result.current == value } = Box<A>(keep(value))
            """.trimIndent()
            val library = root.resolve("cells.lymlib")
            val digest = CompilationSession().use { compiler ->
                provider.writeText(source.replace("#ensures { result == value }", ""))
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(providerRoot)) }
                provider.writeText(source)
                compiler.publishInterface(listOf(provider), listOf(providerRoot), library)
            }
            Files.delete(provider)
            val actual = """
                package use
                import cells.*
                public fun fresh<A: Type>(value: A): Box<A> #nothrow $total
                    #ensures { result.current == value } = put(keep(value))
            """.trimIndent()
            CompilationSession(listOf(LogicLibraryInput(library, digest.sha256))).use { compiler ->
                client.writeText(actual)
                val entry = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.fresh")
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
                client.writeText(actual.replace("value: A", "value: A,other: A").replace("put(keep(value))", "put(keep(other))"))
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
        }
    }

    @Test fun unconstrainedLoopExitPreservesThePositionButNotItsContents() {
        val file = root.resolve("steps").createDirectories().resolve("Step.lym")
        val program = """
            package steps
            import lym.core.*
            public class Cell(var value: Nat) {
                public ghost val current: Nat = this.value
            }
            public fun disrupt(c: Cell, count: Bool): Unit #nothrow {
                var i = count
                while (i) { c.value = 0; i = false }
            }
            public fun advance(c: Cell, count: Bool): Unit #nothrow
                #ensures { c.current == Nat.Succ(old(c.current)) } {
                val saved = c.value
                disrupt(c,count)
                c.value = Nat.Succ(saved)
            }
        """.trimIndent()
        for ((index, body) in listOf("disrupt(c,count)", "var j = count; while (j) { c.value = 0; j = false }").withIndex()) {
            val good = program.replace("disrupt(c,count)", body)
            val snapshot = root.resolve("step$index.snapshot")
            val digest = CompilationSession().use { compiler ->
                file.writeText(good)
                compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            }
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
                val entry = compiler.checkLibraryFor("steps.advance").selectExport("steps.advance")
                val replay = entry.owner.replayDependencies(entry.name)
                assertContains(replay.certificates.keys, entry.name.child("\$heapPost\$0"))
                assertEquals(emptySet(), replay.axioms)
            }
            CompilationSession().use { compiler ->
                for (bad in listOf(
                    good.replace("Nat.Succ(saved)", "Nat.Succ(c.value)"),
                    good.replace("c.value = Nat.Succ(saved)", "c.value = saved"),
                    good.replace("#ensures", "#terminating #ensures"),
                )) {
                    file.writeText(bad)
                    assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
                }
            }
        }
    }

    @Test fun logicalMethodsApplyArgumentsAtTheSelectedHeapWithoutRunningCode() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val source = """
            package cells
            import lym.core.*
            public class Box<A: Type>(private var stored: A) {
                public ghost fun displayed(mark: Nat, other: A): Pair<Pair<A,A>,Nat> = ((this.stored,other),mark)
                public ghost fun has(a: A): Prop = this.stored == a
                private ghost fun hidden(flag: Bool): A = this.stored
                public fun show(n: Nat, a: A): Pair<Pair<A,A>,Nat> #nothrow
                    #ensures { result == old(this.displayed(n,a)) } = ((this.stored,a),n)
                public fun put(a: A): Unit #nothrow #terminating #ensures { this.has(a) } { this.stored = a }
            }
        """.trimIndent()
        val snapshot = root.resolve("box.snapshot")
        val header = root.resolve("box.lymlib")
        val inputs = CompilationSession().use { compiler ->
            for (bad in listOf(
                source.replace("((this.stored,other),mark)", "((other,this.stored),mark)"),
                source.replace("= this.stored == a", "= this.has(a)"),
                source.replace("= this.stored == a", "= this.put(a) == Unit.unit"),
            )) {
                provider.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(provider), listOf(providerRoot)) }
            }
            provider.writeText(source)
            val abi = compiler.publishInterface(listOf(provider), listOf(providerRoot), header)
            val digest = compiler.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            listOf(LogicLibraryInput.localSnapshot(snapshot, digest), LogicLibraryInput(header, abi.sha256))
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        val use = """
            package use
            import lym.core.*
            import cells.Box
            public fun set(box: Box<Nat>, n: Nat): Unit #nothrow #ensures { box.has(n) } {
                val alias = box
                alias.put(n)
                check { box.has(n) }
            }
            public fun read(box: Box<Nat>, mark: Nat): Pair<Pair<Nat,Nat>,Nat> #nothrow
                #ensures { result == old(box.displayed(mark,0)) } = box.show(mark,0)
        """.trimIndent()
        for (input in inputs) CompilationSession(listOf(input)).use { compiler ->
            client.writeText(use)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val proof = checked.selectExport("use.read")
            assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
            for (bad in listOf(
                use.replace("box.displayed(mark,0)", "box.displayed(0,mark)"),
                use.replace("old(box.displayed(mark,0))", "box.displayed(mark,0)"),
                use.replace("box.has(n)", "box.hidden(true) == n"),
                use.replace("box.show(mark,0)", "box.displayed(mark,0)"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(client), listOf(clientRoot)) }
            }
        }
    }

    @Test fun anOpaqueFunctionOfPreservedFieldsAlsoStaysEqual() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val source = """
            package cells
            import lym.core.*
            public inductive class Storage<A: Type>: Type {
                private case store(capacity: Size, info: A): Storage<A>
            }
            public ghost fun logical<A: Type>(a: Storage<A>): Size = a.capacity
            public class Box<A: Type>(private var stored: Storage<A>, private var n: Size) {
                public ghost val length: Size = this.n
                public fun size(): Size #nothrow #noescape(this) #terminating
                    #reads {this} #modifies {} #ensures { result == old(this.length) } = this.n
                public ghost val pair: Pair<Size,Size> = (this.n,logical<A>(this.stored))
                public ghost val other: Size = logical<A>(this.stored)
            }
        """.trimIndent()
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        val use = """
            package use
            import cells.*
            public fun count<A: Type>(xs: Box<A>, ys: Box<A>): Size #nothrow #terminating
                #ensures { result == old(xs.length) }
                #ensures { xs.other == old(xs.other) }
                #ensures { xs.pair == old(xs.pair) } = xs.size()
        """.trimIndent()
        fun publish(text: String, name: String): LogicLibraryInput {
            val header = root.resolve(name)
            provider.writeText(text)
            val abi = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), header) }
            Files.delete(provider)
            return LogicLibraryInput(header, abi.sha256)
        }
        val immutable = publish(source, "read.lymlib")
        val mutable = publish(source.replace("#modifies {}", "#modifies {this}"), "write.lymlib")
        CompilationSession(listOf(immutable)).use { compiler ->
            client.writeText(use)
            val proof = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.count")
            assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
            for (bad in listOf(use.replace("old(xs.other)", "old(ys.other)"), use.replace("old(xs.pair)", "old(ys.pair)"))) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            compiler.replaceLibraries(listOf(mutable))
            client.writeText(use)
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "#ensures")
        }
    }

    @Test fun aReadOnlyReceiverFrameOpensAtEachGenericCall() {
        val provider = root.resolve("cells").createDirectories().resolve("Box.lym")
        val source = """
            package cells
            import lym.core.*
            public class Box<A: Type>(private var stored: A, private var n: Size) {
                public ghost val length: Size = this.n
                public fun size(): Size #nothrow #noescape(this) #terminating
                    #reads {this} #modifies {} #ensures { result == old(this.length) } = this.n
                public fun merge(other: Box<A>): Unit
                    #ensures { this.length == old(this.length) + old(other.length) } {
                    val x = this.n
                    val y = other.size()
                    this.n = x + y
                }
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            provider.writeText(source)
            val snapshot = root.resolve("box.snapshot")
            val digest = compiler.writeLocalBuildSnapshot(listOf(provider), listOf(root), snapshot)
            provider.writeText(source.replace("= this.n\n    public fun merge", "{ this.n = this.n; return this.n }\n    public fun merge"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(root)) }
            assertContains(failure.message.orEmpty(), "#modifies")
            Files.delete(provider)
            compiler.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(snapshot, digest)))
            val checked = compiler.checkLibraryFor("cells.Box")
            val entry = checked.selectExport("cells.Box.merge")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
        }
    }

    @Test fun aGenericClientUsesOnlyTheTimeOfObservationPromisedByTheGetter() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val source = """
            package cells
            public class Box<A: Type>(private var stored: A) {
                public ghost val current: A = this.stored
                public fun put(value: A): Unit #nothrow #ensures { this.current == value } { this.stored = value }
                public fun get(): A #nothrow #ensures { result == old(this.current) } = this.stored
            }
        """.trimIndent()
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        client.writeText("""
            package use
            import cells.Box
            public fun setThenGet<A: Type>(c: Box<A>, value: A): A #nothrow #ensures { result == value } {
                c.put(value)
                return c.get()
            }
        """.trimIndent())
        fun publish(name: String, text: String): LogicLibraryInput {
            val header = root.resolve("$name.lymlib")
            provider.writeText(text)
            val abi = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), header) }
            Files.delete(provider)
            return LogicLibraryInput(header, abi.sha256)
        }
        val entry = publish("entry", source)
        val exitOnly = publish("exit", source.replace("old(this.current)", "this.current"))
        val box = assertNotNull(PublishedLogicLibrary.read(entry).contents.modules.getValue("cells").surface)
            .nominalClasses.single()
        assertNotNull(box.opaqueConstructor)
        assertEquals(listOf(lymc.sir.NominalStorage.ARGUMENT), box.fields.map { it.storage })
        CompilationSession(listOf(entry)).use { compiler ->
            val proof = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.setThenGet")
            assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
        }
        CompilationSession(listOf(exitOnly)).use { compiler ->
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(failure.message.orEmpty(), "#ensures")
        }
        assertFailsWith<LogicDiagnostic> { publish("exposed", source.replace("old(this.current)", "old(this.stored)")) }
    }

    @Test fun aSnapshotAfterACallNeedsTheCompletionContract() {
        val file = root.resolve("sealedstate").createDirectories().resolve("Vault.lym")
        val source = """
            package sealedstate
            import lym.core.*
            public class Vault(private var stored: Nat,private var untouched: Nat) {
                public ghost val current: Nat = this.stored
                public ghost val next: Nat = Nat.Succ(this.stored)
                public fun tick(): Nat #terminating #nothrow #ensures { this.current == old(this.next) }
                    #ensures { result == this.current } {
                    this.stored = Nat.Succ(this.stored)
                    return this.stored
                }
            }
            public fun count(c: Vault): Nat #nothrow #ensures { c.current == Nat.Succ(old(c.next)) }
                #ensures { result == c.current } {
                val alias = c
                ghost val before = c.current
                alias.tick()
                check { c.current == Nat.Succ(before) }
                return c.tick()
            }

            public fun main(): Nat #nothrow = count(Vault(4,17))
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(source)
            compiler.check(listOf(file), listOf(root))
            file.writeText(source.replace("#terminating ", ""))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "#terminating")
        }
    }

    @Test fun propertiesAreCheckedOnReplayAndChangingJustTheEquationInvalidatesClients() {
        val file = root.resolve("model").createDirectories().resolve("Box.lym")
        val source = """
            package model
            public class Box(var n: Nat, var other: Bool) {
                public ghost val value: Nat = this.n
            }
        """.trimIndent()
        val snapshot = root.resolve("model.snapshot")
        val original = root.resolve("original.lymlib")
        val next = root.resolve("next.lymlib")
        val (digest, first, second) = CompilationSession().use { session ->
            file.writeText(source)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            val first = session.publishInterface(listOf(file), listOf(root), original)
            file.writeText(source.replace("= this.n", "= 0"))
            Triple(digest, first, session.publishInterface(listOf(file), listOf(root), next))
        }
        Files.delete(file)
        assertNotEquals(first.sha256, second.sha256)
        val client = root.resolve("use").createDirectories().resolve("Client.lym")
        client.writeText("""
            package use
            import model.Box
            public fun get(c: Box): Nat #nothrow #ensures { result == c.value } = c.n
        """.trimIndent())
        CompilationSession(listOf(LogicLibraryInput(original, first.sha256))).use { it.check(listOf(client), listOf(root)) }
        CompilationSession(listOf(LogicLibraryInput(next, second.sha256))).use {
            assertFailsWith<LogicDiagnostic> { it.check(listOf(client), listOf(root)) }
        }

        val input = LogicLibraryInput.localSnapshot(snapshot, digest)
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("model")
        val step = module.steps.single()
        val box = step.candidate as DeclarationCandidate.NominalClass
        val value = box.recipe.observations.single()
        for ((slot, expected) in listOf(1 to "type mismatch", 2 to "unknown field")) {
            val altered = NominalObservation(value.spelling, false, listOf(slot), value.type, value.body)
            val recipe = NominalClassRecipe(box.recipe.parameters, observations = listOf(altered))
            val replacement = step.copy(candidate = DeclarationCandidate.NominalClass(box.name, recipe, true))
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("model" to module.copy(steps = listOf(replacement)))))
            val path = Files.write(root.resolve("wrong-slot-$slot.snapshot"), bytes)
            val forged = LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
            val error = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(forged)).use { it.checkLibraryFor("model.Box") }
            }
            assertContains(error.message.orEmpty(), expected)
        }
    }

    @Test fun definitionsAreTypedAndCannotPerformAnEffectOrDependOnTheirOwnValue() {
        val file = root.resolve("observations").createDirectories().resolve("Counter.lym")
        CompilationSession().use { compiler ->
            for (bad in listOf(
                source.replace("= this.value", "= 0"),
                source.replace("= this.value", "= this.current"),
                source.replace("= this.value", "= old(this.value)"),
                source.replace("= this.value", "= unknown"),
                source.replace("next: Nat = Nat.Succ(this.calls)", "next: Nat = this.tick()"),
                source.replace("val mark:", "val calls:"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
            }
        }
    }
}
