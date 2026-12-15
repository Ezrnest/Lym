package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class MeasuredLoopHeapPostTest {
    @TempDir lateinit var root: Path

    @Test fun aMeasuredIterationChecksItsLocalWitnessAndActualHeapSeparately() {
        val example = testResource("fixtures/program-contracts/surface/GhostLoopHeap.lym")
        val file = Files.copy(example, Files.createDirectories(root.resolve("gcombined")).resolve("Consume.lym"))
        val source = Files.readString(file)
        val snapshot = root.resolve("combined.snapshot")
        val input = CompilationSession().use { compiler ->
            val digest = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for ((variant, reason) in listOf(
                source.replace("c.remaining = rest", "c.remaining = seed") to "establish the heap invariant",
                source.replace("model = Model(rest)", "model = Model(seed)") to "loop back edge",
                source.replace("c.remaining == rest", "c.remaining == model.left") to "changing ghost witness",
            )) {
                Files.writeString(file, variant)
                val failure = assertFailsWith<IllegalArgumentException>(variant) { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), reason)
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { compiler ->
            val entry = compiler.checkLibraryFor("gcombined.consume").selectExport("gcombined.consume")
            val replay = entry.owner.replayDependencies(entry.name)
            assertContains(replay.certificates.keys, entry.name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())
        }
    }

    @Test fun loopOnlyObservationsUseTheCallersActualIterationForFrames() {
        val file = Files.createDirectories(root.resolve("visits")).resolve("Visit.lym")
        val program = """
            package visits
            import lym.core.*
            import lym.math.nat.order.*
            import lym.collections.array.*

            public class Counter(var n: Nat)
            public fun traverse<A: Type,m: Size>(src: MutableArray<A,m>,c: Counter,n: Nat,
                visit: fun(state: Counter,a: MutableArray<A,m>): Unit #nothrow #terminating
                    #reads {a,state.n} #modifies {state.n}): Unit #nothrow #terminating {
                ghost val before = src.snapshot()
                var k = n
                while (true)
                    #invariant { src.snapshot() == before }
                    #decreases { k } {
                    ghost val oldK = k
                    when (k) {
                        case Zero => { break }
                        case Succ(previous) => {
                            visit(c,src)
                            visit(c,src)
                            k = previous
                            check { Lt<k,oldK> } by proof { @exact(ltSucc(previous)) }
                            continue
                        }
                    }
                }
            }
        """.trimIndent()
        val snapshot = root.resolve("visits.snapshot")
        val input = CompilationSession().use { compiler ->
            Files.writeString(file, program)
            val digest = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.writeString(file, program.replace("#modifies {state.n}", "#modifies {state.n,a}"))
            val failure = assertFailsWith<IllegalArgumentException> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "establish the heap invariant")
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { compiler ->
            val entry = compiler.checkLibraryFor("visits.traverse").selectExport("visits.traverse")
            val replay = entry.owner.replayDependencies(entry.name)
            assertContains(replay.certificates.keys, entry.name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())
        }
    }

    @Test fun observingAnAssignmentRetainsEarlierProofsAndFrozenInputsInTheirOwnScope() {
        val file = Files.createDirectories(root.resolve("positions")).resolve("First.lym")
        val program = """
            package positions
            import lym.core.*
            import lym.logic.*
            import lym.collections.array.*
            import lym.math.nat.order.*

            public fun first<A: Type,n: Size>(xs: MutableArray<Option<A>,n>,top: Index<n>): Index<n>
                #nothrow #terminating #reads {xs} #modifies {}
                #ensures { result.value == 0 }
                #ensures { xs.snapshot() == old(xs.snapshot()) } {
                ghost val before = xs.snapshot()
                var index: Index<n> = top
                var remaining: Nat = top.value.toNat
                check { Lt<remaining,n.toNat> } by proof { @exact(top.valid) }
                while (true)
                    #invariant { Lt<remaining,n.toNat> }
                    #invariant { xs.snapshot() == before }
                    #decreases { remaining } {
                    ghost val prior = remaining
                    when (remaining) {
                        case Zero => {
                            val inside = check { Lt<Nat.Zero,n.toNat> } by proof { @assumption() }
                            val here = Index<n>(Size(Nat.Zero),inside)
                            ghost val now = xs.snapshot()
                            val same = check { here.value == 0 } by proof { @exact(refl) }
                            val held = check { now == before } by proof { @assumption() }
                            check { And<here.value == 0,now == before> } by proof { @exact(And(same,held)) }
                            index = here
                            break
                        }
                        case Succ(previous) => {
                            val outside = check { Lt<Nat.Succ(previous),n.toNat> } by proof { @assumption() }
                            check { Lt<previous,n.toNat> } by proof { @exact(natLeOfSucc(Nat.Succ(previous),n.toNat,outside)) }
                            remaining = previous
                            check { Lt<remaining,prior> } by proof { @exact(ltSucc(previous)) }
                            continue
                        }
                    }
                }
                return index
            }
        """.trimIndent()
        val snapshot = root.resolve("positions.snapshot")
        val input = CompilationSession().use { session ->
            Files.writeString(file, program)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                program.replace("result.value == 0", "result.value == top.value"),
                program.replace("index = here", "index = top"),
            )) {
                Files.writeString(file, bad)
                val failure = assertFailsWith<IllegalArgumentException>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(file)
        CompilationSession(listOf(input)).use { compiler ->
            val entry = compiler.checkLibraryFor("positions.first").selectExport("positions.first")
            entry.owner.replay(entry.name)
            assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
        }
    }

    @Test fun replaysTheSnapshotAndFieldClaimsOfTheSameMeasuredLoopExit() {
        val fixture = testResource("fixtures/program-contracts/surface")
        val dir = Files.createDirectories(root.resolve("summed"))
        val laws = Files.copy(fixture.resolve("SumMappedLaws.lym"), dir.resolve("SumMappedLaws.lym"))
        val source = Files.copy(fixture.resolve("SumMapped.lym"), dir.resolve("SumMapped.lym"))
        val files = listOf(laws, source)
        val archive = root.resolve("summed.snapshot")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(files, listOf(root), archive) }

        // The snapshot must still replay the original worker after its source changes.
        Files.writeString(source, Files.readString(source).replace(
            "acc.spare == old(acc.spare)", "acc.spare == Nat.Succ(old(acc.spare))"))
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        CompilationSession(listOf(input)).use { session ->
            val symbol = "summed.sumMapped"
            val entry = session.checkLibraryFor(symbol).selectExport(symbol)
            val replay = entry.owner.replayDependencies(entry.name)
            assertContains(replay.certificates.keys, entry.name.child("\$termination"))
            for (index in 0..2) assertContains(replay.certificates.keys, entry.name.child("\$heapPost\$$index"))
            assertTrue(replay.axioms.isEmpty())
        }

        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(files, listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "could not establish #ensures")
    }

    @Test fun anOrdinaryFieldWritePreservesAnArrayButAnotherArrayParameterMayAliasIt() {
        val file = Files.createDirectories(root.resolve("views")).resolve("Observe.lym")
        val program = """
            package views
            import lym.core.*
            import lym.collections.array.*
            public class Tally(var sum: Nat)
            public fun observe(a: MutableArray<Nat,2>, b: MutableArray<Nat,2>, i: Index<2>, t: Tally): Nat
                #terminating #nothrow #ensures { a.snapshot() == old(a.snapshot()) } {
                t.sum = 3
                return t.sum
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            Files.writeString(file, program)
            compiler.check(listOf(file), listOf(root))
            for (receiver in listOf("a", "b")) {
                Files.writeString(file, program.replace("return t.sum", "$receiver.setIndexed(i,7)\n    return t.sum"))
                val failure = assertFailsWith<IllegalArgumentException> { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
        }
    }
}
