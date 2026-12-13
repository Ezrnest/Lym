package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import org.junit.jupiter.api.io.TempDir

class MeasuredLoopHeapPostTest {
    @TempDir lateinit var root: Path

    @Test fun replaysTheSnapshotAndFieldClaimsOfTheSameMeasuredLoopExit() {
        val fixture = Path.of("../../tests/fixtures/program-contracts/surface").toAbsolutePath().normalize()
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
