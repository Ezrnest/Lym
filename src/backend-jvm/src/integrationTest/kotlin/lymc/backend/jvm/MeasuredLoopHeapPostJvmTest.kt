package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.testing.testResource
import lymc.toolchain.CheckedCompilation
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class MeasuredLoopHeapPostJvmTest {
    @TempDir lateinit var root: Path

    private fun CheckedCompilation.execute(name: String, test: (JvmFixtureCall) -> Unit) {
        val entry = assertNotNull(effectExecutionEntry(name))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("$name.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar, test)
    }

    @Test fun nestedCleanupPreservesBothCountersAndPendingExits() {
        val fixture = testResource("fixtures/program-contracts/surface/TransactionCleanup.lym")
        val file = Files.copy(fixture, Files.createDirectories(root.resolve("cleanup")).resolve(fixture.fileName))
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }

        checked.execute("cleanup.run") { run ->
            for (outer in 0..3) for (inner in 0..3) {
                val rounds = outer + 1
                val passes = rounds * (inner + 1)
                assertEquals("(${rounds + passes}, $passes)", run.display(true, outer, inner))
                // Disabled inner loops still test the guard once per outer round.
                assertEquals("($rounds, $rounds)", run.display(false, outer, inner))
            }
        }
        checked.execute("cleanup.exit") { exit ->
            assertEquals("(2, 18)", exit.display(false, false))
            assertEquals("(1, 18)", exit.display(false, true))
            assertEquals("(3, 18)", exit.display(true, false))
            assertEquals("(3, 18)", exit.display(true, true))
        }
    }

    @Test fun omittingTheFinalCleanupOrTheDisabledGuardBreaksItsPostcondition() {
        val fixture = testResource("fixtures/program-contracts/surface/TransactionCleanup.lym")
        val file = Files.createDirectories(root.resolve("cleanup")).resolve(fixture.fileName)
        val source = Files.readString(fixture)
        CompilationSession().use { session ->
            val omissions = listOf(
                "try { break } finally { cell.closed = Nat.Succ(cell.closed) }" to "break",
                "guardPass(tests,false); return" to "return",
            )
            for ((before, after) in omissions) {
                Files.writeString(file, source.replace(before, after))
                val failure = assertFailsWith<IllegalArgumentException>(before) {
                    session.check(listOf(file), listOf(root))
                }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
        }
    }

    @Test fun runsTheCertifiedScanWithAndWithoutAnIteration() {
        val fixture = testResource("fixtures/program-contracts/surface")
        val dir = Files.createDirectories(root.resolve("summed"))
        val files = listOf("SumMappedLaws.lym", "SumMapped.lym").map { Files.copy(fixture.resolve(it), dir.resolve(it)) }
        val checked = CompilationSession().use { it.check(files, listOf(root)) }

        // Initial sum 11, count 7, spare 23. The three stored inputs are 3, 13 and 5.
        for ((name, expected) in listOf("nonempty" to "(35, (10, 23))", "empty" to "(11, (7, 23))")) {
            checked.execute("summed.$name") { assertEquals(expected, it.display()) }
        }
    }
}
