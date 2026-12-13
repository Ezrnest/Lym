package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class MeasuredLoopHeapPostJvmTest {
    @TempDir lateinit var root: Path

    @Test fun runsTheCertifiedScanWithAndWithoutAnIteration() {
        val fixture = Path.of("../../tests/fixtures/program-contracts/surface").toAbsolutePath().normalize()
        val dir = Files.createDirectories(root.resolve("summed"))
        val files = listOf("SumMappedLaws.lym", "SumMapped.lym").map { Files.copy(fixture.resolve(it), dir.resolve(it)) }
        val checked = CompilationSession().use { it.check(files, listOf(root)) }

        // Initial sum 11, count 7, spare 23. The three stored inputs are 3, 13 and 5.
        for ((name, expected) in listOf("nonempty" to "(35, (10, 23))", "empty" to "(11, (7, 23))")) {
            val entry = assertNotNull(checked.effectExecutionEntry("summed.$name"))
            val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            val jar = root.resolve("$name.jar")
            generateJvmFixture(verified).compile().writeJar(jar)
            withJvmFixture(jar) { assertEquals(expected, it.display()) }
        }
    }
}
