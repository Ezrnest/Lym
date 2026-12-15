package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class CallbackReplyJvmTest {
    @TempDir lateinit var root: Path

    private fun runExample(source: String, entry: String, result: String, vararg rejected: Pair<String, String>) {
        val packageName = entry.substringBefore('.')
        val file = root.resolve(packageName).createDirectories().resolve("$source.lym")
        val original = Path.of("../../tests/fixtures/program-contracts/surface/$source.lym").readText()
        val compilation = CompilationSession().use { session ->
            file.writeText(original)
            val checked = session.check(listOf(file), listOf(root))
            val symbol = checked.declarationName(entry)
            assertTrue(checked.modules.single().replayDependencies(symbol).axioms.isEmpty())
            for ((before, after) in rejected) {
                val bad = original.replace(before, after)
                assertTrue(bad != original)
                file.writeText(bad)
                assertFailsWith<IllegalArgumentException>(bad) { session.check(listOf(file), listOf(root)) }
            }
            checked
        }
        val worker = assertNotNull(compilation.effectExecutionEntry(entry))
        val checked = CheckedEffectMir.verifyErasure(worker, lowerEffectToMir(worker))
        val jar = root.resolve("$source.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals(result, runtime.display()) }
    }

    @Test fun dependentArgumentsKeepTheChosenArray() = runExample("DependentReturnLaw", "dependentlaw.run", "29",
        "f(n,a,b)" to "f(n,b,a)", "left, right -> right" to "left, right -> left")

    @Test fun higherRankedResultKeepsTheActualReply() = runExample("OpenRankedReturn", "raisedcall.run", "41",
        "reply = f(n)" to "reply = f(0)")

    @Test fun copiedAndIndependentCallbacksKeepTheirOwnCaptures() =
        runExample("TwoCallbackEntries", "twoentries.run", "((11, 12), (30, 12))",
            "second = g(following)" to "second = g(n)")
}
