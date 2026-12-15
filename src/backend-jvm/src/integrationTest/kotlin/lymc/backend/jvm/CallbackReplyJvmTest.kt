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

    @Test fun forwardedFactoriesPreserveTheirTerminalPostThroughAnIndexedRecord() =
        runExample("ReturnedFactoryCheck", "stage.higherRun", "(30, 30)",
            "val r = g(29)" to "val r = g(11)", "val r = inner(n)" to "val r = inner(0)")

    @Test fun eachLayerOfAnImportedFactorySuppliesItsOwnCheckedReply() {
        val sources = Path.of("../../tests/fixtures/program-contracts/factories")
        val providerRoot = root.resolve("provider")
        val layers = providerRoot.resolve("factories").createDirectories().resolve("Layers.lym")
        Files.copy(sources.resolve("provider/factories/Layers.lym"), layers)
        val (logic, library) = publishJvmFixtureLibrary(layers, providerRoot, root.resolve("layers.jar"),
            listOf("factories.factory", "factories.start", "factories.selectFor", "factories.selectWriter")) {
            assertTrue(it.trustedAxioms.isEmpty())
        }
        Files.delete(layers)
        val clientRoot = root.resolve("client")
        val file = clientRoot.resolve("factoryclient").createDirectories().resolve("Use.lym")
        val original = sources.resolve("client/factoryclient/Use.lym").readText()
        val compilation = CompilationSession(listOf(logic)).use { session ->
            file.writeText(original)
            val checked = session.check(listOf(file), listOf(clientRoot))
            val owner = checked.modules.single()
            for (name in listOf("apply", "applyNested", "applyForwarded")) {
                assertTrue(owner.replayDependencies(checked.declarationName("factoryclient.$name")).axioms.isEmpty())
            }
            for (changed in listOf(
                original.replaceFirst("val answer = write(value)", "val answer = write(0)"),
                original.replace("return write(value)", "return write(0)"),
                original.replace("answer == value", "answer == 0"),
                original.replace("#nothrow #ensures", "#nothrow #terminating #ensures"),
            )) {
                file.writeText(changed)
                assertFailsWith<IllegalArgumentException>(changed) { session.check(listOf(file), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("factoryclient.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(11, (29, (13, 29)))", runtime.display()) }
    }

    @Test fun dependentArgumentsKeepTheChosenArray() = runExample("DependentReturnLaw", "dependentlaw.run", "29",
        "f(n,a,b)" to "f(n,b,a)", "left, right -> right" to "left, right -> left")

    @Test fun higherRankedResultKeepsTheActualReply() = runExample("OpenRankedReturn", "raisedcall.run", "41",
        "reply = f(n)" to "reply = f(0)")

    @Test fun copiedAndIndependentCallbacksKeepTheirOwnCaptures() =
        runExample("TwoCallbackEntries", "twoentries.run", "((11, 12), (30, 12))",
            "second = g(following)" to "second = g(n)")
}
