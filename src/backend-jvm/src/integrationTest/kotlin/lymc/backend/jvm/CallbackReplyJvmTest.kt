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
import lymc.mir.MirEffectInstruction
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class CallbackReplyJvmTest {
    @TempDir lateinit var root: Path

    private fun runExample(
        source: String, entry: String, result: String, vararg rejected: Pair<String, String>, captures: List<Int>? = null,
    ) {
        val packageName = entry.substringBefore('.')
        val file = root.resolve(packageName).createDirectories().resolve("$source.lym")
        val original = testResource("fixtures/program-contracts/surface/$source.lym").readText()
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
        val mir = lowerEffectToMir(worker)
        val checked = CheckedEffectMir.verifyErasure(worker, mir)
        if (captures != null) {
            val actual = mir.functions.flatMap { it.blocks }.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.BindCallable>().map { it.captures.size }
            assertEquals(captures, actual)
        }
        val jar = root.resolve("$source.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals(result, runtime.display()) }
    }

    @Test fun aWitnessInTheResultClauseIsCheckedAndNeverStored() =
        runExample("ProofOnlyCapture", "proofcapture.run", "(47, 5)",
            "n: Nat -> n" to "n: Nat -> wanted.value",
            "n: Nat -> n" to "n: Nat -> 0", captures = listOf(0))

    @Test fun onlyExecutableCapturesSurviveInOrderOnEitherSideOfAProofIndex() {
        val file = root.resolve("mixedcaptures").createDirectories().resolve("Keep.lym")
        val source = """
            package mixedcaptures

            import lym.core.*

            public inductive class Witness(value: Nat): Type 1
            public type Keep(wanted: Witness) = fun(n: Nat): Pair<Nat,Pair<Nat,Nat>> #nothrow #ensures { (result.first,wanted.value) == (n,wanted.value) }

            public fun make(left: Nat,ghost wanted: Witness,right: Nat): Keep<wanted> #nothrow = { n: Nat -> (n,(left,right)) }

            public fun run(): Pair<Nat,Pair<Nat,Nat>> #nothrow {
                val first = make(13,Witness(11),37)
                return first(47)
            }

        """.trimIndent()
        for (explicit in listOf(true, false)) {
            file.writeText(if (explicit) source else source.replace("ghost wanted", "wanted"))
            val compilation = CompilationSession().use { session -> session.check(listOf(file), listOf(root)) }
            val entry = assertNotNull(compilation.effectExecutionEntry("mixedcaptures.run"))
            val mir = lowerEffectToMir(entry)
            val checked = CheckedEffectMir.verifyErasure(entry, mir)
            val binding = mir.functions.flatMap { it.blocks }.flatMap { it.instructions }
                .filterIsInstance<MirEffectInstruction.BindCallable>().single()
            assertEquals(2, binding.captures.size)
            val jar = root.resolve("mixed-$explicit.jar")
            generateJvmFixture(checked).compile().writeJar(jar)
            withJvmFixture(jar) { runtime -> assertEquals("(47, (13, 37))", runtime.display()) }
        }
    }

    @Test fun nonthrowingViewsKeepTheOriginalHigherRankedHandle() =
        runExample("MixedRankReturn", "mixedrank.run", "(11, 3)",
            "Box<n>(n)" to "Box<n>(0)", "forget(f: Read): Plain" to "forget(f: Plain): Read",
            "fun(n: Nat): Box<n> #nothrow #ensures" to "fun(n: Nat): Box<n> #ensures",
            "fun(n: Nat): Box<n> #nothrow #ensures" to "fun(n: Nat): Box<n> #nothrow #requires { n == 1 } #ensures",
            "return (checked(11),observed(raw(3)))" to
                "val reply = raw(3)\n    check { reply.value == 3 } by proof { @assumption() }\n    return (checked(11),observed(reply))")

    @Test fun anImportedTotalViewSelectsTheSignedOperandAndCanBeForwarded() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("projections").createDirectories().resolve("Select.lym")
        provider.writeText("""
            package projections
            import lym.core.*

            public type Read = fun(n: Nat): Pair<Nat,Nat> #nothrow #ensures { result.first == n }
            public type Plain = fun(n: Nat): Pair<Nat,Nat> #nothrow
            public fun select(left: Read, right: Read): Plain #total = right
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("projection.jar"),
            listOf("projections.select")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val file = clientRoot.resolve("reader").createDirectories().resolve("Use.lym")
        file.writeText("""
            package reader
            import lym.core.*
            import projections.*

            public fun use(f: Plain, n: Nat): Nat #nothrow = f(n).second
            public fun apply(left: Read, right: Read, n: Nat): Pair<Nat,Nat> #nothrow {
                val g = select(left,right)
                return (g(n).second,use(g,n))
            }
            public fun main(): Pair<Nat,Nat> #nothrow {
                val one: Read = { x -> (x,11) }
                val two: Read = { x -> (x,x) }
                return apply(one,two,29)
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { session ->
            session.check(listOf(file), listOf(clientRoot))
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("reader.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(29, 29)", runtime.display()) }
    }

    @Test fun forwardedFactoriesPreserveTheirTerminalPostThroughAnIndexedRecord() =
        runExample("ReturnedFactoryCheck", "stage.higherRun", "(30, 30)",
            "val r = g(29)" to "val r = g(11)", "val r = inner(n)" to "val r = inner(0)")

    @Test fun eachLayerOfAnImportedFactorySuppliesItsOwnCheckedReply() {
        val sources = testResource("fixtures/program-contracts/factories")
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

    @Test fun aCapturedArrayReturnsOnlyTheValueWrittenToTheObservedSlot() =
        runExample("SlotReadBack", "readback.runChecked", "29",
            "arr[1] = value" to "arr[2] = value",
            "arr[1] = value" to "arr[1] = 0",
            "arr[1] = value" to "arr[3] = value",
            "reply == n" to "reply == 0")

    @Test fun dependentArgumentsKeepTheChosenArray() = runExample("DependentReturnLaw", "dependentlaw.run", "29",
        "f(n,a,b)" to "f(n,b,a)", "left, right -> right" to "left, right -> left")

    @Test fun higherRankedResultKeepsTheActualReply() = runExample("OpenRankedReturn", "raisedcall.run", "41",
        "reply = f(n)" to "reply = f(0)")

    @Test fun copiedAndIndependentCallbacksKeepTheirOwnCaptures() =
        runExample("TwoCallbackEntries", "twoentries.run", "((11, 12), (30, 12))",
            "second = g(following)" to "second = g(n)")
}
