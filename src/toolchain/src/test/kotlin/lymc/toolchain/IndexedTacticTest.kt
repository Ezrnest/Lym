package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class IndexedTacticTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val tests = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests") }.first { Files.isDirectory(it.resolve("installed-toolchain/indexed")) }
    private val indexed = tests.resolve("installed-toolchain/indexed")

    private fun publish(relative: String, text: String = indexed.resolve(relative).readText()): LogicLibraryInput {
        val module = relative.substringBeforeLast('/').replace('/', '.')
        val input = source(relative, text)
        val library = root.resolve("$module.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(input), roots, library, module) }
        Files.delete(input)
        return LogicLibraryInput(library, publication.sha256)
    }

    @Test fun generatedBranchesRespectBothFieldsOuterHypothesesAndGeneralizedParameters() {
        val inputs = listOf(publish("induction/Index.lymx"), publish("balanced/Tree.lymx"))
        val text = indexed.resolve("client/Mirror.lymx").readText()
        val file = source("client/Mirror.lymx", text)
        CompilationSession(inputs).use { session ->
            val log = LogicObservations(recordTactics = true)
            val checked = session.inspect(listOf(file), roots, log)
            fun dependencies(name: String): Set<LName> {
                val theorem = LName("client.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(emptySet(), report.axioms)
                return report.opaqueTheorems
            }
            for (name in listOf("generated", "handwritten", "explicit", "generalized", "nested")) {
                assertEquals(setOf(LName("balanced.join")), dependencies(name), name)
            }
            assertEquals(emptySet(), dependencies("fixed"))
            val traces = checkNotNull(log.tacticTrace)
            assertEquals(5, traces.size)
            for (trace in traces.dropLast(1)) {
                assertEquals(listOf("induct", "exact"), trace.events.map { it.operation })
                assertEquals("balanced.Tree.fork", trace.events.last().branch)
            }
            assertEquals(listOf("induct"), traces.last().events.map { it.operation })
            fun reject(before: String, after: String, message: String) {
                val changed = text.replaceFirst(before, after)
                file.writeText(changed)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(failure.message.orEmpty(), message)
                assertEquals(text.lines().indexOfFirst { before in it } + 1, failure.span.start.line)
            }
            reject("tree, dependentJoin<A>", "tree, join<A>", "type mismatch")
            reject("tree, join<A>", "tree, dependentJoin<A>", "type mismatch")
            reject("@byIndex(tree, join<A>) { @exact(refl) }",
                "@byIndex(tree, join<A>) { @assumption() }", "base plan did not close")
            reject("k, left, first, right, second", "k, left, second, right, first", "type mismatch")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun sameStrategyReadsTheActualIndexOfAnIndependentlyDefinedVector() {
        val tactic = publish("induction/Index.lymx")
        val vector = "fixture/vector/Vec.lymx"
        val data = publish(vector, tests.resolve("fixtures/language/packages/$vector").readText())
        val text = """
            package client
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            import fixture.vector.*
            import induction.byIndex
            universe u
            public theorem byLength<A: Type u, n: Nat>(P: Nat -> Prop, base: P(Zero),
                step: (k: Nat) -> Vec<A, k> -> P(k) -> P(Succ(k)), xs: Vec<A, n>): P(n) by proof {
                @byIndex(xs, step) { @exact(base) }
            }
        """.trimIndent()
        val file = source("client/Vector.lymx", text)
        CompilationSession(listOf(tactic, data)).use { session ->
            val name = LName("client.byLength")
            val checked = session.check(listOf(file), roots)
            assertEquals(emptySet(), checked.selectExport(name.value).owner.replayDependencies(name).opaqueTheorems)
            file.writeText(text.replace("P(k) -> P(Succ(k))", "P(k) -> P(k)"))
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(error.message.orEmpty(), "type mismatch")
        }
    }
}
