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

internal class WellFoundedRecursionTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val fixtures = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests/installed-toolchain/recursion") }.first { Files.isDirectory(it) }

    @Test fun changingOneRecursiveArgumentChecksBothTheEdgeAndItsReturnFamily() {
        val path = "stride/Countdown.lymx"
        val text = fixtures.resolve(path).readText()
        val file = source(path, text)
        val call = "call(k, decrease(k))"
        CompilationSession().use { session ->
            session.check(listOf(file), roots)
            for (bad in listOf("call(k, ltSucc(k))", "call(Succ(k), ltSucc(Succ(k)))")) {
                file.writeText(text.replace(call, bad))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), "type mismatch")
                assertEquals(text.lines().indexOfFirst { call in it } + 1, error.span.start.line)
            }
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun clientsProveOneStepFromTwoAndRequireAgreementOnlyWhenChangingTrees() {
        val providerPath = "stride/Countdown.lymx"
        val provider = source(providerPath, fixtures.resolve(providerPath).readText())
        val archive = root.resolve("stride.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), roots, archive, "stride") }
        Files.delete(provider)
        val path = "client/Countdown.lymx"
        val text = fixtures.resolve(path).readText()
        val file = source(path, text)
        val library = LogicLibraryInput(archive, publication.sha256)
        CompilationSession(listOf(library)).use { session ->
            val checked = session.check(listOf(file), roots)
            fun pending(theorem: String): Set<String> {
                val name = LName("client.$theorem")
                val report = checked.selectExport(name.value).owner.replayDependencies(name)
                assertEquals(emptySet(), report.axioms)
                return report.opaqueTheorems.map { it.value.substringAfterLast('.') }.toSet()
            }
            assertEquals(setOf("unfold", "decrease"), pending("next"))
            assertEquals(setOf("decrease"), pending("four"))
            assertEquals(emptySet(), pending("readMap"))
            assertEquals(setOf("decrease"), pending("observed"))
            assertEquals(emptySet(), pending("actualEdge"))
            assertEquals(emptySet(), pending("anyWitness"))
            fun reject(before: String, after: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), "type mismatch")
            }
            reject("wellFoundedRecUnfold<A, r, B, x>(tree, step)", "refl")
            reject("wellFoundedRecIndependent<A, r, B, x>(step, respects, left, right)", "refl")
            reject("step, respects, left, right", "step, left, right")
            reject("Chain.push<k>(k, countdown(k))", "Chain.push<k>(Succ(k), countdown(k))")
            reject("f(item), mapChain(f, rest)", "item, mapChain(f, rest)")
            reject("[2, 1], [2, 1, 0]", "[2, 1], [2, 1]")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }
}
