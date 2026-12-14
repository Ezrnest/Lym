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
import lymc.frontend.TacticLimits

internal class ScopedSimplificationTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val fixture = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests/installed-toolchain/simplification") }.first { Files.isDirectory(it) }

    private fun publish(relative: String, sourceText: String = fixture.resolve(relative).readText()): LogicLibraryInput {
        val module = relative.substringBefore('/')
        val file = source(relative, sourceText)
        val library = root.resolve("$module.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), roots, library, module) }
        Files.delete(file)
        return LogicLibraryInput(library, publication.sha256)
    }

    @Test fun premiseSearchUsesEnabledRulesAndLocalFactsUnderCongruence() {
        val inputs = listOf(publish("strategy/Simplify.lymx"), publish("guard/Fixed.lymx"), publish("boxes/Rules.lymx"))
        val text = fixture.resolve("client/Simplify.lymx").readText()
        val file = source("client/Simplify.lymx", text)
        val files = listOf(file)
        val log = LogicObservations(recordTactics = true)
        CompilationSession(inputs).use { session ->
            val checked = session.inspect(files, roots, log)
            fun used(name: String, vararg rules: String) {
                val theorem = LName("client.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(emptySet(), report.axioms)
                assertEquals(rules.map(::LName).toSet(), report.opaqueTheorems)
            }
            used("localFact", "guard.fixed")
            used("useBoth", "guard.fixed", "boxes.remove")
            used("byHand", "guard.fixed", "boxes.remove")
            used("twice", "guard.fixed", "boxes.remove")
            used("additional", "boxes.remove")
            val traces = checkNotNull(log.tacticTrace)
            assertEquals(listOf("guard.atFixedPoints"), traces.first().events.first().groups.map { it.name })
            assertEquals(listOf("boxes.remove", "guard.fixed"),
                traces[2].events.filter { it.operation == "rewrite" }.flatMap { it.rules })

            fun reject(before: String, after: String, why: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(files, roots) }
                assertContains(error.message.orEmpty(), why)
            }
            reject("point: f(x) == x", "point: f(x) == f(x)", "no evidence for")
            reject("@simplify(fixed, unpack, true)", "@simplify(fixed, unpack, false)", "no evidence for")
            reject("@simpOnly(fixed, unpack, fixed)", "@simpOnly(fixed)", "left parameter 'premise' unsolved")
            reject("@simplify(unpack, fixed, true)", "@simplify(unpack, fixed, false)", "@simplify failed: type mismatch")
            reject("x: A, y: A, path: x == y", "x: A, y: A, path: x == x", "@simplifyWith failed: type mismatch")
            file.writeText(text)
            session.check(files, roots)
        }
        val error = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(execution = 10), inputs).use { it.check(files, roots) }
        }
        assertContains(error.message.orEmpty(), "execution budget exhausted")
    }

    @Test fun failedConditionsDoNotHideLaterRulesOrInventNonProofArguments() {
        val module = publish("boxes/Rules.lymx", """
            package boxes
            import lym.core.*
            universe u
            public fun box<A: Type u>(x: A): A = x
            public theorem remove<A: Type u>(x: A): box(x) == x by proof { @exact(refl) }
            public rulegroup unpack { remove }
            public fun other<A: Type u>(x: A): A = x
            public theorem guarded<A: Type u>(x: A, p: x == other(x)): box(x) == x by proof { @exact(refl) }
            public theorem forward<A: Type u>(x: A): box(x) == other(x) by proof { @exact(refl) }
            public theorem backward<A: Type u>(x: A): other(x) == box(x) by proof { @exact(refl) }
            public theorem spare<A: Type u>(x: A, flag: Bool): box(x) == x by proof { @exact(refl) }
            public theorem unrelated(): True by proof { @exact(True.intro) }
            public rulegroup fallback { guarded, remove }
            public rulegroup loop { forward, backward }
            public rulegroup bad { unrelated }
            public rulegroup missing { spare }
        """.trimIndent())
        val strategy = publish("strategy/Simplify.lymx")
        val text = """
            package client
            import boxes.*
            import strategy.simplify
            public theorem trial(x: Nat, flag: Bool): box(x) == x by proof {
                @simplify(fallback, loop, false)
            }
        """.trimIndent()
        val file = source("client/Test.lymx", text)
        CompilationSession(listOf(module, strategy)).use { session ->
            val checked = session.check(listOf(file), roots)
            val proof = LName("client.trial")
            assertEquals(setOf(LName("boxes.remove")), checked.selectExport(proof.value).owner.replayDependencies(proof).opaqueTheorems)
            fun reject(call: String, why: String, line: Int = 5) {
                file.writeText(text.replace("@simplify(fallback, loop, false)", call))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), why)
                assertEquals(line, error.span.start.line)
            }
            reject("@simpOnly(loop)", "rewrite cycle")
            reject("@simplify(loop, unpack, false)", "rewrite cycle")
            reject("@simpOnly(missing)", "left parameter 'flag' unsolved")
            reject("@simplify(bad, unpack, false)", "requires an equality or Iff")
            reject("@simpOnly(unpack,\n        bad)", "requires an equality or Iff", line = 6)
        }
    }
}
