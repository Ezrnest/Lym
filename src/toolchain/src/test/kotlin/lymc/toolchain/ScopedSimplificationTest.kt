package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits
import lymc.testing.testResource

private val simplificationProviders = FixedProviders()

internal class ScopedSimplificationTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val fixture = testResource("fixtures/proofs/simplification")

    private fun publish(relative: String) =
        simplificationProviders.publish(root, relative, source(relative, fixture.resolve(relative).readText()))

    private fun publish(relative: String, sourceText: String): LogicLibraryInput {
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

    @Test fun replayTracksImplicitLogicalHelpersByVisibilityEvenWithNoDirectReference() {
        val original = """
            package api
            public import lym.logic.Iff
            public import lym.logic.iffRefl
        """.trimIndent()
        val api = source("api/Helpers.lymx", original)
        val client = source("client/Use.lymx", """
            package client
            import api.*
            public theorem reflexive(P: Prop): Iff(P, P) by proof { @simp() }
        """)
        fun check() = compileClient(client, api).moduleWork.getValue("client")
        assertEquals(1, check().elaborationAttempts)
        api.writeText(original + " as renamed")
        assertEquals(1, check().replayedProofGroups)
        api.writeText(original.substringBeforeLast('\n'))
        val error = assertFailsWith<LogicDiagnostic> { check() }
        assertContains(error.message.orEmpty(), "requires checked logical support 'lym.logic.iffRefl'")
    }

    @Test fun replaySeparatesExplicitRulesFromTheGroupsThatUseThem() {
        val inputs = fixture.resolveSibling("library-changes")
        val original = inputs.resolve("laws/Keep.lymx").readText()
        val laws = source("laws/Keep.lymx", original)
        val client = source("client/Keep.lymx", inputs.resolve("client/Keep.lymx").readText())
        fun check(replayed: Int, rule: String) {
            val compiled = compileClient(client, laws)
            assertEquals(replayed, compiled.moduleWork.getValue("client").replayedProofGroups)
            for (name in listOf("reduced", "forwards", "backwards")) {
                val target = LName("client.$name")
                val proof = compiled.selectExport(target.value).owner.replayDependencies(target)
                val expected = LName(if (name == "reduced") "laws.$rule" else "laws.first")
                assertEquals(setOf(expected), proof.opaqueTheorems + proof.certificates.keys - target)
            }
        }
        check(0, "first")
        laws.writeText(original + "\npublic rulegroup idle { last }")
        check(4, "first")
        laws.writeText(original.replace("first, last", "last, first"))
        check(3, "last")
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

    @Test fun higherOrderPatternsSkipIllTypedApplicationsBeforeSearchingTheirPremises() {
        val law = publish("laws/Rule.lymx", """
            package laws
            import lym.core.*
            universe u
            public theorem atPoint<A: Type u>(f: A -> A, x: A, p: f(x) == x): f(x) == x by proof {
                @exact(p)
            }
            public rulegroup points { atPoint }
        """.trimIndent())
        val strategy = publish("strategy/Simplify.lymx")
        val text = """
            package client
            import laws.*
            import strategy.simplify
            universe u
            public theorem use<A: Type u, B: Type u>(q: A -> B, f: A -> A, x: A, p: f(x) == x):
                q(f(x)) == q(x) by proof {
                @simplify(points, points, false)
            }
            public theorem other<A: Type u, B: Type u>(q: A -> B, x: A): q(x) == q(x) by proof {
                @simpOnly(atPoint)
                @simp()
            }
        """.trimIndent()
        val client = source("client/Use.lymx", text)
        CompilationSession(listOf(law, strategy)).use { session ->
            fun check() = session.check(listOf(client), roots)
            val checked = check()
            fun used(name: String) = checked.selectExport(name).owner.replayDependencies(LName(name)).opaqueTheorems
            assertEquals(setOf(LName("laws.atPoint")), used("client.use"))
            assertEquals(emptySet(), used("client.other"))
            fun reject(before: String, after: String, reason: String) {
                client.writeText(text.replace(before, after))
                val error = assertFailsWith<LogicDiagnostic> { check() }
                assertContains(error.message.orEmpty(), reason)
            }
            reject("p: f(x) == x", "p: x == x", "no evidence for")
            reject("@simpOnly(atPoint)", "@rewrite(atPoint)", "pattern did not match")
            reject("@simplify(points, points, false)", "@rewrite(atPoint)", "left parameter 'p' unsolved")
        }
    }

    @Test fun replayTracksTheGroupThatSuppliesAConditionEvenWhenTheClientIsUnchanged() {
        val strategy = publish("strategy/Simplify.lymx")
        val fixed = publish("guard/Fixed.lymx")
        val client = source("client/Simplify.lymx", fixture.resolve("client/Simplify.lymx").readText())
        val original = fixture.resolve("boxes/Rules.lymx").readText() + "\n" + """
            public theorem alternate<A: Type u>(flag: Bool, x: A): box<A>(flag)(x) == x by proof {
                @induct(flag) {
                    case Bool.false => @exact(refl)
                    case Bool.true => @exact(refl)
                }
            }
            public theorem conditional<A: Type u>(flag: Bool, x: A, missing: False):
                box<A>(flag)(x) == x by proof { @exact(remove<A>(flag, x)) }
        """.trimIndent()
        fun enable(name: String) = publish("boxes/Rules.lymx", original.replace("unpack { remove }", "unpack { $name }"))
        var boxes = enable("remove")
        fun check() = clientSession(listOf(strategy, fixed, boxes)).use { it.check(listOf(client), roots) }
        fun verify(expected: String): CheckedCompilation {
            val checked = check()
            val name = LName("client.useBoth")
            val report = checked.selectExport(name.value).owner.replayDependencies(name)
            assertEquals(setOf(LName("guard.fixed"), LName("boxes.$expected")), report.opaqueTheorems)
            return checked
        }
        verify("remove")
        assertContains(verify("remove").restoredModules, "client")
        boxes = enable("alternate")
        verify("alternate")
        boxes = enable("conditional")
        assertContains(assertFailsWith<LogicDiagnostic> { check() }.message.orEmpty(), "no evidence for")
        boxes = enable("remove")
        verify("remove")
    }
}
