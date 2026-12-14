package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits
import org.junit.jupiter.api.io.TempDir

class OpenTermTacticTest {
    @TempDir lateinit var root: Path

    private val fixture = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests/installed-toolchain/formalization") }
        .first { Files.isDirectory(it) }

    @Test fun anIndependentStrategyUsesOnlyTheCustomersVisibleFieldsAndActualTypes() {
        val producer = root.resolve("producer")
        fun publish(relative: String, extra: String = ""): LogicLibraryInput {
            val module = relative.substringBefore('/')
            val source = producer.resolve(relative)
            source.parent.createDirectories()
            source.writeText(fixture.resolve("provider/$relative").readText() + extra)
            val file = root.resolve("$module.lymlib")
            val publication = CompilationSession().use { it.publishInterface(listOf(source), listOf(producer), file, module) }
            Files.delete(source)
            return LogicLibraryInput(file, publication.sha256)
        }
        val strategy = publish("strategies/Apply.lymx")
        val algebra = publish("algebra/Monoid.lymx", """

            public ghost fun Hidden<A: Type u>(): Type u = Monoid<A>
            public ghost fun hide<A: Type u>(m: Monoid<A>): Hidden<A>() = m
        """.trimIndent())
        val consumer = root.resolve("consumer")
        val client = consumer.resolve("customer").createDirectories().resolve("Fold.lymx")
        val source = fixture.resolve("client/customer/Fold.lymx").readText() + """

            public interface Retraction<A: Type u> {
                fun retract(x: A): A
                theorem stable(x: A): retract(x) == x
            }
            public theorem later<A: Type u>(r: Retraction<A>, x: A): r.retract(x) == x by proof {
                @applyLaw(A, r, "stable", x)
            }
            public theorem large<A: Type 1>(m: Monoid<A>, x: A): m.parent.op(x, m.identity) == x by proof {
                @applyLaw(A, m, "rightUnit", x)
            }
        """.trimIndent()
        val inputs = listOf(strategy, algebra)
        CompilationSession(inputs).use { session ->
            fun check(text: String): CheckedCompilation {
                client.writeText(text)
                return session.check(listOf(client), listOf(consumer))
            }
            val checked = check(source)
            assertEquals(setOf(LName("algebra.monoidFoldAppend")), checked.selectExport("customer.groupedAppend")
                .owner.replayDependencies(LName("customer.groupedAppend")).opaqueTheorems)
            for (name in listOf("abstractRightUnit", "additionRightUnit", "multiplicationRightUnit", "later", "large")) {
                val theorem = LName("customer.$name")
                val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
                assertEquals(emptySet(), report.axioms)
                assertEquals(emptySet(), report.opaqueTheorems)
            }

            val abstract = """@applyLaw(A, m, "rightUnit", x)"""
            fun reject(before: String, after: String, reason: String) {
                val changed = source.replaceFirst(before, after)
                val failure = assertFailsWith<LogicDiagnostic> { check(changed) }
                assertContains(failure.message.orEmpty(), reason)
                assertEquals(source.lines().indexOfFirst { before in it } + 1, failure.span.start.line)
            }
            reject(abstract, abstract.replace("A, m", "Nat, m"), "different carrier")
            reject(abstract, abstract.replace("m,", "NatAddition,"), "does not accept this argument")
            reject(abstract, abstract.replace("m,", "hide(m),"), "no visible law")
            reject(abstract, abstract.replace("rightUnit", "missing"), "no visible law")
            reject(abstract, abstract.replace("rightUnit", "identity"), "does not accept this argument")
            reject(abstract, abstract.replace("rightUnit", "leftUnit"), "different conclusion")
            val addition = """@applyLaw(Nat, NatAddition, "rightUnit", x)"""
            reject(addition, addition.replace("NatAddition", "NatMultiplication"), "different conclusion")
            check(source)
        }
        client.writeText(source.substringBefore("public val") + "public theorem abstractRightUnit" +
            source.substringAfter("public theorem abstractRightUnit").substringBefore("public theorem additionRightUnit"))
        val limited = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(generation = 1), inputs).use { it.check(listOf(client), listOf(consumer)) }
        }
        assertContains(limited.message.orEmpty(), "@applyLaw failed")
        assertContains(limited.message.orEmpty(), "generation budget exhausted")
    }

    @Test fun computedHandlesExpireBeforeTheNextStepEvenWhenTheTypeStillFits() {
        val client = root.resolve("client").createDirectories().resolve("Expired.lymx")
        client.writeText("""
            package client
            import lym.core.*
            import lym.proof.plan.*

            private inductive class Stage: Type {
                case start: Stage
                case later(ref: ProofRef): Stage
            }
            private fun step(state: Stage)(_: ProofGoal): ProofStep<Stage, ProofPlan> = when (state) {
                case Stage.start => ProofStep.queryTerm<Stage, ProofPlan>(ProofTermQuery.target, { result -> when (result) {
                    case Option.none => ProofStep.fail<Stage, ProofPlan>("missing target")
                    case Option.some(saved) => ProofStep.focus<Stage, ProofPlan>(1, Stage.later(saved))
                } })
                case Stage.later(saved) => ProofStep.sameTerm<Stage, ProofPlan>(saved, saved, { _ ->
                    ProofStep.perform<Stage, ProofPlan>(ProofAction.assumption, state)
                })
            }
            @tactic public fun expired(): ProofPlan = proofStepping(Stage.start, step)
            public theorem attempted(given: True): True by proof { @expired() }
        """.trimIndent())
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(client), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "outside the current tactic step")
    }
}
