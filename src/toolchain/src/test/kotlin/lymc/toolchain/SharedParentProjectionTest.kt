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
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class SharedParentProjectionTest {
    @TempDir lateinit var root: Path

    @Test fun transparentViewsShareOneAbstractParentAcrossAPublishedInterface() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("algebra").createDirectories().resolve("Views.lymx")
        provider.writeText(testResource("fixtures/proofs/polynomial/algebra/Ring.lymx").readText())
        val archive = root.resolve("views.lymlib")
        val input = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producerRoot), archive)
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client").createDirectories().resolve("Diamond.lymx")
        val client = testResource("fixtures/proofs/polynomial/client/Ring.lymx").readText()
        CompilationSession(listOf(input)).use { session ->
            fun check(source: String): CheckedCompilation {
                consumer.writeText(source)
                return session.check(listOf(consumer), listOf(consumerRoot))
            }

            val checked = check(client)
            for (name in listOf("client.shared", "client.inheritedParent", "client.addZeroLaw",
                "client.multiplyInverse", "client.compute", "client.roundTrip")) {
                val theorem = checked.selectExport(name)
                val conversion = theorem.owner.replayDependencies(theorem.name)
                assertEquals(emptySet(), conversion.opaqueTheorems)
                assertEquals(emptySet(), conversion.axioms)
            }
            val reuse = checked.selectExport("client.reuse")
            val application = reuse.owner.replayDependencies(reuse.name)
            assertEquals(setOf(LName("algebra.unitLaw")), application.opaqueTheorems)
            assertEquals(emptySet(), application.axioms)

            val expand = checked.selectExport("client.expand")
            val expanded = expand.owner.replayDependencies(expand.name)
            assertContains(expanded.opaqueTheorems, LName("algebra.squareSum"))
            assertEquals(emptySet(), expanded.axioms)

            val split = client.replace("add(x, r.semiring.parent.identity)", "add(x)(r.semiring.parent.identity)")
            val regrouped = assertFailsWith<LogicDiagnostic> { check(split) }
            assertContains(regrouped.message.orEmpty(), "parameter group")
            assertEquals(split.lines().indexOfFirst { "add(x)(" in it } + 1, regrouped.span.start.line)

            val wrongParent = client + "\n" + """
                public fun wrong<A: Type u>(r: Ring<A>): AddGroup<A> =
                    AddGroup.mk<A>(r.semiring.multiplication, r.additive.neg, r.additive.leftInverse, r.additive.rightInverse)
            """.trimIndent()
            val conflict = assertFailsWith<LogicDiagnostic> { check(wrongParent) }
            assertContains(conflict.message.orEmpty(), "type mismatch")
            assertEquals(wrongParent.lines().size, conflict.span.start.line)

            val disputed = client + "\n" + """
                public fun conflict<A: Type u>(s: Semiring<A>, g: AddGroup<A>, same: s.parent == g.parent): Ring<A> =
                    Ring.mk<A>(s, inverseLaws(g))
            """.trimIndent()
            val mismatch = assertFailsWith<LogicDiagnostic> { check(disputed) }
            assertContains(mismatch.message.orEmpty(), "Ring.semiring.parent.op")
            assertContains(mismatch.message.orEmpty(), "Ring.additive.base.op")
            assertContains(mismatch.message.orEmpty(), "algebra.Inverses")
            assertEquals(disputed.lines().size, mismatch.span.start.line)
            assertEquals(disputed.lines().last().indexOf("inverseLaws") + 1, mismatch.span.start.column)

            fun reject(before: String, after: String, at: String = after) {
                val invalid = client.replace(before, after)
                val failure = assertFailsWith<LogicDiagnostic>(before) { check(invalid) }
                assertContains(failure.message.orEmpty(), "type mismatch")
                assertEquals(invalid.lines().indexOfFirst { at in it } + 1, failure.span.start.line, failure.message)
            }
            // With its last argument omitted the constructor is a function, rejected at the value annotation.
            reject("timesPlusLeft), timesComm)", "timesPlusLeft))", "public val naturals")
            for ((before, after) in listOf(
                "plusZeroLeft, plusZeroRight" to "plusZeroLeft",
                "timesZeroLeft, timesZeroRight" to "timesZeroRight",
                "timesZeroLeft, timesZeroRight" to "timesZeroLeft",
                "timesPlusLeft), timesComm)" to "timesPlusLeft), plusComm)",
                "timesZeroLeft, timesZeroRight" to "timesZeroRight, timesZeroLeft",
            )) reject(before, after)

            val distinct = client.replace("asSemiring(r).parent ==", "asSemiring(r).multiplication ==")
            val unrelated = assertFailsWith<LogicDiagnostic> { check(distinct) }
            assertContains(unrelated.message.orEmpty(), "type mismatch")
            assertEquals(distinct.lines().indexOfFirst { "theorem shared" in it } + 1, unrelated.span.start.line)

            val omitted = client.replace("withUnit(multiplication, x)", "withUnit(x)")
            val ambiguous = assertFailsWith<LogicDiagnostic> { check(omitted) }
            assertContains(ambiguous.message.orEmpty(), "ambiguous lexical context")
            assertContains(ambiguous.message.orEmpty(), "addition")
            assertContains(ambiguous.message.orEmpty(), "multiplication")
            assertEquals(omitted.lines().indexOfFirst { "withUnit(addition, withUnit(x))" in it } + 1, ambiguous.span.start.line)
        }
    }

    @Test fun rolesCanRemainIndependentAndAnIndexedRoleComparesTheFirstDifferentField() {
        val source = root.resolve("client").createDirectories().resolve("Roles.lymx")
        val program = """
            package client
            import lym.core.*
            import lym.math.nat.*
            public interface Operations {
                fun op(x: Nat, y: Nat): Nat
                context val zero: Nat
            }
            public interface Mark<owner: Operations> { context val item: Nat }
            public interface Linked: Operations as first, Mark<first> as second {
                theorem member(): first.op(first.zero, second.item) == second.item
            }
            public val batch: Linked #transparent =
                Linked.mk(Operations.mk(plus, 0), Mark.mk<Operations.mk(plus, 0)>(3), eqRefl(3))
            public theorem stored(): batch.second.item == 3 by proof { @exact(refl) }
            public interface Pairing: Operations as addition, Operations as multiplication {}
            public object Distinct: Pairing {
                context val addition: Operations = Operations.mk(plus, 0)
                context val multiplication: Operations = Operations.mk(times, 1)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            fun check(text: String) {
                source.writeText(text)
                session.check(listOf(source), listOf(root))
            }
            check(program)
            fun reject(before: String, after: String, vararg reasons: String) {
                val changed = program.replaceFirst(before, after)
                val failure = assertFailsWith<LogicDiagnostic>(after) { check(changed) }
                for (reason in reasons) assertContains(failure.message.orEmpty(), reason)
                assertEquals(changed.lines().indexOfFirst { after in it } + 1, failure.span.start.line, failure.message)
            }
            reject("Mark.mk<Operations.mk(plus, 0)>", "Mark.mk<Operations.mk(plus, 1)>",
                "Linked.first.zero", "Linked.second.owner.zero")
            reject("Mark.mk<Operations.mk(plus, 0)>", "Mark.mk<Operations.mk(times, 1)>",
                "Linked.first.op", "Linked.second.owner.op")
            reject("as first,", "as first, Mark<first>,", "explicit 'as' role")
            reject("as multiplication {}", "as addition {}", "Pairing.addition", "conflicts with a record field")
            reject("Operations as addition,", "Nat as addition,", "parent must be an instance")
            check(program)
        }
    }
}
