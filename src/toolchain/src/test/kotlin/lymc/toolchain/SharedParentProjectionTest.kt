package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class SharedParentProjectionTest {
    @TempDir lateinit var root: Path

    @Test fun transparentViewsShareOneAbstractParentAcrossAPublishedInterface() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("algebra").createDirectories().resolve("Views.lymx")
        provider.writeText(checkNotNull(javaClass.getResource("/algebra/Ring.lymx")).readText())
        val archive = root.resolve("views.lymlib")
        val input = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producerRoot), archive)
            LogicLibraryInput(archive, published.sha256)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client").createDirectories().resolve("Diamond.lymx")
        val client = checkNotNull(javaClass.getResource("/client/Ring.lymx")).readText()
        CompilationSession(listOf(input)).use { session ->
            fun check(source: String): CheckedCompilation {
                consumer.writeText(source)
                return session.check(listOf(consumer), listOf(consumerRoot))
            }

            val checked = check(client)
            for (name in listOf("client.shared", "client.addZeroLaw", "client.multiplyInverse", "client.compute")) {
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

            val split = client.replace("add(x, r.parent.parent.identity)", "add(x)(r.parent.parent.identity)")
            val regrouped = assertFailsWith<LogicDiagnostic> { check(split) }
            assertContains(regrouped.message.orEmpty(), "parameter group")
            assertEquals(split.lines().indexOfFirst { "add(x)(" in it } + 1, regrouped.span.start.line)

            val wrongParent = client + "\n" + """
                public fun wrong<A: Type u>(r: Ring<A>): AddGroup<A> =
                    AddGroup.mk<A>(r.parent.multiplication, r.neg, r.leftInverse, r.rightInverse)
            """.trimIndent()
            val conflict = assertFailsWith<LogicDiagnostic> { check(wrongParent) }
            assertContains(conflict.message.orEmpty(), "type mismatch")
            assertEquals(wrongParent.lines().size, conflict.span.start.line)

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
            assertEquals(omitted.lines().indexOfFirst { "withUnit(x)" in it } + 1, ambiguous.span.start.line)
        }
    }
}
