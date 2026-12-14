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

internal class FiniteSetInterfaceTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val tests = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests") }.first { Files.isDirectory(it.resolve("installed-toolchain/finite")) }
    private val fixtures = tests.resolve("fixtures/language/packages/fixture/quotient")
    private val finite = tests.resolve("installed-toolchain/finite")
    private val multiset = fixtures.resolve("Multiset.lymx").readText()

    private fun publish(module: String, files: List<Path>, libraries: List<LogicLibraryInput> = emptyList()): LogicLibraryInput {
        val output = root.resolve("$module.lymlib")
        val publication = CompilationSession(libraries).use { it.publishInterface(files, roots, output, module) }
        files.forEach(Files::delete)
        return LogicLibraryInput(output, publication.sha256)
    }

    private fun base(): LogicLibraryInput =
        publish("fixture.quotient", listOf(source("fixture/quotient/Multiset.lymx", multiset)))

    private fun libraries(): List<LogicLibraryInput> {
        val base = base()
        val files = listOf("Predicates").map { file ->
            source("finite/$file.lymx", finite.resolve("finite/$file.lymx").readText())
        }
        return listOf(base, publish("finite", files, listOf(base)))
    }

    @Test fun listPredicatesDescendThroughSwapsButDoNotExposeRepresentatives() {
        val inputs = libraries()
        val original = finite.resolve("client/Representatives.lymx").readText()
        val file = source("client/Representatives.lymx", original)
        CompilationSession(inputs).use { session ->
            fun check() = session.check(listOf(file), roots)
            val checked = check()
            assertEquals(listOf("lym.logic.extensionality.propExt", "lym.quotient.quotSound"), checked.trustedAxioms())
            for ((name, required) in listOf("belowPrefix" to "inListStable", "distinctBelowPrefix" to "distinctStable")) {
                val item = checked.selectExport("client.$name")
                assertEquals(setOf(LName("finite.$required")), item.owner.replayDependencies(item.name).opaqueTheorems)
            }

            fun reject(why: String, addition: String) {
                file.writeText(original + "\n" + addition.trimIndent())
                val diagnostic = assertFailsWith<LogicDiagnostic> { check() }
                assertContains(diagnostic.message.orEmpty(), why)
            }
            reject("type mismatch", """
                public fun first(xs: List<Nat>): Nat #transparent = when (xs) {
                    case List.nil => 0
                    case List.cons(a, tail) => a
                }
                public fun ordered(s: Multiset<Nat>): Nat =
                    quotLift<List<Nat>, swaps<Nat>, Nat>(first,
                        { (xs: List<Nat>, ys: List<Nat>, step: swaps(xs, ys)) -> eqRefl(first(xs)) }, s)
            """)
            reject("when needs a checked inductive type", """
                public fun expose(s: Multiset<Nat>): List<Nat> = when (s) {
                    case Quot.mk(xs) => xs
                }
            """)
            reject("unknown logical name 'quotSound'", """
                public theorem unimported(a: Nat, b: Nat, rest: List<Nat>):
                    ofList(List.cons<Nat>(a, List.cons<Nat>(b, rest))) ==
                    ofList(List.cons<Nat>(b, List.cons<Nat>(a, rest))) by proof {
                    @exact(quotSound<List<Nat>, swaps<Nat>>(
                        List.cons<Nat>(a, List.cons<Nat>(b, rest)), List.cons<Nat>(b, List.cons<Nat>(a, rest)),
                        ListSwap.swap<Nat>(a, b, rest)))
                }
            """)
            reject("finite.nodup", """
                public fun repeated(a: Nat): Finset<Nat> =
                    Subtype<Multiset<Nat>, nodup<Nat>>(ofList(List.cons<Nat>(a, List.cons<Nat>(a, List.nil<Nat>))), True.intro)
            """)
            reject("wrong number of arguments for 'Subtype'", """
                public fun unsupported(s: Multiset<Nat>): Finset<Nat> = Subtype<Multiset<Nat>, nodup<Nat>>(s)
            """)
            file.writeText(original)
            check().selectExport("client.sizeOfList")
        }
    }

    @Test fun binaryLiftRequiresCompatibilityInBothArguments() {
        val file = source("fixture/quotient/Multiset.lymx", multiset)
        CompilationSession().use { session ->
            fun reject(real: String, bogus: String, at: String = real) {
                assertContains(multiset, real)
                file.writeText(multiset.replace(real, bogus))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), "type mismatch")
                assertEquals(multiset.substringBefore(at).count { it == '\n' } + 1, error.span.start.line)
            }
            reject("leftCompatible.{u}<A>,",
                "{ (xs: List<A>, ys: List<A>, step: swaps(xs, ys), suffix: List<A>) -> eqRefl(ofList(append(xs, suffix))) },")
            reject("quotSound<List<A>, swaps.{u}<A>>(append(prefix, xs), append(prefix, ys), appendRightStable(prefix, xs, ys, step))",
                "eqRefl(ofList(append(prefix, xs)))", at = "{ (prefix: List<A>) ->")
        }
        val input = base()
        val client = source("fixture/quotient/client/Card.lymx", fixtures.resolve("client/Card.lymx").readText())
        CompilationSession(listOf(input)).use { session ->
            val theorem = session.check(listOf(client), roots).selectExport("fixture.quotient.client.cardAdd")
            val pending = theorem.owner.replayDependencies(theorem.name).opaqueTheorems
            assertContains(pending, LName("fixture.quotient.lengthAppend"))
            assertEquals(listOf("appendRightStable", "leftCompatible", "lengthAppend", "sizeStable"),
                pending.map { it.value.substringAfterLast('.') }.sorted())
        }
    }
}
