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

    @Test fun surfaceRecursionChecksTheOriginalProgramAndItsPublicComputation() {
        val example = fixtures.parent.parent.resolve("fixtures/language/checked-well-founded-recursion.lym")
        val text = example.readText()
        val file = source("examples/wellfounded/Entry.lym", text)
        CompilationSession().use { session ->
            session.check(listOf(file), roots)
            fun reject(before: String, after: String, message: String, where: String = before) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
                assertEquals(text.lines().indexOfFirst { where in it } + 1, error.span.start.line)
            }
            reject("Previous, access(x))", "Previous, access(Zero))", "AccessibilityTree")
            reject("decreases (x", "decreases (unknown", "value parameter")
            reject("x: Nat, allowed: Bool", "x: Nat, allowed: Bool, Previous: (Nat, Nat) -> Prop",
                "relation must be fixed", "#decreases")
            reject("checkedDepth(previous, true)", "checkedDepth(Succ(previous), true)", "declared decrease")
            reject("checkedDepth(previous, true)", "checkedDepth(previous, false)", "precondition")
            reject("surfaceDepth(8) == 48", "surfaceDepth(8) == 49", "type mismatch")
            file.writeText(text)
            session.check(listOf(file), roots)
        }
    }

    @Test fun nonLeadingIndexChecksTheActualRecursiveEdgeWhilePreservingOtherArguments() {
        val path = "step/Series.lymx"
        val text = fixtures.resolve(path).readText()
        val file = source(path, text)
        val archive = root.resolve("step.lymlib")
        val publication = CompilationSession().use { session ->
            val publication = session.publishInterface(listOf(file), roots, archive, "step")
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("generate<A>(next(second), k", "generate<A>(next(second), Succ(Succ(k))", "declared decrease")
            reject("generate<A>(next(second)", "generate<Nat>(next(second)", "must keep its type arguments")
            reject("k, next, true", "k, next, false", "precondition")
            reject("Series.more<A, k>(second, rest)", "Series.more<A, k>(second, Series.empty<A>)", "type mismatch")
            publication
        }
        Files.delete(file)
        val customer = source("client/Series.lymx", fixtures.resolve("client/Series.lymx").readText())
        CompilationSession(listOf(LogicLibraryInput(archive, publication.sha256))).use { session ->
            val checked = session.check(listOf(customer), roots)
            for (name in listOf("client.three", "client.five")) {
                val dependencies = checked.selectExport(name).owner.replayDependencies(LName(name))
                assertEquals(emptySet(), dependencies.axioms)
                assertEquals("lower", dependencies.opaqueTheorems.single().value.substringAfterLast('.'))
            }
        }
    }

    @Test fun aNaturalMeasureKeepsTheDependentResultAndTheOtherParameters() {
        val path = "step/Series.lymx"
        val text = fixtures.resolve(path).readText()
            .replace("#decreases (n, Lt, natAccessibility(n))", "#decreases { n }")
        val file = source(path, text)
        val customer = source("client/Series.lymx", fixtures.resolve("client/Series.lymx").readText())
        CompilationSession().use { session ->
            session.check(listOf(file, customer), roots)
            file.writeText(text.replace("k, next, true", "k, next, false"))
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
            assertContains(error.message.orEmpty(), "precondition")
        }
    }

    @Test fun abstractRelationsAndWitnessesCheckBothProgramAndSpecificationCalls() {
        val text = """
            package walk
            import lym.core.*
            import lym.logic.wellfounded.AccessibilityTree
            universe u
            public inductive class Hop<A: Type u, r: (A, A) -> Prop, x: A>: Type u {
                case stop: Hop<A, r, x>
                case move(y: A, edge: r(y, x)): Hop<A, r, x>
            }
            public fun follow<A: Type u, r: (A, A) -> Prop, access: (z: A) -> AccessibilityTree<A, r, z>>(
                x: A, hop: (z: A) -> Hop<A, r, z>): A #decreases (x, r, access(x)) = when (hop(x)) {
                case Hop.stop => x
                case Hop.move(y, edge) => {
                    check { follow(y, hop) == follow(y, hop) } by proof { @exact(refl) }
                    follow(y, hop)
                }
            }
        """.trimIndent()
        val file = source("walk/Entry.lymx", text)
        CompilationSession().use { session ->
            session.check(listOf(file), roots)
            val call = "follow(y, hop)"
            for (bad in listOf(text.replaceFirst(call, "follow(x, hop)"),
                text.replaceRange(text.lastIndexOf(call), text.lastIndexOf(call) + call.length, "follow(x, hop)"))) {
                file.writeText(bad)
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), "declared decrease")
            }
        }
    }

    @Test fun singleArgumentUsesTheCallbackDirectlyWithAnExplicitDescentProof() {
        val file = source("single/Depth.lymx", """
            package single
            import lym.core.*
            import lym.math.nat.order.*
            import lym.math.nat.recursion.natAccessibility
            public fun size(n: Nat): Nat #decreases (n, Lt, natAccessibility(n)) = when (n) {
                case Nat.Zero => 0
                case Nat.Succ(k) => {
                    check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
                    Nat.Succ(size(k))
                }
            }
            public theorem result(): size(7) == 7 by proof { @exact(refl) }
        """.trimIndent())
        CompilationSession().use { it.check(listOf(file), roots).program("single.size").prepare().function }
    }

    @Test fun aGhostMeasureDecreasesWhenTheActualCursorIsRebuilt() {
        val path = "route/Trail.lymx"
        val text = fixtures.resolve(path).readText()
        val file = source(path, text)
        val archive = root.resolve("route.lymlib")
        val publication = CompilationSession().use { session ->
            val publication = session.publishInterface(listOf(file), roots, archive, "route")
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("Cursor(k, !light)", "Cursor(Succ(k), !light)", "declared decrease")
            reject("height(c) }", "c.light }", "Nat measure")
            publication
        }
        Files.delete(file)
        val customer = source("client/Trail.lymx", fixtures.resolve("client/Trail.lymx").readText())
        CompilationSession(listOf(LogicLibraryInput(archive, publication.sha256))).use { it.check(listOf(customer), roots) }
    }

    @Test fun threeCarriedValuesIncludeAnAbstractTypeAndGeneralizeALaterDependentArgument() {
        val text = """
            package counts
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            import lym.math.nat.plus
            universe u
            public ghost fun cost<A: Type u>(left: Nat, marker: A, right: Nat): Nat #transparent = plus(left, right)
            public inductive class Box<n: Nat>(value: Bool): Type
            public fun transfer<A: Type u>(left: Nat, marker: A, row: Box<left>, right: Nat, ready: Bool):
                A #transparent #requires { ready == true } #decreases { cost<A>(left, marker, right) } =
                when (left) {
                    case Succ(k) => transfer<A>(k, marker, Box<k>(row.value), right, true)
                    case Zero => when (right) {
                        case Zero => marker
                        case Succ(j) => {
                            check { transfer<A>(Zero, marker, row, j, true) == transfer<A>(Zero, marker, row, j, true) }
                                by proof { @exact(refl) }
                            transfer<A>(Zero, marker, row, j, true)
                        }
                    }
                }
            public theorem result<A: Type u>(x: A): transfer<A>(2, x, Box<2>(true), 3, true) == x
                by proof { @exact(refl) }
        """.trimIndent()
        val file = source("counts/Transfer.lymx", text)
        CompilationSession().use { session ->
            session.check(listOf(file), roots)
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("k, marker, Box<k>", "k, marker, Box<Succ(k)>", "type mismatch")
            reject("j, true) ==", "Succ(j), true) ==", "declared decrease")
            reject("row, j, true)\n", "row, Succ(j), true)\n", "declared decrease")
            reject("right, true)", "right, false)", "precondition")
            reject("cost<A>(left, marker, right)", "cost<Box<left>>(left, row, right)", "fixed across recursive calls")
            reject("cost<A>(left, marker, right)", "0", "depend on an ordinary parameter")
        }
    }

    @Test fun aFunctionalFieldConsumesItsFullDependentArgumentsBeforeTheGeneralizedStep() {
        val name = "edges/Descend.lymx"
        val text = fixtures.resolve(name).readText()
        val file = source(name, text)
        val archive = root.resolve("edges.lymlib")
        val published = CompilationSession().use { session ->
            fun reject(before: String, after: String, message: String) {
                file.writeText(text.replaceFirst(before, after))
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), roots) }
                assertContains(error.message.orEmpty(), message)
            }
            reject("below(y, edge)", "below(y)", "recursive field needs all 2 arguments")
            reject("below(y, edge)", "below(at, edge)", "type mismatch")
            reject("B, y>(below", "B, at>(below", "index does not match the smaller field")
            reject("below(y, edge)", "AccessibilityTree.step<A, r, at>(below)", "direct smaller constructor field")
            for (call in listOf("descend(below(y, edge), step)", "descend(below(y)(edge), step)",
                "{ val smaller = below(y, edge); descend(smaller, step) }")) {
                file.writeText(text.replaceFirst("descend<A, r, B, y>(below(y, edge), step)", call))
                session.check(listOf(file), roots)
            }
            file.writeText(text)
            session.publishInterface(listOf(file), roots, archive, "edges")
        }
        Files.delete(file)
        val consumer = "client/Descend.lymx"
        val original = fixtures.resolve(consumer).readText()
        val client = source(consumer, original)
        CompilationSession(listOf(LogicLibraryInput(archive, published.sha256))).use { session ->
            val checked = session.check(listOf(client), roots)
            val theorem = LName("client.agrees")
            val report = checked.selectExport(theorem.value).owner.replayDependencies(theorem)
            assertEquals(emptySet(), report.axioms)
            assertEquals(setOf(LName("edges.descendStep")), report.opaqueTheorems)
            client.writeText(original.replace("ih(y, edge)", "eqRefl(descend<A, r, B, y>(below(y, edge), step))"))
            assertContains(assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }.message.orEmpty(),
                "type mismatch")
        }
    }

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
            assertEquals(emptySet(), pending("explicitSame"))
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
