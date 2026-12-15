package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.CoreInterfaceEntry
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class MutualInductiveTest {
    @TempDir lateinit var root: Path

    @Test fun inductionInfersResultMotivesForBothImportedFamilies() {
        val providerRoot = root.resolve("provider")
        val provider = source("provider/paths/Types.lymx", """
            package paths
            universe u

            mutual {
                public inductive class Start<A: Type u>: Type u {
                    case stop(item: A): Start<A>
                    case next(tail: Edge<A>): Start<A>
                    case skip(tail: Edge<A>): Start<A>
                }
                public inductive class Edge<A: Type u>: Type u {
                    case next(tail: Start<A>): Edge<A>
                }
            }
        """)
        val archive = root.resolve("paths.lymi")
        val digest = CompilationSession().use { publisher ->
            publisher.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val proofs = """
            package use
            import lym.core.*
            import paths.*
            universe u

            public ghost fun fromStart<A: Type u>(value: Start<A>): Nat #transparent by proof {
                @induct(value) {
                    case Start.stop(item) => @exact(Nat.Zero)
                    case Start.next(tail) with ih => @exact(Nat.Succ(ih))
                    case Start.skip(tail) with ih => @exact(Nat.Succ(ih))
                    case Edge.next(tail) with ih => @exact(Nat.Succ(ih))
                }
            }

            public ghost fun fromEdge<A: Type u>(value: Edge<A>): Nat #transparent by proof {
                @induct(value) {
                    case Edge.next(tail) with ih => @exact(Nat.Succ(ih))
                    case Start.skip(tail) with ih => @exact(Nat.Succ(ih))
                    case Start.next(tail) with ih => @exact(Nat.Succ(ih))
                    case Start.stop(item) => @exact(Nat.Zero)
                }
            }

            public theorem traversesFromStart():
                fromStart(Start.next<Bool>(Edge.next<Bool>(Start.stop<Bool>(true)))) == 2 by proof {
                @exact(refl)
            }

            public theorem traversesFromEdge():
                fromEdge(Edge.next<Bool>(Start.next<Bool>(Edge.next<Bool>(Start.stop<Bool>(true))))) == 3 by proof {
                @exact(refl)
            }

            public theorem coversBoth<A: Type u>(startLaw: Start<A> -> Prop, edgeLaw: Edge<A> -> Prop,
                leaf: (item: A) -> startLaw(Start.stop<A>(item)),
                startNext: (tail: Edge<A>, edgeLaw(tail)) -> startLaw(Start.next<A>(tail)),
                startSkip: (tail: Edge<A>, edgeLaw(tail)) -> startLaw(Start.skip<A>(tail)),
                edgeNext: (tail: Start<A>, startLaw(tail)) -> edgeLaw(Edge.next<A>(tail)),
                value: Start<A>): startLaw(value) by proof {
                @induct(value) {
                    case Start.stop(item) => @exact(leaf(item))
                    case Start.next(tail) with ih: edgeLaw(tail) => @exact(startNext(tail, ih))
                    case Start.skip(tail) with ih: edgeLaw(tail) => @exact(startSkip(tail, ih))
                    case Edge.next(tail) with ih => @exact(edgeNext(tail, ih))
                }
            }
        """.trimIndent()
        val client = source("consumer/use/Proof.lymx", proofs)
        val inputs = listOf(LogicLibraryInput(archive, digest))
        CompilationSession(inputs).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot)).modules.single()
            for (name in listOf(LName("use.traversesFromStart"), LName("use.traversesFromEdge"), LName("use.coversBoth"))) {
                checked.replay(name)
                assertEquals(emptySet<LName>(), checked.axiomsOf(name))
            }
        }

        client.writeText(proofs.replace("with ih: edgeLaw(tail) => @exact(startSkip", "with ih: tail == tail => @exact(startSkip"))
        val conflict = assertFailsWith<LogicDiagnostic> {
            CompilationSession(inputs).use { it.check(listOf(client), listOf(clientRoot)) }
        }
        assertContains(conflict.message.orEmpty(), "conflicting induction motive for 'paths.Edge'")
    }

    @Test fun mutualFamiliesWithDifferentIndicesEliminateThroughBothPublishedForms() {
        val providerRoot = root.resolve("provider")
        val provider = source("provider/parity/Types.lymx", """
            package parity
            import lym.core.*
            universe u

            mutual {
                public inductive class Seed<A: Type u>: Type u {
                    case value(item: A): Seed<A>
                }
                public inductive class Even<A: Type u, n: Nat>: Type u {
                    case zero(item: Seed<A>): Even<A, Nat.Zero>
                    case more(tail: Odd<A, true>): Even<A, Nat.Succ(Nat.Zero)>
                }
                public inductive class Odd<A: Type u, marked: Bool>: Type u {
                    case more<k: Nat>(tail: Even<A, k>): Odd<A, true>
                }
            }
        """)
        val archive = root.resolve("parity.lymi")
        val local = root.resolve("parity-build.lymlib")
        val inputs = CompilationSession().use { publisher ->
            listOf(
                LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256),
                LogicLibraryInput.localSnapshot(local, publisher.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), local)),
            )
        }
        val surface = PublishedLogicLibrary.read(inputs.first()).contents.modules.getValue("parity").surface!!
        val block = surface.core.filterIsInstance<CoreInterfaceEntry.Inductives>().single().block
        assertEquals(listOf(LName("parity.Seed"), LName("parity.Even"), LName("parity.Odd")), block.inductives.map { it.name })
        assertEquals(2, surface.constructorParameters[LName("parity.Odd.more")])
        Files.delete(provider)

        val client = source("consumer/use/Proof.lymx", """
            package use
            import lym.core.*
            import parity.*

            public ghost fun depth(value: Even<Bool, Nat.Succ(Nat.Zero)>): Nat #transparent =
                Even.rec.{0, 1}(Bool,
                    { s: Seed<Bool> -> Nat },
                    { n: Nat, e: Even<Bool, n> -> Nat },
                    { flag: Bool, o: Odd<Bool, flag> -> Nat },
                    { item -> Nat.Zero },
                    { item, ih -> Nat.Zero },
                    { tail, ih -> Nat.Succ(ih) },
                    { k, tail, ih -> Nat.Succ(ih) },
                    Nat.Succ(Nat.Zero), value)

            public theorem traversesBoth():
                depth(Even.more<Bool>(Odd.more<Bool, Nat.Zero>(Even.zero<Bool>(Seed.value<Bool>(true))))) == 2 by proof {
                @exact(refl)
            }
        """)
        for (input in inputs) CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), listOf(root.resolve("consumer"))).modules.single()
            checked.replay(LName("use.traversesBoth"))
            assertEquals(emptySet<LName>(), checked.axiomsOf(LName("use.traversesBoth")))
        }
    }

    @Test fun inductionAbstractsTheActualIndexOfATypedRecursiveHypothesis() {
        val indexed = source("indexed/Types.lymx", """
            package indexed
            import lym.core.*

            mutual {
                public inductive class Left<n: Nat>: Type {
                    case zero: Left<Nat.Zero>
                    case more<flag: Bool>(tail: Right<flag>): Left<Nat.Succ(Nat.Zero)>
                }
                public inductive class Right<flag: Bool>: Type {
                    case back<k: Nat>(tail: Left<k>): Right<true>
                }
            }

            public theorem coversBoth<n: Nat>(
                leftLaw: (i: Nat, Left<i>) -> Prop,
                rightLaw: (marked: Bool, Right<marked>) -> Prop,
                zeroCase: leftLaw(Nat.Zero, Left.zero),
                leftStep: (flag: Bool, tail: Right<flag>, rightLaw(flag, tail)) ->
                    leftLaw(Nat.Succ(Nat.Zero), Left.more<flag>(tail)),
                rightStep: (k: Nat, tail: Left<k>, leftLaw(k, tail)) ->
                    rightLaw(true, Right.back<k>(tail)),
                value: Left<n>): leftLaw(n, value) by proof {
                @induct(value) {
                    case Left.zero => @exact(zeroCase)
                    case Left.more(flag, tail) with ih: rightLaw(flag, tail) => @exact(leftStep(flag, tail, ih))
                    case Right.back(k, tail) with ih => @exact(rightStep(k, tail, ih))
                }
            }
        """)
        CompilationSession().use { session ->
            val checked = session.check(listOf(indexed), listOf(root)).modules.single()
            val name = LName("indexed.coversBoth")
            checked.replay(name)
            assertEquals(emptySet<LName>(), checked.axiomsOf(name))
        }
    }

    @Test fun anEffectArmBindsTheActualFieldsAfterAnIndexedPeerAndRespectsEliminatorVisibility() {
        val providerRoot = root.resolve("provider")
        val provider = source("provider/paths/Mixed.lymx", """
            package paths
            import lym.core.*
            mutual {
                public inductive class Step<n: Nat>: Type {
                    case go(tail: Branch): Step<1>
                }
                public inductive class Branch: Type {
                    case end: Branch
                    case back(step: Step<1>, number: Nat, h: number == number): Branch
                }
            }
            mutual {
                public inductive class Plain: Type { case visible: Plain }
                public inductive class Locked: Type { private case secret: Locked }
            }
        """)
        val archive = root.resolve("paths.lymlib")
        val digest = CompilationSession().use { it.publish(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val header = """
            package use
            import lym.core.*
            import paths.*
            public class Cell(var value: Nat)
        """.trimIndent()
        val client = source("client/use/Mixed.lym", header + "\n" + """
            public fun pick(x: Branch, c: Cell): Nat #terminating #nothrow
                #modifies { c.value } #ensures { c.value == result }
            = when (x) {
                case Branch.end => {
                    c.value = 0
                    0
                }
                case Branch.back(step, number, h) => {
                    check { number == number } by proof { @exact(h) }
                    c.value = number
                    number
                }
            }
            public fun fromStep(x: Step<1>, c: Cell): Nat #terminating #nothrow
                #modifies { c.value } #ensures { c.value == result }
            = when (x) {
                case Step.go(Branch.end()) => {
                    c.value = 1
                    1
                }
                case Step.go(Branch.back(_, n, h)) => {
                    check { n == n } by proof { @exact(h) }
                    c.value = n
                    n
                }
            }
        """.trimIndent())
        CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            for (method in listOf("pick", "fromStep")) {
                val selected = checked.selectExport("use.$method")
                selected.owner.replay(selected.name)
                assertEquals(emptySet(), selected.owner.axiomsOf(selected.name))
            }
            client.writeText(header + "\n" + """
                public fun original(x: Step<1>, c: Cell): Nat #nothrow = when (x) {
                    case whole: Step.go(_) => {
                        c.value = 1
                        1
                    }
                }
            """.trimIndent())
            val observation = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            assertContains(observation.message.orEmpty(), "equality with the original subject")
            client.writeText(header + "\n" + """
                public fun pick(x: Plain, c: Cell): Nat #nothrow = when (x) {
                    case Plain.visible => {
                        c.value = 0
                        0
                    }
                }
            """.trimIndent())
            val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            assertContains(error.message.orEmpty(), "inaccessible eliminator")
        }
    }

    @Test fun mutualFamiliesMustAgreeOnTheirSharedParameterTelescope() {
        val invalid = source("bad/Types.lymx", """
            package bad
            import lym.core.*
            mutual {
                inductive class First<A: Type>: Type {
                    case intro: First<A>
                }
                inductive class Second<n: Nat>: Type {
                    case intro: Second<n>
                }
            }
        """)
        val problem = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(invalid), listOf(root)) }
        }
        assertContains(problem.message.orEmpty(), "shared parameter telescope")
    }

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }
}
