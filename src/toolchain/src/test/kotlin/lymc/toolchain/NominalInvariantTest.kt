package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalObservation
import org.junit.jupiter.api.io.TempDir

class NominalInvariantTest {
    @TempDir lateinit var root: Path

    private val provider = """
        package paired
        import lym.core.*

        public class PairCell(private var left: Nat, private var right: Nat) {
            public ghost val first: Nat = this.left
            public #invariant aligned { this.first == this.right }
            private #invariant hidden { this.right == this.left }
            public fun put(n: Nat, fail: Bool): Unit {
                this.left = n
                try {
                    if (fail) { throw RuntimeException("early") }
                } finally {
                    this.right = n
                }
            }
            public fun reset(n: Nat): Unit #nothrow {
                this.left = n
                this.right = n
            }
            public fun current(): Nat #nothrow = this.left
        }

    """.trimIndent()
    private val client = """
        package clients
        import lym.core.*
        import paired.PairCell
        public fun make(n: Nat): PairCell #nothrow #ensures {result.aligned} {
            val c = PairCell(n,n)
            val alias = c
            alias.reset(Nat.Succ(n))
            return c
        }
    """.trimIndent()

    @Test fun constructionAndRestorationFollowTheActualReceiverAndExit() {
        val file = root.resolve("paired").createDirectories().resolve("Pair.lym")
        CompilationSession().use { session ->
            val bad = listOf(
                provider.replace("private var right", "var right") to "private mutable storage",
                provider.replace("this.right = n\n    }", "return Unit.unit\n    }") to "normal exit",
                provider.replace("this.right = n", "this.right = Nat.Succ(n)") to "normal exit",
                provider.replace("this.right = n", "if (!fail) { this.right = n }") to "exceptional exit",
                provider.replace("reset(n: Nat)", "reset(n: Nat, other: PairCell)").replace("this.right = n\n    }", "other.right = n\n    }") to "current receiver",
                provider.replace("reset(n: Nat)", "reset(n: Nat, f: fun(): Nat #nothrow)").replace("this.right = n\n    }", "f()\n        this.right = n\n    }") to "open class invariant",
            )
            for ((source, diagnosis) in bad) {
                file.writeText(source)
                val error = assertFailsWith<LogicDiagnostic>(source) { session.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), diagnosis)
            }
        }
    }

    @Test fun publicLawsSurviveInterfacePublicationAndReplayButPrivateNamesDoNot() {
        val file = root.resolve("paired").createDirectories().resolve("Pair.lym")
        file.writeText(provider)
        val snapshot = root.resolve("pair.snapshot")
        val header = root.resolve("pair.lymlib")
        val libraries = CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            val abi = session.publishInterface(listOf(file), listOf(root), header)
            listOf(LogicLibraryInput.localSnapshot(snapshot, digest), LogicLibraryInput(header, abi.sha256))
        }
        Files.delete(file)
        val published = assertNotNull(PublishedLogicLibrary.read(libraries.last()).contents.modules.getValue("paired").surface)
        assertEquals(listOf("aligned"), published.nominalClasses.single().observations.filter { it.invariant }.map { it.spelling })
        val use = root.resolve("clients").createDirectories().resolve("Main.lym")
        for (library in libraries) CompilationSession(listOf(library)).use { compiler ->
            use.writeText(client)
            val checked = compiler.check(listOf(use), listOf(root)).selectExport("clients.make")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf(
                client.replace("result.aligned", "result.hidden"),
                client.replace("PairCell(n,n)", "PairCell(n,Nat.Succ(n))"),
                client.replace("alias.reset(Nat.Succ(n))", "alias.right = 2"),
            )) {
                use.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(use), listOf(root)) }
            }
        }
    }

    @Test fun genericStorageCanBeRestoredWithoutKnowingItsElementType() {
        val file = root.resolve("cells").createDirectories().resolve("Duo.lym")
        file.writeText("""
            package cells
            import lym.core.*
            public class Duo<A: Type>(private var x: A, private var y: A) {
                public #invariant agree { this.x == this.y }
                public fun change(value: A): Unit #nothrow {
                    this.x = value
                    this.y = value
                }
            }
            public fun changed<A:Type>(a:A, b:A): Duo<A> #nothrow #ensures {result.agree} {
                val d = Duo<A>(a,a)
                d.change(b)
                return d
            }
        """.trimIndent())
        CompilationSession().use { session ->
            val entry = session.check(listOf(file), listOf(root)).selectExport("cells.changed")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
        }
    }

    @Test fun changingAPropertyIntoAnInvariantInvalidatesUncheckedAllocations() {
        val file = root.resolve("raw").createDirectories().resolve("Cell.lym")
        file.writeText("""
            package raw
            public class Cell(private var x: Nat, private var y: Nat) {
                public ghost val same: Prop = this.x == this.y
            }
            public fun make(): Cell #nothrow = Cell(1,2)
        """.trimIndent())
        val snapshot = root.resolve("raw.snapshot")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot) }
        val contents = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(snapshot, digest)).contents
        val module = contents.modules.getValue("raw")
        val steps = module.steps.map { step ->
            val owner = step.candidate as? DeclarationCandidate.NominalClass ?: return@map step
            val value = owner.recipe.observations.single()
            val altered = NominalObservation(value.spelling, false, value.inputs, value.type, value.body, invariant = true)
            val recipe = NominalClassRecipe(owner.recipe.parameters, observations = listOf(altered))
            step.copy(candidate = DeclarationCandidate.NominalClass(owner.name, recipe, true))
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("raw" to module.copy(steps = steps))))
        val path = Files.write(root.resolve("tampered.snapshot"), bytes)
        val forged = LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
        val error = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(forged)).use { it.checkLibraryFor("raw.make") }
        }
        assertContains(error.message.orEmpty(), "invariant premises")
    }
}
