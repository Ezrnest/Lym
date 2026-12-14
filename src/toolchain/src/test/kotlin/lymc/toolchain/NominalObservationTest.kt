package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalObservation
import org.junit.jupiter.api.io.TempDir

class NominalObservationTest {
    @TempDir lateinit var root: Path

    private val source = """
        package observations
        import lym.core.*

        public class Counter(var calls: Nat, val tag: Nat) {
            public ghost val next: Nat = Nat.Succ(this.calls)
            public ghost val current: Nat = calls
            private ghost val again: Nat = Nat.Succ(calls)
            public ghost val mark: Nat = this.tag
            public fun tick(): Nat #nothrow #ensures { this.current == old(this.next) }
                #ensures { result == this.current } {
                this.calls = Nat.Succ(this.calls)
                return this.calls
            }
        }
        public class Box<A: Type>(var value: A, var version: Nat) {
            public ghost val current: A = this.value
            public ghost val next: Nat = Nat.Succ(this.version)
        }
        public fun put<A: Type>(b: Box<A>, v: A): Unit #nothrow #ensures { b.current == v } {
            b.value = v
        }
        public fun read(c: Box<Nat>): Nat #nothrow #ensures { result == c.current } = c.value
    """.trimIndent()
    private val use = """
        package use
        import lym.core.*
        import observations.*
        public fun count(c: Counter): Nat #nothrow
            #ensures { c.current == old(c.next) } #ensures { result == c.current } = c.tick()
        public fun alias(c: Counter): Nat #nothrow #ensures { result == c.next }
            #ensures { c.current == old(c.next) } {
            ghost val before = c.current
            val other = c
            other.calls = Nat.Succ(c.calls)
            check { c.current == Nat.Succ(before) } by proof { @exact(refl) }
            return Nat.Succ(c.calls)
        }
        public fun tag(c: Counter): Nat #nothrow #ensures { result == c.mark } = c.tag
        public fun stored(c: Box<Nat>,value: Nat): Unit #nothrow #ensures { c.current == value } = put(c,value)
    """.trimIndent()

    @Test fun eachUseReadsTheSelectedHeapAndOnlyLocalSnapshotsFreezeTheOldValue() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("observations").createDirectories().resolve("Counter.lym")
        provider.writeText(source)
        val snapshot = root.resolve("implementation.snapshot")
        val header = root.resolve("observations.lymlib")
        val (implementation, surface) = CompilationSession().use { session ->
            val replay = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot)
            val abi = session.publishInterface(listOf(provider), listOf(providerRoot), header)
            LogicLibraryInput.localSnapshot(snapshot, replay) to LogicLibraryInput(header, abi.sha256)
        }
        Files.delete(provider)
        val module = assertNotNull(PublishedLogicLibrary.read(surface).contents.modules.getValue("observations").surface)
        val counter = module.nominalClasses.single { it.name.value == "observations.Counter" }
        assertEquals(listOf("calls", "tag"), counter.fields.map { it.spelling })
        assertEquals(listOf("next", "current", "mark"), counter.observations.map { it.spelling })
        assertEquals(listOf(listOf(0), listOf(0), listOf(1)), counter.observations.map { it.inputs })

        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        for (input in listOf(implementation, surface)) CompilationSession(listOf(input)).use { compiler ->
            client.writeText(use)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val alias = checked.selectExport("use.alias")
            assertEquals(emptySet(), alias.owner.replayDependencies(alias.name).axioms)
            for (bad in listOf(
                use.replace("old(c.next)", "old(c.current)"),
                use.replace("c.current == Nat.Succ(before)", "c.current == before"),
                use.replace("c.current == Nat.Succ(before)", "before == c.current"),
                use.replace("result == c.next", "result == c.again"),
                use.replace("return Nat.Succ(c.calls)", "return c.next"),
                use.replace("c.current == value", "c.current == 0"),
                use.replace("other.calls =", "other.current ="),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(client), listOf(clientRoot)) }
            }
        }
    }

    @Test fun propertiesAreCheckedOnReplayAndChangingJustTheEquationInvalidatesClients() {
        val file = root.resolve("model").createDirectories().resolve("Box.lym")
        val source = """
            package model
            public class Box(var n: Nat, var other: Bool) {
                public ghost val value: Nat = this.n
            }
        """.trimIndent()
        val snapshot = root.resolve("model.snapshot")
        val original = root.resolve("original.lymlib")
        val next = root.resolve("next.lymlib")
        val (digest, first, second) = CompilationSession().use { session ->
            file.writeText(source)
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            val first = session.publishInterface(listOf(file), listOf(root), original)
            file.writeText(source.replace("= this.n", "= 0"))
            Triple(digest, first, session.publishInterface(listOf(file), listOf(root), next))
        }
        Files.delete(file)
        assertNotEquals(first.sha256, second.sha256)
        val client = root.resolve("use").createDirectories().resolve("Client.lym")
        client.writeText("""
            package use
            import model.Box
            public fun get(c: Box): Nat #nothrow #ensures { result == c.value } = c.n
        """.trimIndent())
        CompilationSession(listOf(LogicLibraryInput(original, first.sha256))).use { it.check(listOf(client), listOf(root)) }
        CompilationSession(listOf(LogicLibraryInput(next, second.sha256))).use {
            assertFailsWith<LogicDiagnostic> { it.check(listOf(client), listOf(root)) }
        }

        val input = LogicLibraryInput.localSnapshot(snapshot, digest)
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("model")
        val step = module.steps.single()
        val box = step.candidate as DeclarationCandidate.NominalClass
        val value = box.recipe.observations.single()
        for ((slot, expected) in listOf(1 to "type mismatch", 2 to "unknown field")) {
            val altered = NominalObservation(value.spelling, false, listOf(slot), value.type, value.body)
            val recipe = NominalClassRecipe(box.recipe.parameters, observations = listOf(altered))
            val replacement = step.copy(candidate = DeclarationCandidate.NominalClass(box.name, recipe, true))
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("model" to module.copy(steps = listOf(replacement)))))
            val path = Files.write(root.resolve("wrong-slot-$slot.snapshot"), bytes)
            val forged = LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
            val error = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(forged)).use { it.checkLibraryFor("model.Box") }
            }
            assertContains(error.message.orEmpty(), expected)
        }
    }

    @Test fun definitionsAreTypedAndCannotPerformAnEffectOrDependOnTheirOwnValue() {
        val file = root.resolve("observations").createDirectories().resolve("Counter.lym")
        CompilationSession().use { compiler ->
            for (bad in listOf(
                source.replace("= this.value", "= 0"),
                source.replace("= this.value", "= this.current"),
                source.replace("= this.value", "= old(this.value)"),
                source.replace("= this.value", "= unknown"),
                source.replace("next: Nat = Nat.Succ(this.calls)", "next: Nat = this.tick()"),
                source.replace("val mark:", "val calls:"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
            }
        }
    }
}
