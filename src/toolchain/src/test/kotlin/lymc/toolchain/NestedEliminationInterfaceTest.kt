package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class NestedEliminationInterfaceTest {
    @TempDir lateinit var root: Path

    @Test fun onlyCheckedPublicNestedRecursorsAreAvailableFromSourceFreeArtifacts() {
        val producerRoot = root.resolve("producer")
        val provider = producerRoot.resolve("trees").createDirectories().resolve("Tree.lymx")
        provider.writeText("""
            package trees
            import lym.core.*
            universe u

            public inductive class Tree<A: Type u>: Type u {
                case node(label: A, children: List<Tree<A>>): Tree<A>
            }
            public inductive class Hidden<A: Type u>: Type u {
                private case node(label: A, children: List<Hidden<A>>): Hidden<A>
            }
            public inductive class Pairish<A: Type u>: Type u {
                case pair(left: A, right: A): Pairish<A>
            }
            public inductive class Unavailable<A: Type u>: Type u {
                case node(children: Pairish<Unavailable<A>>): Unavailable<A>
            }
        """.trimIndent())
        val archive = root.resolve("trees.lymlib")
        val snapshot = root.resolve("trees.snapshot")
        val (library, local) = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(provider), listOf(producerRoot), archive)
            val snapshotDigest = session.writeLocalBuildSnapshot(listOf(provider), listOf(producerRoot), snapshot)
            LogicLibraryInput(archive, published.sha256) to LogicLibraryInput.localSnapshot(snapshot, snapshotDigest)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("client").createDirectories().resolve("Use.lymx")
        val source = """
            package client
            import lym.core.*
            import trees.Tree.nestedRec as choose

            public theorem keepsEntry(): choose.{0, 0}<Nat> == choose.{0, 0}<Nat> by proof { @exact(refl) }
        """.trimIndent()
        val entry = LName("trees.Tree.nestedRec")
        for (input in listOf(library, local)) CompilationSession(listOf(input)).use { session ->
            consumer.writeText(source)
            val checked = session.check(listOf(consumer), listOf(consumerRoot))
            val exported = checked.selectExport(entry.value)
            assertEquals(entry, exported.name)
            assertFalse(LName("trees.Hidden.nestedRec") in exported.owner.exports)
            assertFalse(LName("trees.Unavailable.nestedRec") in exported.owner.exports)
            val theorem = checked.selectExport("client.keepsEntry")
            theorem.owner.replay(theorem.name)

            consumer.writeText(source + "\npublic fun invalid(): Nat = choose.{0, 1}<Nat>()\n")
            val runtime = assertFailsWith<LogicDiagnostic> { session.check(listOf(consumer), listOf(consumerRoot)) }
            assertContains(runtime.message.orEmpty(), "nested elimination requires a logical position")
        }
    }
}
