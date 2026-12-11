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

    @Test fun mutualFamiliesWithDifferentIndicesEliminateThroughBothPublishedForms() {
        val providerRoot = root.resolve("provider")
        val provider = source("provider/parity/Types.lymx", """
            package parity
            import lym.core.*
            universe u

            mutual {
                public inductive class Even<A: Type u, n: Nat>: Type u {
                    case zero(item: A): Even<A, Nat.Zero>
                    case more(tail: Odd<A, true>): Even<A, Nat.Succ(Nat.Zero)>
                }
                public inductive class Odd<A: Type u, marked: Bool>: Type u {
                    case more(tail: Even<A, Nat.Zero>): Odd<A, true>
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
        val core = PublishedLogicLibrary.read(inputs.first()).contents.modules.getValue("parity").surface!!.core
        val block = core.filterIsInstance<CoreInterfaceEntry.Inductives>().single().block
        assertEquals(listOf(LName("parity.Even"), LName("parity.Odd")), block.inductives.map { it.name })
        Files.delete(provider)

        val client = source("consumer/use/Proof.lymx", """
            package use
            import lym.core.*
            import parity.*

            private ghost fun depth(value: Even<Bool, Nat.Succ(Nat.Zero)>): Nat #transparent =
                Even.rec.{0, 1}(Bool,
                    { n: Nat, e: Even<Bool, n> -> Nat },
                    { flag: Bool, o: Odd<Bool, flag> -> Nat },
                    { item -> Nat.Zero },
                    { tail, ih -> Nat.Succ(ih) },
                    { tail, ih -> Nat.Succ(ih) },
                    Nat.Succ(Nat.Zero), value)

            public theorem traversesBoth(): depth(Even.more<Bool>(Odd.more<Bool>(Even.zero<Bool>(true)))) == 2 by proof {
                @exact(refl)
            }
        """)
        for (input in inputs) CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), listOf(root.resolve("consumer"))).modules.single()
            checked.replay(LName("use.traversesBoth"))
            assertEquals(emptySet<LName>(), checked.axiomsOf(LName("use.traversesBoth")))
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
