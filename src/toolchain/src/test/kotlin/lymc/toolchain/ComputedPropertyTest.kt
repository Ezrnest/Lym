package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.Lexer
import lymc.frontend.Parser
import lymc.frontend.SourceFile
import lymc.sir.SirEffectTerminator
import org.junit.jupiter.api.io.TempDir

class ComputedPropertyTest {
    @TempDir lateinit var root: Path

    @Test fun genericGettersRemainCheckedCallsAfterBothKindsOfPublication() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Box.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public class Box<A: Type>(private var stored: A) {
                public ghost val model: A = this.stored
                public val current: A
                    get() #nothrow #terminating #reads {this} #ensures { result == old(this.model) } = this.stored
                public val identity: A -> A get() #total #transparent = { x: A -> x }
                public val copy: A -> A get() #nothrow = this.identity
                public fun peek(): A #nothrow = this.current
            }
        """.trimIndent())
        val snapshot = root.resolve("local.lymlib")
        val library = root.resolve("public.lymi")
        val inputs = CompilationSession().use { publisher ->
            val sources = listOf(provider)
            val roots = listOf(providerRoot)
            listOf(
                LogicLibraryInput.localSnapshot(snapshot, publisher.writeLocalBuildSnapshot(sources, roots, snapshot)),
                LogicLibraryInput(library, publisher.publishInterface(sources, roots, library).sha256),
            )
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val header = """
            package use
            import lym.core.*
            import api.Box as Cell
        """.trimIndent() + "\n"
        for (input in inputs) CompilationSession(listOf(input)).use { compiler ->
            fun check(body: String): CheckedCompilation {
                client.writeText(header + body)
                return compiler.check(listOf(client), listOf(clientRoot))
            }
            val checked = check("""
                public fun read(box: Cell<Nat>): Nat #nothrow #terminating #reads {box} #modifies {}
                    #ensures { result == old(box.model) } = box.current
                public fun make(n: Nat): Cell<Nat> #nothrow = Cell<Nat>(n)
                public fun run(n: Nat): Nat #nothrow = make(n).current
                public fun pass(box: Cell<Nat>, n: Nat): Nat #total #ensures { result == n } = box.identity(n)
                public fun apply(box: Cell<Nat>, n: Nat): Nat #nothrow = box.copy(n)
                public fun fromTemporary(n: Nat): Nat #nothrow = make(n).copy(n)
                public theorem law(box: Cell<Nat>, n: Nat): box.identity(n) == n by proof { @exact(refl) }
            """.trimIndent())
            val read = checked.selectExport("use.read")
            assertTrue(read.owner.replayDependencies(read.name).axioms.isEmpty())
            val run = assertNotNull(read.owner.effectProgramOf(checked.selectExport("use.run").name))
            assertEquals(listOf(checked.selectExport("use.make").name, LName("api.Box.current")),
                run.blocks.mapNotNull { (it.end as? SirEffectTerminator.Invoke)?.target })
            val temporary = assertNotNull(read.owner.effectProgramOf(checked.selectExport("use.fromTemporary").name))
            assertEquals(listOf(checked.selectExport("use.make").name, LName("api.Box.copy")),
                temporary.blocks.mapNotNull { (it.end as? SirEffectTerminator.Invoke)?.target })
            val denied = assertFailsWith<LogicDiagnostic> {
                check("public fun bad(box: Cell<Nat>): Nat #reads {} = box.current")
            }
            assertContains(denied.message.orEmpty(), "#reads")
            val write = assertFailsWith<LogicDiagnostic> {
                check("public fun bad(box: Cell<Nat>, n: Nat): Unit { box.current = n }")
            }
            assertContains(write.message.orEmpty(), "read-only")
            for (expression in listOf("box.current()", "box.peek", "box.identity()")) {
                assertFailsWith<LogicDiagnostic>(expression) { check("public fun bad(box: Cell<Nat>): Nat = $expression") }
            }
        }
    }

    @Test fun aGetterCanUseAnUnrelatedExtensionOfTheSameNameInItsContractAndBody() {
        val source = Files.createDirectories(root.resolve("api")).resolve("Counts.lym")
        source.writeText("""
            package api
            import lym.core.*
            import lym.program.iteration.*
            public class Counts(private var count: Size) {
                public ghost val length: Size = this.count
                public val indices: RankedTraversal<AscendingIndices> get() #nothrow #terminating #reads {this}
                    #ensures { result == old(this.length).indices } = this.count.indices
            }
            public fun range(c: Counts): RankedTraversal<AscendingIndices> #nothrow = c.indices
        """.trimIndent())
        CompilationSession().use { compiler ->
            val range = compiler.check(listOf(source), listOf(root)).selectExport("api.range")
            val program = assertNotNull(range.owner.effectProgramOf(range.name))
            assertEquals(listOf(LName("api.Counts.indices")),
                program.blocks.mapNotNull { (it.end as? SirEffectTerminator.Invoke)?.target })
        }
    }

    @Test fun boundedGettersCannotWriteOrAdvertiseWrites() {
        for (getter in listOf("var value: Nat get()", "val value: Nat get(x: Nat)", "ghost val value: Nat get()",
            "val value: Nat get() #modifies *", "val value: Nat get() #modifies {this}", "val n: Nat get()")) {
            val text = "class Cell(var n: Nat) { $getter = this.n }"
            assertTrue(Parser(Lexer(SourceFile("Cell.lym", text)).lex()).parseProgram().second.isNotEmpty(), text)
        }
        val source = Files.createDirectories(root.resolve("api")).resolve("Cell.lym")
        source.writeText("""
            package api
            import lym.core.*
            public class Cell(var n: Nat) {
                public val value: Nat get() { this.n = 0; return this.n }
            }
        """.trimIndent())
        CompilationSession().use { compiler ->
            val denied = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(source), listOf(root)) }
            assertContains(denied.message.orEmpty(), "#modifies")
        }
    }
}
