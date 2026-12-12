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
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectGroupContractTest {
    @TempDir lateinit var root: Path

    @Test fun onlyACompleteCallMayEnterTheCheckedWorker() {
        val provider = root.resolve("api").createDirectories().resolve("Pick.lym")
        provider.writeText("""
            package api
            public fun pick(a: Nat)(b: Nat)(c: Nat, d: Nat): Nat
                #requires static (same: b == d)
                #requires (agree: a == c) = b
            public fun first(a: Nat)(b: Nat): Nat #ensures { result == a } = a
        """.trimIndent())
        val archive = root.resolve("api.snapshot")
        val input = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(provider), listOf(root), archive))
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val source = """
            package client
            import api.pick as choose
            import api.first
            public fun direct(x: Nat, y: Nat): Nat = choose(x)(y)(y, y)
            public fun saved(x: Nat, y: Nat): Nat {
                val partial = choose(x)
                val alias = partial
                val select = alias(y)
                return select(y, y)
            }
            public fun proved(x: Nat, y: Nat): Nat #requires static (p: x == y) =
                choose(x)(y)(y, y) using (agree = p)
            public fun post(): Nat #ensures { result == 7 } = first(7)(2)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(root))
            for (name in listOf("direct", "saved", "proved")) {
                val entry = checked.selectExport("client.$name")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val sites = effectTerminators(sir.blocks).toList()
                val guards = sites.filterIsInstance<SirEffectTerminator.Decide>().mapNotNull { it.runtimeGuard?.requirementIndex }
                assertEquals(if (name == "proved") emptyList() else listOf(1), guards)
                assertEquals(1, sites.filterIsInstance<SirEffectTerminator.Invoke>().size)
            }
            for ((before, after) in listOf(
                "choose(x)(y)(y, y)" to "choose(x, y, y, y)",
                "return select(y, y)" to "return select(y)(y)",
                "val partial = choose(x)" to "val partial = choose(x) using (agree = x)",
            )) {
                client.writeText(source.replace(before, after))
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
            client.writeText(source.replace("return select(y, y)", "return select(y, x)"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
        }
    }

    @Test fun publishedGroupPreservesTheGenericTypeAndDependentIndexOfItsFirstCall() {
        val provider = root.resolve("indexed").createDirectories().resolve("Read.lym")
        provider.writeText("""
            package indexed
            import lym.core.*
            public inductive class Box<A: Type, n: Nat>(value: A): Type
            public fun read<A>(fallback: A, index: Nat)(held: Box<A,index>, requested: Nat): A #nothrow
                #requires static (same: index == requested) = held.value
        """.trimIndent())
        val header = root.resolve("indexed.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), header) }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Read.lym")
        val source = """
            package client
            import indexed.Box
            import indexed.read as openBox
            public fun entry(n: Nat, other: Nat, held: Box<Nat,n>): Nat #nothrow {
                val readAt = openBox(n, n)
                return readAt(held, n)
            }
            public fun direct(n: Nat, held: Box<Nat,n>): Nat #nothrow = openBox<Nat>(0, n)(held, n)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { compiler ->
            client.writeText(source)
            val entry = compiler.check(listOf(client), listOf(root)).selectExport("client.entry")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            val mismatched = source.replace("openBox(n, n)", "openBox(n, other)")
                .replace("readAt(held, n)", "readAt(held, other)")
            client.writeText(mismatched)
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(failure.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun standalonePostconditionMustBeEstablishedForTheFinalBody() {
        val source = root.resolve("bad").createDirectories().resolve("Bad.lym")
        source.writeText("package bad\npublic fun wrong(a: Nat)(b: Nat): Nat #ensures { result == a } = b")
        CompilationSession().use { session ->
            assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
        }
    }
}
