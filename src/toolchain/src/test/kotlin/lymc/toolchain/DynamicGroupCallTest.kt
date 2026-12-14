package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class DynamicGroupCallTest {
    @TempDir lateinit var root: Path

    @Test fun onlyTheLastApplicationChecksTheCapturedArguments() {
        val provider = root.resolve("api").createDirectories().resolve("Pick.lym")
        provider.writeText("""
            package api
            import lym.logic.bool.boolDecidableEq
            public fun pick(a: Bool)(b: Bool)(c: Bool, d: Bool): Bool #total
                #requires static { b == b }
                #requires { same: a == c }
                #requires { other: b == d }
                #ensures { result == c } by proof { @exact(same) } = a
        """.trimIndent())
        val archive = root.resolve("pick.lymlib")
        val digest = CompilationSession().use { it.publishInterface(listOf(provider), listOf(root), archive).sha256 }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val source = """
            package client
            import api.pick as choose
            public fun direct(x: Bool, y: Bool): Bool = choose(x)(y)(y, x)
            public fun prefix(x: Bool, y: Bool): Bool {
                val partial = choose(x)
                return partial(y)(y, x)
            }
            public fun suffix(x: Bool, y: Bool): Bool {
                val select = choose(x)(y)
                return select(y, x)
            }
            public fun staged(x: Bool, y: Bool): Bool {
                val partial = choose(x)
                val select = partial(y)
                return select(y, x)
            }
            public fun proved(x: Bool, y: Bool): Bool #nothrow #requires static { p: x == y } =
                choose(x)(x)(y, y) using (same = p, other = p)
            public fun pure(x: Bool): Bool #total = choose(x)(x)(x, x)
            public fun certified(x: Bool, y: Bool): Bool #total #requires static { p: x == y } =
                choose(x)(x)(y, y) using (same = p, other = p)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(archive, digest))).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(root))
            for (name in listOf("pure", "certified")) {
                val entry = checked.selectExport("client.$name")
                val sir = assertNotNull(entry.owner.programOf(entry.name)).sir
                val call = assertIs<SirValue.Call>(sir.returned)
                assertEquals(7, call.arguments.size)
                assertEquals(3, call.arguments.count { it is SirValue.Proof })
            }
            for (name in listOf("direct", "prefix", "suffix", "staged", "proved")) {
                val entry = checked.selectExport("client.$name")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val sites = effectTerminators(sir.blocks).toList()
                val values = sites.filterIsInstance<SirEffectTerminator.Evaluate>().map { it.value }
                val captures = if (name == "direct" || name == "proved") 0 else 1
                assertEquals(captures, values.count { it is SirValue.Lambda }, name)
                assertEquals(name == "staged", values.any { it is SirValue.Apply }, name)
                val guards = sites.filterIsInstance<SirEffectTerminator.Decide>()
                    .mapNotNull { it.runtimeGuard?.requirementIndex }.toList()
                assertEquals(if (name == "proved") emptyList() else listOf(1, 2), guards)
            }
            for ((before, after) in listOf(
                "return select(y, x)" to "return select(y)(x)",
                "choose(x)(y)(y, x)" to "choose(x)(y, y)(x)",
            )) {
                client.writeText(source.replace(before, after))
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
                assertContains(failure.message.orEmpty(), "parameter group")
            }
            client.writeText(source + "\npublic fun missing(x: Bool, y: Bool): Bool #total = choose(x)(x)(y, y)")
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(failure.message.orEmpty(), "precondition")
        }
    }
}
