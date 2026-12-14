package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class FinalGroupInterfaceTest {
    @TempDir lateinit var root: Path

    @Test fun importingAPartialApplicationRetainsItsFinalProofObligation() {
        val provider = root.resolve("api").createDirectories().resolve("Select.lymx")
        provider.writeText("""
            package api
            public fun select<A: Type>(a: A)(b: A, c: A): A
                #requires static { same: a == b }
                #requires static { c == c }
                #ensures { result == b } by proof { @exact(same) } = a
        """.trimIndent())
        val archive = root.resolve("select.lymlib")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Use.lymx")
        val source = """
            package client
            import api.select as pick
            public fun checked(x: Nat, y: Nat, h: x == y): Nat {
                val partial = pick(x)
                return partial(y, x) using (same = h)
            }
            public fun automatic(x: Nat, y: Nat): Nat = pick(x)(x, y)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            compiler.check(listOf(client), listOf(root))
            client.writeText(source.replace("pick(x)(x, y)", "pick(x)(y, x)"))
            val missing = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(root)) }
            assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'same'")
        }
    }
}
