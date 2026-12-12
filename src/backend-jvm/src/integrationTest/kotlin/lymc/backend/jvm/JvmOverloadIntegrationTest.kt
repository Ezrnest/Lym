package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.erasure.lowerToMir
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicInputError
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class JvmOverloadIntegrationTest {
    @TempDir lateinit var root: Path

    @Test fun anAddedOverloadKeepsTheOriginalIdentityAndLinksDespiteAnIdenticalJvmDescriptor() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("numbers")).resolve("Pick.lymx")
        val original = """
            package numbers
            public fun pick(value: Nat): Nat = Nat.Succ(value)
        """.trimIndent()
        Files.writeString(provider, original)
        val names = CompilationSession().use { session ->
            val single = session.check(listOf(provider), listOf(providerRoot)).declarationName("numbers.pick")
            Files.writeString(provider, original + "\npublic fun pick(value: Int): Nat = 17")
            val both = session.check(listOf(provider), listOf(providerRoot))
            val candidates = FixtureFunctions(provider).overloads("numbers.pick")
            assertEquals(2, candidates.distinct().size)
            assertEquals(single.value, candidates.first())
            for (name in candidates) {
                assertTrue(name.startsWith("numbers.pick\$overload"))
                assertEquals(name, both.declarationName(name).value)
            }
            assertContains(assertFailsWith<LogicInputError> {
                both.declarationName("numbers.pick")
            }.message.orEmpty(), "ambiguous declaration 'numbers.pick'")
            candidates.toSet()
        }
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("numbers.jar"), emptyList()) {
            assertEquals(names, it.programs.keys)
        }
        Files.delete(provider)
        val exports = LibrarySnapshot.read(library).exports
        assertEquals(names, exports.keys)
        assertEquals(setOf("(Ljava/math/BigInteger;)Ljava/math/BigInteger;"),
            exports.values.mapTo(mutableSetOf()) { it.getValue("descriptor") })
        assertEquals(2, exports.values.map { it.getValue("method") }.distinct().size)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lymx")
        Files.writeString(client, """
            package use
            import numbers.pick as chosen
            public fun both(n: Nat, i: Int): Pair<Nat, Nat> = (chosen(value = n), chosen(i))
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = compilation.program("use.both").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        assertEquals(names, checked.program.functions.filter { it.importedInterface }.mapTo(mutableSetOf()) { it.name })
        val pending = root.resolve("client.link")
        val digest = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins).write(pending)
        Files.delete(client)
        val linked = root.resolve("client.jar")
        JvmLinkInput.read(pending, digest).link(listOf(library)).writeJar(linked)
        withJvmFixture(linked) { assertEquals("(42, 17)", it.display(41, -3)) }
    }
}
