package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.backend.jvm.application.publishJvmInterfaceLibrary
import lymc.erasure.lowerLibraryToMir
import lymc.erasure.lowerToMir
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicInputError
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

/** Every call site is final in the detached client, even when the provider also exports
 * overloads the client never references. Linking may add archives but must not rewrite classes. */
internal fun assertClientClassesUnchanged(input: Path, linked: Path) {
    fun classes(path: Path) = JarFile(path.toFile()).use { jar ->
        jar.entries().asSequence().filter { it.name.endsWith(".class") }.associate { entry ->
            entry.name to jar.getInputStream(entry).use { it.readBytes() }
        }
    }
    val before = classes(input)
    val after = classes(linked)
    assertTrue(before.isNotEmpty())
    assertEquals(before.keys, after.keys)
    for ((name, bytes) in before) assertContentEquals(bytes, after.getValue(name), name)
}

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
            Files.writeString(provider, original + "\n" + """
                public fun pick(value: Int): Nat = 17
                public fun pick(value: Bool): Nat = if (value) 1 else 0
                public fun pick(flag: Bool, value: Nat): Nat = if (flag) value else 0
            """.trimIndent())
            val overloaded = session.check(listOf(provider), listOf(providerRoot))
            val candidates = FixtureFunctions(provider).overloads("numbers.pick")
            assertEquals(4, candidates.distinct().size)
            assertEquals(single.value, candidates.first())
            for (name in candidates) {
                assertTrue(name.startsWith("numbers.pick\$overload"))
                assertEquals(name, overloaded.declarationName(name).value)
            }
            assertContains(assertFailsWith<LogicInputError> {
                overloaded.declarationName("numbers.pick")
            }.message.orEmpty(), "ambiguous declaration 'numbers.pick'")
            candidates
        }
        val publication = CompilationSession().use { session ->
            session.publishInterface(listOf(provider), listOf(providerRoot), root.resolve("plain.lymlib")).sha256
        }
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("numbers.jar"), emptyList()) {
            assertEquals(names.toSet(), it.programs.keys)
            assertEquals(publication, it.publicationId)
        }
        assertNotEquals(publication, logic.sha256)
        Files.delete(provider)
        val exports = LibrarySnapshot.read(library).exports
        assertEquals(names.toSet(), exports.keys)
        assertEquals(setOf("numbers.\$Fns"), exports.values.mapTo(mutableSetOf()) { it.getValue("owner") })
        val integer = "Ljava/math/BigInteger;"
        assertEquals(listOf("pick\$Nat", "pick\$Int", "pick", "pick"), names.map { exports.getValue(it).getValue("method") })
        assertEquals(listOf("($integer)$integer", "($integer)$integer", "(Z)$integer", "(Z$integer)$integer"),
            names.map { exports.getValue(it).getValue("descriptor") })

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lymx")
        Files.writeString(client, """
            package use
            import numbers.pick as chosen
            public fun both(n: Nat, i: Int): Pair<Nat, Nat> = (chosen(value = n), chosen(i))
            public fun subset(n: Nat, flag: Bool): Pair<Nat, Nat> = (chosen(n), chosen(flag, chosen(flag)))
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        fun compile(name: String, expected: Set<String>): JvmLinkInput {
            val entry = compilation.program("use.$name").prepare()
            val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
            assertEquals(expected, checked.program.functions.filter { it.importedInterface }.mapTo(mutableSetOf()) { it.name })
            if (name == "subset") {
                val built = root.resolve("direct.jar")
                generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(built)
                withJvmFixture(built) { assertEquals("(42, 1)", it.display(41, true)) }
            }
            val pending = root.resolve("$name.link")
            val digest = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames).write(pending)
            return JvmLinkInput.read(pending, digest)
        }
        val both = compile("both", names.take(2).toSet())
        // The client uses pick$Nat and both unmangled methods but never references pick$Int.
        val subset = compile("subset", setOf(names[0], names[2], names[3]))
        Files.delete(client)
        val linked = root.resolve("client.jar")
        both.link(listOf(library)).writeJar(linked)
        assertClientClassesUnchanged(root.resolve("both.link"), linked)
        withJvmFixture(linked) { assertEquals("(42, 17)", it.display(41, -3)) }
        val subsetJar = root.resolve("subset.jar")
        subset.link(listOf(library)).writeJar(subsetJar)
        assertClientClassesUnchanged(root.resolve("subset.link"), subsetJar)
        withJvmFixture(subsetJar) { assertEquals("(42, 1)", it.display(41, true)) }
    }

    @Test fun onePublicationKeepsSameNamedFunctionsInTheirOwnPackages() {
        val providerRoot = root.resolve("provider")
        fun source(pkg: String, body: String) = Files.writeString(
            Files.createDirectories(providerRoot.resolve("samples").resolve(pkg)).resolve("Pick.lymx"),
            "package samples.$pkg\n$body",
        )
        val alpha = source("alpha", "public fun pick(value: Nat): Nat = Nat.Succ(value)")
        val beta = source("beta", """
            import samples.alpha.pick as earlier
            public fun pick(value: Nat): Nat = Nat.Succ(earlier(value))
        """.trimIndent())
        val surface = root.resolve("shared.lymlib")
        val provider = root.resolve("shared.jar")
        val (logic, jvm) = CompilationSession().use { publisher ->
            publisher.publishExecutables(listOf(alpha, beta), listOf(providerRoot), surface, module = "shared") { selected ->
                val roots = selected.programs.values.toList()
                val checked = CheckedExecutableMir.verifyLibraryErasure(roots, lowerLibraryToMir(roots))
                publishJvmInterfaceLibrary(checked, selected.logicSha256, provider, logicOrigins = selected.libraryOrigins,
                    recordJvmNames = selected::recordJvmNames)
            }
        }
        Files.delete(alpha)
        Files.delete(beta)
        val library = JvmLibraryInput(provider, jvm)
        val snapshot = LibrarySnapshot.read(library)
        val exports = snapshot.exports.values
        assertEquals(setOf("samples/alpha/\$Fns.class", "samples/beta/\$Fns.class"), snapshot.classes.keys)
        assertEquals(2, exports.size)
        assertEquals(setOf("samples.alpha.\$Fns", "samples.beta.\$Fns"), exports.mapTo(mutableSetOf()) { it.getValue("owner") })
        assertEquals(setOf("pick"), exports.mapTo(mutableSetOf()) { it.getValue("method") })
        assertEquals(1, exports.map { it.getValue("descriptor") }.distinct().size)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lymx")
        Files.writeString(client, """
            package use
            import samples.alpha.pick as firstPick
            import samples.beta.pick as secondPick
            public fun both(n: Nat): Pair<Nat, Nat> = (firstPick(n), secondPick(n))
        """.trimIndent())
        val compilation = CompilationSession(listOf(LogicLibraryInput(surface, logic))).use {
            it.check(listOf(client), listOf(clientRoot))
        }
        val entry = compilation.program("use.both").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val linked = root.resolve("client.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
            .link(listOf(library)).writeJar(linked)
        withJvmFixture(linked) { assertEquals("(41, 42)", it.display(40)) }
    }
}
