package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.backend.jvm.application.writeJvmLibraryArchive
import lymc.compiler.backend.KotlinBackendException
import lymc.erasure.lowerEffectToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_TARGET_LIBRARY
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.jetbrains.org.objectweb.asm.tree.MethodInsnNode
import org.junit.jupiter.api.io.TempDir

class GroupedLibraryJvmTest {
    @TempDir lateinit var root: Path

    private fun publish(name: String, selected: String): PublishedJvmFixture {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("groups").createDirectories().resolve("Operations.lym")
        provider.writeText("""
            package groups
            import lym.core.*
            public fun middle(a: Nat)(b: Nat)(c: Nat): Nat #nothrow = b
            private fun select(a: Nat, b: Nat): Nat #total = $selected
            public fun first(a: Nat)(b: Nat)(c: Nat): Nat #total = select(a, b)
            public fun last<A>(a: A)(b: A): A #total = b
            public fun witness(a: Nat)(b: Nat): Nat #total #requires static (same: a == b) = b
            public fun ordinary(a: Nat): (fun(b: Nat): Nat #nothrow) #nothrow = { b: Nat -> a }
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("$name.jar"), emptyList())
        Files.delete(provider)
        return published
    }

    @Test fun independentlyCompiledGroupsLinkToStaticMethodsAndKeepTheirClosureAbi() {
        val published = publish("library", "a")
        val exports = LibrarySnapshot.read(published.jvm).exports
        val middle = exports.getValue(published.functions["groups.middle"])
        val first = exports.getValue(published.functions["groups.first"])
        val last = exports.getValue(published.functions["groups.last"])
        val witness = exports.getValue(published.functions["groups.witness"])
        assertFalse("directDescriptor" in exports.getValue(published.functions["groups.ordinary"]))

        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("client").createDirectories().resolve("Entry.lym")
        fun compile(name: String, body: String): JvmLinkInput {
            source.writeText("""
                package client
                import lym.core.*
                import groups.middle as choose
                import groups.first as takeFirst
                import groups.last as takeLast
                import groups.witness as takeEqual
                private class Counter(var n: Nat)
                private fun tick(c: Counter): Nat #nothrow {
                    c.n = Nat.Succ(c.n)
                    return c.n
                }
                public fun entry(flag: Bool): List<Nat> {
                    val c = Counter(0)
                    $body
                }
            """.trimIndent())
            val client = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
            val entry = assertNotNull(client.effectExecutionEntry("client.entry"))
            val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
            val path = root.resolve("$name.link")
            val digest = compileJvmFixtureLinkInput(checked, client.libraryOrigins, client.callableGroups).write(path)
            return JvmLinkInput.read(path, digest)
        }

        val pending = compile("direct", """
            val a = choose(tick(c))(if (flag) tick(c) else 42)(tick(c))
            val b = takeFirst(tick(c))(tick(c))(0)
            val d = takeLast<Nat>(tick(c))(tick(c))
            val e = takeEqual(8)(8)
            return [a, b, d, e, c.n]
        """)
        val jar = root.resolve("direct.jar")
        val application = pending.link(listOf(published.jvm))
        application.writeJar(jar)
        assertNoReachableClosures(jar)
        val calls = JarFile(jar.toFile()).use { archive ->
            val owner = ClassNode()
            val file = archive.getJarEntry(JVM_ENTRY_CLASS.replace('.', '/') + ".class")
            ClassReader(archive.getInputStream(file).use { it.readBytes() }).accept(owner, ClassReader.SKIP_DEBUG)
            owner.methods.single { it.name == "lymEntry" }.instructions.toArray().filterIsInstance<MethodInsnNode>()
        }
        for (export in listOf(middle, first, last, witness)) {
            val method = export.getValue("method") + "_direct"
            assertTrue(calls.any { it.name == method && it.desc == export.getValue("directDescriptor") }, method)
            assertNoReachableClosures(published.jvm.file, export.getValue("owner"), method)
        }
        withJvmFixture(jar) {
            assertEquals("[2, 4, 7, 8, 7]", it.display(true))
            assertEquals("[42, 3, 6, 8, 6]", it.display(false))
        }

        val replacement = publish("replacement", "b")
        assertEquals(published.logic.sha256, replacement.logic.sha256)
        val changedJar = root.resolve("relinked.jar")
        application.relink(listOf(replacement.jvm)).writeJar(changedJar)
        withJvmFixture(changedJar) { assertEquals("[2, 5, 7, 8, 7]", it.display(true)) }

        // Authenticate the altered JAR so that the ABI check itself must catch the difference.
        val files = JarFile(published.jvm.file.toFile()).use { archive ->
            archive.entries().asSequence().associate { it.name to archive.getInputStream(it).use { input -> input.readBytes() } }
        }
        val invalid = root.resolve("wrong-signature.jar")
        val changed = files.getValue(JVM_TARGET_LIBRARY).decodeToString().replaceFirst(".directDescriptor=", ".directDescriptor=()V")
        val digest = writeJvmLibraryArchive(invalid, files + (JVM_TARGET_LIBRARY to changed.encodeToByteArray()))
        assertContains(assertFailsWith<KotlinBackendException> {
            pending.link(listOf(JvmLibraryInput(invalid, digest)))
        }.message.orEmpty(), "public JVM ABI digest differs")

        val reused = compile("partial", """
            val saved = choose(tick(c))(tick(c))
            val a = saved(tick(c))
            val b = saved(tick(c))
            return [a, b, c.n]
        """)
        val partial = root.resolve("partial.jar")
        reused.link(listOf(published.jvm)).writeJar(partial)
        withJvmFixture(partial) { assertEquals("[2, 2, 4]", it.display(true)) }
    }
}
