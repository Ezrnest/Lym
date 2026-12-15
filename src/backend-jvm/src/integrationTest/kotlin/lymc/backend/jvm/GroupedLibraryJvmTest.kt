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
import lymc.erasure.lowerToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_TARGET_LIBRARY
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.jetbrains.org.objectweb.asm.tree.MethodInsnNode
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.TestInstance
import org.junit.jupiter.api.io.TempDir

@TestInstance(TestInstance.Lifecycle.PER_CLASS)
class GroupedLibraryJvmTest {
    private lateinit var published: PublishedJvmFixture

    @BeforeAll fun publishBaseline(@TempDir root: Path) {
        published = publish(root, "library", "a")
    }

    private fun publish(root: Path, name: String, selected: String): PublishedJvmFixture {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("groups").createDirectories().resolve("Operations.lym")
        provider.writeText("""
            package groups
            import lym.core.*
            public fun middle(a: Nat)(b: Nat)(c: Nat): Nat #nothrow = b
            private fun select(a: Nat, b: Nat): Nat #total = $selected
            public fun first(a: Nat)(b: Nat)(c: Nat): Nat #total = select(a, b)
            public fun last<A>(a: A)(b: A): A #total = b
            public fun both(n: Nat, flag: Bool): Pair<Nat, Bool> #total = (last<Nat>(0)(n), last<Bool>(false)(flag))
            public fun witness(a: Nat)(b: Nat): Nat #total #requires static { same: a == b } = b
            public fun ordinary(a: Nat): (fun(b: Nat): Nat #nothrow) #nothrow = { b: Nat -> a }
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("$name.jar"), emptyList())
        Files.delete(provider)
        return published
    }

    private fun readClass(jar: Path, name: String): ClassNode = JarFile(jar.toFile()).use { archive ->
        val owner = ClassNode()
        val file = archive.getJarEntry(name.replace('.', '/') + ".class")
        ClassReader(archive.getInputStream(file).use { it.readBytes() }).accept(owner, ClassReader.SKIP_DEBUG)
        owner
    }

    private fun entryCalls(jar: Path): List<MethodInsnNode> = readClass(jar, JVM_ENTRY_CLASS)
        .methods.single { it.name == "lymEntry" }.instructions.toArray().filterIsInstance<MethodInsnNode>()

    private fun MethodInsnNode.calls(export: Map<String, String>, direct: Boolean = false): Boolean =
        owner == export.getValue("owner").replace('.', '/') &&
            name == export.getValue(if (direct) "directMethod" else "method") &&
            desc == export.getValue(if (direct) "directDescriptor" else "descriptor")

    private fun assertDirectCalls(jar: Path, vararg exports: Map<String, String>) {
        assertNoReachableClosures(jar)
        val calls = entryCalls(jar)
        for (export in exports) {
            val method = export.getValue("method")
            assertEquals(method, export.getValue("directMethod"))
            assertTrue(calls.any { it.calls(export, direct = true) }, method)
            assertFalse(calls.any { it.calls(export) }, method)
        }
    }

    @Test fun totalClientReusesPrefixesOfAnIndependentlyCompiledLibrary(@TempDir root: Path) {
        val exports = LibrarySnapshot.read(published.jvm).exports
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("client").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package client
            import groups.first
            import groups.last

            public fun entry(a: Nat, b: Nat, flag: Bool): List<Nat> #total {
                val prefix = first(a)
                val saved = prefix(b)
                val alias = saved
                val generic = last<Nat>(a)
                if (flag) { return [alias(0), saved(1), generic(b), generic(a)] }
                return [prefix(2)(3), generic(4)]
            }
        """.trimIndent())
        val client = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = client.program("client.entry").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("client.jar")
        compileJvmFixtureLinkInput(checked, client.libraryOrigins, client.callableGroups, jvmNames = client.jvmNames)
            .link(listOf(published.jvm)).writeJar(jar)
        assertDirectCalls(jar, exports.getValue(published.functions["groups.first"]),
            exports.getValue(published.functions["groups.last"]))
        withJvmFixture(jar) {
            assertEquals("[5, 5, 12, 5]", it.display(5, 12, true))
            assertEquals("[5, 4]", it.display(5, 12, false))
        }
    }

    @Test fun independentlyCompiledGroupsLinkToStaticMethodsAndKeepTheirClosureAbi(@TempDir root: Path) {
        val library = LibrarySnapshot.read(published.jvm)
        val exports = library.exports
        val digestSuffix = Regex("[0-9a-f]{64}|_[A-Za-z0-9]{22}")
        assertFalse(library.classes.keys.any(digestSuffix::containsMatchIn))
        assertEquals(setOf("groups.\$Fns"), exports.values.mapTo(mutableSetOf()) { it.getValue("owner") })
        val middle = exports.getValue(published.functions["groups.middle"])
        val first = exports.getValue(published.functions["groups.first"])
        val last = exports.getValue(published.functions["groups.last"])
        val witness = exports.getValue(published.functions["groups.witness"])
        assertFalse("directDescriptor" in exports.getValue(published.functions["groups.ordinary"]))
        assertEquals(listOf("middle", "first", "last", "witness"),
            listOf(middle, first, last, witness).map { it.getValue("method") })
        // The Nat and Bool specializations in both() share one public pair of erased entries.
        val methods = readClass(published.jvm.file, last.getValue("owner")).methods
        val publicLast = methods.filter { it.name == "last" && it.access and Opcodes.ACC_PUBLIC != 0 }
        assertEquals(setOf(last.getValue("descriptor"), "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;"),
            publicLast.mapTo(mutableSetOf()) { it.desc })
        val privateLast = methods.filter { it.name == "last" && it.access and Opcodes.ACC_PRIVATE != 0 }
        val specialized = privateLast.mapTo(mutableSetOf()) { it.desc }
        assertTrue("(ZZ)Z" in specialized)
        assertTrue("(Ljava/math/BigInteger;Ljava/math/BigInteger;)Ljava/math/BigInteger;" in specialized)
        assertFalse(methods.any { it.name.startsWith("export_") || "_lym_" in it.name || digestSuffix.containsMatchIn(it.name) })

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
                private class Slot(var action: Nat -> Nat)
                private class Stop(): RuntimeException("stop")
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
            val digest = compileJvmFixtureLinkInput(checked, client.libraryOrigins, client.callableGroups, jvmNames = client.jvmNames)
                .write(path)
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
        assertClientClassesUnchanged(root.resolve("direct.link"), jar)
        assertDirectCalls(jar, middle, first, last, witness)
        for (export in listOf(middle, first, last, witness)) {
            assertNoReachableClosures(published.jvm.file, export.getValue("owner"),
                export.getValue("directMethod"), export.getValue("directDescriptor"))
        }
        withJvmFixture(jar) {
            assertEquals("[2, 4, 7, 8, 7]", it.display(true))
            assertEquals("[42, 3, 6, 8, 6]", it.display(false))
        }

        val replacement = publish(root, "replacement", "b")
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
            val prefix = choose(tick(c))
            val saved = prefix(tick(c))
            val alias = saved
            val before = c.n
            val a = saved(tick(c))
            val b = alias(tick(c))
            val branch = if (flag) prefix(tick(c))(tick(c)) else saved(tick(c))
            val generic = takeLast<Nat>(tick(c))
            val x = generic(tick(c))
            val attempted = try {
                saved(if (flag) tick(c) else { throw Stop() })
            } catch { case caught: Stop => 91 }
            val y = generic(tick(c))
            val selected = takeFirst(11)(22)
            val p = selected(0)
            val q = selected(1)
            var repeat = flag
            var value: Nat = 0
            while (repeat) {
                value = saved(tick(c))
                repeat = false
            }
            return [before, a, b, branch, x, attempted, y, p, q, value, c.n]
        """)
        val partial = root.resolve("partial.jar")
        val linked = reused.link(listOf(published.jvm))
        linked.writeJar(partial)
        assertClientClassesUnchanged(root.resolve("partial.link"), partial)
        assertDirectCalls(partial, middle, first, last)
        withJvmFixture(partial) {
            assertEquals("[2, 2, 2, 5, 8, 2, 10, 11, 11, 2, 11]", it.display(true))
            assertEquals("[2, 2, 2, 2, 7, 91, 8, 11, 11, 0, 8]", it.display(false))
        }
        val relinked = root.resolve("partial-relinked.jar")
        linked.relink(listOf(replacement.jvm)).writeJar(relinked)
        withJvmFixture(relinked) { assertEquals("[2, 2, 2, 5, 8, 2, 10, 22, 22, 2, 11]", it.display(true)) }

        // A stored prefix is a real function value, even if it is also called directly.
        val escaped = compile("stored", """
            val saved = takeFirst(tick(c))(tick(c))
            val a = saved(tick(c))
            val slot = Slot(saved)
            val original = slot.action
            slot.action = takeFirst(tick(c))(tick(c))
            val b = original(tick(c))
            val updated = slot.action
            val next = updated(tick(c))
            return [a, b, next, c.n]
        """)
        val stored = root.resolve("stored.jar")
        escaped.link(listOf(published.jvm)).writeJar(stored)
        assertClientClassesUnchanged(root.resolve("stored.link"), stored)
        assertEquals(2, entryCalls(stored).count { it.calls(first) })
        withJvmFixture(stored) { assertEquals("[1, 1, 4, 7]", it.display(true)) }
    }
}
