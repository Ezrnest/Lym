package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.toolchain.InstalledStandardLibrary
import lymc.toolchain.StandardLibrarySources
import lymc.toolchain.discoverProject
import lymc.translation.validation.CheckedEffectMir
import org.jetbrains.org.objectweb.asm.Type
import org.junit.jupiter.api.io.TempDir

class TreeOrderJvmTest {
    @TempDir lateinit var root: Path

    @Test fun separatelyPublishedComparatorRemainsBoundToItsCapturedDirection() {
        val example = Path.of("../../examples/verified-collections/tree-map")
        val provider = root.resolve("tree").createDirectories()
        Files.copy(example.resolve("lym-stdlib.properties"), provider.resolve("lym-stdlib.properties"))
        val sources = Files.walk(example.resolve("stdlib")).use { paths ->
            paths.filter { Files.isRegularFile(it) }.sorted().map {
                val file = provider.resolve(example.relativize(it))
                file.parent.createDirectories()
                Files.copy(it, file)
            }.toList()
        }
        val authority = StandardLibrarySources.open(provider)
        val release = root.resolve("extensions/LymStdlib").resolve(authority.version).createDirectories()
        val jarFile = release.resolve("tree.jar")
        lateinit var tree: PublishedJvmFixture
        authority.publish(release.resolve("tree.lymlib"), jarFile) {
            tree = publishJvmFixtureLibrary(sources, emptyList(), jarFile, standardLibrary = authority) {
                assertTrue(it.trustedAxioms.isEmpty())
            }
            tree.logic.sha256 to tree.jvm.sha256
        }
        val plan = discoverProject(example.resolveSibling("tree-map-client"))
        val selected = InstalledStandardLibrary.resolve(checkNotNull(plan.extension), root)
        sources.forEach(Files::delete)
        val descriptor = LibrarySnapshot.read(tree.jvm).exports.getValue(tree.functions["lym.collections.treemap.empty"])
        assertEquals(1, Type.getArgumentTypes(descriptor.getValue("descriptor")).size)

        val orderRoot = root.resolve("order")
        val order = orderRoot.resolve("orders").createDirectories().resolve("Signed.lymx")
        order.writeText("""
            package orders
            import lym.collections.treemap.*
            import lym.math.nat.order.*
            public fun direction(reverse: Bool): Order<Nat> #transparent =
                { x,y -> if (reverse) natLess(y,x) else natLess(x,y) }
            public theorem ordered(reverse: Bool): lawful<Nat>(direction(reverse)) by proof {
                @exact(selectedOrder<Nat>(natLess,naturalOrder(),reverse))
            }
        """.trimIndent())
        val comparator = publishJvmFixtureLibrary(listOf(order), listOf(orderRoot), root.resolve("orders.jar"),
            listOf("orders.direction"), installed = selected) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(order)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("app").createDirectories().resolve("Main.lym")
        client.writeText("""
            package app
            import lym.collections.treemap.*
            import lym.core.*
            import orders.*
            private fun first(reverse: Bool): Nat #nothrow = try {
                val before = direction(reverse)
                val tree = empty<Nat,Nat>(before) using (ordered(reverse))
                tree.put(3,30)
                tree.put(2,20)
                tree.put(4,40)
                when (tree.snapshot()) {
                    case List.cons(pair,tail) => pair.key
                    case List.nil => 0
                }
            } catch { case err: Exception => 0 }
            public fun main(): List<Nat> #nothrow = [first(false),first(true)]
        """.trimIndent())
        val compilation = CompilationSession.forProject(listOf(comparator.logic), selected, persist = false).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            client.writeText(client.readText().replace("ordered(reverse)", "ordered(false)"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            assertTrue("invalid using proof" in failure.message.orEmpty(), failure.message)
            checked
        }
        val program = checkNotNull(compilation.effectExecutionEntry("app.main"))
        val checked = CheckedEffectMir.verifyErasure(program, lowerEffectToMir(program))
        val jar = root.resolve("app.jar")
        generateJvmFixture(checked, listOf(tree.jvm, comparator.jvm), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[2, 4]", runtime.display()) }
    }
}
