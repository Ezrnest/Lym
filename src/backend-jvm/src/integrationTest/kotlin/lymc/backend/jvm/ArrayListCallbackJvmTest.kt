package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.toolchain.InstalledStandardLibrary
import lymc.toolchain.StandardLibrarySources
import lymc.toolchain.discoverProject
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class ArrayListCallbackJvmTest {
    @TempDir lateinit var root: Path

    @Test fun independentlyPublishedUpdateCommitsOnlyTheSuccessfulPrefix() {
        val example = testResource("examples/verified-collections/array-list")
        val provider = root.resolve("list").createDirectories()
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
        val jarFile = release.resolve("list.jar")
        lateinit var list: PublishedJvmFixture
        authority.publish(release.resolve("list.lymlib"), jarFile) {
            list = publishJvmFixtureLibrary(sources, emptyList(), jarFile, standardLibrary = authority) {
                assertTrue(it.trustedAxioms.isEmpty())
            }
            list.logic.sha256 to list.jvm.sha256
        }
        sources.forEach(Files::delete)
        val clientExample = testResource("examples/verified-collections/array-list-client")
        val selected = InstalledStandardLibrary.resolve(checkNotNull(discoverProject(clientExample).extension), root)

        val updates = root.resolve("provider")
        val update = updates.resolve("updates").createDirectories().resolve("Advance.lym")
        update.writeText("""
            package updates
            import lym.collections.arraylist.*
            import lym.core.*
            import lym.math.nat.compare.natEqual

            public fun advance(item: Nat,n: VisitState<Nat>,stop: Nat,issue: RuntimeException): Nat
                #terminating #throws RuntimeException #reads {n.value} #modifies {n.value}
                #ensures { n.value == Nat.Succ(old(n.value)) }
                #ensures { result == Nat.Succ(item) }
                #ensures { natEqual(old(n.value),stop) == false }
                #ensures throws { n.value == Nat.Succ(old(n.value)) }
                #ensures throws { natEqual(old(n.value),stop) == true }
                #ensures throws { error == issue } {
                val prior = n.value
                n.value = Nat.Succ(prior)
                if (natEqual(prior,stop)) { throw issue }
                return Nat.Succ(item)
            }
        """.trimIndent())
        val callback = publishJvmFixtureLibrary(listOf(update), listOf(updates), root.resolve("updates.jar"),
            listOf("updates.advance"), installed = selected) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(update)

        // Preserve the full example's proof of the exact count, exception identity and alias contents.
        // Only the callback implementation moves behind a separately published signature.
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("app").createDirectories().resolve("Main.lym")
        val local = """
            val prior = n.value
            n.value = Nat.Succ(prior)
            if (natEqual(prior,2)) { throw issue }
            Nat.Succ(item)
        """.trimIndent().prependIndent("        ")
        // The full client also imports the advance extensions on both index ranges.
        val imported = "import updates.advance as advanceItem"
        val call = "advanceItem(item,n,2,issue)"
        val original = clientExample.resolve("src/app/Main.lym").readText().replace("\r\n", "\n")
        assertTrue(local in original, "Missing the in-place callback in the published client example")
        val source = original.replace("package app", "package app\n$imported")
            .replaceFirst(local, "        $call") +
            "\npublic fun interruption(): List<List<Nat>> #nothrow = checkedInterruption()\n"
        client.writeText(source)
        val compilation = CompilationSession.forProject(listOf(callback.logic), selected, persist = false).use { session ->
            // Check one small binding before changing one capture at a time.
            // Rechecking the entire example for each rejected binding would repeat unrelated proofs.
            val binding = clientRoot.resolve("binding").createDirectories().resolve("Check.lym")
            val control = """
                package binding
                import lym.collections.arraylist.*
                import lym.core.*
                import lym.math.nat.compare.natEqual
                $imported

                public class Trace(var last: Nat)
                private ghost fun plan(): Update<Nat,Nat> #transparent =
                    Update<Nat,Nat>(countVisit<Nat>,{ _,item -> Nat.Succ(item) },{ prior,_ -> natEqual(prior,2) })

                public fun bind(xs: ArrayList<Nat>,n: VisitState<Nat>,other: VisitState<Nat>,trace: Trace,
                    issue: RuntimeException,otherIssue: RuntimeException): Unit #throws RuntimeException =
                    xs.mapInPlaceWith<Nat,plan()>(n,issue,{ item -> $call })
            """.trimIndent()
            binding.writeText(control)
            session.check(listOf(binding), listOf(clientRoot))
            fun reject(replacement: String) {
                binding.writeText(control.replace(call, replacement))
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(binding), listOf(clientRoot)) }
                assertContains(failure.message.orEmpty(), "could not establish #ensures")
            }
            reject("advanceItem(item,n,1,issue)")
            reject("advanceItem(item,n,2,otherIssue)")
            reject("advanceItem(item,other,2,issue)")
            // The extra write already fails the callback's exit observation.
            reject("{ trace.last = item; $call }")
            Files.delete(binding)
            session.check(listOf(client), listOf(clientRoot))
        }
        val entry = checkNotNull(compilation.effectExecutionEntry("app.interruption"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("app.jar")
        generateJvmFixture(checked, listOf(list.jvm, callback.jvm), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[[1, 3], [11, 21, 30, 40], [11, 21, 30, 40]]", runtime.display()) }
    }
}
