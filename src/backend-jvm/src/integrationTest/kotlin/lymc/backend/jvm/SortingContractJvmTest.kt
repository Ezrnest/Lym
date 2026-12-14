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
import lymc.erasure.lowerToMir
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.Type
import org.junit.jupiter.api.io.TempDir

class SortingContractJvmTest {
    @TempDir lateinit var root: Path

    private val source = Path.of("../../examples/program-contracts/sorting").toAbsolutePath().normalize()

    private fun copy(base: Path, name: String): Path {
        val target = base.resolve(name)
        target.parent.createDirectories()
        return Files.copy(source.resolve(name), target)
    }

    @Test fun clientsUseOnlyThePublishedPermutationContractAndTheActualCapturedOrder() {
        val providerRoot = root.resolve("provider")
        val law = copy(providerRoot, "sortlaw/Sorting.lymx")
        val header = root.resolve("contract.lymlib")
        val surface = CompilationSession().use { it.publishInterface(listOf(law), listOf(providerRoot), header) }
        val contract = LogicLibraryInput(header, surface.sha256)
        Files.delete(law)
        fun publish(file: String, entry: String): PublishedJvmFixture {
            val provider = copy(providerRoot, file)
            val jar = root.resolve(file.substringBefore('/') + ".jar")
            val published = publishJvmFixtureLibrary(provider, providerRoot, jar, listOf(entry), listOf(contract)) {
                assertTrue(it.trustedAxioms.isEmpty())
            }
            Files.delete(provider)
            val exports = LibrarySnapshot.read(published.jvm).exports
            val symbol = published.functions[entry]
            assertEquals(setOf(symbol), exports.keys)
            val abi = exports.getValue(symbol)
            assertEquals(1, Type.getArgumentTypes(abi.getValue("descriptor")).size)
            assertEquals(2, Type.getArgumentTypes(abi.getValue("directDescriptor")).size)
            return published
        }
        val insertion = publish("insertion/Insertion.lymx", "insertion.insertionSort")
        val selection = publish("selection/Selection.lymx", "selection.selectionSort")
        val libraries = listOf(insertion, selection)

        val clientRoot = root.resolve("client")
        val derived = copy(clientRoot, "analysis/Counts.lymx")
        val client = copy(clientRoot, "sortdemo/Main.lym")
        CompilationSession(listOf(contract)).use { it.check(listOf(derived), listOf(clientRoot)) }
        val compilation = CompilationSession(listOf(contract) + libraries.map { it.logic }).use { session ->
            val checked = session.check(listOf(client), listOf(clientRoot))
            client.writeText(client.readText().replace("selectionSort(o)", "selectionSort(descending())"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            Files.delete(client)
            val uniform = clientRoot.resolve("sortdemo/Uniform.lymx")
            val fill = Path.of("../../tests/fixtures/program-contracts/sorting/Uniform.lymx").readText()
            uniform.writeText(fill)
            session.check(listOf(uniform), listOf(clientRoot))
            uniform.writeText(fill.replace("#orderedBy(o)", "#satisfies(sorting(o))"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(uniform), listOf(clientRoot)) }
            assertEquals(fill.lines().indexOfFirst { "#orderedBy" in it } + 1, failure.span.start.line, failure.message)
            checked
        }
        val program = compilation.program("sortdemo.main").prepare()
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val jar = root.resolve("demo.jar")
        compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, compilation.callableGroups, compilation.jvmNames)
            .link(libraries.map { it.jvm }).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[[[1, 1, 1, 2, 3, 3], [1, 1, 1, 2, 3, 3]], " +
                "[[3, 2, 2, 2, 1], [3, 2, 2, 2, 1]], [[], []], [[7], [7]]]", runtime.display())
        }
    }
}
