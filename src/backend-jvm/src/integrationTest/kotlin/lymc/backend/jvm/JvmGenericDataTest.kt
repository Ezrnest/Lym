package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.core.LName
import lymc.erasure.lowerToMir
import lymc.mir.MirDataType
import lymc.mir.MirTypeParameter
import lymc.mir.MirVariantField
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class JvmGenericDataTest {
    @TempDir lateinit var root: Path

    @Test fun genericProductsShareStorageInsideListsAndRetainTheActualComponentTypes() {
        val sources = root.resolve("provider")
        val provider = sources.resolve("data").createDirectories().resolve("Products.lymx")
        provider.writeText("""
            package data
            import lym.core.*
            universe u, v
            public fun together<A: Type u, B: Type v>(x: A, y: B): List<Pair<A, B>> #transparent =
                [Pair<A, B>(x, y)]
            public fun flip<A: Type u, B: Type v>(p: Pair<A, B>): Pair<B, A> #transparent =
                Pair<B, A>(p.second, p.first)
            public fun marked<A: Type u>(x: A): Pair<True, A> #transparent = Pair<True, A>(True.intro, x)
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, sources, root.resolve("products.jar"),
            listOf("data.together", "data.flip", "data.marked"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("use").createDirectories().resolve("Products.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import data.*
            public fun entry(n: Nat, b: Bool): Pair<List<Pair<Nat, Bool>>, Pair<Bool, Nat>> #transparent {
                val p = Pair<Nat, Bool>(marked(n).second, b)
                return (together(p.first, p.second), flip(p))
            }
            public theorem result: entry(7, true) == ([(7, true)], (true, 7)) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val proof = LName("use.result")
        compilation.modules.single { proof in it.exports }.replay(proof)
        val entry = compilation.program("use.entry").prepare()
        val candidate = lowerToMir(entry)
        val flip = candidate.functions.single { it.name == published.functions["data.flip"] }
        assertTrue(flip.importedInterface)
        val inputType = assertNotNull(assertIs<MirDataType>(flip.ordinaryParameterTypes.single()).record)
        val outputType = assertNotNull(assertIs<MirDataType>(flip.returnType).record)
        assertEquals(listOf(MirTypeParameter(0), MirTypeParameter(1)), inputType.storageTypes)
        assertEquals(inputType.storageTypes, outputType.storageTypes)
        assertEquals(inputType.fields.reversed(), outputType.fields)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(source)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("([(7, true)], (true, 7))", runtime.display(7, true))
            assertEquals("([(0, false)], (false, 0))", runtime.display(0, false))
        }
    }

    @Test fun recordsInErasedListFieldsKeepTheirSharedClassInBothDirections() {
        val sources = root.resolve("provider")
        val provider = sources.resolve("data").createDirectories().resolve("Batch.lymx")
        provider.writeText("""
            package data
            import lym.core.*
            public inductive class Event<A: Type>(step: Nat, value: A): Type
            public inductive class Batch<A: Type>(seen: Bool, events: List<Event<A>>): Type
            public fun batch<A: Type>(n: Nat, x: A): Batch<A> #transparent =
                Batch<A>(true, [Event<A>(n, x)])
            public fun first<A: Type>(b: Batch<A>, fallback: A): A #transparent = when (b.events) {
                case List.nil => fallback
                case List.cons(e, _) => e.value
            }
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, sources, root.resolve("batch.jar"),
            listOf("data.batch", "data.first"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("use").createDirectories().resolve("Client.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import data.*
            public fun entry(n: Nat, b: Bool): Pair<Nat, Bool> #transparent = when (batch(n, b).events) {
                case List.nil => (0, false)
                case List.cons(e, _) => (e.step, first(Batch<Bool>(false, [Event<Bool>(n, e.value)]), false))
            }
            public theorem result: entry(7, true) == (7, true) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val proof = LName("use.result")
        compilation.modules.single { proof in it.exports }.replay(proof)
        val entry = compilation.program("use.entry").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(source)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(7, true)", runtime.display(7, true))
            assertEquals("(1, false)", runtime.display(1, false))
        }
    }

    @Test fun uniformDataArgumentsKeepTheOriginalTypeParameterSlots() {
        val sources = root.resolve("provider")
        val provider = sources.resolve("data").createDirectories().resolve("Tagged.lymx")
        provider.writeText("""
            package data
            import lym.core.*
            universe u
            public inductive class Chain<tag: Nat, A: Type u>: Type u {
                case empty: Chain<tag, A>
                case link(value: A, rest: Chain<tag, A>): Chain<tag, A>
            }
            public fun pack<A: Type u>(tag: Nat, x: A): Chain<tag, A> #transparent =
                Chain.link<tag, A>(x, Chain.empty<tag, A>)
            public fun read<tag: Nat, A: Type u>(xs: Chain<tag, A>, fallback: A): A #transparent = when (xs) {
                case Chain.empty => fallback
                case Chain.link(x, _) => x
            }
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, sources, root.resolve("chain.jar"),
            listOf("data.pack", "data.read"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("use").createDirectories().resolve("Client.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import data.*
            public fun entry(n: Nat, b: Bool): Pair<Nat, Bool> #transparent =
                (read(pack(2, n), 0), read(pack(n, b), false))
            public theorem result: entry(7, true) == (7, true) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val proof = LName("use.result")
        compilation.modules.single { proof in it.exports }.replay(proof)
        val entry = compilation.program("use.entry").prepare()
        val candidate = lowerToMir(entry)
        val reader = candidate.functions.single { it.name == published.functions["data.read"] }
        assertTrue(reader.importedInterface)
        val chain = assertNotNull(assertIs<MirDataType>(reader.ordinaryParameterTypes.first()).variant)
        assertEquals(listOf(MirVariantField.Stored(MirTypeParameter(1), 1), MirVariantField.Self),
            chain.constructors.last().fields)
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(source)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(7, true)", runtime.display(7, true))
            assertEquals("(1, false)", runtime.display(1, false))
        }
    }
}
