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
import lymc.mir.MirCallable
import lymc.mir.MirDataType
import lymc.mir.MirTypeParameter
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class JvmNestedDictionaryTest {
    @TempDir lateinit var root: Path

    private fun publish(vararg entries: String): PublishedJvmFixture {
        val sources = root.resolve("provider")
        val provider = sources.resolve("algebra").createDirectories().resolve("Monoid.lymx")
        val fixture = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
            .map { it.resolve("tests/installed-toolchain/formalization/provider/algebra/Monoid.lymx") }
            .first { Files.isRegularFile(it) }
        Files.copy(fixture, provider)
        val published = publishJvmFixtureLibrary(provider, sources, root.resolve("fold.jar"), entries.toList())
        Files.delete(provider)
        return published
    }

    @Test fun aGenericPayloadSurvivesItsPredicateAndAnErasedFieldAcrossPublication() {
        val sources = root.resolve("provider")
        val provider = sources.resolve("box").createDirectories().resolve("Box.lymx")
        provider.writeText("""
            package box
            import lym.core.*
            universe u
            public inductive class Box<A: Type u, P: A -> Prop>(
                ghost label: Nat, value: A, valid: P(value)
            ): Type u
            public fun pack<A: Type u, P: A -> Prop>(x: A, hx: P(x)): Box<A, P> #transparent =
                Box<A, P>(42, x, hx)
            public fun unwrap<A: Type u, P: A -> Prop>(b: Box<A, P>): Subtype<A, P> #transparent =
                Subtype<A, P>(b.value, b.valid)
            public fun read<A: Type u, P: A -> Prop>(x: Subtype<A, P>): A #transparent = x.value
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, sources, root.resolve("box.jar"),
            listOf("box.pack", "box.unwrap", "box.read"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("use").createDirectories().resolve("Boxes.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import box.*
            public fun entry(n: Nat, b: Bool): Pair<Nat, Pair<Bool, List<Nat>>> #transparent {
                val a = pack<Nat, { x: Nat -> x == n }>(n, eqRefl(n))
                val flag = pack<Bool, { x: Bool -> x == b }>(b, eqRefl(b))
                val xs: List<Nat> = [2, n]
                val values = pack<List<Nat>, { x: List<Nat> -> x == xs }>(xs, eqRefl(xs))
                return (read(unwrap(a)), (read(unwrap(flag)), read(unwrap(values))))
            }
            public theorem result(): entry(3, true) == (3, (true, [2, 3])) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val proof = LName("use.result")
        compilation.modules.single { proof in it.exports }.replay(proof)
        val entry = compilation.program("use.entry").prepare()
        val candidate = lowerToMir(entry)
        val unwrap = candidate.functions.single { it.name == published.functions["box.unwrap"] }
        assertTrue(unwrap.importedInterface)
        val box = assertNotNull(assertIs<MirDataType>(unwrap.ordinaryParameterTypes.single()).record)
        assertEquals(MirTypeParameter(0), box.fields.single())
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(source)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(3, (true, [2, 3]))", runtime.display(3, true))
            assertEquals("(0, (false, [2, 0]))", runtime.display(0, false))
        }
    }

    @Test fun publishedValuesSupplyBothInstancesToAnIndependentlyCompiledFoldClient() {
        val published = publish("algebra.monoidFold", "algebra.NatAddition", "algebra.NatMultiplication")
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("use").createDirectories().resolve("Choices.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import algebra.*
            private val choices: Pair<Monoid<Nat>, Monoid<Nat>> #transparent = (NatAddition, NatMultiplication)
            public fun entry(n: Nat): Pair<Nat, Nat> #transparent =
                withContext(add = choices.first, mul = choices.second) {
                    val xs: List<Nat> = [2, n]
                    Pair<Nat, Nat>(monoidFold(add, xs), monoidFold(mul, xs))
                }
            public theorem different(): entry(3) == Pair<Nat, Nat>(5, 6) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = compilation.program("use.entry").prepare()
        val candidate = lowerToMir(entry)
        for (name in listOf("algebra.NatAddition", "algebra.NatMultiplication")) {
            val instance = candidate.functions.single { it.name == name }
            assertTrue(instance.importedInterface)
            assertTrue(instance.parameterTypes.isEmpty())
        }
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(source)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(5, 6)", runtime.display(3))
            assertEquals("(2, 0)", runtime.display(0))
        }
    }

    @Test fun oneFoldEntryAcceptsTwoNaturalMonoidsAndAListMonoid() {
        val published = publish("algebra.monoidFold")

        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("use").createDirectories().resolve("Entry.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import lym.collections.*
            import lym.math.nat.*
            import algebra.*

            private fun additive(): Monoid<Nat> #transparent =
                Monoid.mk<Nat>(Semigroup.mk<Nat>(plus, plusAssoc), 0, plusZeroLeft, plusZeroRight)
            private fun multiplicative(): Monoid<Nat> #transparent =
                Monoid.mk<Nat>(Semigroup.mk<Nat>(times, timesAssoc), 1, plusZeroRight, { value: Nat ->
                    eqTrans(times(value, 1), times(1, value), value, timesComm(value, 1), plusZeroRight(value))
                })
            private fun concatenate(): Monoid<List<Bool>> #transparent =
                Monoid.mk<List<Bool>>(Semigroup.mk<List<Bool>>(listAppend<Bool>, listAppendAssoc<Bool>),
                    List.nil<Bool>, listAppendNilLeft<Bool>, listAppendNilRight<Bool>)

            public fun entry(n: Nat, b: Bool): Pair<List<Nat>, List<Bool>> #transparent {
                val numbers: List<Nat> = [n, 3]
                val flags: List<List<Bool>> = [[b, false], [true]]
                val results: List<Nat> = [
                    monoidFold(additive(), numbers), monoidFold(multiplicative(), numbers),
                    monoidFold(additive(), List.nil<Nat>), monoidFold(multiplicative(), List.nil<Nat>)
                ]
                return Pair<List<Nat>, List<Bool>>(results, withContext(op = concatenate()) { monoidFold(flags) })
            }
            public theorem evaluated(): entry(2, true) ==
                Pair<List<Nat>, List<Bool>>([5, 6, 0, 1], [true, false, true]) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val proof = LName("use.evaluated")
        compilation.modules.single { proof in it.exports }.replay(proof)
        val entry = compilation.program("use.entry").prepare()
        val candidate = lowerToMir(entry)
        val fold = candidate.functions.single { it.name == published.functions["algebra.monoidFold"] }
        assertTrue(fold.importedInterface)
        val dictionary = assertNotNull(assertIs<MirDataType>(fold.ordinaryParameterTypes.first()).record)
        val storage = assertNotNull(dictionary.storageTypes)
        assertEquals(2, storage.size)
        assertEquals(MirTypeParameter(0), storage.last())
        val parent = assertNotNull(assertIs<MirDataType>(storage.first()).record)
        assertIs<MirCallable>(assertNotNull(parent.storageTypes).single())
        val checked = CheckedMir.verifyErasure(entry, candidate)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        Files.delete(source)
        Files.delete(published.logic.file)
        val jar = root.resolve("use.jar")
        input.link(listOf(published.jvm)).writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("([5, 6, 0, 1], [true, false, true])", runtime.display(2, true))
            assertEquals("([3, 0, 0, 1], [false, false, true])", runtime.display(0, false))
        }
    }
}
