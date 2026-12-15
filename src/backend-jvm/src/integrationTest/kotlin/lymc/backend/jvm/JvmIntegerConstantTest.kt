package lymc.backend.jvm

import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class JvmIntegerConstantTest {
    @TempDir lateinit var root: Path

    @Test fun publishedIntegersSpanMultipleClassfileStringsAndShareAcrossPackages() {
        // Both the decimal spelling and the Base64 payload exceed a CONSTANT_Utf8 entry.
        val wide = BigInteger.ONE.shiftLeft(400_000) + BigInteger.valueOf(17)
        val digits = wide.toString()
        val first = root.resolve("first").createDirectories().resolve("Numbers.lym")
        val second = root.resolve("second").createDirectories().resolve("Numbers.lym")
        first.writeText("""
            package first
            import lym.core.*
            public fun imported(): Nat #total = $digits
        """.trimIndent())
        second.writeText("""
            package second
            import lym.core.*
            import first.*
            public fun natural(): Nat #total = imported()
            public fun signed(): Int #total = -$digits
            public fun least(): Int #total = -9223372036854775808
            public fun again(): Int #total = $digits
            public fun effect(): Nat #nothrow { return $digits }
            public class Values(var big: Bool) {
                public fun stored(): Nat #nothrow { return if (this.big) $digits else 9223372036854775808 }
            }
            public fun byClass(): Nat #nothrow { val box = Values(true); return box.stored() }
            public fun above(): Nat #nothrow { val box = Values(false); return box.stored() }
        """.trimIndent())
        val jar = root.resolve("numbers.jar")
        val entries = listOf("natural", "signed", "least", "again", "effect", "byClass", "above").map { "second.$it" }
        val published = publishJvmFixtureLibrary(listOf(first, second), root, jar, entries)
        val exports = LibrarySnapshot.read(published.jvm).exports
        URLClassLoader(arrayOf(jar.toUri().toURL()), javaClass.classLoader).use { loader ->
            fun call(name: String): BigInteger {
                val entry = exports.getValue(published.functions[name])
                return loader.loadClass(entry.getValue("owner")).getMethod(entry.getValue("method")).invoke(null) as BigInteger
            }
            val natural = call("second.natural")
            assertEquals(wide, natural)
            assertSame(natural, call("second.again"))
            assertSame(natural, call("second.effect"))
            assertSame(natural, call("second.byClass"))
            assertEquals(BigInteger.ONE.shiftLeft(63), call("second.above"))
            val negative = call("second.signed")
            assertEquals(wide.negate(), negative)
            assertSame(negative, call("second.signed"))
            assertEquals(BigInteger.valueOf(Long.MIN_VALUE), call("second.least"))
        }
    }

    @Test fun applicationLoadsTheFirstNegativeIntegerBelowLongRange() {
        val source = root.resolve("app").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package app
            import lym.core.*
            public fun entry(n: Nat): Int #nothrow { return -9223372036854775809 }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("app.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("app.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("-9223372036854775809", runtime.display(0)) }
    }
}
