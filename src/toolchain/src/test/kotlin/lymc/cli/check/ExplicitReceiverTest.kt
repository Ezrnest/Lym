package lymc.cli.check

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import org.junit.jupiter.api.io.TempDir

class ExplicitReceiverTest {
    @TempDir lateinit var root: Path

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }

    @Test fun directAndDotCallsShareOneGenericDefinitionAcrossPublication() {
        val provider = source("provider/List.lymx", """
            package provider
            public fun map<A, B>(this: List<A>, f: A -> B): List<B> #transparent = when (this) {
                case List.nil => List.nil<B>
                case List.cons(x, xs) => List.cons<B>(f(x), List.map(xs, f))
            }
            public fun direct(xs: List<Nat>, f: Nat -> Bool): List<Bool> = map(xs, f)
            public fun dotted(xs: List<Nat>, f: Nat -> Bool): List<Bool> = xs.map(f)
            public theorem same(xs: List<Nat>, f: Nat -> Bool):
                map(xs, f = f) == xs.map<Nat, Bool>(f = f) by proof { @exact(refl) }
        """)
        val library = root.resolve("provider.lymlib")
        val (identity, input) = CompilationSession().use { session ->
            val checked = session.check(listOf(provider), listOf(root))
            val identity = checked.declarationName("provider.map")
            assertEquals(identity, checked.declarationName("provider.List.map"))
            for (name in listOf("direct", "dotted")) {
                assertEquals(identity, assertIs<SirValue.Call>(checked.program(name).sir.returned).name)
            }
            val publication = session.publishInterface(listOf(provider), listOf(root), library)
            identity to LogicLibraryInput(library, publication.sha256)
        }
        Files.delete(provider)
        source("facade/Exports.lymx", "package facade\npublic import provider.map as convert")
        val client = source("client/Use.lymx", """
            package client
            import facade.convert as transform
            public fun plain(xs: List<Nat>, f: Nat -> Bool): List<Bool> = transform<Nat, Bool>(xs, f = f)
            public fun member(xs: List<Nat>, f: Nat -> Bool): List<Bool> = xs.transform(f = f)
        """)
        CompilationSession(listOf(input)).use { session ->
            val checked = session.check(listOf(client), listOf(root))
            for (name in listOf("plain", "member")) {
                assertEquals(identity, assertIs<SirValue.Call>(checked.program(name).sir.returned).name)
            }
        }
    }

    @Test fun directOverloadsIncludeOrdinaryFunctionsAndCheckDuplicateSignatures() = CompilationSession().use { session ->
        val file = source("choices/Pick.lymx", """
            package choices
            public fun pick(this: Nat, flag: Bool): Nat = this
            public fun pick(this: Bool, flag: Bool): Bool = flag
            public fun pick(value: Nat, other: Nat): Nat = other
            public fun direct(n: Nat): Nat = pick(n, flag = true)
            public fun dotted(n: Nat): Nat = n.pick(flag = true)
            public fun ordinary(n: Nat): Nat = pick(n, n)
        """)
        val checked = session.check(listOf(file), listOf(root))
        fun target(name: String) = assertIs<SirValue.Call>(checked.program(name).sir.returned).name
        assertEquals(checked.declarationName("choices.Nat.pick"), target("direct"))
        assertEquals(target("direct"), target("dotted"))
        assertNotEquals(target("direct"), target("ordinary"))
        source("choices/Duplicate.lymx", """
            package choices
            public fun pick(n: Nat, b: Bool): Bool = b
        """)
        val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        assertContains(error.message.orEmpty(), "duplicate callable signature for 'pick'")
    }

    @Test fun namedEffectArgumentsKeepTheReceiverInTheFirstSlot() = CompilationSession().use { session ->
        val file = source("effects/Choose.lym", """
            package effects
            public fun choose(this: Nat, flag: Bool, other: Nat): Nat #nothrow = if (flag) this else other
            public fun direct(n: Nat, m: Nat): Nat #nothrow = choose(n, other = m, flag = true)
            public fun dotted(n: Nat, m: Nat): Nat #nothrow = n.choose(other = m, flag = true)
        """)
        val checked = session.check(listOf(file), listOf(root))
        fun invocation(name: String): SirEffectTerminator.Invoke {
            val entry = assertNotNull(checked.effectExecutionEntry(name))
            return effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
        }
        val direct = invocation("direct")
        val dotted = invocation("dotted")
        assertEquals(checked.declarationName("effects.choose"), dotted.target)
        assertEquals(direct.arguments, dotted.arguments)
    }
}
