package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTerminators

internal class NamedRecordConstructionTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val algebra = """
        package algebra
        universe u
        public interface Add<A: Type u> { fun plus(x: A, y: A): A }
        public interface Mul<A: Type u> { fun times(x: A, y: A): A }
        public interface Semiring<A: Type u>: Add<A> as add, Mul<A> as mul {
            context val zero: A
            context val one: A
            theorem left(x: A): add.plus(zero, x) == x
        }
        public interface Monoid<A: Type u>: Add<A> {
            context val identity: A
            theorem unit(x: A): super.plus(identity, x) == x
        }
        public interface Mark<a: Add<Nat>> { context val key: Nat }
        public interface Indexed: Add<Nat> as first, Mark<first> as second {}
        public type Operations = Semiring<Nat>
        public inductive class Box<A: Type u>(value: A): Type u
        private interface Secret { context val key: Nat }
    """.trimIndent()

    @Test fun expectedTypesReachNestedConstructorsAndLawsAcrossPublishedInterfaces() {
        val provider = source("algebra/Operations.lymx", algebra)
        val library = root.resolve("algebra.lymlib")
        val publication = clientSession().use { it.publishInterface(listOf(provider), roots, library, "algebra") }
        Files.delete(provider)
        val text = """
            package client
            import lym.core.*
            import lym.math.nat.*
            import algebra.Operations
            import algebra.Semiring.mk as create
            import algebra.Add.mk as addOperation
            import algebra.Mul.mk as mulOperation
            import algebra.Monoid
            import algebra.Box
            public fun make(): Operations #transparent =
                create(left = plusZeroLeft, one = 1, mul = mulOperation(times), zero = 0, add = addOperation(plus))
            public fun box(): Box<Nat> #transparent = Box(value = 7)
            public val addition: Monoid<Nat> #transparent =
                Monoid.mk(identity = 0, super = addOperation(plus = { x, y -> x + y }), unit = plusZeroLeft)
            public theorem key(): addition.identity == 0 by proof { @exact(refl) }
            public theorem stored(): box().value == 7 by proof { @exact(refl) }
            public theorem created(): make() ==
                create<Nat>(addOperation(plus), mul = mulOperation(times), zero = 0, one = 1, left = plusZeroLeft)
                by proof { @exact(refl) }
        """.trimIndent()
        val file = source("client/Use.lymx", text)
        clientSession(listOf(LogicLibraryInput(library, publication.sha256))).use { compiler ->
            val checked = compiler.check(listOf(file), roots)
            checked.program("client.make").prepare()
            for (name in listOf("key", "stored", "created")) {
                checked.selectExport("client.$name").owner.replay(LName("client.$name"))
            }
            file.writeText("package client\nimport algebra.Secret.mk as hidden\npublic val value = hidden(key = 2)")
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), roots) }
            assertContains(failure.message.orEmpty(), "Secret")
        }
    }

    @Test fun dependentParentIndicesUseDeclarationSlotsInLogicAndPrograms() {
        val provider = source("algebra/Operations.lymx", algebra)
        val text = """
            package client
            import algebra.*
            import lym.core.*
            import lym.math.nat.*
            public val arithmetic: Semiring<Nat> #transparent =
                Semiring.mk(add = Add.mk(plus), mul = Mul.mk(times), zero = 0, one = 1, left = plusZeroLeft)
            public fun build(): Indexed #transparent =
                Indexed.mk(second = Mark.mk(key = 4), first = Add.mk(plus))
            public type Has(a: Add<Nat>) = Mark<a>
            public fun marker(): Has<Add.mk<Nat>(plus = plus)> #transparent = build().second
            public theorem same(): marker() == Mark.mk(key = 4) by proof { @exact(refl) }
        """.trimIndent()
        val file = source("client/Use.lymx", text)
        val checked = compileClient(provider, file)
        checked.selectExport("client.same").owner.replay(LName("client.same"))
        file.writeText(text.replace(", left = plusZeroLeft", ""))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(provider, file) }.message.orEmpty(),
            "missing argument 'left'")
        for ((invalid, reason) in listOf(
            "Indexed.mk(first = Add.mk(plus))" to "missing argument 'second'",
            "Indexed.mk(first = Add.mk(plus), other = Mark.mk(key = 4))" to "unknown argument 'other'",
            "Indexed.mk(Add.mk(plus), first = Add.mk(plus))" to "argument 'first' was already supplied",
            "Indexed.mk(second = Mark.mk<Add.mk<Nat>(times)>(key = 4), first = Add.mk(plus))" to "type mismatch",
        )) {
            file.writeText(text.replace("Indexed.mk(second = Mark.mk(key = 4), first = Add.mk(plus))", invalid))
            val failure = assertFailsWith<LogicDiagnostic>(invalid) { compileClient(provider, file) }
            assertContains(failure.message.orEmpty(), reason, message = invalid)
        }
    }

    @Test fun effectfulOperandsRunInWritingOrderAndPopulateDeclarationSlots() {
        val file = source("client/Order.lym", """
            package client
            public interface Slots { context val left: Nat context val right: Nat }
            public fun first(n: Nat): Nat #nothrow = n
            public fun second(n: Nat): Nat #nothrow = n
            public fun build(n: Nat): Slots #nothrow = Slots.mk(right = first(n), left = second(n))
        """)
        val checked = compileClient(file)
        val entry = assertNotNull(checked.effectExecutionEntry("client.build"))
        val terms = effectTerminators(entry.sir.blocks).toList()
        val calls = terms.filterIsInstance<SirEffectTerminator.Invoke>()
        assertEquals(listOf("client.first", "client.second").map(checked::declarationName), calls.map { it.target })
        val result = terms.filterIsInstance<SirEffectTerminator.Evaluate>().map { it.value }
            .filterIsInstance<SirValue.Constructor>().single()
        val left = assertIs<SirValue.Local>(result.fields[0])
        val right = assertIs<SirValue.Local>(result.fields[1])
        assertEquals(right.index + 1, left.index)
    }
}
