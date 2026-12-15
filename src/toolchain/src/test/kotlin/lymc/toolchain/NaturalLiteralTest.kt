package lymc.toolchain

import java.math.BigInteger
import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class NaturalLiteralTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))

    @Test fun constructorPatternsInferPredecessorsOfCompactIndicesWithoutGuessing() {
        val index = BigInteger.ONE.shiftLeft(8193)
        val declarations = """
            package client
            import lym.core.*
            public inductive class Box<n: Nat>(payload: Nat): Type
            public fun peel<n: Nat>(x: Box<Nat.Succ(n)>): Box<n> #transparent = Box<n>(x.payload)
            public fun first<n: Nat>(x: Box<Nat.Succ(Nat.Succ(n))>): Nat #transparent = x.payload
            public fun same<n: Nat>(x: Box<Nat.Succ(n)>, y: Box<n>): Nat #transparent = y.payload
            public fun constant(n: Nat): Nat #transparent = 2
            public fun opaque<n: Nat>(x: Box<constant(n)>): Nat = x.payload
        """.trimIndent()
        val file = source("client/Indices.lymx", declarations + "\n" + """
            public fun step(x: Box<$index>): Nat #transparent {
                val before = peel(x)
                return same(x, before)
            }
            public theorem exact(x: Box<$index>): peel(x) == Box<${index - BigInteger.ONE}>(x.payload) by proof {
                @exact(refl)
            }
            public theorem two(x: Box<2>): first(x) == x.payload by proof { @exact(refl) }
            public fun build<n: Nat>(x: Nat): Box<Nat.Succ(n)> = Box<Nat.Succ(n)>(x)
            public fun viaResult(): Box<2> = build(9)
        """.trimIndent())
        clientSession().use { compiler ->
            val checked = compiler.check(listOf(file), roots)
            for (name in listOf("exact", "two")) checked.selectExport("client.$name").owner.replay(LName("client.$name"))
            fun reject(definition: String, diagnostic: String) {
                file.writeText(declarations + "\npublic fun bad" + definition)
                assertContains(assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), roots) }.message.orEmpty(), diagnostic)
            }
            reject("(x: Box<1>): Nat = first(x)", "unresolved argument")
            reject("(x: Box<0>): Nat { val before = peel(x); return before.payload }", "unresolved argument")
            reject("(x: Box<2>, y: Box<2>): Nat = same(x, y)", "type mismatch")
            reject("(x: Box<2>): Nat = opaque(x)", "unresolved argument")
        }
    }

    @Test fun effectCallsCanInferAnIndexFromACompactSuccessor() {
        val file = source("client/Indexed.lym", """
            package client
            import lym.core.*
            public inductive class Box<n: Nat>(payload: Nat): Type
            private fun extract<n: Nat>(x: Box<Nat.Succ(n)>): Nat #nothrow { return x.payload }
            public fun entry(x: Box<2>): Nat #nothrow { return extract(x) }
        """)
        val checked = compileClient(file)
        assertNotNull(checked.effectExecutionEntry("client.entry"))
    }

    @Test fun aLongDecimalIndexMatchesItsExactValueThroughReplay() {
        val digits = BigInteger.ONE.shiftLeft(8193).add(BigInteger.ONE).toString()
        val file = source("client/Large.lymx", """
            package client
            import lym.core.*
            public theorem large<A: Type>(context d: OfNat<A, ０٠$digits>):
                $digits == d.value by proof { @exact(refl) }
        """)
        val digest = clientSession().use { compiler ->
            compiler.publishInterface(listOf(file), roots, root.resolve("cold.lymlib")).sha256
        }
        clientSession().use { compiler ->
            val restored = compiler.check(listOf(file), roots)
            assertContains(restored.restoredModules, "client")
            restored.selectExport("client.large").owner.replay(LName("client.large"))
            assertEquals(digest, compiler.publishInterface(listOf(file), roots, root.resolve("restored.lymlib")).sha256)
        }
    }

    @Test fun anIndexedInstanceUsesTheExactNaturalInBothProgramsAndProofs() {
        val provider = source("digits/Read.lymx", """
            package digits
            import lym.core.*
            universe u
            public interface Reader<A: Type u> { fun read(n: Nat): A }
            public fun interpret<A: Type u, n: Nat>(context r: Reader<A>): OfNat<A, n> #transparent =
                OfNat.mk(value = r.read(n))
        """)
        val library = root.resolve("digits.lymlib")
        val published = clientSession().use { it.publishInterface(listOf(provider), roots, library, "digits") }
        Files.delete(provider)
        val file = source("client/Use.lymx", """
            package client
            import digits.*
            universe u
            public fun choose<A: Type u>(context r: Reader<A>): A #transparent =
                withContext(instance interpret) { 37 }
            public theorem read<A: Type u>(context r: Reader<A>):
                choose(r) == r.read(37) by proof { @exact(refl) }
            public theorem literal<A: Type u>(context r: Reader<A>):
                withContext(instance interpret) { 37 } == r.read(37) by proof { @exact(refl) }
            public fun sample(): Nat #transparent = choose<Nat>(Reader.mk({ n -> Nat.Succ(n) }))
            public theorem chosen: sample() == 38 by proof { @exact(refl) }
        """)
        clientSession(listOf(LogicLibraryInput(library, published.sha256))).use { compiler ->
            val checked = compiler.check(listOf(file), roots)
            checked.program("client.sample").prepare()
            for (name in listOf("read", "literal", "chosen")) {
                checked.selectExport("client.$name").owner.replay(LName("client.$name"))
            }
        }
    }

    @Test fun directAndInheritedDictionariesFollowLexicalScope() {
        val file = source("client/Scoped.lymx", """
            package client
            import lym.core.OfNat
            universe u
            public fun unitValue<A: Type u>(context one: OfNat<A, 1>): A #transparent = 1
            public theorem unitLaw<A: Type u>(context one: OfNat<A, 1>):
                unitValue(one) == one.value by proof { @exact(refl) }
            public interface Pointed<A: Type u>: OfNat<A, 1> {}
            public fun scoped<A: Type u>(context p: Pointed<A>, other: OfNat<A, 1>): Pair<A, A> #transparent {
                val local: A = withContext(other) { 1 }
                return (local, 1)
            }
            public theorem both<A: Type u>(context p: Pointed<A>, other: OfNat<A, 1>):
                scoped(p, other) == (other.value, p.value) by proof { @exact(refl) }
            public inductive class Box<A: Type u, index: A>(item: A): Type u
            public fun box<A: Type u>(context one: OfNat<A, 1>, x: A): Box<A, 1> =
                Box<A, one.value>(x)
        """)
        val checked = compileClient(file)
        for (name in listOf("unitLaw", "both")) {
            checked.selectExport("client.$name").owner.replay(LName("client.$name"))
        }
    }

    @Test fun signedLiteralsUseOrdinaryNegationAfterChoosingTheUnsignedIndex() {
        val file = source("client/Signs.lymx", """
            package client
            import lym.core.*
            universe u
            public interface Neg<A: Type u> { fun negate(x: A): A }
            public operator("-", prefix) fun minus<A: Type u>(context op: Neg<A>, x: A): A #transparent = op.negate(x)
            public interface Add<A: Type u> { fun plus(x: A, y: A): A }
            public operator("+", infixl) fun add<A: Type u>(context a: Add<A>, x: A, y: A): A #transparent = a.plus(x, y)
            public fun negative<A: Type u>(context op: Neg<A>, context two: OfNat<A, 2>): A #transparent = -2
            public fun shift<A: Type u>(context a: Add<A>, context op: Neg<A>, context two: OfNat<A, 2>, x: A): A
                #transparent = x + -2
            public theorem shiftLaw<A: Type u>(context a: Add<A>, context op: Neg<A>, context two: OfNat<A, 2>, x: A):
                shift(a, op, two, x) == a.plus(x, op.negate(two.value)) by proof { @exact(refl) }
            public theorem law<A: Type u>(context op: Neg<A>, context two: OfNat<A, 2>):
                negative(op, two) == op.negate(two.value) by proof { @exact(refl) }
            public theorem fromLeft<A: Type u>(context op: Neg<A>, context two: OfNat<A, 2>):
                -2 == op.negate(two.value) by proof { @exact(refl) }
            public theorem fromRight<A: Type u>(context op: Neg<A>, context zero: OfNat<A, 0>):
                op.negate(zero.value) == -0 by proof { @exact(refl) }
            public fun mixed<A: Type u>(context two: OfNat<A, 2>, context zero: OfNat<A, 0>): List<A> #transparent =
                [0, two.value, 2]
            public theorem ordered<A: Type u>(context two: OfNat<A, 2>, context zero: OfNat<A, 0>):
                mixed(two, zero) == [zero.value, two.value, two.value] by proof { @exact(refl) }
            public theorem large<A: Type u>(context big: OfNat<A, 18446744073709551616>):
                18446744073709551616 == big.value by proof { @exact(refl) }
            public fun minimum(): Int32 = -2147483648
            public theorem unconstrained(context d: OfNat<Bool, 1>): 1 == 1 by proof { @exact(refl) }
            public theorem builtin(context d: OfNat<Nat, 0>): 0 == Nat.Zero by proof { @exact(refl) }
        """)
        val checked = compileClient(file)
        for (name in listOf("law", "shiftLaw", "fromLeft", "fromRight", "ordered", "large", "unconstrained", "builtin")) {
            checked.selectExport("client.$name").owner.replay(LName("client.$name"))
        }
    }

    @Test fun anEffectReplyCanPrecedeAProjectedLiteral() {
        val file = source("client/Entry.lym", """
            package client
            import lym.core.*
            public interface Add<A: Type> { fun plus(x: A, y: A): A }
            public operator("+", infixl) fun add<A: Type>(context a: Add<A>, x: A, y: A): A #total = a.plus(x, y)
            private fun fromAdd(context a: Add<Bool>): OfNat<Bool, 3> #total = OfNat.mk(a.plus(true, false))
            private fun obtain<A: Type>(x: A): A #nothrow { return x }
            private fun combine(context a: Add<Bool>, context two: OfNat<Bool, 2>, x: Bool): Bool #nothrow {
                val first = obtain(x) + 2
                return withContext(instance fromAdd) { 3 + first }
            }
            public fun entry(x: Bool): Bool #nothrow {
                return combine(Add.mk({ a, b -> b }), OfNat.mk(true), x)
            }
        """)
        val checked = compileClient(file)
        assertNotNull(checked.effectExecutionEntry("client.entry"))
    }

    @Test fun noCarrierGuessingOrImplicitConversionOfOrdinaryNats() {
        val file = source("client/Reject.lymx", "")
        clientSession().use { compiler ->
            fun reject(body: String, vararg reasons: String) {
                file.writeText("package client\nimport lym.core.*\npublic fun bad<A: Type>($body")
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), roots) }
                for (reason in reasons) assertContains(failure.message.orEmpty(), reason)
            }
            reject("context one: OfNat<A, 1>): A = 2", "missing lexical context", "OfNat")
            reject("one: OfNat<A, 1>): A = 1", "missing lexical context", "OfNat")
            reject("context a: OfNat<A, 1>, context b: OfNat<A, 1>): A = 1", "ambiguous lexical context", "OfNat")
            reject("context one: OfNat<A, 1>, n: Nat): A = n", "type mismatch")
            reject("context one: OfNat<A, 1>): A { val n = 1; return n }", "type mismatch")
            reject("context d: OfNat<Int32, 2147483648>): Int32 = 2147483648", "out of range")
            reject("): Int64 = ${"9".repeat(4097)}", "out of range for Int64")
            reject("context d: OfNat<Nat, 1>): Nat = -1", "non-negative")
        }
    }
}
