package lymc.toolchain

import java.nio.file.Files
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.level
import lymc.elab.LogicDiagnostic

internal class DerivedNumeralTest : ReplayCacheFixture() {
    @Test fun anIndexedMethodKeepsTheEntireNaturalAcrossPublicationAndReplay() {
        val prefix = "1" + "0".repeat(9999)
        val digits = prefix + "7"
        val definitions = source("digits/Map.lymx", """
            package digits
            import lym.core.*
            universe u
            public interface NaturalMap<A: Type u> {
                fun fromNat(n: Nat): A
                instance fun ofNat(n: Nat): OfNat<A, n> = OfNat.mk(value = fromNat(n))
            }
            public fun explicit<A: Type u>(s: NaturalMap<A>): OfNat<A, $digits> #transparent =
                s.ofNat($digits)
        """)
        val sources = listOf(root.resolve("sources"))
        val archive = root.resolve("digits.lymlib")
        val publication = clientSession().use { it.publishInterface(listOf(definitions), sources, archive) }
        Files.delete(definitions)
        fun customer(literal: String) = """
            package customer
            import lym.core.*
            import digits.*
            universe u
            public fun read<A: Type u>(context s: NaturalMap<A>): A #transparent = $literal
            public theorem exactIndex<A: Type u>(context s: NaturalMap<A>):
                read(s) == explicit(s).value by proof { @exact(refl) }
        """.trimIndent()
        val file = source("customer/Read.lymx", customer(digits))
        clientSession(listOf(LogicLibraryInput(archive, publication.sha256))).use { compiler ->
            val name = LName("customer.exactIndex")
            val checked = compiler.check(listOf(file), sources)
            checked.selectExport(name.value).owner.replay(name)
            checked.program("customer.read").specialize(listOf(level(0)), listOf(CorePrelude.boolType()))
            file.writeText(customer(prefix + "8"))
            assertContains(assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), sources) }.message.orEmpty(),
                "type mismatch")
        }
    }

    @Test fun literalsFollowTheSamePublishedReceiverAsArithmetic() {
        val definitions = source("digits/Operations.lymx", """
            package digits
            import lym.core.*
            universe u, v, w
            public interface Multiply<A: Type u, B: Type v, out C: Type w> { fun times(x: A, y: B): C }
            public operator("*", infixl) fun product<A: Type u, B: Type v, C: Type w>(
                context m: Multiply<A, B, C>, x: A, y: B): C #transparent = m.times(x, y)
            public interface Arithmetic<A: Type u>: Multiply<A, A, A> {
                fun read(n: Nat): A
            }
            public interface Extended<A: Type u>: Arithmetic<A> {}
            public interface Difference<A: Type u> { fun difference(x: A, y: A): A }
            public operator("-", infixl) fun subtract<A: Type u>(context d: Difference<A>, x: A, y: A): A
                #transparent = d.difference(x, y)
            public instance fun difference<A: Type u>(context e: Extended<A>): Difference<A> #transparent =
                Difference.mk({ x, y -> e.times(x, y) })
            public instance fun numeral<A: Type u>(n: Nat, context s: Arithmetic<A>): OfNat<A, n> #transparent =
                OfNat.mk(value = s.read(n))
        """)
        val sources = listOf(root.resolve("sources"))
        val archive = root.resolve("numbers.lymlib")
        val input = clientSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(definitions), sources, archive).sha256)
        }
        Files.delete(definitions)
        val declarations = """
            package customer
            import lym.core.*
            import digits.Arithmetic as System
            import digits.Extended
            import digits.Multiply
            import digits.product
            import digits.Difference
            import digits.subtract
            universe u
            public fun get<A: Type u, n: Nat>(context d: OfNat<A, n>): A #transparent = d.value
            public theorem linked<A: Type u>(context s: Extended<A>, x: A):
                x - 2 == s.times(x, s.read(2)) by proof { @exact(refl) }
            public fun apply<A: Type u>(context s: Extended<A>, x: A): A #transparent = 2 * x
            public theorem readTwo<A: Type u>(context s: Extended<A>, x: A):
                apply(x) == s.times(s.read(2), x) by proof { @exact(refl) }
            public fun overrideNumber<A: Type u>(context s: System<A>, inner: System<A>, x: A): A #transparent =
                withContext(inner) { x * 2 }
            public theorem overridden<A: Type u>(s: System<A>, t: System<A>, x: A):
                overrideNumber(s, t, x) == t.times(x, t.read(2)) by proof { @exact(refl) }
            public fun heterogeneous<A: Type u>(context s: System<A>, context act: Multiply<A, Bool, Bool>, x: Bool): Bool =
                2 * x
        """.trimIndent()
        val file = source("customer/Check.lymx", declarations)
        clientSession(listOf(input)).use { compiler ->
            val checked = compiler.check(listOf(file), sources)
            for (name in listOf("customer.linked", "customer.readTwo", "customer.overridden")) {
                checked.selectExport(name).owner.replay(LName(name))
            }
            checked.program("customer.apply").specialize(listOf(level(0)), listOf(CorePrelude.boolType()))
            fun reject(parameters: String, expression: String, reason: String) {
                file.writeText(declarations + "\npublic fun bad<A: Type u>($parameters): A = $expression")
                val problem = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), sources) }
                assertContains(problem.message.orEmpty(), reason)
            }
            reject("context s: System<A>, n: Nat", "get<A, n>()", "missing lexical context")
            reject("context s: Extended<A>, context d: OfNat<A, 2>, x: A", "x - 2", "conflicting literal interpretation")
            reject("s: System<A>", "2", "missing lexical context")
            reject("context s: System<A>, context t: System<A>", "2", "ambiguous lexical context")
            reject("context s: System<A>, context d: OfNat<A, 2>, x: A", "2 * x", "conflicting literal interpretation")
            reject("context s: System<A>, d: OfNat<A, 2>, x: A", "withContext(d) { x * 2 }",
                "conflicting literal interpretation")
        }
    }
}
