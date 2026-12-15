package lymc.toolchain

import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator

internal class OperatorApplicationTest : ReplayCacheFixture() {
    @Test fun positionsSelectDifferentFunctionsInTermsIndicesAndContracts() {
        val declarations = """
            package notation
            import lym.core.*
            public operator("!", postfix, 90) fun step(x: Nat): Nat #transparent = Nat.Succ(x)
            public operator("~", prefix, 80) fun before(x: Nat): Nat #transparent = x
            public operator("~", postfix, 90) fun after(x: Nat): Nat #transparent = Nat.Succ(x)
            public operator("advance", prefix, 80) fun advance(x: Nat): Nat #transparent = Nat.Succ(x)
            public operator("pick", infixl, 60) fun first(x: Nat, y: Nat): Nat #transparent = x
            public operator("⋆", infixl, 65) fun natFirst(x: Nat, y: Nat): Nat #transparent = x
            public operator("⋆", infixl, 65) fun intFirst(x: Int, y: Int): Int #transparent = x
            public fun defaultInt(): Int = 2 ⋆ 3
            public inductive class Box<n: Nat>(payload: Nat): Type
            public fun indexed<n: Nat>(x: Box<n!>): Box<Nat.Succ(n)> = x
            public fun mixed(n: Nat): Nat #ensures { result == n! } = advance n
            public fun use(n: Nat): Nat #transparent = ~n pick n~
            public fun flag(p: Bool): Bool = !p
            public theorem positions(n: Nat): n~ == (~n)! by proof { @exact(refl) }
            public theorem spelling(n: Nat): advance n! == advance(step(n)) by proof { @exact(refl) }
            public theorem literals(): (5! pick 2) == (6 pick 3) by proof { @exact(refl) }
            public theorem unaryDigit(): advance 4 == 4! pick 7 by proof { @exact(refl) }
        """.trimIndent()
        val file = source("notation/Use.lymx", declarations)
        val checked = compileClient(file)
        for (name in listOf("positions", "spelling", "literals", "unaryDigit")) {
            checked.selectExport("notation.$name").owner.replay(LName("notation.$name"))
        }
        checked.program("notation.use").prepare()
        for (invalid in listOf(
            "public fun wrong(p: Bool): Bool = p!",
            "public fun wrong(n: Nat): Nat = !n",
            "public theorem wrong(n: Nat): ~n == n~ by proof { @exact(refl) }",
        )) {
            file.writeText(declarations + "\n" + invalid)
            assertFailsWith<LogicDiagnostic>(invalid) { compileClient(file) }
        }
    }

    @Test fun notationWorksOnTheResultOfAnEffectCall() {
        val file = source("effect/Use.lym", """
            package effect
            import lym.core.*
            private operator("!", postfix, 90) fun step(x: Nat): Nat #total = Nat.Succ(x)
            private fun identity(x: Nat): Nat #nothrow { return x }
            public fun use(n: Nat): Nat #nothrow { return identity(n)! }
        """)
        assertNotNull(compileClient(file).effectExecutionEntry("effect.use"))
    }

    @Test fun literalPeersUseTheResultOfEffectfulOperandsWithoutRepeatingTheirCalls() {
        val declarations = """
            package effect
            import lym.core.*
            public class Counter(var n: Size) {
                public val size: Size get() #nothrow #reads {this} = this.n
            }
            public fun select(c: Counter): Counter #nothrow = c
            public fun read(n: Size): Size #nothrow = n
            private operator("!", postfix, 90) fun step(n: Size): Size #total = n
            private operator("advance", prefix, 80) fun advance(n: Size): Size #total = n
            private operator("pick", infixl, 60) fun pick(x: Size, y: Size): Size #total = x
            public fun empty(c: Counter): Bool #nothrow = c.size == 0
            public fun positive(c: Counter): Bool #nothrow = 0 < select(c).size
            public fun after(n: Size): Bool #nothrow = read(n)! == 1
            public fun before(n: Size): Bool #nothrow = 1 == advance read(n)
            public fun both(c: Counter, n: Size): Bool #nothrow = select(c).size pick read(n) == 1
        """.trimIndent()
        val file = source("effect/Use.lym", declarations)
        val checked = compileClient(file)
        fun calls(name: String): List<LName> {
            val entry = checked.selectExport("effect.$name")
            return assertNotNull(entry.owner.effectProgramOf(entry.name)).blocks.mapNotNull {
                (it.end as? SirEffectTerminator.Invoke)?.target
            }
        }
        val getter = LName("effect.Counter.size")
        val select = checked.selectExport("effect.select").name
        val read = checked.selectExport("effect.read").name
        assertEquals(listOf(getter), calls("empty"))
        assertEquals(listOf(select, getter), calls("positive"))
        assertEquals(listOf(read), calls("after"))
        assertEquals(listOf(read), calls("before"))
        assertEquals(listOf(select, getter, read), calls("both"))
        for (invalid in listOf("c.size == n", "select(c).size! == -1", "0 == advance n")) {
            file.writeText(declarations + "\npublic fun wrong(c: Counter, n: Int): Bool = $invalid")
            assertFailsWith<LogicDiagnostic>(invalid) { compileClient(file) }
        }
    }
}
