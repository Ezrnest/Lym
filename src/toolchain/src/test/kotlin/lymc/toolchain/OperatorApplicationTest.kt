package lymc.toolchain

import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.core.LName
import lymc.elab.LogicDiagnostic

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
}
