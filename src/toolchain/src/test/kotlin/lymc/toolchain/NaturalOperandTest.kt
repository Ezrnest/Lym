package lymc.toolchain

import java.math.BigInteger
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.elab.LogicDiagnostic
import lymc.installation.ModuleInstallation
import lymc.signature.preludeName

internal class NaturalOperandTest : ReplayCacheFixture() {
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private fun literal(n: Int) = CorePrelude.natLiteral(BigInteger.valueOf(n.toLong()))
    private fun succ(term: LymTerm) = LymTerm.App(LymTerm.Const(CorePrelude.NAT.child("Succ")), term)
    private fun plus(x: LymTerm, y: LymTerm) = LymTerm.App(LymTerm.App(LymTerm.Const(LName("lym.math.nat.plus")), x), y)

    @Test fun delayedSuccessorsBelongToOneOperandAndStayOnTheNormalizationStack() {
        val prelude = sourcePrelude
        ModuleInstallation().apply { reuse(prelude) }.install("client", listOf(prelude)) {
            val queries = queryKernel().typeQueries()
            val div = LymTerm.Const(preludeName("lym.math.nat.divrem.natDivRemSuccValues"))
            val pred = LymTerm.Const(preludeName("lym.math.nat.compare.natPredecessor"))
            val context = CoreContext.empty
            // 49 / (4 + 1). The two operands have different suspended tails and prefix lengths.
            val dividend = succ(LymTerm.Let(nat, literal(48), bound(0)))
            val divisor = succ(succ(plus(literal(1), literal(1))))
            val call = LymTerm.App(LymTerm.App(div, dividend), divisor)
            queries.infer(context, call)
            val pair = queries.withNormalizationBudget(2048, 512) { queries.whnf(context, call) }
            val remainder = assertIs<LymTerm.App>(pair)
            assertEquals(literal(4), remainder.argument)
            assertEquals(literal(9), assertIs<LymTerm.App>(remainder.function).argument)

            val wide = BigInteger.ONE.shiftLeft(1024)
            val largeCall = LymTerm.App(LymTerm.App(div, succ(plus(CorePrelude.natLiteral(wide), literal(0)))), divisor)
            val largePair = queries.withNormalizationBudget(2048, 512) { queries.whnf(context, largeCall) }
            val result = assertIs<LymTerm.App>(largePair)
            val (q, r) = (wide + BigInteger.ONE).divideAndRemainder(BigInteger.valueOf(5))
            assertEquals(CorePrelude.natLiteral(r), result.argument)
            assertEquals(CorePrelude.natLiteral(q), assertIs<LymTerm.App>(result.function).argument)

            val variable = bound(0)
            val open = context.extend("n", nat)
            assertEquals(variable, queries.whnf(open, LymTerm.App(pred, succ(variable))))

            // Nested calculations must not re-enter WHNF via the host call stack.
            var value: LymTerm = literal(0)
            repeat(4096) { value = LymTerm.App(pred, succ(succ(value))) }
            assertEquals(literal(4096), queries.whnf(context, value))
        }
    }

    @Test fun anOpaqueTailResumesTheOrdinaryEquationWithTheOriginalOperand() {
        val prelude = sourcePrelude
        ModuleInstallation().apply { reuse(prelude) }.install("client", listOf(prelude)) {
            val kernel = queryKernel()
            val hidden = LymTerm.Const(LName("client.hidden"))
            kernel.checkDeclaration(UncheckedDeclaration(hidden.name, nat, literal(8), CoreTransparency.OPAQUE))
            val pred = LymTerm.Const(preludeName("lym.math.nat.compare.natPredecessor"))
            val call = LymTerm.App(pred, succ(succ(hidden)))
            assertEquals(succ(hidden), kernel.whnf(CoreContext.empty, call))
            assertFalse(kernel.isDefEq(CoreContext.empty, nat, call, literal(9)))
        }
    }

    @Test fun recursiveSuccessorsComputeDivisorsAndOpenArgumentsRemainSymbolic() {
        val text = """
            package client
            import lym.core.*
            import lym.math.nat.*
            import lym.math.nat.divrem.*
            import lym.math.nat.compare.*
            private fun scan(n: Nat, fuel: Nat, previous: Nat): Nat #transparent = when (fuel) {
                case Nat.Zero => n
                case Nat.Succ(rest) => {
                    val candidate = Nat.Succ(previous)
                    if (natEqual(natDivRemSuccValues(n, previous).second, 0)) candidate
                    else scan(n, rest, candidate)
                }
            }
            public fun factor(n: Nat): Nat #transparent = scan(n, n, 1)
            public theorem square: factor(49) == 7 by proof { @exact(refl) }
            public theorem open(n: Nat): natPredecessor(Nat.Succ(n)) == n by proof { @exact(refl) }
        """.trimIndent()
        val file = source("client/Scan.lymx", text)
        val checked = compileClient(file)
        for (name in listOf("square", "open")) checked.selectExport("client.$name").owner.replay(LName("client.$name"))
        for (wrong in listOf(text.replace("== 7", "== 49"), text.replace("== n by", "== 0 by"))) {
            file.writeText(wrong)
            assertContains(assertFailsWith<LogicDiagnostic> { compileClient(file) }.message.orEmpty(), "type mismatch")
        }
    }
}
