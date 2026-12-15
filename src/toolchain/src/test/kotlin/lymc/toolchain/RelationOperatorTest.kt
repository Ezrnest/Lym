package lymc.toolchain

import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertNotNull
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.core.CorePrelude
import lymc.core.level
import lymc.elab.LogicDiagnostic

internal class RelationOperatorTest : ReplayCacheFixture() {
    private val relations = """
        package orders
        import lym.logic.*
        universe u
        public interface LE<A: Type u> {
            operator("<=") fun le(x: A, y: A): Prop
            operator(">=") fun ge(x: A, y: A): Prop = le(y, x)
        }
        public interface Checked<A: Type u>: LE<A> {
            @decisionFor(le)
            fun run(x: A, y: A): Decidable<le(x, y)>
            @decisionFor(ge)
            fun reverse(x: A, y: A): Decidable<ge(x, y)> = run(y, x)
        }
    """.trimIndent()

    @Test fun executableRelationsRetainTheirSelectedReceiverAcrossPublication() {
        val provider = source("orders/Def.lymx", relations)
        val roots = listOf(root.resolve("sources"))
        val archive = root.resolve("orders.lymlib")
        val publication = clientSession().use { it.publishInterface(listOf(provider), roots, archive) }
        Files.delete(provider)
        val client = source("use/Main.lymx", """
            package use
            import orders.*
            universe u
            public theorem relation<A: Type u>(context o: LE<A>, x: A, y: A, p: x ≤ y): y >= x by proof { @exact(p) }
            public theorem agrees<A: Type u>(context o: Checked<A>, x: A, y: A):
                (x <= y) == true -> (x <= y) == true by proof { @intro(p) @exact(p) }
            public fun choose<A: Type u>(context o: Checked<A>, x: A, y: A): A =
                if (x <= y) x else y
            public fun flag<A: Type u>(context o: Checked<A>, x: A, y: A): Bool = x >= y
        """)
        clientSession(listOf(LogicLibraryInput(archive, publication.sha256))).use { compiler ->
            val checked = compiler.check(listOf(client), roots)
            checked.selectExport("use.relation").owner.replay(LName("use.relation"))
            checked.program("use.choose").specialize(listOf(level(0)), listOf(CorePrelude.boolType()))
            checked.program("use.flag").specialize(listOf(level(0)), listOf(CorePrelude.boolType()))
        }
    }

    @Test fun derivedOperatorsBindThisAndRespectTheDeclaredExponentDomain() {
        val file = source("power/Use.lymx", """
            package power
            public interface Power<A: Type> {
                fun act(x: A, n: Nat): A
                operator("^") fun raise(x: A, n: Nat): A = act(x, n)
            }
            public fun number(context p: Power<Int>): Int = 2 ^ 3
            public fun natural(context p: Power<Nat>): Nat = 2 ^ 3 ^ 2
            public theorem law(context p: Power<Nat>, x: Nat): x ^ 2 == p.raise(x, 2) by proof { @exact(refl) }
        """)
        val checked = compileClient(file)
        checked.selectExport("power.law").owner.replay(LName("power.law"))
        checked.program("power.number").prepare()
        checked.program("power.natural").prepare()
    }

    @Test fun effectRegionsEvaluateTheDecisionMethodBeforeApplyingIt() {
        val file = source("orders/Def.lym", relations + "\n" + """
            public fun branch(context o: Checked<Nat>, x: Nat, y: Nat): Nat #nothrow {
                if (x <= y) { return x } else { return y }
            }
            public fun flag(context o: Checked<Nat>, x: Nat, y: Nat): Bool #nothrow {
                val b: Bool = x <= y
                return b
            }
        """.trimIndent())
        val checked = compileClient(file)
        assertNotNull(checked.effectExecutionEntry("orders.branch"))
        assertNotNull(checked.effectExecutionEntry("orders.flag"))
    }

    @Test fun aDifferentRelationOnTheSameCarrierCannotSupplyTheDecision() {
        val file = source("orders/Def.lymx", relations + "\n" + """
            public fun bad<A: Type u>(context o: Checked<A>, context p: LE<A>, x: A, y: A): A =
                if (x <= y) x else y
        """.trimIndent())
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(file) }.message.orEmpty(), "missing executable Decidable")
    }

    @Test fun aDecisionMustProveTheAnnouncedRelationInOperandOrder() {
        val file = source("orders/Def.lymx", relations.replace("Decidable<le(x, y)>", "Decidable<le(y, x)>"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(file) }.message.orEmpty(), "@decisionFor")
    }
}
