package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class CallEvidenceTest {
    @TempDir lateinit var root: Path

    @Test fun resultAliasesIdentifyOnlyTheActualCallsCertificate() {
        val source = root.resolve("calls").createDirectories().resolve("Result.lym")
        val program = """
            package calls
            import lym.core.*
            private fun same(n: Nat): Nat #total #requires static { p: n == n }
                #ensures { result == n } = n
            private fun plain(n: Nat): Nat #total = n
            private fun use(a: Nat, b: Nat): Nat #total #requires static { p: a == b } = a
            public fun total(n: Nat): Nat #total {
                val x = same(n) using (p = eqRefl(n)) gives (received: x == n)
                return use(x, n) using (received)
            }
            public fun checked(n: Nat): Nat #nothrow {
                val x = same(n) gives (received: result == n)
                return use(x, n) using (p = received)
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(text: String) {
                source.writeText(text)
                compiler.check(listOf(source), listOf(root))
            }
            check(program)
            check(program.replace("received: x == n", "received"))
            for ((before, after, diagnostic) in listOf(
                Triple("received: x == n", "received: true", "does not match"),
                Triple("received: result == n", "received: true", "does not match"),
                Triple("same(n) gives", "plain(n) gives", "checked value postcondition"),
                Triple("received: result == n", "x: result == n", "different name"),
                Triple("return use(x, n) using (received)", "return use(plain(x) gives (h), n)", "gives"),
            )) {
                val error = assertFailsWith<LogicDiagnostic>(after) { check(program.replace(before, after)) }
                assertContains(error.message.orEmpty(), diagnostic)
            }
        }
    }

    @Test fun onlyTheCompletedGroupSuppliesCallEvidence() {
        val source = root.resolve("calls").createDirectories().resolve("Grouped.lym")
        val program = """
            package calls
            import lym.core.*
            private fun left(n: Nat)(m: Nat): Nat #total #ensures { result == n } = n
            private fun keep(flag: Bool)(n: Nat): Nat #total #requires { ok: flag } #ensures { result == n } = n
            private fun use(a: Nat, b: Nat): Nat #total #requires static { same: a == b } = a
            public fun example(n: Nat, other: Nat): Nat #nothrow {
                val f = left(n)
                val g = f
                val m = g(other) gives (post: m == n)
                return use(m, n) using (post)
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(text: String) {
                source.writeText(text)
                compiler.check(listOf(source), listOf(root))
            }
            for (mode in listOf("#nothrow", "#total")) {
                val staged = program.replace("#nothrow", mode)
                check(staged)
                check(staged.replace("g(other)", "left(n)(other)"))
                check(staged.replace("g(other)", "keep(true)(n)"))
                val early = assertFailsWith<LogicDiagnostic> {
                    check(staged.replace("val f = left(n)", "val f = left(n) gives (early)"))
                }
                assertContains(early.message.orEmpty(), "completed call")
                val wrong = assertFailsWith<LogicDiagnostic> { check(staged.replace("left(n)", "left(other)")) }
                assertContains(wrong.message.orEmpty(), "does not match")
            }
            check(program.replace("n: Nat, other: Nat): Nat #nothrow", "n: Nat, other: Nat, flag: Bool): Nat")
                .replace("g(other)", "keep(flag)(n)"))
        }
    }

    @Test fun aGuardedCallReturnsAllClausesOfItsOwnCertificate() {
        val source = root.resolve("calls").createDirectories().resolve("Clauses.lym")
        val program = """
            package calls
            import lym.core.*
            import lym.logic.And
            private fun verify(n: Nat, flag: Bool): Nat #total
                #requires { accepted: flag }
                #ensures { result == n }
                #ensures { flag == true } by proof { @exact(accepted) } = n
            private fun keep(n: Nat, m: Nat, flag: Bool): Nat #total
                #requires static { same: m == n }
                #requires static { ok: flag } = m
            public fun example(n: Nat, flag: Bool): Nat #nothrow = try {
                val m = verify(n, flag) gives (post: And<m == n, flag == true>)
                keep(n, m, flag) using (same = post.left, ok = post.right)
            } catch { case err: RuntimeException => 0 }
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(text: String) {
                source.writeText(text)
                compiler.check(listOf(source), listOf(root))
            }
            check(program)
            check(program.replace("post: And<m == n, flag == true>", "post"))
            val failure = assertFailsWith<LogicDiagnostic> {
                check(program.replace("And<m == n, flag == true>", "m == n"))
            }
            assertContains(failure.message.orEmpty(), "does not match")
        }
    }

    @Test fun aSuccessfulDecisionSuppliesDependentPremisesAndTheNormalResultOnly() {
        val source = root.resolve("calls").createDirectories().resolve("Dependent.lym")
        val program = """
            package calls
            import lym.core.*
            import lym.logic.Decidable
            import lym.logic.bool.boolDecidableEq
            private fun accepts(a: Bool, b: Bool, first: a == true): Prop #total #transparent = b == true
            @decisionFor(accepts)
            private fun decideAccepts(a: Bool, b: Bool, first: a == true): Decidable<accepts(a, b, first)> #total =
                boolDecidableEq(b, true)
            private fun verify(a: Bool, b: Bool): Bool #total
                #requires { one: a }
                #requires { two: accepts(a, b, one) }
                #ensures { accepts(a, result, one) } by proof { @exact(two) } = b
            private fun keep(a: Bool, b: Bool, answer: Bool): Bool #total
                #requires static { p: a }
                #requires static { q: accepts(a, b, p) }
                #requires static { r: accepts(a, answer, p) } = answer
            private fun need(a: Bool): Bool #total #requires { ready: a } = a
            public fun example(a: Bool, b: Bool, other: Bool): Bool #nothrow = try {
                val y = verify(a, b) gives (post)
                keep(a, b, y) using (r = post)
            } catch { case err: RuntimeException => false }
            public fun again(flag: Bool): Bool {
                need(flag)
                return need(flag)
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            source.writeText(program)
            val client = compiler.check(listOf(source), listOf(root))
            for ((function, expected) in mapOf("example" to listOf(0, 1), "again" to listOf(0))) {
                val entry = client.selectExport("calls.$function")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val guards = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Decide>()
                assertEquals(expected, guards.mapNotNull { it.runtimeGuard?.requirementIndex }.toList())
            }
            for (bad in listOf("keep(other, b, y)", "keep(a, other, y)", "keep(a, b, other)")) {
                source.writeText(program.replace("keep(a, b, y)", bad))
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(source), listOf(root)) }
            }
        }
    }

    @Test fun theWitnessIsForTheEvaluatedArgumentEvenWhenItsVariableIsReassigned() {
        val source = root.resolve("calls").createDirectories().resolve("Rebind.lym")
        source.writeText("""
            package calls
            private fun need(a: Bool): Bool #total #requires { ready: a } = a
            public fun checkInputs(first: Bool, second: Bool): Bool {
                var current = first
                need(current)
                current = second
                return need(current)
            }
        """.trimIndent())
        CompilationSession().use { compiler ->
            val entry = compiler.check(listOf(source), listOf(root)).selectExport("calls.checkInputs")
            val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
            val guards = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Decide>()
            assertEquals(2, guards.count { it.runtimeGuard != null })
        }
    }

    @Test fun namedAndImplicitEvidenceBothStopAtTheFailureEdge() {
        val source = root.resolve("calls").createDirectories().resolve("Guard.lym")
        val program = """
            package calls
            import lym.core.*
            private fun verify(flag: Bool): Unit #total #requires { accepted: flag }
                #ensures { flag == true } = unit
            private fun keep(flag: Bool): Bool #total #requires static { accepted: flag } = flag
            public fun example(flag: Bool): Bool #nothrow = try {
                verify(flag) gives (checked: flag)
                keep(flag) using (accepted = checked)
            } catch { case err: RuntimeException => false }
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(text: String): Unit {
                source.writeText(text)
                val entry = compiler.check(listOf(source), listOf(root)).selectExport("calls.example")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val guards = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Decide>()
                assertEquals(1, guards.count { it.runtimeGuard != null })
            }
            check(program)
            val implicit = program.replace(" gives (checked: flag)", "").replace(" using (accepted = checked)", "")
            check(implicit)
            val message = assertFailsWith<LogicDiagnostic> {
                check(program.replace("=> false", "=> keep(flag) using (accepted = checked)"))
            }.message.orEmpty()
            assertContains(message, "checked")
            assertFailsWith<LogicDiagnostic> { check(implicit.replace("=> false", "=> keep(flag)")) }
        }
    }
}
