package lymc.toolchain

import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class PublishedTacticReplayTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val original = """
        package plans
        import lym.core.*
        import lym.proof.plan.*

        public theorem same(n: Nat): n == n by proof { @exact(refl) }
        public rulegroup active { same }
        public fun byDefault(): Bool #transparent = true

        private fun select(group: ProofRuleGroup, enabled: Bool): ProofPlan =
            if (enabled) ProofPlan.sequence([ProofAction.solve(group)])
            else ProofPlan.sequence([ProofAction.refl])

        @tactic public fun choose(group: ProofRuleGroup, flag: Bool): ProofPlan = select(group, flag)
        @tactic public fun preferred(group: ProofRuleGroup): ProofPlan = select(group, byDefault())
        @tactic public fun take(h: ProofRef): ProofPlan = ProofPlan.sequence([ProofAction.exact(h)])
        @tactic public fun spare(): ProofPlan = ProofPlan.sequence([ProofAction.refl])
    """.trimIndent()
    private val customer = """
        package client
        import plans.*
        import options.toggle
        public theorem configured(n: Nat): n == n by proof { @choose(active, toggle()) }
        public theorem defaulted(n: Nat): n == n by proof { @preferred(active) }
        public theorem given(n: Nat, h: n == n): n == n by proof { @take(h) }
    """

    private fun publish(module: String, version: String, text: String): LogicLibraryInput {
        val provider = source("$module/Provider.lymx", text)
        val file = root.resolve("$version.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), roots, file, module) }
        Files.delete(provider)
        return LogicLibraryInput(file, publication.sha256)
    }

    private fun flag(value: Boolean) = publish("options", "flag-$value",
        "package options\npublic fun toggle(): Bool #transparent = $value")

    @Test fun casePlansDependOnTheWholeSelectedFamilyAndItsEliminationPermission() {
        val split = publish("plans", "split", """
            package plans
            import lym.core.*
            import lym.proof.plan.*
            @tactic public fun split(x: ProofRef): ProofPlan =
                ProofPlan.sequencePlans([ProofPlan.sequence([ProofAction.cases(x)]),
                    ProofPlan.allGoals(ProofPlan.sequence([ProofAction.refl]))])
        """.trimIndent())
        val shapes = """
            package shapes
            import lym.core.*
            universe u
            mutual {
                public inductive class Left<n: Nat>: Type {
                    case zero: Left<0>
                    case next<flag: Bool>(tail: Right<flag>): Left<1>
                }
                public inductive class Right<flag: Bool>: Type {
                    case back<k: Nat>(tail: Left<k>): Right<true>
                }
            }
            public inductive class Box<A: Type u>(value: A): Type u
        """.trimIndent()
        val client = source("client/Split.lymx", """
            package client
            import lym.core.*
            import shapes.*
            import plans.split
            public theorem keep(x: Nat): x == x by proof { @exact(refl) }
            public theorem item(x: Box<Type>): x == x by proof { @split(x) }
            public theorem path(x: Left<0>): x == x by proof { @split(x) }
        """)
        fun check(version: String, data: String, vararg rebuilt: String) {
            val types = publish("shapes", version, data)
            clientSession(listOf(split, types)).use { session ->
                val work = mutableListOf<DeclarationWork>()
                val checked = session.checkForReport(listOf(client), roots, null, work)
                val events = work.filter { it.module == "client" }
                assertEquals(3, events.size)
                assertEquals(rebuilt.toSet(), events.filterNot { it.replayed }.map { it.name!!.value.substringAfter('.') }.toSet())
                for (symbol in listOf("item", "path")) {
                    val target = LName("client.$symbol")
                    val proof = checked.selectExport(target.value).owner.replayDependencies(target)
                    assertEquals(emptySet(), proof.opaqueTheorems)
                    assertEquals(emptySet(), proof.axioms)
                }
            }
        }
        check("both", shapes, "keep", "item", "path")
        check("other", shapes + "\npublic inductive class Spare(flag: Bool): Type")
        val field = shapes.replace("value: A", "entry: A")
        check("field", field, "item")
        val peer = field.replace("tail: Left<k>", "tail: Left<k>, mark: Nat")
        check("peer", peer, "path")
        val order = peer.replace("case zero: Left<0>", "").replace(": Left<1>", ": Left<1>\n        case zero: Left<0>")
        check("order", order, "path")
        val hidden = order.replace("case next", "private case next")
        val failure = assertFailsWith<LogicDiagnostic> { check("hidden", hidden) }
        assertContains(failure.message.orEmpty(), "inaccessible eliminator")
        assertEquals(7, failure.span.start.line)
    }

    @Test fun onlyTheSelectedImplementationAndActualConfigurationReadsInvalidateTheCustomer() {
        val yes = flag(true)
        val no = flag(false)
        val base = publish("plans", "base", original)
        val spare = original.replace("spare(): ProofPlan = ProofPlan.sequence([ProofAction.refl])",
            "spare(): ProofPlan = ProofPlan.sequence([ProofAction.assumption])")
        val other = publish("plans", "other", spare)
        val disabled = spare.replace("#transparent = true", "#transparent = false")
        val off = publish("plans", "off", disabled)
        val inverse = publish("plans", "inverse", disabled.replace("if (enabled)", "if (!enabled)"))
        val client = source("client/Calls.lymx", customer)
        fun check(plans: LogicLibraryInput, options: LogicLibraryInput, rebuilt: Set<String>, usesRule: Set<String>) {
            clientSession(listOf(plans, options)).use { session ->
                val work = mutableListOf<DeclarationWork>()
                val checked = session.checkForReport(listOf(client), roots, null, work)
                val events = work.filter { it.module == "client" }
                assertEquals(3, events.size)
                assertEquals(rebuilt, events.filterNot { it.replayed }.map { it.name!!.value.substringAfter('.') }.toSet())
                for (symbol in listOf("configured", "defaulted", "given")) {
                    val target = LName("client.$symbol")
                    val proof = checked.selectExport(target.value).owner.replayDependencies(target)
                    val rules = if (symbol in usesRule) setOf(LName("plans.same")) else emptySet()
                    assertEquals(rules, proof.opaqueTheorems, symbol)
                    assertEquals(emptySet(), proof.axioms)
                }
            }
        }
        val both = setOf("configured", "defaulted")
        check(base, yes, both + "given", both)
        check(other, yes, emptySet(), both)
        check(other, no, setOf("configured"), setOf("defaulted"))
        check(off, no, setOf("defaulted"), emptySet())
        check(inverse, no, both, both)
    }

    @Test fun aChangedPrivatePlanCannotBorrowAClosedGoalFromThePreviousImplementation() {
        val base = publish("plans", "base", original)
        val reject = publish("plans", "reject", original.replace("ProofAction.solve(group)", "ProofAction.assumption"))
        val flag = flag(true)
        val client = source("client/Calls.lymx", customer)
        CompilationSession(listOf(base, flag)).use { session ->
            fun check() = session.check(listOf(client), roots)
            check()
            session.replaceLibraries(listOf(reject, flag))
            val failure = assertFailsWith<LogicDiagnostic> { check() }
            assertContains(failure.message.orEmpty(), "no local evidence proves the goal")
            assertEquals(4, failure.span.start.line)
            session.replaceLibraries(listOf(base, flag))
            assertContains(check().reusedModules, "client")
        }
    }
}
