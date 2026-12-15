package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.readText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.LName
import lymc.elab.LogicDiagnostic

internal class NestedProofReplayTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val formal = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
        .map { it.resolve("tests/installed-toolchain/formalization") }.first(Files::isDirectory)

    private fun publish(module: String, text: String): LogicLibraryInput {
        val provider = source("$module/Provider.lymx", text)
        val file = Files.createTempFile(root, module, ".lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), roots, file, module) }
        Files.delete(provider)
        return LogicLibraryInput(file, publication.sha256)
    }

    private fun check(client: Path, inputs: List<LogicLibraryInput>, vararg replayed: String): CheckedCompilation =
        clientSession(inputs).use { session ->
            val work = mutableListOf<DeclarationWork>()
            val checked = session.checkForReport(listOf(client), roots, null, work)
            val module = client.parent.fileName.toString()
            val events = work.filter { it.module == module }
            assertEquals(replayed.toSet(), events.filter { it.replayed }.map { it.name!!.value.substringAfter('.') }.toSet(),
                events.toString())
            checked
        }

    private fun CheckedCompilation.used(name: String): Set<String> {
        val proof = selectExport(name).owner.replayDependencies(LName(name))
        assertEquals(emptySet(), proof.axioms)
        return proof.opaqueTheorems.map { it.value }.toSet()
    }

    @Test fun aGroupingRejectionBeforeTheTermLookupStillRecordsTheRejectedAlternative() {
        val initial = """
            package plans
            public val operation #transparent = { x: Nat -> { y: Nat -> x } }
            public fun apply(f: (Nat, Nat) -> Nat): Nat #transparent = f(1, 2)
            public inductive class Box(op: (Nat, Nat) -> Nat, seed: Nat): Type
            public theorem first(n: Nat): true == true by proof { @exact(refl) }
            public theorem second(): true == true by proof { @exact(refl) }
        """
        val customer = source("client/Proofs.lymx", """
            package client
            import plans.*
            public theorem direct(): true == true by proof {
                @first() {
                    @try() { @exact(first(apply(operation))) }
                    @try() { @exact(second()) }
                }
            }
            public theorem constructor(curried: Nat -> Nat -> Nat): true == true by proof {
                @first() {
                    @try() { @exact(first(Box(curried, 1).seed)) }
                    @try() { @exact(second()) }
                }
            }
            public theorem independent(): true == true by proof { @exact(second()) }
        """)
        fun checkWith(text: String, vararg reused: String) = check(customer, listOf(publish("plans", text)), *reused)
        val first = checkWith(initial)
        assertEquals(setOf("plans.second"), first.used("client.direct"))
        assertEquals(setOf("plans.second"), first.used("client.constructor"))
        checkWith(initial + "\npublic val extra: Nat = 1", "direct", "constructor", "independent")
        val direct = initial.replace("{ x: Nat -> { y: Nat -> x } }", "{ x: Nat, y: Nat -> x }")
        val fixed = checkWith(direct, "constructor", "independent")
        assertEquals(setOf("plans.first"), fixed.used("client.direct"))
        val primary = direct.replace("op: (Nat, Nat) -> Nat", "op: Nat -> Nat -> Nat")
        val both = checkWith(primary, "direct", "independent")
        assertEquals(setOf("plans.first"), both.used("client.constructor"))
        val restored = checkWith(initial + "\npublic val other: Bool = false", "independent")
        assertEquals(setOf("plans.second"), restored.used("client.direct"))
        assertEquals(setOf("plans.second"), restored.used("client.constructor"))
        val original = checkWith(initial)
        assertContains(original.restoredModules, "client")
        assertEquals(setOf("plans.second"), original.used("client.direct"))
        assertEquals(setOf("plans.second"), original.used("client.constructor"))
    }

    @Test fun changingAFailedAlternativeOrATrailingBlockDoesNotReuseItsOldProof() {
        val initial = """
            package plans
            import lym.core.*
            import lym.proof.plan.*
            public theorem earlier(x: Nat): x == x by proof { @exact(refl) }
            public theorem later(x: Bool): x == x by proof { @exact(refl) }
            public theorem split(x: Bool, first: x == x, second: x == x): x == x by proof { @exact(first) }
            @tactic public fun proceed(body: ProofPlan): ProofPlan = ProofPlan.allGoals(body)
        """
        val customer = source("client/Proofs.lymx", """
            package client
            import lym.core.*
            import plans.*
            public theorem choose(x: Bool): x == x by proof {
                @have(saved, x == x) {
                    @first() {
                        @try() { @apply(earlier) }
                        @try() { @apply(later) }
                    }
                }
                @exact(saved)
            }
            public theorem focused(x: Bool): x == x by proof {
                @apply(split)
                @onGoal(2) { @apply(later) }
                @exact(refl)
            }
            public theorem tail(x: Bool): (x == x) -> x == x by proof {
                @intro(h)
                @proceed() { @sequence() { @exact(h) } }
            }
            public theorem cases(x: Bool): x == x by proof {
                when (x) { case true => @exact(refl) case false => @exact(refl) }
            }
            public theorem deferred(x: Bool): x == x by proof {
                @proceed() {
                    @first() {
                        @try() { @exact(future(x)) }
                        @try() { @exact(refl) }
                    }
                }
            }
        """)
        fun checkWith(text: String, vararg reused: String) = check(customer, listOf(publish("plans", text)), *reused)
        val first = checkWith(initial)
        assertEquals(setOf("plans.later"), first.used("client.choose"))
        assertEquals(emptySet(), first.used("client.deferred"))
        val extra = initial + "\npublic theorem spare(): true == true by proof { @exact(refl) }"
        val same = checkWith(extra, "choose", "focused", "tail", "cases", "deferred")
        assertEquals(setOf("plans.split", "plans.later"), same.used("client.focused"))
        val changed = extra.replace("earlier(x: Nat)", "earlier(x: Bool)")
        assertEquals(setOf("plans.earlier"), checkWith(changed, "focused", "tail", "cases", "deferred").used("client.choose"))
        val extended = changed + "\npublic theorem future(x: Bool): x == x by proof { @exact(refl) }"
        val gained = checkWith(extended, "choose", "focused", "tail", "cases")
        assertEquals(setOf("plans.future"), gained.used("client.deferred"))
        val updated = extended.replace("ProofPlan.allGoals(body)", "ProofPlan.sequencePlans([body])")
        checkWith(updated, "choose", "focused", "cases")
        val failure = assertFailsWith<LogicDiagnostic> {
            checkWith(updated.replace("later(x: Bool)", "later(x: Nat)"))
        }
        assertContains(failure.message.orEmpty(), "does not match")
    }

    @Test fun mixedInductionReadsItsCasesAndEachCompanionMotive() {
        val plans = formal.resolve("provider/companions/Induct.lymx").readText()
        val shapes = formal.resolve("provider/shapes/Tree.lymx").readText()
        val client = source("branching/Shapes.lymx", formal.resolve("client/branching/Shapes.lymx").readText())
        val initial = publish("shapes", shapes)
        val tactics = publish("companions", plans)
        assertEquals(setOf("shapes.joinEquation"), check(client, listOf(initial, tactics)).used("branching.rebuilt"))
        val extra = publish("shapes", shapes + "\npublic inductive class Other(value: Bool): Type")
        val checked = check(client, listOf(extra, tactics), "rebuilt", "planned", "children", "higher")
        assertEquals(emptySet(), checked.used("branching.planned"))
        val reverse = publish("companions", plans.replace("simplify(subject, [first, second])", "simplify(subject, [second, first])"))
        val wrong = assertFailsWith<LogicDiagnostic> { check(client, listOf(extra, reverse)) }
        assertContains(wrong.message.orEmpty(), "invalid companion motive for 'lym.core.List'")
        val closed = publish("shapes", shapes.replace("case stop:", "private case stop:"))
        val hidden = assertFailsWith<LogicDiagnostic> { check(client, listOf(closed, tactics)) }
        assertContains(hidden.message.orEmpty(), "inaccessible eliminator 'shapes.Tree.nestedRec'")
    }

    @Test fun aLocalCheckReadsTheContextThatActuallyConfiguredItsPlan() {
        val changes = formal.resolveSibling("library-changes")
        val plans = changes.resolve("plans/Choose.lymx").readText()
        val client = source("client/Local.lymx", changes.resolve("client/Local.lymx").readText())
        fun run(provider: String, vararg reused: String) = check(client, listOf(publish("plans", provider)), *reused)
        val initial = run(plans)
        assertEquals(setOf("plans.direct"), initial.used("client.configured"))
        val spare = plans.replace("fallback(n: Nat)", "fallback(n: Bool)")
        val same = run(spare, "ordinary", "explicit", "configured")
        assertEquals(setOf("plans.direct"), same.used("client.explicit"))
        val off = plans.replace("Switch(true)", "Switch(false)")
        val changed = run(off, "ordinary", "explicit")
        assertEquals(setOf("plans.fallback"), changed.used("client.configured"))
        assertEquals(setOf("plans.direct"), changed.used("client.explicit"))
        val wrong = assertFailsWith<LogicDiagnostic> { run(off.replace("fallback(n: Nat)", "fallback(n: Bool)")) }
        assertContains(wrong.message.orEmpty(), "does not match")
        assertContains(assertFailsWith<LogicDiagnostic> {
            run(plans.replace("context setting: Switch", "setting: Switch"))
        }.message.orEmpty(), "ProofPlan")
    }

    @Test fun anUnavailableBuilderInAnEarlierAlternativeMayBecomeUsable() {
        val changes = formal.resolveSibling("library-changes")
        val plans = changes.resolve("plans/Choose.lymx").readText()
        val without = plans.replace("fun defaultSwitch", "fun other")
        val client = source("client/Local.lymx", """
            package client
            import plans.*
            public theorem pick(n: Nat): n == n by proof {
                @first() {
                    @try() {
                        @exact(withContext(instance defaultSwitch) {
                            check { n == n } by proof { @choose(direct(n)) { @apply(fallback) } }
                        })
                    }
                    @try() { @exact(refl) }
                }
            }
        """)
        val original = check(client, listOf(publish("plans", without)))
        assertEquals(emptySet(), original.used("client.pick"))
        check(client, listOf(publish("plans", without + "\npublic fun extra(): Bool = false")), "pick")
        val after = check(client, listOf(publish("plans", plans)))
        assertEquals(setOf("plans.direct"), after.used("client.pick"))
    }

    @Test fun localBranchesAndCalculatedLinksRememberSeparateReads() {
        val initial = """
            package data
            public fun current(n: Nat): Nat #transparent = n
            public fun test(b: Bool): Bool #transparent = b
            public theorem equation(n: Nat): current(n) == n by proof { @exact(refl) }
        """
        val client = source("client/Computed.lymx", """
            package client
            import data.*
            public theorem chosen(b: Bool, n: Nat): n == n by proof {
                @exact({
                    val flag: Bool = if (test(b)) b else false
                    val value: Nat = when (flag) { case true => n case false => n }
                    check { n == n } by proof { @exact(refl) }
                })
            }
            public theorem rewritten(n: Nat): current(n) == n by proof {
                @rewrite(equation(n)) @exact(refl)
            }
            public theorem linked(n: Nat): n == n by proof {
                @calc(Nat, n, current(n), n) @exact(refl) @exact(refl)
            }
        """)
        fun run(data: String, vararg reused: String) = check(client, listOf(publish("data", data)), *reused)
        val checked = run(initial)
        assertEquals(setOf("data.equation"), checked.used("client.rewritten"))
        val extra = initial + "\npublic fun spare(): Bool = false"
        run(extra, "chosen", "rewritten", "linked")
        val changed = extra.replace("test(b: Bool)", "test(b: Nat)").replace("transparent = b", "transparent = false")
        val condition = assertFailsWith<LogicDiagnostic> { run(changed) }
        assertEquals(5, condition.span.start.line)
        val sealed = extra.replace("Nat #transparent = n", "Nat = n")
        val chain = assertFailsWith<LogicDiagnostic> { run(sealed) }
        assertEquals(14, chain.span.start.line)
    }
}
