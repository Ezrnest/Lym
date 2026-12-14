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
}
