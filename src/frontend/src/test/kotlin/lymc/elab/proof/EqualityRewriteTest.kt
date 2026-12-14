package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.lccContext
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.termDependencies
import lymc.core.universeParam
import lymc.core.weaken
import lymc.elab.LexicalVisibility
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class EqualityRewriteTest {
    private val kernel = LymKernel.create().apply {
        val signature = lccTerm { pi("A", sort(universe(0))) { pi("x", "A".v) { pi("y", "A".v) { prop } } } }
        checkInductive(lccInductive(CorePrelude.EQ.value, signature, parameterCount = 1, universeParameters = listOf(0)) {
            constructor(CorePrelude.EQ_REFL.value,
                pi("A", sort(universe(0))) { pi("x", "A".v) { eq("A".v, "x".v, "x".v, universe(0)) } })
        })
    }

    @Test
    fun rewritesUnderAQuantifierWithoutCapturingItsLocal() {
        val context = lccContext {
            bind("A", sort(universe(3)))
            bind("x", "A".v)
            bind("y", "A".v)
            bind("path", eq("A".v, "x".v, "y".v, universe(3)))
            bind("h", pi("z", "A".v) { eq("A".v, "z".v, "x".v, universe(3)) })
        }
        val carrier = bound(4)
        val sort = universeParam(3)
        val equality = Equality(carrier, bound(3), bound(2), sort)
        val goal = LymTerm.Pi(carrier, CorePrelude.eqType(bound(5), bound(0), bound(4), sort))
        val queries = kernel.typeQueries()
        val forward = assertNotNull(rewriteEqualityGoal(queries, context, goal, equality, bound(1), RewriteDirection.FORWARD))
        assertEquals(LymTerm.Pi(carrier, CorePrelude.eqType(bound(5), bound(0), bound(3), sort)), forward.goal)
        val backward = assertNotNull(rewriteEqualityGoal(queries, context, forward.goal, equality, bound(1), RewriteDirection.BACKWARD))
        assertEquals(goal, backward.goal)
        kernel.checkTerm(context, LymTerm.App(forward.transport, LymTerm.App(backward.transport, bound(0))), goal)
    }

    @Test
    fun substitutesAWholeDependentMotiveBeforeChoosingTheRewrittenOccurrence() {
        val context = lccContext {
            bind("A", type())
            bind("x", "A".v)
            bind("y", "A".v)
            bind("path", eq("A".v, "x".v, "y".v))
        }
        val motive = lccTerm {
            lam("T", type()) {
                lam("u", "T".v) {
                    lam("v", "T".v) { lam("p", eq("T".v, "u".v, "v".v)) { eq("T".v, "u".v, "v".v) } }
                }
            }
        }
        val goal = listOf(bound(3), bound(2), bound(1), bound(0)).fold(motive, LymTerm::App)
        val equality = Equality(bound(3), bound(2), bound(1), level(1))
        assertEquals(equality.proposition(), instantiateCaseMotive(goal))
        val forward = assertNotNull(rewriteEqualityGoal(kernel.typeQueries(), context, goal, equality, bound(0),
            RewriteDirection.FORWARD))
        assertEquals(CorePrelude.eqType(bound(3), bound(1), bound(1)), forward.goal)
        kernel.checkTerm(context, LymTerm.App(forward.transport, CorePrelude.eqRefl(bound(3), bound(1))), goal)
    }

    @Test
    fun rewritesAllOccurrencesOfANonlocalEndpointAfterReduction() {
        val context = lccContext {
            bind("A", type())
            bind("x", "A".v)
            bind("y", "A".v)
            bind("path", eq("A".v, lam("z", "A".v) { "z".v }("x".v), "y".v))
        }
        val carrier = bound(3)
        val reduced = bound(2)
        val endpoint = LymTerm.App(LymTerm.Lam("z", carrier, bound(0)), reduced)
        val equality = Equality(carrier, endpoint, bound(1), level(1))
        val goal = CorePrelude.eqType(carrier, endpoint, reduced)
        val queries = kernel.typeQueries()
        val rewritten = assertNotNull(rewriteEqualityGoal(queries, context, goal, equality, bound(0), RewriteDirection.FORWARD))
        assertEquals(CorePrelude.eqType(carrier, bound(1), bound(1)), rewritten.goal)
        kernel.checkTerm(context, LymTerm.App(rewritten.transport, CorePrelude.eqRefl(carrier, bound(1))), goal)
        assertNull(rewriteEqualityGoal(queries, context, rewritten.goal, equality, bound(0), RewriteDirection.FORWARD))
    }

    @Test
    fun conversionAloneDoesNotCountAsSimplificationWithAnIdentityRule() {
        val context = lccContext {
            bind("A", type())
            bind("x", "A".v)
            bind("same", eq("A".v, lam("a", "A".v) { "a".v }("x".v), "x".v))
        }
        val queries = kernel.typeQueries()
        val carrier = bound(2)
        val x = bound(1)
        val id = LymTerm.Lam("a", carrier, bound(0))
        val call = LymTerm.App(id, x)
        val rule = Equality(carrier, call, x, level(1))
        val different = LymTerm.Let("y", carrier, x, bound(0))
        val goal = CorePrelude.eqType(carrier, different, x)
        val result = assertNotNull(rewriteEqualityGoal(queries, context, goal, rule, bound(0), RewriteDirection.FORWARD))
        assertEquals(CorePrelude.eqType(carrier, x, x), result.goal)
        kernel.checkTerm(context, LymTerm.App(result.transport, CorePrelude.eqRefl(carrier, x)), goal)
        val fact = RewriteRule(kernel.infer(context, bound(0)), emptyList()) { bound(0) }
        val simplified = simplifyByRules(queries, context, goal, listOf(fact))
        assertEquals(goal, simplified.goal)
        assertEquals(LymTerm.Lam(goal, bound(0)), simplified.transport)
    }

    @Test
    fun exposesNestedCallsInACaseMotiveAndKeepsItsUnrelatedWrapper() {
        val carrier = LymTerm.Const(LName("Value"))
        val hidden = LymTerm.Const(LName("Provider.hidden"))
        val projection = LymTerm.Const(LName("Provider.projection"))
        val inner = LymTerm.Const(LName("Provider.inner"))
        val enclosing = LymTerm.Const(LName("Provider.enclosing"))
        val read = LymTerm.Const(LName("Provider.read"))
        val alias = LymTerm.Const(LName("Provider.alias"))
        val operationType = LymTerm.Pi(carrier, carrier)
        kernel.checkInductive(lccInductive(carrier.name.value, lccTerm { type() }) {})
        val identity = LymTerm.Lam(carrier, bound(0))
        kernel.checkDeclaration(UncheckedDeclaration(read.name, operationType, identity, CoreTransparency.OPAQUE))
        kernel.checkDeclaration(UncheckedDeclaration(hidden.name, operationType, LymTerm.Lam(carrier, LymTerm.App(read, bound(0)))))
        kernel.checkDeclaration(UncheckedDeclaration(projection.name, operationType, LymTerm.Lam(carrier, LymTerm.App(hidden, bound(0)))))
        val innerBody = LymTerm.App(projection, LymTerm.App(read, bound(0)))
        kernel.checkDeclaration(UncheckedDeclaration(inner.name, operationType, LymTerm.Lam(carrier, innerBody)))
        kernel.checkDeclaration(UncheckedDeclaration(enclosing.name, operationType, LymTerm.Lam(carrier, LymTerm.App(inner, bound(0)))))
        kernel.checkDeclaration(UncheckedDeclaration(alias.name, operationType, identity))
        kernel.finishModule(listOf(hidden.name), listOf(projection.name, inner.name, enclosing.name, alias.name), emptySequence())

        val open = CoreContext.empty.extend("x", carrier).extend("y", carrier).extend("other", carrier)
        val equality = Equality(carrier, LymTerm.App(read, bound(3)), bound(2), level(1))
        val context = open.extend("path", CorePrelude.eqType(carrier, LymTerm.App(read, bound(2)), bound(1)))
        val expected = LymTerm.App(projection, bound(2))
        fun makeGoal(index: Int) = CorePrelude.eqType(carrier,
            LymTerm.App(enclosing, LymTerm.App(alias, bound(index))), expected)
        val caseMotive = LymTerm.Lam("caseProof", kernel.infer(context, bound(0)), makeGoal(3).weaken(1))
        val goal = LymTerm.App(caseMotive, bound(0))
        val visible = setOf(projection.name, inner.name, enclosing.name, read.name, alias.name)
        val rewritten = assertNotNull(rewriteEqualityGoal(kernel.typeQueries(), context, goal, equality, bound(0),
            RewriteDirection.FORWARD, LexicalVisibility(visible)))
        assertEquals(CorePrelude.eqType(carrier, expected, expected), rewritten.goal)
        assertFalse(hidden.name in termDependencies(rewritten.goal, rewritten.transport))
        kernel.checkTerm(context, LymTerm.App(rewritten.transport, CorePrelude.eqRefl(carrier, expected)), goal)

        assertNull(rewriteEqualityGoal(kernel.typeQueries(), context, makeGoal(1), equality, bound(0), RewriteDirection.FORWARD))
        val sealedGoal = CorePrelude.eqType(carrier, LymTerm.App(projection, bound(3)), expected)
        assertNull(rewriteEqualityGoal(kernel.typeQueries(), context, sealedGoal, equality, bound(0), RewriteDirection.FORWARD))
    }

    @Test
    fun normalizesAwayAnUnusedDependentWitnessBeforeRewriting() {
        val context = lccContext {
            bind("A", type())
            bind("x", "A".v)
            bind("y", "A".v)
            bind("path", eq("A".v, "x".v, "y".v))
            bind("P", pi("a", "A".v) { type() })
            bind("value", "P".v("x".v))
        }
        val carrier = bound(5)
        val left = bound(4)
        val right = bound(3)
        val identity = LymTerm.Const(LName("identity"))
        kernel.checkDeclaration(UncheckedDeclaration(identity.name,
            lccTerm { pi("A", type()) { pi("value", "A".v) { "A".v } } },
            lccTerm { lam("A", type()) { lam("value", "A".v) { "value".v } } }))
        fun kept(value: LymTerm) = LymTerm.App(LymTerm.App(identity, carrier), value)
        val original = CorePrelude.eqType(carrier, kept(left), kept(left))
        val domain = LymTerm.App(bound(1), left)
        fun applyMotive(body: LymTerm) = LymTerm.App(LymTerm.Lam("unused", domain, body.weaken(1)), bound(0))
        val goal = applyMotive(applyMotive(original))
        val equality = Equality(carrier, left, right, level(1))
        val rewritten = assertNotNull(rewriteEqualityGoal(kernel.typeQueries(), context, goal, equality, bound(2), RewriteDirection.FORWARD))
        assertEquals(CorePrelude.eqType(carrier, kept(right), kept(right)), rewritten.goal)
        kernel.checkTerm(context, LymTerm.App(rewritten.transport, CorePrelude.eqRefl(carrier, kept(right))), goal)
    }

    @Test
    fun rejectsADependentFamilyThatWouldLeaveAWitnessAtTheWrongIndex() {
        val context = lccContext {
            bind("A", type())
            bind("x", "A".v)
            bind("y", "A".v)
            bind("path", eq("A".v, "x".v, "y".v))
            bind("P", pi("a", "A".v) { type() })
            bind("value", "P".v("x".v))
        }
        val equality = Equality(bound(5), bound(4), bound(3), level(1))
        val goal = CorePrelude.eqType(LymTerm.App(bound(1), bound(4)), bound(0), bound(0))
        assertFailsWith<CoreKernelException> {
            rewriteEqualityGoal(kernel.typeQueries(), context, goal, equality, bound(2), RewriteDirection.FORWARD)
        }
    }

    @Test
    fun simplificationRevisitsRulesAndComposesCheckedTransport() {
        val context = lccContext {
            bind("A", type())
            bind("a", "A".v)
            bind("b", "A".v)
            bind("c", "A".v)
            bind("ab", eq("A".v, "a".v, "b".v))
            bind("bc", eq("A".v, "b".v, "c".v))
        }
        val carrier = bound(5)
        val goal = CorePrelude.eqType(carrier, bound(4), bound(2))
        val rules = listOf(bound(0), bound(1)).map { evidence ->
            RewriteRule(kernel.infer(context, evidence), emptyList()) { evidence }
        }
        val simplified = simplifyByRules(kernel.typeQueries(), context, goal, rules)
        val c = bound(2)
        assertEquals(CorePrelude.eqType(carrier, c, c), simplified.goal)
        kernel.checkTerm(context, LymTerm.App(simplified.transport, CorePrelude.eqRefl(carrier, c)), goal)
    }

    @Test
    fun simplificationRejectsCyclesAndUnsolvedPremises() {
        val context = lccContext {
            bind("A", type())
            bind("a", "A".v)
            bind("b", "A".v)
            bind("ab", eq("A".v, "a".v, "b".v))
            bind("ba", eq("A".v, "b".v, "a".v))
            bind("guarded", pi("premise", eq("A".v, "b".v, "a".v)) { eq("A".v, "a".v, "b".v) })
        }
        val goal = CorePrelude.eqType(bound(5), bound(4), bound(4))
        fun rule(slot: Int): RewriteRule {
            val evidence = bound(slot)
            return RewriteRule(kernel.infer(context, evidence), emptyList()) { evidence }
        }
        val queries = kernel.typeQueries()
        val cycle = assertFailsWith<SimplificationFailure> {
            simplifyByRules(queries, context, goal, listOf(rule(2), rule(1)))
        }
        assertEquals(1, cycle.ruleIndex)
        assertContains(cycle.message.orEmpty(), "rewrite cycle")
        val premise = assertFailsWith<SimplificationFailure> {
            simplifyByRules(queries, context, goal, listOf(rule(0)))
        }
        assertEquals(0, premise.ruleIndex)
        assertContains(premise.message.orEmpty(), "left parameter 'premise' unsolved")
    }
}
