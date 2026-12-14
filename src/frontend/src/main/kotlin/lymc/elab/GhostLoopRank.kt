package lymc.elab

import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.prop
import lymc.core.weaken
import lymc.elab.proof.Equality
import lymc.elab.proof.RewriteDirection
import lymc.elab.proof.rewriteEqualityGoal
import lymc.frontend.ast.DecreaseClause
import lymc.signature.preludeName
import lymc.sir.EffectLoopOperands
import lymc.sir.SirLoopAccessibility

/**
 * Evidence that state x has a particular rank n, indexed by the user's
 * measure. The continuation exposes only a proposition about that rank.
 *
 *   Rank(x,n) = (P : Nat -> Prop) ->
 *               ((g : G) -> (h : Inv(x,g)) -> P(measure(x,g,h))) -> P(n)
 *
 * A back edge must work for every admitted n. It uses the very same incoming
 * model, updates and invariant evidence as the ordinary loop proof.
 */
internal class GhostLoopRank(
    private val claims: GhostLoopClaims, private val packet: LymTerm, private val depth: Int,
    carried: LogicScope, logical: LogicScope, goals: List<LymTerm>, private val decrease: DecreaseClause,
    private val terms: LogicTerms, private val kernel: CoreTypeQueries, bind: (LymTerm) -> LymTerm.Lam,
) {
    private val nat = LymTerm.Const(CorePrelude.NAT)
    private val test = LymTerm.Pi(nat, prop())
    private val measure: LymTerm
    private val rule: LymTerm
    private val rank: LymTerm

    init {
        var at = logical.extend(null, ContractConjunction(goals).type, isGhost = true)
        val facts = ContractConjunction(goals.map { it.weaken(1) }).open(bound(0))
        for (fact in facts) at = at.withFact(fact)
        val value = terms.expr(decrease.expr, at, nat)
        kernel.checkTerm(at.context, value, nat)
        val start = carried.bindings.size
        measure = bind(at.lambda(value, start))
        val inputs = at.bindings.drop(start)
        val result: LymTerm = LymTerm.App(bound(inputs.size), value.weaken(1, under = inputs.size))
        val body = inputs.foldRightIndexed(result) { index, input, rest ->
            LymTerm.Pi(input.type.weaken(1, under = index), rest)
        }
        rule = bind(LymTerm.Lam(test, body))
        // Under x, n, P. The last binder accepts the actual witnesses.
        val continuation = rule.weaken(3).applyTo(bound(2), bound(0))
        rank = LymTerm.Lam(packet, LymTerm.Lam(nat, LymTerm.Pi(test,
            LymTerm.Pi(continuation, LymTerm.App(bound(1), bound(2))))))
    }

    private fun member(name: String, added: Int, vararg args: LymTerm): LymTerm =
        LymTerm.Const(preludeName("lym.program.loop.$name"), listOf(level(0)))
            .applyTo(packet.weaken(added), rank.weaken(added), *args)

    private fun introduce(added: Int, state: LymTerm, evidence: List<LymTerm>): LymTerm {
        val continuation = rule.weaken(added + 1).applyTo(state.weaken(1), bound(0))
        val intro = evidence.fold(bound(0) as LymTerm) { function, actual -> LymTerm.App(function, actual.weaken(2)) }
        return LymTerm.Lam(test, LymTerm.Lam(continuation, intro))
    }

    fun initial(scope: LogicScope, state: LymTerm, holds: LymTerm): SirLoopAccessibility {
        val evidence = claims.values(scope) + holds
        val first = evidence.fold(LymTerm.App(measure, state) as LymTerm, LymTerm::App)
        val relation = LymTerm.Lam(packet, LymTerm.Lam(packet.weaken(1), member("rankedStep", 2, bound(1), bound(0))))
        return SirLoopAccessibility(null, relation, member("witnessedRankTree", 0, state, first, introduce(0, state, evidence)))
    }

    fun step(scope: LogicScope, current: LymTerm, next: LymTerm): LymTerm? {
        val frame = scope.ghostLoop
            ?: throw LogicDiagnostic(decrease.span, "the loop back edge needs its current logical witnesses")
        val opened = frame.open(scope)
        val added = scope.bindings.size - depth
        val inner = added + frame.width
        val following = next.weaken(frame.width)
        val facts = claims.holds(terms, opened, following) ?: return null
        val updated = claims.values(opened) + facts
        val before = (frame.width - 1 downTo 0).fold(LymTerm.App(measure.weaken(inner),
            current.weaken(frame.width)) as LymTerm) { f, index -> LymTerm.App(f, bound(index)) }
        val after = updated.fold(LymTerm.App(measure.weaken(inner), following) as LymTerm, LymTerm::App)
        val goal = LymTerm.Const(EffectLoopOperands.less).applyTo(after, before)
        val smaller = proveDecrease(opened, goal) ?: return null
        val advanced = member("rankedBelowIntro", inner, following, before, after, smaller,
            introduce(inner, following, updated))
        val continuation = opened.lambda(advanced, scope.bindings.size)
        val predicate = LymTerm.Lam(nat, member("rankedBelow", added + 1, next.weaken(1), bound(0)))
        val source = rank.weaken(added + 1).applyTo(current.weaken(1), bound(0))
        return LymTerm.Lam(nat, LymTerm.Lam(source, bound(0).applyTo(predicate.weaken(2), continuation.weaken(2))))
    }

    private fun proveDecrease(scope: LogicScope, goal: LymTerm): LymTerm? {
        terms.assumption(scope, goal)?.let { return it }
        // A clause can relate a model observation to a concrete counter.
        // Transport the authored rank comparison over a checked equality.
        for (fact in scope.localFacts()) {
            val equality = Equality.read(kernel.whnf(scope.context, kernel.infer(scope.context, fact))) ?: continue
            if (equality.carrier != nat) continue
            for (direction in RewriteDirection.entries) {
                val rewritten = try {
                    rewriteEqualityGoal(kernel, scope.context, goal, equality, fact, direction)
                } catch (_: CoreKernelException) { null } ?: continue
                val proof = terms.assumption(scope, rewritten.goal) ?: continue
                return LymTerm.App(rewritten.transport, proof)
            }
        }
        return null
    }
}

private fun LymTerm.applyTo(vararg args: LymTerm): LymTerm = args.fold(this, LymTerm::App)
