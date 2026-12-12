package lymc.elab

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.level
import lymc.core.weaken
import lymc.frontend.SourceSpan
import lymc.frontend.ast.CheckStmt
import lymc.frontend.ast.Exits
import lymc.signature.preludeName
import lymc.sir.EffectValueRefinement

internal class LoopInvariantClause(
    val span: SourceSpan,
    val proposition: LymTerm,
    val initialize: ((LogicScope, LymTerm) -> LymTerm)? = null,
    val position: LoopInvariantPosition? = null,
)

/** The same authored invariant abstracted over the public position of a carried cursor. */
internal class LoopInvariantPosition(
    val type: LymTerm,
    val family: LymTerm.Lam,
    val model: LymTerm,
    val initial: (LogicScope) -> Pair<LymTerm, LymTerm>,
    val followingAlias: String?,
)

internal class CheckedLoopInvariants(
    clauses: List<LoopInvariantClause>, private val entryDepth: Int? = null, bind: (LymTerm) -> LymTerm.Lam,
) {
    private class Part(
        val source: LoopInvariantClause,
        val predicate: LymTerm.Lam,
        val positionFamily: LymTerm.Lam?,
        val positionModel: LymTerm.Lam?,
    )

    private val parts = clauses.map { clause ->
        Part(clause, bind(clause.proposition), clause.position?.family?.let(bind), clause.position?.model?.let(bind))
    }
    val proposition: LymTerm = LoopConjunction(clauses.map(LoopInvariantClause::proposition)).type
    val predicate: LymTerm.Lam = bind(proposition)

    private fun goal(scope: LogicScope, part: Part, packet: LymTerm): LymTerm {
        val offset = entryDepth?.let { scope.bindings.size - it } ?: 0
        return LymTerm.App(part.predicate.weaken(offset), packet)
    }

    fun prove(terms: LogicTerms, scope: LogicScope, packet: LymTerm, initial: Boolean = false): LymTerm? {
        val goals = parts.map { goal(scope, it, packet) }
        val proofs = parts.zip(goals).map { (part, goal) ->
            val proof = part.source.initialize?.takeIf { initial }?.invoke(scope, goal)
                ?: terms.implicitEvidence(scope, goal)
                ?: proveAtPosition(terms, scope, part, packet, initial)
            if (proof == null) {
                if (!initial) return null
                throw LogicDiagnostic(part.source.span, "loop entry needs evidence that its actual state satisfies the invariant")
            }
            proof
        }
        return LoopConjunction(goals).introduce(proofs)
    }

    private fun proveAtPosition(terms: LogicTerms, at: LogicScope, part: Part, packet: LymTerm, initial: Boolean): LymTerm? {
        val view = part.source.position ?: return null
        val model = LymTerm.App(checkNotNull(part.positionModel), packet)
        val family = LymTerm.App(checkNotNull(part.positionFamily), packet)
        val (position, toModel) = if (initial) view.initial(at) else {
            val observed = view.followingAlias?.let(at::local) ?: return null
            val equality = terms.implicitEvidence(at, CorePrelude.eqType(view.type, model, observed)) ?: return null
            val reversed = apply(LymTerm.Const(preludeName("lym.core.eqSym"), listOf(level(1))), view.type, model, observed, equality)
            observed to reversed
        }
        val proof = terms.implicitEvidence(at, LymTerm.App(family, position)) ?: return null
        return transport(view.type, family, position, model, toModel, proof)
    }

    fun expose(scope: LogicScope, packet: LymTerm, proof: LymTerm): LogicScope {
        val goals = parts.map { goal(scope, it, packet) }
        return LoopConjunction(goals).open(proof).fold(scope, LogicScope::withFact)
    }

    fun exposePosition(terms: LogicTerms, scope: LogicScope, packet: LymTerm,
                       initializer: LymTerm, value: LymTerm, equality: LymTerm): LogicScope = parts.fold(scope) { at, part ->
        val view = part.source.position ?: return@fold at
        val goal = LymTerm.App(part.predicate, packet)
        val proof = checkNotNull(terms.assumption(at, goal)) { "missing checked loop invariant at its header" }
        val family = LymTerm.App(checkNotNull(part.positionFamily), packet)
        at.withFact(transport(view.type, family, initializer, value, equality, proof))
    }

    private fun transport(type: LymTerm, family: LymTerm, left: LymTerm, right: LymTerm, path: LymTerm, proof: LymTerm): LymTerm =
        apply(LymTerm.Const(LName("lym.core.subst"), listOf(level(1))), type, family, left, right, path, proof)
}

/** Source clauses share one exit proof field in the loop's state packet. */
internal class CheckedLoopExits(
    clauses: List<Pair<Exits, LymTerm>>, data: LymTerm, private val entryDepth: Int, bind: (LymTerm) -> LymTerm.Lam,
) {
    private val parts = clauses.map { (source, proposition) -> source to bind(proposition) }
    private val refinement = EffectValueRefinement(data, bind(LoopConjunction(clauses.map { it.second }).type))

    fun refinementAt(depth: Int): EffectValueRefinement = refinement.weaken(depth - entryDepth)

    private fun goals(scope: LogicScope, packet: LymTerm): List<LymTerm> =
        parts.map { (_, predicate) -> LymTerm.App(predicate.weaken(scope.bindings.size - entryDepth), packet) }

    fun prove(terms: LogicTerms, scope: LogicScope, packet: LymTerm, natural: Boolean = false): LymTerm? {
        val goals = goals(scope, packet)
        val proofs = parts.zip(goals).map { (part, goal) ->
            val source = part.first
            val script = source.proof
            if (natural && script != null) {
                terms.checkLocalProof(CheckStmt(source.expr, script, source.span), scope, goal)
            } else terms.assumption(scope, goal) ?: return null
        }
        return LoopConjunction(goals).introduce(proofs)
    }

    fun expose(scope: LogicScope, packet: LymTerm, proof: LymTerm): LogicScope {
        val goals = goals(scope, packet)
        return LoopConjunction(goals).open(proof).fold(scope, LogicScope::withFact)
    }
}

private class LoopConjunction(private val goals: List<LymTerm>) {
    private val and = LName("lym.logic.And")
    private val suffixes = goals.dropLast(1).asReversed().runningFold(goals.last()) { rest, goal ->
        apply(LymTerm.Const(and), goal, rest)
    }.asReversed()

    val type: LymTerm get() = suffixes.first()

    fun introduce(proofs: List<LymTerm>): LymTerm = (goals.lastIndex - 1 downTo 0).fold(proofs.last()) { rest, index ->
        apply(LymTerm.Const(and.child("intro")), goals[index], suffixes[index + 1], proofs[index], rest)
    }

    fun open(proof: LymTerm): List<LymTerm> = buildList {
        var rest = proof
        for (index in 0 until goals.lastIndex) {
            add(apply(LymTerm.Const(and.child("left")), goals[index], suffixes[index + 1], rest))
            rest = apply(LymTerm.Const(and.child("right")), goals[index], suffixes[index + 1], rest)
        }
        add(rest)
    }
}

private fun apply(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)
