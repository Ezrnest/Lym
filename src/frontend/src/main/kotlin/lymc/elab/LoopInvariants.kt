package lymc.elab

import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.level
import lymc.core.weaken
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Expr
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
    clauses: List<LoopInvariantClause>, private val entryDepth: Int, val ghosts: GhostLoopClaims? = null, bind: (LymTerm) -> LymTerm.Lam,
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
    val proposition: LymTerm = ContractConjunction(clauses.map(LoopInvariantClause::proposition)).type
    val predicate: LymTerm.Lam = bind(proposition)

    private fun atPacket(scope: LogicScope, function: LymTerm.Lam, packet: LymTerm): LymTerm =
        LymTerm.App(function.weaken(scope.bindings.size - entryDepth), packet)

    fun prove(terms: LogicTerms, scope: LogicScope, packet: LymTerm, initial: Boolean = false): LymTerm? {
        if (ghosts != null) {
            val proof = ghosts.introduce(terms, scope, packet)
            if (initial && proof == null) {
                throw LogicDiagnostic(ghosts.span, "loop entry needs evidence that its actual state satisfies the invariant")
            }
            return proof
        }
        val goals = parts.map { atPacket(scope, it.predicate, packet) }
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
        return ContractConjunction(goals).introduce(proofs)
    }

    private fun proveAtPosition(terms: LogicTerms, at: LogicScope, part: Part, packet: LymTerm, initial: Boolean): LymTerm? {
        val view = part.source.position ?: return null
        val model = atPacket(at, checkNotNull(part.positionModel), packet)
        val family = atPacket(at, checkNotNull(part.positionFamily), packet)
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
        if (ghosts != null) return ghosts.expose(scope, packet, proof)
        val goals = parts.map { atPacket(scope, it.predicate, packet) }
        return ContractConjunction(goals).open(proof).fold(scope, LogicScope::withFact)
    }

    fun exposePosition(terms: LogicTerms, scope: LogicScope, packet: LymTerm,
                       initializer: LymTerm, value: LymTerm, equality: LymTerm): LogicScope = parts.fold(scope) { at, part ->
        val view = part.source.position ?: return@fold at
        val goal = atPacket(at, part.predicate, packet)
        val proof = checkNotNull(terms.assumption(at, goal)) { "missing checked loop invariant at its header" }
        val family = atPacket(at, checkNotNull(part.positionFamily), packet)
        at.withFact(transport(view.type, family, initializer, value, equality, proof))
    }

    private fun transport(type: LymTerm, family: LymTerm, left: LymTerm, right: LymTerm, path: LymTerm, proof: LymTerm): LymTerm =
        apply(LymTerm.Const(LName("lym.core.subst"), listOf(level(1))), type, family, left, right, path, proof)
}

/** Source clauses share one exit proof field in the loop's state packet. */
internal class CheckedLoopExits(
    clauses: List<Pair<Exits, LymTerm>>, data: LymTerm, private val entryDepth: Int,
    private val ghosts: GhostLoopClaims? = null, bind: (LymTerm) -> LymTerm.Lam,
) {
    // Retain the source telescope for the heap checker. Reopening the packed
    // proof alone would leave tuple projections in place of the cursor.
    val claims = if (ghosts == null) clauses.map { it.second } else emptyList()
    private val parts = clauses.map { (source, proposition) -> source to bind(proposition) }
    private val refinement = EffectValueRefinement(data, bind(ghosts?.proposition ?: ContractConjunction(claims).type))

    fun refinementAt(depth: Int): EffectValueRefinement = refinement.weaken(depth - entryDepth)

    private fun goals(scope: LogicScope, packet: LymTerm): List<LymTerm> =
        parts.map { (_, predicate) -> LymTerm.App(predicate.weaken(scope.bindings.size - entryDepth), packet) }

    fun prove(terms: LogicTerms, scope: LogicScope, packet: LymTerm, natural: Boolean = false): LymTerm? {
        if (ghosts != null) return ghosts.introduce(terms, scope, packet, natural)
        val goals = goals(scope, packet)
        val proofs = parts.zip(goals).map { (part, goal) ->
            val source = part.first
            val script = source.proof
            if (natural && script != null) {
                terms.checkLocalProof(Expr.Check(source.expr, script, source.span), scope, goal)
            } else terms.assumption(scope, goal) ?: return null
        }
        return ContractConjunction(goals).introduce(proofs)
    }

    fun expose(scope: LogicScope, packet: LymTerm, proof: LymTerm): LogicScope {
        if (ghosts != null) return ghosts.expose(scope, packet, proof)
        val goals = goals(scope, packet)
        return ContractConjunction(goals).open(proof).fold(scope, LogicScope::withFact)
    }
}

private fun apply(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)
