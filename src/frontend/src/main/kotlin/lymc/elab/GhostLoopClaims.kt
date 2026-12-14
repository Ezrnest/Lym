package lymc.elab

import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.prop
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.frontend.SourceSpan
import lymc.frontend.ast.AssignStmt
import lymc.frontend.ast.Exits
import lymc.frontend.ast.Expr
import lymc.frontend.ast.GhostStmt
import lymc.frontend.ast.Stmt

/** Only names written by this loop need an existential in its state. */
internal fun ghostWrites(body: Expr, scope: LogicScope): List<GhostVariable> {
    val result = linkedSetOf<GhostVariable>()
    body.visitHeapObservationSyntax { occurrence, shadowed ->
        val block = occurrence.source as? Expr.Block
        if (block != null) {
            tailrec fun unwrap(s: Stmt): Stmt = if (s is GhostStmt) unwrap(s.statement) else s
            for (step in block.statements) {
                val name = (unwrap(step) as? AssignStmt)?.name ?: continue
                if (name !in shadowed) scope.ghostVariable(name)?.let(result::add)
            }
        }
    }
    return result.toList()
}

internal fun List<GhostVariable>.bindWitnesses(scope: LogicScope): LogicScope =
    fold(scope) { at, variable ->
        at.extend(null, variable.typeAt(at), isGhost = true).withGhostVariable(variable, bound(0))
    }

/**
 * Church existential in Prop. Neither an arbitrary universe of G nor a witness
 * becomes a field of an executable loop state.
 *
 *     (P : Prop) -> ((g : G) -> invariant(state,g) -> P) -> P
 *
 * The same family is applied to the actual operands when constructing and
 * eliminating this evidence. Goals are abstracted first over G, then the state.
 */
internal class GhostLoopClaims(
    val variables: List<GhostVariable>, val span: SourceSpan, carried: LogicScope,
    claims: List<LymTerm>, private val entryDepth: Int, bind: (LymTerm) -> LymTerm.Lam,
    private val exits: List<Exits> = emptyList(),
) {
    private val domains = variables.map { it.typeAt(carried) }
    private val families = claims.map { claim -> bind(lambdas(domains, claim)) }

    private fun lambdas(types: List<LymTerm>, body: LymTerm): LymTerm =
        types.foldRightIndexed(body) { index, type, rest -> LymTerm.Lam(type.weaken(index), rest) }

    /** In the context extended by P. */
    private fun continuation(types: List<LymTerm>, property: LymTerm): LymTerm {
        val width = types.size
        val body = LymTerm.Pi(property.weaken(1, under = width), bound(width + 1))
        return types.foldRightIndexed(body as LymTerm) { index, type, rest -> LymTerm.Pi(type.weaken(index + 1), rest) }
    }

    val proposition: LymTerm = LymTerm.Pi(prop(),
        LymTerm.Pi(continuation(domains, ContractConjunction(claims).type), bound(1)))

    private fun at(scope: LogicScope, packet: LymTerm, added: Int = 0): List<LymTerm> = families.map {
        LymTerm.App(it.weaken(scope.bindings.size - entryDepth + added), packet)
    }

    fun values(scope: LogicScope): List<LymTerm> = variables.map { variable ->
        if (scope.ghostVariable(variable.name) !== variable) {
            throw LogicDiagnostic(span, "a loop witness '${variable.name}' is hidden at this edge")
        }
        checkNotNull(scope.local(variable.name))
    }

    fun initialGoal(scope: LogicScope, packetUnderBinder: LymTerm): LymTerm {
        val actual = values(scope).map { it.weaken(1) }
        return ContractConjunction(at(scope, packetUnderBinder, 1).map { it.applied(actual) }).type
    }

    fun holds(terms: LogicTerms, scope: LogicScope, packet: LymTerm, natural: Boolean = false): LymTerm? {
        val values = values(scope)
        val goals = at(scope, packet).map { it.applied(values) }
        val proofs = goals.mapIndexed { index, goal ->
            val clause = exits.getOrNull(index)
            if (natural && clause?.proof != null) {
                terms.checkLocalProof(Expr.Check(clause.expr, clause.proof, clause.span), scope, goal)
            } else terms.implicitEvidence(scope, goal) ?: return null
        }
        return ContractConjunction(goals).introduce(proofs)
    }

    fun introduce(terms: LogicTerms, scope: LogicScope, packet: LymTerm, natural: Boolean = false): LymTerm? {
        val evidence = holds(terms, scope, packet, natural) ?: return null
        val values = values(scope)
        val property = underWitnesses(at(scope, packet)).type
        val k = continuation(variables.map { it.typeAt(scope) }, property)
        val intro = bound(0).applied((values + evidence).map { it.weaken(2) })
        return LymTerm.Lam(prop(), LymTerm.Lam(k, intro))
    }

    fun expose(scope: LogicScope, packet: LymTerm, proof: LymTerm): LogicScope {
        val frame = GhostLoopFrame(variables, span, scope.bindings.size, at(scope, packet), proof)
        return variables.fold(scope.copy(ghostLoop = frame)) { at, variable ->
            at.deferWitness(variable.name, variable, span)
        }
    }

    private fun underWitnesses(goals: List<LymTerm>): ContractConjunction {
        val args = variables.indices.reversed().map(::bound)
        return ContractConjunction(goals.map { it.weaken(args.size).applied(args) })
    }
}

private fun LymTerm.applied(args: List<LymTerm>): LymTerm = args.fold(this, LymTerm::App)

/** All terms below are held under the local witness telescope and its proof.
 * Intervening machine replies extend the context *outside* these binders. */
internal class GhostLoopFrame(
    val variables: List<GhostVariable>, val span: SourceSpan, private val depth: Int,
    private val families: List<LymTerm>, private val witness: LymTerm,
    private val locals: Map<String, Saved> = emptyMap(), private val facts: List<Saved> = emptyList(),
) {
    internal class Saved(val term: LymTerm, val depth: Int, val variable: GhostVariable? = null)
    val width: Int get() = variables.size + 1

    fun open(scope: LogicScope): LogicScope {
        for (variable in variables) {
            if (!scope.hasDeferredWitness(variable.name) || scope.ghostVariable(variable.name) !== variable) {
                throw LogicDiagnostic(span, "a loop witness '${variable.name}' is hidden by a local binding")
            }
        }
        var at = variables.bindWitnesses(scope.copy(ghostLoop = null))
        val args = variables.indices.reversed().map(::bound)
        val claims = families.map { it.weaken(at.bindings.size - depth).applied(args) }
        at = at.extend(null, ContractConjunction(claims).type, isGhost = true)
        val pieces = ContractConjunction(claims.map { it.weaken(1) })
        for (proof in pieces.open(bound(0))) at = at.withFact(proof)
        fun Saved.here() = term.weaken(scope.bindings.size - this.depth, under = width)
        for ((name, value) in locals) {
            if (!scope.hasDeferredWitness(name)) continue
            at = if (value.variable == null) at.withAlias(name, value.here(), isGhost = true)
            else at.withGhostVariable(value.variable, value.here())
        }
        for (proof in facts) at = at.withFact(proof.here())
        return at
    }

    fun save(scope: LogicScope, opened: LogicScope, after: LogicScope): LogicScope {
        check(after.bindings.size == opened.bindings.size)
        val current = scope.bindings.size
        var result = scope
        val additions = after.newGhostLocals(opened).associate { name ->
            val variable = after.ghostVariable(name)
            result = result.deferWitness(name, variable, span)
            name to Saved(checkNotNull(after.local(name)), current, variable)
        }
        val proofs = after.newGhostFacts(opened).map { Saved(it, current) }
        return result.copy(ghostLoop = GhostLoopFrame(variables, span, depth, families, witness, locals + additions, facts + proofs))
    }

    /** Eliminate the witness only into a proposition independent of its value. */
    fun close(opened: LogicScope, goal: LymTerm, proof: LymTerm): LymTerm {
        val outer = opened.bindings.size - width
        val continuation = opened.lambda(proof, outer)
        return LymTerm.App(LymTerm.App(witness.weaken(outer - depth), goal), continuation)
    }

    fun checkedFact(opened: LogicScope, goal: LymTerm, proof: LymTerm): Pair<LymTerm, LymTerm> {
        val outer = opened.bindings.size - width
        val independent = goal.withoutInnerBinders(width)
        return if (independent == null) opened.pi(goal, outer) to opened.lambda(proof, outer)
        else independent to close(opened, independent, proof)
    }
}
