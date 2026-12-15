package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.frontend.SourceSpan
import lymc.sir.EffectValueRefinement

/**
 * Close the successful call's telescope over its already evaluated arguments. For
 * p : P, q : Q(p), and R(p, q, result), the returned evidence proves
 * P, (p : P) -> Q(p), and (p : P, q : Q(p)) -> R(p, q, result).
 * Proof irrelevance lets each function return its checked witness. On the outside
 * apply it to the recovered earlier witnesses. No decision-local variable escapes.
 */
internal class GuardedCallFacts(
    kernel: CoreTypeQueries, outer: LogicScope, head: LymTerm.Const, inputs: List<LymTerm>,
    private val count: Int, private val hasPost: Boolean,
) {
    private val depth = outer.bindings.size
    private val clauses: List<Clause>
    private val refinement: EffectValueRefinement

    init {
        var type = kernel.infer(outer.context, inputs.fold<LymTerm, LymTerm>(head, LymTerm::App))
        val parameters = List(count) {
            val binder = type as LymTerm.Pi
            type = binder.codomain
            binder.domain
        }
        // The installer checks the public certificate's final let against the worker.
        val post = if (hasPost) type as LymTerm.Let else null
        val data = checkNotNull((post?.type ?: type).withoutInnerBinders(count))
        val sort = kernel.whnf(outer.context, kernel.infer(outer.context, data)) as LymTerm.Sort
        clauses = buildList {
            for ((i, domain) in parameters.withIndex()) {
                add(Clause(parameters, i, domain.weaken(1, under = i)))
            }
            if (post != null) {
                val predicate = LymTerm.Lam(post.type, post.body).weaken(1, under = count)
                add(Clause(parameters, count, LymTerm.App(predicate, bound(count))))
            }
        }
        val goal = ContractConjunction(clauses.map(Clause::goal)).type
        refinement = EffectValueRefinement(data, LymTerm.Lam(data, goal), sort.level)
    }

    /** The goal is under the result binder. Keep the earlier premises only for dependent clauses. */
    private class Clause(parameters: List<LymTerm>, count: Int, dependent: LymTerm) {
        private val closed = dependent.withoutInnerBinders(count)
        private val prefix = if (closed == null) parameters.take(count) else emptyList()
        val goal = closed ?: prefix.indices.reversed().fold(dependent) { body, i ->
            LymTerm.Pi(prefix[i].weaken(1, under = i), body)
        }

        fun introduce(witness: LymTerm, added: Int): LymTerm =
            prefix.indices.reversed().fold(witness.weaken(prefix.size)) { body, i ->
                LymTerm.Lam(prefix[i].weaken(added, under = i), body)
            }

        fun use(proof: LymTerm, earlier: List<LymTerm>): LymTerm =
            prefix.indices.fold(proof) { term, i -> LymTerm.App(term, earlier[i]) }
    }

    private fun facts(value: LymTerm, added: Int) = ContractConjunction(clauses.map {
        it.goal.instantiateArguments(listOf(value), addedBinders = added)
    })

    fun pack(
        value: PureValue, premises: List<LymTerm>, scope: () -> LogicScope,
        guard: ProgramGuardEvaluation<PureValue>, span: SourceSpan,
    ): PureValue {
        val before = scope().bindings.size
        val stored = guard.retain(value, refinement.data.weaken(before - depth), span)
        val current = scope().bindings.size
        val witnesses = clauses.mapIndexed { i, clause ->
            val proof = if (i < count) premises[i] else checkNotNull(value.postconditionProof)
            clause.introduce(proof.weaken(current - before), current - depth)
        }
        return packRefinement(refinement.weaken(current - depth), stored,
            facts(stored.term, current - depth).introduce(witnesses))
    }

    fun open(
        packet: PureValue, scope: LogicScope, accessor: (LName) -> LName, remember: (LymTerm) -> Unit,
    ): PureValue {
        val added = scope.bindings.size - depth
        val outside = refinement.weaken(added)
        val result = outside.projectValue(packet, accessor)
        val proofs = facts(result.term, added).open(outside.property(packet.term, accessor))
        val recovered = buildList {
            for ((i, clause) in clauses.withIndex()) add(clause.use(proofs[i], this))
        }
        recovered.take(count).forEach(remember)
        return if (!hasPost) result else result.copy(postconditionProof = recovered.last())
    }
}
