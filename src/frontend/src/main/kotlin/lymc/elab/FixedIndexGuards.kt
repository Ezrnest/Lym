package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.prop
import lymc.core.sameStructure
import lymc.core.succ
import lymc.core.weaken
import lymc.elab.proof.Equality
import lymc.elab.proof.IndexGuard
import lymc.elab.proof.constructorGuard

/** Premises over the fresh indices and subject, each witnessed at the written application. */
internal class FixedIndexGuards(
    private val kernel: CoreTypeQueries,
    private val outer: CoreContext,
    private val written: List<LymTerm>,
    private val subject: LymTerm,
    private val visible: (LName) -> Boolean,
) {
    private val arity = written.size + 1

    fun build(scope: CoreContext, fixed: Set<Int> = emptySet()): List<IndexGuard> = buildList {
        var local = scope
        val dependent = mutableListOf<Int>()
        fun bind(guard: IndexGuard) {
            add(guard)
            local = local.extend(null, guard.type)
        }
        for ((i, original) in written.withIndex()) {
            val index = bound(written.size - i + size)
            // A repeated variable imposes equality between its two slots. An
            // independent variable must still range over every constructor.
            val endpoint = if (original is LymTerm.BVar && i !in fixed) {
                val prior = (0 until i).firstOrNull { written[it].sameStructure(original) } ?: continue
                bound(written.size - prior + size)
            } else original.weaken(arity + size)
            val carrier = kernel.infer(outer, original)
            val lifted = carrier.weaken(arity + size)
            val level = (kernel.whnf(outer, kernel.infer(outer, carrier)) as LymTerm.Sort).level
            val proof = CorePrelude.eqRefl(carrier, original, level)
            val actual = kernel.infer(local, index)
            val type = if (kernel.isTypeDefEq(local, actual, lifted) &&
                kernel.isTypeDefEq(local, kernel.infer(local, endpoint), lifted)) {
                CorePrelude.eqType(lifted, index, endpoint, level)
            } else {
                if (original !is LymTerm.BVar) dependent.add(i)
                dependentEquation(local, i, index, actual, endpoint, level, proof, this)
            }
            if (type != null) bind(IndexGuard(type, proof))
            else carrierEquations(local, index, actual, endpoint, level, proof, this)?.forEach(::bind)
        }
        // These predicates depend on the indices alone. Check them in that
        // telescope and only then put them after the transported equalities.
        for (i in dependent) {
            val index = bound(written.size - i)
            val guard = constructorGuard(kernel, outer, written[i], scope, index, visible) ?: continue
            kernel.checkTerm(scope, guard.type, prop())
            kernel.checkTerm(outer, guard.proof, guard.type.instantiateArguments(written + subject))
            add(guard.copy(type = guard.type.weaken(size)))
        }
    }

    /** The next index may have type Code<i> while its written endpoint has type
     * Code<on>. Move the endpoint back along the earlier guard i == on. Both
     * the general equation and its reflexive application must typecheck. */
    private fun dependentEquation(
        scope: CoreContext, position: Int, index: LymTerm, carrier: LymTerm, endpoint: LymTerm,
        level: CoreLevel, proof: LymTerm, earlier: List<IndexGuard>,
    ): LymTerm? {
        fun checked(candidate: LymTerm): LymTerm? = try {
            kernel.checkTerm(scope, candidate, carrier)
            val equation = CorePrelude.eqType(carrier, index, candidate, level)
            kernel.checkTerm(outer, proof, equation.instantiateArguments(written + subject + earlier.map { it.proof }))
            equation
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null) throw error
            null
        }

        checked(endpoint)?.let { return it }
        // A constructor may itself receive the earlier index as a parameter.
        // Rebase explicit arguments before attempting transport under a guard.
        val original = written[position]
        if (original !is LymTerm.BVar) {
            val prior = (0 until position).map { written[it] to bound(written.size - it + earlier.size) }
            val rebased = CoreOccurrenceSpecialization(prior, arity + earlier.size)(original)
            if (!rebased.sameStructure(endpoint)) checked(rebased)?.let { return it }
        }
        if (!visible(CorePrelude.EQ_REC)) return null
        val transports = mutableListOf<LymTerm>()
        var current = carrier
        for (slot in earlier.indices.reversed()) {
            val evidence = bound(earlier.lastIndex - slot)
            val equality = Equality.read(kernel.infer(scope, evidence)) ?: continue
            val family = current.abstractOccurrences(equality.left) ?: continue
            transports.add(equality.transport(evidence, LymTerm.Lam(equality.carrier, family),
                fromRight = true, resultLevel = level))
            current = family.instantiateArguments(listOf(equality.right))
        }
        if (transports.isEmpty()) return null
        return checked(transports.foldRight(endpoint) { move, value -> LymTerm.App(move, value) })
    }

    /** In Slot<i, j> the equality for j may itself use the proof for i.
     * Abstracting i alone would then leave that proof at the old endpoint.
     * Guard the whole carrier before transporting the written value. At the
     * original indices both guards must be witnessed by reflexivity. */
    private fun carrierEquations(
        scope: CoreContext, index: LymTerm, carrier: LymTerm, endpoint: LymTerm, level: CoreLevel,
        proof: LymTerm, earlier: List<IndexGuard>,
    ): List<IndexGuard>? {
        if (!visible(CorePrelude.EQ_REC)) return null
        val sort = LymTerm.Sort(level)
        val actual = kernel.infer(scope, endpoint)
        val path = Equality(sort, carrier, actual, level.succ())
        val guard = path.proposition()
        val inputs = written + subject + earlier.map { it.proof }
        val same = CorePrelude.eqRefl(sort, carrier.instantiateArguments(inputs), path.level)
        val move = path.copy(left = carrier.weaken(1), right = actual.weaken(1))
            .transport(bound(0), LymTerm.Lam(sort, bound(0)), fromRight = true, resultLevel = level)
        val value = LymTerm.App(move, endpoint.weaken(1))
        val comparison = CorePrelude.eqType(carrier.weaken(1), index.weaken(1), value, level)
        return try {
            kernel.checkTerm(scope, guard, prop())
            kernel.checkTerm(outer, same, guard.instantiateArguments(inputs))
            kernel.checkTerm(scope.extend(null, guard), comparison, prop())
            kernel.checkTerm(outer, proof, comparison.instantiateArguments(inputs + same))
            listOf(IndexGuard(guard, same), IndexGuard(comparison, proof))
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null) throw error
            null
        }
    }
}
