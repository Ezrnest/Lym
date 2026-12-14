package lymc.sir

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.level
import lymc.core.succ
import lymc.core.weaken

data class PartialLoopWorkerCandidate(val ordinal: Int, val iteration: LymTerm)

/** The Core encoding of an ordered vector of carried values and a decreasing iteration. */
object EffectLoopOperands {
    val measuredComputation = LName("lym.program.loop.measuredComputation")
    val less = LName("lym.math.nat.order.Lt")

    fun decreasing(state: LymTerm, measure: LymTerm, current: LymTerm): LymTerm {
        val rank = measure.weaken(1)
        val nextMeasure = LymTerm.App(rank, bound(0))
        val currentMeasure = LymTerm.App(rank, current.weaken(1))
        return LymTerm.Lam(state, apply(LymTerm.Const(less), nextMeasure, currentMeasure))
    }

    fun stepType(state: LymTerm, restriction: LymTerm, result: LymTerm, universe: CoreLevel): LymTerm =
        EffectRegionResult(EffectValueRefinement(state, restriction, universe.succ()).type, result, workUniverse = universe).type

    private fun apply(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)
}

/** A measured step descends on a state already refined by its invariant. */
class EffectLoopBack(
    val data: LymTerm, val invariant: LymTerm? = null, val decrease: LymTerm? = null,
    private val workUniverse: CoreLevel = level(0),
) {
    val requiresProof: Boolean get() = invariant != null || decrease != null
    val invariantState = invariant?.let { EffectValueRefinement(data, it) }
    val decreasingState = decrease?.let { EffectValueRefinement(invariantState?.type ?: data, it, workUniverse.succ()) }
    val type: LymTerm get() = decreasingState?.type ?: invariantState?.type ?: data

    fun goal(value: LymTerm): LymTerm = when {
        invariant != null && decrease != null -> conjunction(and, value)
        invariant != null -> LymTerm.App(invariant, value)
        else -> decreaseGoal(value, null)
    }

    fun decreaseGoal(value: LymTerm, preserved: LymTerm?): LymTerm {
        val next = invariantState?.pack(value, checkNotNull(preserved)) ?: value
        return LymTerm.App(checkNotNull(decrease), next)
    }

    fun proof(value: LymTerm, preserved: LymTerm?, decreased: LymTerm?): LymTerm? = when {
        invariant != null && decrease != null -> {
            // The rank may use this proposition as a static precondition. Proof irrelevance lets
            // the checked decrease hold with any witness of the same proposition.
            val decreasing = LymTerm.Lam(LymTerm.App(invariant, value), checkNotNull(decreased).weaken(1))
            conjunction(and.child("intro"), value, checkNotNull(preserved), decreasing)
        }
        else -> preserved ?: decreased
    }

    fun invariantProof(value: LymTerm, proof: LymTerm): LymTerm =
        if (decrease == null) proof else conjunction(and.child("left"), value, proof)

    fun decreaseProof(value: LymTerm, proof: LymTerm): LymTerm =
        if (invariant == null) proof else LymTerm.App(conjunction(and.child("right"), value, proof), invariantProof(value, proof))

    fun pack(value: LymTerm, proof: LymTerm): LymTerm {
        val preserved = invariantState?.pack(value, invariantProof(value, proof)) ?: value
        return decreasingState?.pack(preserved, decreaseProof(value, proof)) ?: preserved
    }

    fun atUniverse(universe: CoreLevel): EffectLoopBack =
        if (universe == workUniverse || decrease == null) this else EffectLoopBack(data, invariant, decrease, universe)

    fun weaken(count: Int): EffectLoopBack =
        EffectLoopBack(data.weaken(count), invariant?.weaken(count), decrease?.weaken(count), workUniverse)

    private fun conjunction(name: LName, value: LymTerm, vararg proofs: LymTerm): LymTerm {
        val left = LymTerm.App(checkNotNull(invariant), value)
        val right = LymTerm.Pi(left, weaken(1).decreaseGoal(value.weaken(1), bound(0)))
        return proofs.fold(LymTerm.App(LymTerm.App(LymTerm.Const(name), left), right) as LymTerm, LymTerm::App)
    }

    private companion object {
        val and = LName("lym.logic.And")
    }
}

/** Specialize the invariant to the loop activation's fixed values. */
fun SirLoopRefinement.lexicalState(
    carried: List<LymTerm>, frozenValues: List<LymTerm>, accessor: (LName) -> LName,
): EffectValueRefinement {
    require(frozenValues.size == frozen.size)
    val raw = EffectCallOperands.argumentType(carried)
    val values = EffectCallOperands.unpack(carried.map { it.weaken(1) }, bound(0), accessor)
    val body = proposition.instantiateArguments(frozenValues.map { it.weaken(1) } + values)
    return EffectValueRefinement(raw, LymTerm.Lam(raw, body))
}

/** An outlined worker takes fixed captures and state indexed by those captures. */
class EffectPartialLoopOperands internal constructor(
    private val signature: SirPartialLoopSignature,
    /** Templates under source parameters and fixed captures, never under earlier state fields. */
    private val carried: List<LymTerm>,
    private val refinement: SirLoopRefinement?,
    private val accessor: (LName) -> LName,
    private val ambient: List<LymTerm>,
) {
    private val scopeSize = 1 + (ambient.maxOfOrNull { it.maxLooseBVarIndex } ?: -1)
    val captureLayout = EffectLoopArguments(signature.captureDomains(ambient), scopeSize)
    private val frozenIndices = refinement?.frozen.orEmpty().map { frozen ->
        signature.captures.indexOf(frozen.local).also { require(it >= 0) }
    }
    private val indexed = carried.any { it.maxLooseBVarIndex >= 0 }
    private val parameters = ambient.drop(EffectCore.ambientBinders)
    val stateDomains: List<LymTerm> get() = carried.mapIndexed { slot, type ->
        type.instantiateArgumentsUnder(parameters, signature.captures.size).weaken(slot)
    }
    val argumentLayout = EffectLoopArguments(listOf(captureLayout.type,
        stateType(if (indexed || frozenIndices.isNotEmpty()) captureLayout.unpack(bound(0), accessor, addedBinders = 1)
            else emptyList(), addedBinders = 1)), scopeSize)
    val argumentType: LymTerm get() = argumentLayout.type
    val resultFamily = LymTerm.Lam(argumentType, resultAt(bound(0), addedBinders = 1))

    fun inAmbient(values: List<LymTerm>): EffectPartialLoopOperands =
        EffectPartialLoopOperands(signature, carried, refinement, accessor, values)

    fun weaken(count: Int): EffectPartialLoopOperands = if (count == 0 || scopeSize == 0) this else
        inAmbient(ambient.map { it.weaken(count) })

    private fun inputs(captures: List<LymTerm>, addedBinders: Int): List<LymTerm> =
        if (parameters.isEmpty()) captures else parameters.map { it.weaken(addedBinders) } + captures

    fun carriedAt(captures: List<LymTerm>, addedBinders: Int = 0): List<LymTerm> =
        if (!indexed) carried else carried.map { it.instantiateArguments(inputs(captures, addedBinders)) }

    fun stateRefinement(captures: List<LymTerm>, addedBinders: Int = 0): EffectValueRefinement? =
        refinement?.lexicalState(carriedAt(captures, addedBinders), frozenIndices.map(captures::get), accessor)

    fun stateType(captures: List<LymTerm>, addedBinders: Int = 0): LymTerm =
        stateRefinement(captures, addedBinders)?.type ?: EffectCallOperands.argumentType(carriedAt(captures, addedBinders))

    fun pack(captures: List<LymTerm>, state: LymTerm): LymTerm =
        argumentLayout.pack(listOf(captureLayout.pack(captures), state))

    fun captures(packed: LymTerm, addedBinders: Int = 0): List<LymTerm> =
        captureLayout.unpack(argumentLayout.unpack(packed, accessor, addedBinders).first(), accessor, addedBinders)

    fun unpack(packed: LymTerm): Pair<List<LymTerm>, LymTerm> {
        val (fixed, state) = argumentLayout.unpack(packed, accessor)
        return captureLayout.unpack(fixed, accessor) to state
    }

    fun repack(packed: LymTerm, nextState: LymTerm): LymTerm =
        argumentLayout.pack(listOf(argumentLayout.unpack(packed, accessor).first(), nextState))

    fun resultAt(packed: LymTerm, addedBinders: Int = 0): LymTerm =
        if (signature.actionType.maxLooseBVarIndex < 0) signature.actionType
        else signature.actionType.instantiateArguments(inputs(captures(packed, addedBinders), addedBinders))
}
