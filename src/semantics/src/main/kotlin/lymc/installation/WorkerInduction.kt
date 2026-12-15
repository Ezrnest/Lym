package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.dataUniverse
import lymc.core.firstUniverseParameterOutside
import lymc.core.instantiateArguments
import lymc.core.isTypeBinding
import lymc.core.level
import lymc.core.normalize
import lymc.core.prop
import lymc.core.withoutInnerBinders
import lymc.signature.preludeName
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectMeasure
import lymc.sir.EffectRecursionOrder
import lymc.sir.SirEffectFunction

private val accessibilityTree = LName("lym.logic.wellfounded.AccessibilityTree")
internal val naturalAccessibility = preludeName("lym.math.nat.recursion.natAccessibility")

private class Carrier(val type: LymTerm, val universe: CoreLevel)

private fun EffectMeasure.Relational.carrier(sir: SirEffectFunction): Carrier {
    if (sir.arguments.typeParameters.isNotEmpty() || sir.universeParameters.isNotEmpty()) {
        throw CoreKernelException("a relational effect worker must be monomorphic")
    }
    val type = sir.parameterTypes.getOrNull(parameter)?.withoutInnerBinders(parameter)
        ?: throw CoreKernelException("recursive relation needs a fixed value parameter type")
    val universe = sir.arguments.parameterSorts[parameter].normalize().dataUniverse()
        ?: throw CoreKernelException("recursive relation needs a data parameter")
    return Carrier(type, universe)
}

/** Recheck even a worker with no recursive edges. Nothing in the source
 * elaborator or the recorded completion proof authenticates this witness. */
internal fun checkWorkerMeasure(
    kernel: LymKernel, scope: CoreContext, sir: SirEffectFunction, arguments: List<LymTerm>,
) {
    fun inScope(term: LymTerm, count: Int) {
        if (term.maxLooseBVarIndex >= count || term.firstUniverseParameterOutside(sir.universeParameters) != null) {
            throw CoreKernelException("recursive measure uses a binder outside its authored telescope")
        }
    }
    when (val measure = sir.measure) {
        null -> Unit
        is EffectMeasure.Natural -> {
            inScope(measure.term, arguments.size)
            kernel.checkTerm(scope, measure.at(arguments), LymTerm.Const(CorePrelude.NAT))
        }
        is EffectMeasure.Relational -> {
            val carrier = measure.carrier(sir)
            if (kernel.isTypeBinding(scope, carrier.type)) throw CoreKernelException("recursive relation needs a data parameter")
            inScope(measure.relation, 0)
            inScope(measure.witness, arguments.size)
            kernel.checkTerm(scope, measure.relation, LymTerm.Pi(carrier.type, LymTerm.Pi(carrier.type, prop())))
            val tree = applyConstant(accessibilityTree, listOf(carrier.universe),
                listOf(carrier.type, measure.relation, measure.at(arguments)))
            kernel.checkTerm(scope, measure.witness.instantiateArguments(arguments), tree)
        }
    }
}

/** A single well-founded order for the workers in a proof. A natural-number
 * group refines its measure with the registration phase. A declared relation
 * uses the selected argument directly, so every edge needs a strict proof. */
internal class WorkerInduction private constructor(
    val type: LymTerm, val level: CoreLevel, val relation: LymTerm, private val phases: EffectRecursionOrder?,
) {
    val parameters = listOf(type, relation)

    fun tree(index: LymTerm) = applyConstant(accessibilityTree, listOf(level), parameters + index)

    private fun index(sir: SirEffectFunction, values: List<LymTerm>): LymTerm {
        val raw = checkNotNull(sir.measure).at(values)
        return phases?.rank(sir.name, raw) ?: raw
    }

    fun projection(sir: SirEffectFunction, domain: LymTerm, unpacked: List<LymTerm>) =
        LymTerm.Lam(domain, index(sir, unpacked))

    fun witness(sir: SirEffectFunction, actual: List<LymTerm>): LymTerm = when (val measure = checkNotNull(sir.measure)) {
        is EffectMeasure.Natural -> LymTerm.App(LymTerm.Const(naturalAccessibility), index(sir, actual))
        is EffectMeasure.Relational -> measure.witness.instantiateArguments(actual)
    }

    fun decrease(caller: LName, callee: LName, descent: CheckedRecursiveDescent): LymTerm =
        phases?.rankProof(caller, callee, descent.child, descent.parent, descent.proof) ?: descent.proof

    companion object {
        fun forWorker(sir: SirEffectFunction, group: List<LName> = emptyList()): WorkerInduction =
            when (val measure = checkNotNull(sir.measure)) {
                is EffectMeasure.Natural -> WorkerInduction(LymTerm.Const(CorePrelude.NAT), level(0),
                    LymTerm.Const(EffectLoopOperands.less), if (group.isEmpty()) null else EffectRecursionOrder(group))
                is EffectMeasure.Relational -> {
                    val carrier = measure.carrier(sir)
                    WorkerInduction(carrier.type, carrier.universe, measure.relation, null)
                }
            }
    }
}
