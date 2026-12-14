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

/** Completion and access induction use the same order, packet projection and
 * entry witness. The packet may include dependent arguments and proofs. */
internal class WorkerInduction private constructor(
    val level: CoreLevel, val parameters: List<LymTerm>, val witness: LymTerm,
) {
    companion object {
        fun forWorker(
            sir: SirEffectFunction, domain: LymTerm, unpacked: List<LymTerm>, actual: List<LymTerm>,
        ): WorkerInduction {
            val measure = checkNotNull(sir.measure)
            val index = LymTerm.Lam(domain, measure.at(unpacked))
            return when (measure) {
                is EffectMeasure.Natural -> WorkerInduction(level(0),
                    listOf(LymTerm.Const(CorePrelude.NAT), LymTerm.Const(EffectLoopOperands.less), index),
                    LymTerm.App(LymTerm.Const(naturalAccessibility), measure.at(actual)))
                is EffectMeasure.Relational -> {
                    val carrier = measure.carrier(sir)
                    WorkerInduction(carrier.universe, listOf(carrier.type, measure.relation, index),
                        measure.witness.instantiateArguments(actual))
                }
            }
        }
    }
}
