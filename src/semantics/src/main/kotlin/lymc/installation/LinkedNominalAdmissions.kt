package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.succ
import lymc.core.weaken

private val semantics = LName("lym.program.semantics")
private val callable = semantics.child("callable")
internal val linkedWorkerNormalFromConditionAt = callable.child("linkedWorkerNormalFromConditionAt")
internal val linkedWorkerInvokeNormalAt = callable.child("linkedWorkerInvokeNormalAt")
private val linkedVirtualSlotNormalAt = callable.child("LinkedVirtualSlotNormalAt")
private val normalRunAt = semantics.child("NormalRunAt")
private val entryMachine = semantics.child("entryMachine")

internal val nominalNormalReferences = setOf(normalRunAt, entryMachine, linkedWorkerNormalFromConditionAt,
    linkedWorkerInvokeNormalAt, linkedVirtualSlotNormalAt, concatenateNormalRegistryGrowth, namedEffectHandle)

internal fun linkedNormalRunAt(
    system: LymTerm, error: LymTerm, result: LymTerm, table: LymTerm, program: LymTerm, before: LymTerm, universe: CoreLevel,
): LymTerm {
    val machine = applyConstant(entryMachine, listOf(universe), listOf(system, error, table))
    return applyConstant(normalRunAt, listOf(universe, universe.succ()), linkedNormalRegistryIndices(system, error, table, universe) +
        listOf(error, linkedNormalStateType(system, error, table, universe), machine, result, program, before))
}

/** A worker's or an invocation's admitted initial state and its checked nominal parameters. */
internal class LinkedNominalEntry(
    private val system: LymTerm, private val error: LymTerm, private val table: LymTerm, private val base: LymTerm,
    private val universe: CoreLevel, private val accessor: (LName) -> LName,
    val admissions: List<CheckedNominalAdmission>, private val arguments: List<LymTerm>,
    val callbackFields: List<LinkedCallbackField> = emptyList(),
) {
    val stateType: LymTerm = linkedNormalStateType(system, error, table, universe)
    private val registry = linkedNormalStateRegistry(system.weaken(1), error.weaken(1), table.weaken(1), bound(0), universe, accessor)
    private val growthType = linkedNormalRegistryGrowth(system.weaken(1), error.weaken(1), table.weaken(1), base.weaken(1), registry, universe)
    val binders: List<CoreBinding> = listOf(CoreBinding("before", stateType), CoreBinding("growth", growthType)) +
        admissions.mapIndexed { index, admission ->
            val call = admission.call
            val family = call.resultFamily(accessor)
            val address = admission.address(arguments[admission.parameter].weaken(2))
            val type = applyConstant(linkedVirtualSlotNormalAt, listOf(universe), listOf(system.weaken(2), error.weaken(2),
                family.domain, family, table.weaken(2), address, CorePrelude.textLiteral(call.slot.value), bound(1)))
            CoreBinding("slotNormal", type.weaken(index))
        } + callbackFields.mapIndexed { index, field ->
            val depth = 2 + admissions.size + index
            val reached = field.weaken(depth)
            CoreBinding("fieldCallbackNormal", reached.place.receiptType(reached.signature, bound(depth - 1)))
        }

    private val receiptCount = admissions.size + callbackFields.size
    val before: LymTerm get() = bound(receiptCount + 1)
    val growth: LymTerm get() = bound(receiptCount)
    val currentRegistry: LymTerm get() = registry.weaken(binders.size - 1)
    val receipts: List<LymTerm> get() = (receiptCount - 1 downTo 0).map(::bound)

    fun address(index: Int): LymTerm {
        val admission = admissions[index]
        return admission.address(arguments[admission.parameter].weaken(binders.size))
    }

    fun open(scope: CoreContext): CoreContext = binders.fold(scope) { at, binder -> at.extend(binder.nameHint, binder.type) }

    fun close(proof: LymTerm): LymTerm = binders.foldRight(proof) { binder, body ->
        LymTerm.Lam(binder.nameHint, binder.type, body)
    }

    fun type(result: LymTerm, computation: LymTerm): LymTerm {
        val added = binders.size
        val world = system.weaken(added)
        val failure = error.weaken(added)
        val code = table.weaken(added)
        val conclusion = linkedNormalRunAt(world, failure, result.weaken(added), code, computation.weaken(added), before, universe)
        return binders.foldRight(conclusion) { binder, type -> LymTerm.Pi(binder.nameHint, binder.type, type) }
    }
}

internal fun EffectCallBinding.nominalNormalAdmissions(): List<CheckedNominalAdmission> =
    publicNominalAdmissions.ifEmpty {
        ((this as? CheckedEffectProgram)?.normalExits as? CheckedEffectNormal.Linked)?.requirements?.nominalAdmissions.orEmpty()
    }

internal fun List<CheckedNominalAdmission>.completionAdmissions(): List<CheckedNominalAdmission> =
    filter { it.call.contract.guarantees.terminating }
