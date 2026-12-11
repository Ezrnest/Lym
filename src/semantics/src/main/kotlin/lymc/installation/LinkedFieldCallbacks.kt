package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.weaken
import lymc.signature.NominalFieldName
import lymc.signature.ParameterField
import lymc.sir.EffectCallbackType

internal val linkedCallbackFieldNormalAt = LName("lym.program.semantics.callable.LinkedCallbackFieldNormalAt")
internal val linkedCallbackFieldNormalIntro = LName("lym.program.semantics.callable.linkedCallbackFieldNormalIntro")
internal val withLinkedCallbackFieldNormal = LName("lym.program.semantics.callable.withLinkedCallbackFieldNormal")
internal val carryCallbackFieldAfterRead = LName("lym.program.semantics.callable.carryCallbackFieldAfterRead")
internal val carryCallbackFieldAfterSiblingWrite = LName("lym.program.semantics.callable.carryCallbackFieldAfterSiblingWrite")

/** A source parameter's field, specialized independently at each actual receiver. */
internal class CheckedFieldCallbackAdmission(
    val parameter: Int, val field: NominalFieldName, private val owner: CheckedNominalClass,
) {
    val layoutReferences: List<LName> get() = listOfNotNull(owner.addressAccessor.name, owner.layoutEvidence?.descriptor,
        owner.layoutEvidence?.theorem, owner.stable?.metadataAccessor?.name)
    val path: ParameterField get() = ParameterField(parameter, this.field)

    fun forParameter(index: Int): CheckedFieldCallbackAdmission = CheckedFieldCallbackAdmission(index, field, owner)

    fun at(kernel: LymKernel, scope: CoreContext, receiver: LymTerm, universe: CoreLevel): CallbackFieldPlace {
        val type = kernel.whnf(scope, kernel.infer(scope, receiver))
        val instance = CheckedNominalInstance.instantiate(kernel, scope, owner, type)
            ?: throw CoreKernelException("callback field '${field.spelling}' needs its actual checked receiver")
        val member = checkNotNull(owner.sourceField(field.spelling, owner))
        val placed = instance.objectShape(universe, separateFields = true).at(receiver)
        return CallbackFieldPlace(instance.specialize(member.type), placed.address, member.key, placed)
    }
}

internal data class CallbackFieldPlace(
    val type: LymTerm, val address: LymTerm, val key: LymTerm, val allocation: CompletionObjectPlace? = null,
) {
    fun map(transform: (LymTerm) -> LymTerm): CallbackFieldPlace =
        CallbackFieldPlace(transform(type), transform(address), transform(key), allocation?.map(transform))

    fun signature(
        kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, table: LymTerm, universe: CoreLevel,
    ): LinkedCallbackReceiptSignature {
        val callback = EffectCallbackType.shape(kernel.whnf(scope, type))
            ?: throw CoreKernelException("the actual field does not hold a checked callable type")
        return linkedCallbackNormalSignature(system, error, table, callback, universe)
    }

    fun receiptType(signature: LinkedCallbackReceiptSignature, state: LymTerm): LymTerm =
        applyConstant(linkedCallbackFieldNormalAt, signature.levels, signature.indices + listOf(address, key, state, checkNotNull(allocation).descriptor))
}

internal data class LinkedCallbackField(val place: CallbackFieldPlace, val signature: LinkedCallbackReceiptSignature) {
    fun weaken(count: Int): LinkedCallbackField = LinkedCallbackField(
        place.map { it.weaken(count) }, signature.weaken(count))
}

internal fun List<CheckedFieldCallbackAdmission>.at(
    kernel: LymKernel, scope: CoreContext, arguments: List<LymTerm>, system: LymTerm, error: LymTerm, table: LymTerm, universe: CoreLevel,
): List<LinkedCallbackField> = map { admission ->
    val place = admission.at(kernel, scope, arguments[admission.parameter], universe)
    LinkedCallbackField(place, place.signature(kernel, scope, system, error, table, universe))
}

internal fun EffectCallBinding.fieldCallbackNormalAdmissions(): List<CheckedFieldCallbackAdmission> = when (this) {
    is CheckedEffectProgram -> (normalExits as? CheckedEffectNormal.Linked)?.requirements?.fieldAdmissions.orEmpty()
    is ImportedEffectCall -> callbackFieldAdmissions
}
