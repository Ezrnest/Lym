package lymc.translation

import lymc.installation.CheckedEffectTarget
import lymc.installation.CheckedEffectExecutionEntry
import lymc.installation.CheckedEffectInvocation
import lymc.installation.CheckedRuntimeVirtualMember
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeValueType
import lymc.installation.RuntimeVirtualSignature
import lymc.installation.nominalReferences
import lymc.mir.MirDataType
import lymc.mir.MirEffectType
import lymc.mir.MirNominalType
import lymc.mir.MirResultType
import lymc.mir.MirVirtualMemberKind
import lymc.mir.effectOperandType
import lymc.mir.instantiateTypeParameters
import lymc.mir.isEffectData

internal enum class EffectMirEntryKind { APPLICATION, LIBRARY }

internal fun CheckedEffectExecutionEntry.applicationEntryProblem(): String? = when {
    sourceInterface.callSignature.genericParameterCount != 0 -> "application entry needs a checked type instantiation"
    sourceInterface.arguments.requirements.isNotEmpty() -> "application entry needs a checked source call supplying its static preconditions"
    mayEscape -> "entry may let an exception escape"
    else -> null
}

internal fun RuntimeDataType?.toEffectData(): MirDataType? =
    this?.toMirType()?.takeIf(MirDataType::isEffectData)

internal const val effectDecisionTrueConstructor = "lym.logic.Decidable.isTrue"

internal fun RuntimeDataType?.toEffectDecisionData(): MirDataType? =
    toEffectData()?.takeIf { data ->
        val constructors = data.variant?.constructors
        data.classifier == "lym.logic.Decidable" && constructors != null &&
            constructors.all { it.fields.isEmpty() } &&
            constructors.map { it.name }.toSet() == setOf(effectDecisionTrueConstructor, "lym.logic.Decidable.isFalse")
    }

internal fun RuntimeValueType?.toEffectResult(useNominal: (RuntimeNominalType) -> Unit = {}): MirResultType? {
    val source = this ?: return null
    val type = source.toMirResultType().takeIf { it.effectOperandType() != null } ?: return null
    source.nominalReferences().forEach(useNominal)
    return type
}

internal fun CheckedEffectTarget.effectResultType(useNominal: (RuntimeNominalType) -> Unit = {}): MirResultType? =
    (nominalReturnType ?: runtimeReturnType()).toEffectResult(useNominal)

internal fun CheckedEffectTarget.effectParameterType(index: Int, useNominal: (RuntimeNominalType) -> Unit = {}): MirEffectType? {
    val nominal = nominalParameterOf(index)
    if (nominal != null) {
        return nominal.takeIf { it.referenceOnly || it.hasRuntimeStorage() }?.also(useNominal)
            ?.let { MirEffectType.Nominal(it.mirIdentity()) }
    }
    return runtimeParameterTypeOf(index).toEffectResult(useNominal)?.effectOperandType()
}

internal fun CheckedEffectInvocation.mirArgumentType(
    position: Int, parameter: MirEffectType, typeArguments: Map<Int, MirResultType>, useNominal: (RuntimeNominalType) -> Unit,
): MirEffectType? {
    if (parameter !is MirEffectType.Nominal || !parameter.nominal.hasOpenArguments) {
        return parameter.instantiateTypeParameters(typeArguments)
    }
    val actual = nominalArguments[position] ?: return null
    useNominal(actual)
    return MirEffectType.Nominal(actual.mirIdentity())
}

internal fun CheckedEffectInvocation.mirResultType(
    result: MirResultType, typeArguments: Map<Int, MirResultType>, useNominal: (RuntimeNominalType) -> Unit,
): MirResultType? =
    if (result is MirNominalType && result.hasOpenArguments) nominalResult.toEffectResult(useNominal)
    else result.instantiateTypeParameters(typeArguments)

internal fun RuntimeVirtualSignature.mirParameters(
    useNominal: (RuntimeNominalType) -> Unit, reject: (String) -> Nothing,
): List<MirEffectType> = argumentTypes.indices.map { index ->
    val type = runtimeArgumentTypeOf(index).toEffectResult(useNominal)?.effectOperandType()
    type ?: reject("unsupported virtual parameter ${index + 1}")
}

internal fun CheckedRuntimeVirtualMember.mirVirtualKind(): MirVirtualMemberKind = when {
    kind.overrides && kind.canBeOverridden -> MirVirtualMemberKind.OPEN_OVERRIDE
    kind.overrides -> MirVirtualMemberKind.OVERRIDE
    kind.canBeOverridden -> MirVirtualMemberKind.OPEN
    else -> error("a final declaration has no virtual slot")
}
