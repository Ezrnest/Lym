package lymc.translation

import lymc.installation.RuntimeArray
import lymc.installation.RuntimeCallable
import lymc.installation.RuntimeConstructorShape
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeErasedType
import lymc.installation.RuntimeIndexedArray
import lymc.installation.RuntimeIndexedRecursor
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeParentArgument
import lymc.installation.RuntimeRecord
import lymc.installation.RuntimeTypeParameter
import lymc.installation.RuntimeValueType
import lymc.installation.RuntimeVariant
import lymc.installation.RuntimeVariantField
import lymc.installation.nominalReferences
import lymc.mir.MirArray
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirErasedType
import lymc.mir.MirEffectField
import lymc.mir.MirEffectType
import lymc.mir.MirExceptionMessage
import lymc.mir.MirNominalOrigin
import lymc.mir.MirNominalType
import lymc.mir.MirRecord
import lymc.mir.MirResultType
import lymc.mir.MirStableField
import lymc.mir.MirTypeParameter
import lymc.mir.MirValueType
import lymc.mir.MirVariant
import lymc.mir.MirVariantConstructor
import lymc.mir.MirVariantField
import lymc.mir.VariantCases
import lymc.mir.builtinExceptionOf
import lymc.mir.toEffectValue

/** Share the declared type representation between erasure and its independent checker. */
internal fun RuntimeValueType.toMirType(): MirValueType = when (this) {
    is RuntimeCallable -> toMirType()
    is RuntimeDataType -> toMirType()
    is RuntimeTypeParameter -> MirTypeParameter(index)
    RuntimeErasedType -> MirErasedType
    is RuntimeNominalType -> throw IllegalArgumentException("nominal references need their checked runtime layout")
}

/** Ordinary signatures use the same nominal identity as effect-region values. */
internal fun RuntimeValueType.toMirResultType(): MirResultType = when (this) {
    is RuntimeNominalType -> mirIdentity()
    else -> toMirType()
}

internal fun Map<Int, RuntimeValueType>.toMirTypeArguments(
    useNominal: (RuntimeNominalType) -> Unit = {},
): Map<Int, MirResultType> {
    if (isEmpty()) return emptyMap()
    return mapValues { (_, type) ->
        type.nominalReferences().forEach(useNominal)
        type.toMirResultType()
    }
}

internal fun Map<RuntimeNominalType, RuntimeNominalType>.toMirNominalInstantiations(
    useNominal: (RuntimeNominalType) -> Unit,
): Map<MirNominalType, MirNominalType> = entries.associate { (authored, actual) ->
    useNominal(actual)
    authored.mirIdentity() to actual.mirIdentity()
}

internal fun RuntimeIndexedRecursor.mirTypeArguments(): Map<Int, MirTypeParameter> =
    typeBinders.associateWith(::MirTypeParameter)

internal fun RuntimeCallable.toMirType(): MirCallable =
    MirCallable(parameter?.toMirResultType(), result.toMirResultType(), effectApplications)

internal fun RuntimeConstructorShape.toMirConstructor(): MirConstructor = MirConstructor(name.value, fields.map { it.type.toMirResultType() })

internal fun RuntimeDataType.toMirType(): MirDataType = MirDataType(
    name.value,
    when (val shape = shape) {
        is RuntimeRecord -> MirRecord(
            MirConstructor(shape.constructor.value, shape.fields.map { it.type.toMirResultType() }),
            shape.storageTypes?.map { it.toMirType() },
        )
        is RuntimeArray -> MirArray(shape.element.toMirResultType())
        is RuntimeIndexedArray -> MirArray(shape.element.toMirResultType(), mutable = true)
        is RuntimeVariant -> MirVariant(VariantCases(shape.constructors, shape.companions.mapKeys { it.key.value }).map { constructor ->
            MirVariantConstructor(constructor.name.value, constructor.fields.map { field ->
                when (field) {
                    is RuntimeVariantField.Stored -> MirVariantField.Stored(field.type.toMirResultType(), field.familyParameter)
                    is RuntimeVariantField.Self -> MirVariantField.Self
                    is RuntimeVariantField.Peer -> MirVariantField.Peer(field.family.value)
                }
            })
        }, opaque = shape.opaque, specialized = shape.specialized)
        null -> null
    },
)

internal fun RuntimeNominalType.mirIdentity(): MirNominalType =
    MirNominalType(name.value, specialization, typeArguments.map(RuntimeValueType::toMirResultType), hasOpenErasedArguments)

internal fun RuntimeNominalType.mirFieldType(slot: Int): MirEffectType? = fieldType(slot).toMirStorageType()

internal fun RuntimeValueType?.toMirStorageType(): MirEffectType? = when (this) {
    is RuntimeNominalType -> MirEffectType.Nominal(mirIdentity())
    is RuntimeDataType -> toEffectData()?.let { MirEffectType.Data(it) }
    is RuntimeCallable -> toMirType().toEffectValue()
    is RuntimeTypeParameter -> MirEffectType.TypeParameter(MirTypeParameter(index))
    RuntimeErasedType, null -> null
}

internal fun RuntimeNominalType.mirStableFields(): List<MirStableField>? {
    // The host exception class already provides the builtin message field.
    if (builtinExceptionOf(name.value) != null) return emptyList()
    return declaration.stable?.fields.orEmpty().mapIndexedNotNull { slot, field ->
        if (field.storageOwner != name) return@mapIndexedNotNull null
        val argument = declaration.stableArguments.getOrNull(field.storageSlot) ?: return null
        if (argumentTypes[argument] != stableFieldTypes[slot]) return null
        val storage = stableFieldType(slot).toMirStorageType() ?: return null
        MirStableField(field.spelling, storage, argument)
    }
}

internal fun RuntimeNominalType.mirPrimaryFields(): List<MirEffectField>? = fieldNames.mapIndexed { slot, name ->
    val type = mirFieldType(slot) ?: return null
    MirEffectField(mirIdentity(), name, type, guardSlot(slot))
}

internal fun RuntimeNominalType.referencedNominalTypes(): List<RuntimeNominalType> = buildList {
    parent?.let(::add)
    genericVirtualDeclaration?.takeUnless { it === this@referencedNominalTypes }?.let(::add)
    argumentTypes.indices.forEach { addAll(argumentType(it)?.nominalReferences().orEmpty()) }
    if (referenceOnly) fieldTypes.indices.forEach { addAll(fieldType(it)?.nominalReferences().orEmpty()) }
}

internal fun RuntimeNominalType.mirConstructorTypes(): List<MirEffectType>? =
    argumentTypes.indices.map { argumentType(it).toMirStorageType() ?: return null }

internal fun RuntimeNominalType.mirExceptionMessage(): MirExceptionMessage? {
    val builtin = builtinExceptionOf(name.value) ?: return null
    val messageSlot = if (builtin.parent == null) {
        val message = declaration.stable?.fields?.singleOrNull()
        require(message != null && message.spelling == "message" && message.storageOwner == name &&
            message.storageSlot == builtin.messageFieldSlot) {
            "builtin exception '$name' needs its declared message projection"
        }
        declaration.stableArguments.singleOrNull()
    } else {
        (parentConstructor?.singleOrNull() as? RuntimeParentArgument.Parameter)?.slot
    }
    require(isException && messageSlot == 0 && mirConstructorTypes() == listOf(MirEffectType.Data(MirBuiltinScalars.textType))) {
        "builtin exception '${name}' needs a checked String message in its first constructor argument"
    }
    return MirExceptionMessage.Argument(messageSlot)
}

/** Use the installed primary fields and the checked constructor of an inherited layout. */
internal fun RuntimeNominalType.hasRuntimeStorage(): Boolean =
    !referenceOnly && (parent == null || importedConstructor || parentConstructor != null)

internal fun RuntimeNominalType.mirOrigin(): MirNominalOrigin = when {
    referenceOnly -> MirNominalOrigin.IMPORTED_REFERENCE
    declaration.opaqueConstructor != null -> MirNominalOrigin.PROVIDER_STORAGE
    else -> MirNominalOrigin.STRUCTURAL
}
