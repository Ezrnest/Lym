package lymc.backend.jvm.ir

import lymc.intrinsic.FixedWidthInteger
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirDataType
import lymc.mir.MirErasedType
import lymc.mir.MirEffectField
import lymc.mir.MirEffectType
import lymc.mir.MirNominalType
import lymc.mir.MirTypeParameter
import lymc.mir.MirValueType
import lymc.mir.MirVariantField

private val fixedWidthKindsByClassifier = FixedWidthInteger.entries.associateBy { it.mirType.classifier }

/** Check value layouts that use the standard JVM scalar representations. */
internal fun JvmTargetConfig.canonicalValueLayout(type: MirValueType): JvmDataLayout =
    canonicalValueLayout(type, emptyMap())

internal fun JvmTargetConfig.canonicalValueLayout(type: MirValueType, classSlots: Map<MirNominalType, Int>): JvmDataLayout =
    checkLayout(type, { child -> canonicalValueLayout(child, classSlots) }, classSlots) { scalar, layout ->
        require(layout == canonicalJvmScalarLayouts[scalar]) {
            "JVM scalar layout does not match the checked constructors of '${scalar.classifier}'"
        }
    }

internal fun JvmTargetConfig.erasedArrayFieldLayout(
    field: MirEffectField, classSlots: Map<MirNominalType, Int>,
): JvmDataLayout.ErasedArray? = canonicalValueLayout((field.type as MirEffectType.Data).type, classSlots) as? JvmDataLayout.ErasedArray

/** Check a requested carrier against its MIR type, using scalar evidence from the calling verifier. */
internal fun JvmTargetConfig.checkLayout(
    type: MirValueType,
    checkChild: (MirValueType) -> JvmDataLayout,
    classSlots: Map<MirNominalType, Int>,
    checkScalar: (MirDataType, JvmDataLayout) -> Unit,
): JvmDataLayout {
    if (type is MirTypeParameter) return JvmDataLayout.ErasedData
    if (type == MirErasedType) return JvmDataLayout.UnitData
    if (type is MirCallable) {
        return JvmDataLayout.Function(type.jvmCallableType(classSlots, checkChild))
    }
    type as MirDataType
    val layout = layoutOf(type, classSlots)
    type.array?.let { array ->
        require(layout == array.jvmLayout(array.element.jvmType(classSlots, checkChild))) {
            "JVM array layout changes the checked element representation of '${type.classifier}'"
        }
        return layout
    }
    if (type.classifier == MirBuiltinScalars.sizeType.classifier) {
        require(layout == JvmDataLayout.NativeSize) { "Size needs the native JVM capacity check" }
    }
    fixedWidthKindsByClassifier[type.classifier]?.let { kind ->
        require(layout is JvmDataLayout.FixedWidthData && layout.kind == kind) {
            "${type.classifier} needs its native JVM fixed-width layout"
        }
    }
    if (type.classifier == MirBuiltinScalars.textType.classifier) {
        require(layout is JvmDataLayout.NativeText) { "String needs the native JVM UTF-16 layout" }
    }
    if (type.classifier == MirBuiltinScalars.float64Type.classifier) {
        require(layout == JvmDataLayout.Float64Data) { "Float64 needs the native JVM double layout" }
    }
    if (type.classifier == canonicalJvmDecidableType.classifier) {
        require(type == canonicalJvmDecidableType && layout == canonicalJvmDecidableLayout) {
            "JVM Decidable layout does not match the checked proof-erased constructor roles"
        }
        return layout
    }
    when (layout) {
        JvmDataLayout.NativeSize -> {
            require(type == MirBuiltinScalars.sizeType &&
                checkChild(MirBuiltinScalars.naturalType) is JvmDataLayout.NaturalData) {
                "native Size layout does not match the checked record"
            }
        }
        is JvmDataLayout.FixedWidthData -> {
            val payload = layout.kind.mirExactType
            require(type == layout.kind.mirType && checkChild(payload) == canonicalJvmScalarLayouts.getValue(payload)) {
                "JVM fixed-width layout does not match the checked constructor and payload of '${type.classifier}'"
            }
        }
        is JvmDataLayout.NativeText -> {
            val units = type.record?.fields?.singleOrNull()
            require(type == MirBuiltinScalars.textType && units is MirValueType && checkChild(units).type == layout.units &&
                layout.units.constructors.getOrNull(layout.nilTag)?.name == MirBuiltinScalars.listNilConstructor &&
                layout.units.constructors.getOrNull(layout.consTag)?.name == MirBuiltinScalars.listConsConstructor) {
                "JVM String layout does not match the checked UTF-16 record and code unit list"
            }
        }
        is JvmDataLayout.Record -> {
            val record = requireNotNull(type.record) {
                "JVM record layout needs a checked record type for '${type.classifier}'"
            }
            val fields = record.fields.map { it.jvmType(classSlots, checkChild) }
            require(layout.fields == fields) {
                "JVM record layout changes the checked fields of '${type.classifier}'"
            }
            val storage = record.storageTypes?.map { checkChild(it).type.recordStorage() } ?: fields.map { it.recordStorage() }
            require(layout.storageFields == storage) {
                "JVM record layout changes the declared field storage of '${type.classifier}'"
            }
        }
        is JvmDataLayout.ArrayData, is JvmDataLayout.ErasedArray ->
            throw IllegalArgumentException("JVM array layout needs a checked array type for '${type.classifier}'")
        is JvmDataLayout.Variant -> {
            val variant = requireNotNull(type.variant) { "JVM variant layout needs a checked variant type" }
            val constructors = variant.cases.map { constructor ->
                JvmVariantConstructor(constructor.name, constructor.fields.map { field ->
                    when (field) {
                        is MirVariantField.Stored -> JvmVariantField.Stored(
                            field.type.jvmType(classSlots, checkChild), erasedByFamily = field.familyParameter != null)
                        MirVariantField.Self -> JvmVariantField.Self
                        is MirVariantField.Peer -> JvmVariantField.Peer(field.classifier)
                    }
                })
            }
            require(layout.type.classifier == type.classifier && layout.type.cases == constructors &&
                layout.type.specialized == variant.specialized) {
                "JVM variant layout changes a constructor or field of '${type.classifier}'"
            }
        }
        JvmDataLayout.UnitData -> {
            require(type == MirBuiltinScalars.unitType) { "JVM Unit layout needs the checked Unit type" }
            checkScalar(type, layout)
        }
        is JvmDataLayout.IntegerData -> {
            require(type == MirBuiltinScalars.integerType && layout == canonicalJvmScalarLayouts.getValue(type) &&
                checkChild(MirBuiltinScalars.naturalType) == canonicalJvmScalarLayouts.getValue(MirBuiltinScalars.naturalType)) {
                "JVM integer layout does not match the checked constructor roles and natural payload"
            }
            checkScalar(type, layout)
        }
        JvmDataLayout.Float64Data -> require(type == MirBuiltinScalars.float64Type) {
            "JVM double layout needs the checked Float64 type"
        }
        is JvmDataLayout.BooleanData, is JvmDataLayout.NaturalData -> checkScalar(type, layout)
        is JvmDataLayout.Function, JvmDataLayout.ErasedData ->
            throw IllegalArgumentException("expected a JVM data layout for '${type.classifier}'")
    }
    return layout
}
