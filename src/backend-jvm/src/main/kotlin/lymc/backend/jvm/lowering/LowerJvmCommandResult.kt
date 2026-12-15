package lymc.backend.jvm.lowering

import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.canonicalJvmDecidableLayout
import lymc.backend.jvm.ir.canonicalJvmDecidableType
import lymc.backend.jvm.ir.commandScalar
import lymc.backend.jvm.ir.displayConstructor
import lymc.backend.jvm.ir.fieldStorageAdapter
import lymc.backend.jvm.ir.hostDescription
import lymc.backend.jvm.ir.listDisplay
import lymc.backend.jvm.ir.recordFormat
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirDataType
import lymc.mir.MirResultType
import lymc.mir.MirValueType
import lymc.mir.MirVariantField
import lymc.mir.VariantCases
import lymc.translation.validation.CheckedExecutableMir

internal fun lowerJvmCommandResult(input: CheckedExecutableMir, config: JvmTargetConfig): JvmCommandResult =
    lowerJvmCommandResult(input.program.functions[input.roots.single()].returnType, config)

internal fun lowerJvmCommandResult(result: MirResultType, config: JvmTargetConfig): JvmCommandResult {
    fun lower(source: MirResultType): JvmCommandResult {
        if (source == MirBuiltinScalars.unitType) return JvmCommandResult.UnitResult
        val type = requireNotNull(source as? MirValueType) { "JVM application result cannot contain a nominal reference" }
        val layout = config.layoutOf(type)
        layout.commandScalar()?.let { return JvmCommandResult.Scalar(it) }
        if (type == canonicalJvmDecidableType && layout == canonicalJvmDecidableLayout) {
            return JvmCommandResult.BooleanTag(
                canonicalJvmDecidableType.displayConstructor(canonicalJvmDecidableLayout.falseConstructor),
                canonicalJvmDecidableType.displayConstructor(canonicalJvmDecidableLayout.trueConstructor),
            )
        }
        if (type is MirDataType && layout is JvmDataLayout.ArrayData) {
            val array = requireNotNull(type.array) { "JVM array result needs a checked array type" }
            return JvmCommandResult.NativeArray(layout.type, lower(array.element))
        }
        if (type is MirDataType && layout is JvmDataLayout.Variant) {
            val variant = checkNotNull(type.variant)
            require(!variant.opaque) { "no host result adapter for opaque ${type.hostDescription()}" }
            fun encode(member: MirDataType) = checkNotNull(member.variant).constructors.map { constructor ->
                val fields = constructor.fields.mapIndexed { slot, field ->
                    val result = when (field) {
                        is MirVariantField.Stored -> lower(field.type)
                        MirVariantField.Self -> JvmCommandResult.Self
                        is MirVariantField.Peer -> JvmCommandResult.Peer(field.classifier)
                    }
                    JvmCommandResult.Field(slot, result)
                }
                JvmCommandResult.Case(constructor.name, member.displayConstructor(constructor.name), fields)
            }
            val cases = VariantCases(encode(type), variant.cases.companions.keys.associateWith { encode(type.peer(it)) })
            return JvmCommandResult.Variant(layout.type, type.listDisplay(), cases)
        }
        require(layout is JvmDataLayout.Record && type is MirDataType) { "no host result adapter for ${type.hostDescription()}" }
        val record = checkNotNull(type.record)
        val fields = record.fields.mapIndexed { slot, field ->
            JvmCommandResult.Field(slot.takeIf { layout is JvmDataLayout.Product }, lower(field),
                layout.fieldStorageAdapter(slot)?.reverse())
        }
        return JvmCommandResult.Record(type.recordFormat(record.constructor.name), fields)
    }
    return lower(result)
}
