package lymc.backend.jvm.validation

import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmStringArguments
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.canonicalJvmDecidableLayout
import lymc.backend.jvm.ir.canonicalJvmDecidableType
import lymc.backend.jvm.ir.commandScalar
import lymc.backend.jvm.ir.displayConstructor
import lymc.backend.jvm.ir.fieldStorageAdapter
import lymc.backend.jvm.ir.listDisplay
import lymc.backend.jvm.ir.recordFormat
import lymc.backend.jvm.ir.stringArguments
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirDataType
import lymc.mir.MirResultType
import lymc.mir.MirValueType
import lymc.mir.MirVariantField

/** Checked MIR types at the host boundary. A missing parameter type denotes an effect-only value. */
internal class JvmCommandLineSignature(
    val name: String, parameters: List<MirValueType?>, val result: MirValueType, val config: JvmTargetConfig,
) {
    val parameters: List<MirValueType?> = java.util.Collections.unmodifiableList(ArrayList(parameters))

    fun commandLineArguments(): JvmStringArguments? {
        if (parameters.isEmpty()) return null
        return requireNotNull(config.stringArguments(parameters.singleOrNull())) {
            "JVM command-line entry '$name' must take no arguments or a single List<String>"
        }
    }
}

/** A checked command-line entry, including its argument layout and result display. */
internal class CheckedJvmCommandLine private constructor(
    val entry: CheckedJvmExecutable, val arguments: JvmStringArguments?, val result: JvmCommandResult,
) {
    companion object {
        fun verify(checked: CheckedJvmExecutable, encoding: JvmCommandResult): CheckedJvmCommandLine {
            val signature = checked.applicationSignature()
            val arguments = signature.commandLineArguments()
            checkJvmResultEncoding(signature.result, signature.config, encoding)
            return CheckedJvmCommandLine(checked, arguments, encoding)
        }
    }
}

internal fun CheckedJvmExecutable.applicationSignature(): JvmCommandLineSignature = when (this) {
    is CheckedJvmReturn -> {
        val entry = input.program.functions[target.roots.single()]
        val result = requireNotNull(entry.ordinaryReturnType as? MirValueType) { "JVM application result cannot be a nominal reference" }
        JvmCommandLineSignature(entry.name, entry.ordinaryParameterTypes.map { it as? MirValueType }, result, config)
    }
    is CheckedJvmEffect -> requireNotNull(applicationSignature) { "effect JVM target has no checked application entry" }
}

internal fun checkJvmResultEncoding(checked: CheckedJvmExecutable, encoding: JvmCommandResult) {
    val signature = checked.applicationSignature()
    checkJvmResultEncoding(signature.result, signature.config, encoding)
}

internal fun checkJvmResultEncoding(type: MirValueType, config: JvmTargetConfig, encoding: JvmCommandResult) {
    fun check(type: MirResultType, result: JvmCommandResult) {
        require(type is MirValueType) { "JVM application result cannot contain a nominal reference" }
        val layout = config.layoutOf(type)
        when (result) {
            is JvmCommandResult.Scalar -> require(result.kind == layout.commandScalar()) {
                "JVM result encoding changes the checked scalar"
            }
            is JvmCommandResult.BooleanTag -> require(type == canonicalJvmDecidableType && layout == canonicalJvmDecidableLayout &&
                result.whenFalse == canonicalJvmDecidableType.displayConstructor(canonicalJvmDecidableLayout.falseConstructor) &&
                result.whenTrue == canonicalJvmDecidableType.displayConstructor(canonicalJvmDecidableLayout.trueConstructor)) {
                "JVM result encoding changes the checked decision constructors"
            }
            is JvmCommandResult.Record -> {
                require(type is MirDataType && layout.commandScalar() == null && layout is JvmDataLayout.Record) {
                    "JVM result encoding needs a checked record"
                }
                val record = checkNotNull(type.record)
                require(result.format == type.recordFormat(record.constructor.name)) { "JVM result encoding changes the constructor format" }
                require(result.fields.size == record.fields.size) { "JVM result encoding changes the retained field count" }
                for ((index, field) in result.fields.withIndex()) {
                    val slot = field.slot
                    require(if (layout is JvmDataLayout.Product) slot == index else slot == null) {
                        "JVM result encoding changes the retained field order"
                    }
                    require(field.recordRead == layout.fieldStorageAdapter(index)?.reverse()) {
                        "JVM result encoding changes the record field conversion"
                    }
                    check(record.fields[index], field.result)
                }
            }
            is JvmCommandResult.NativeArray -> {
                require(type is MirDataType && layout is JvmDataLayout.ArrayData && result.type == layout.type) {
                    "JVM result encoding changes the checked array layout"
                }
                val array = requireNotNull(type.array) { "JVM array result needs a checked array type" }
                check(array.element, result.element)
            }
            is JvmCommandResult.Variant -> {
                require(type is MirDataType && layout is JvmDataLayout.Variant && result.type == layout.type) {
                    "JVM result encoding changes the checked variant layout"
                }
                require(result.list == type.listDisplay()) { "JVM result encoding changes the variant presentation" }
                val variant = checkNotNull(type.variant)
                require(!variant.opaque) { "JVM result encoding exposes an opaque value" }
                require(result.block.companions.keys == variant.cases.companions.keys) {
                    "JVM result encoding changes the mutual family set"
                }
                fun checkMember(member: MirDataType, cases: List<JvmCommandResult.Case>) {
                    val constructors = checkNotNull(member.variant).constructors
                    require(cases.size == constructors.size) { "JVM result encoding changes the checked constructor count" }
                    for ((case, constructor) in cases.zip(constructors)) {
                        require(case.constructor == constructor.name && case.displayName == member.displayConstructor(constructor.name)) {
                            "JVM result encoding changes a constructor tag"
                        }
                        require(case.fields.size == constructor.fields.size) { "JVM result encoding changes the retained field count" }
                        for ((index, field) in case.fields.withIndex()) {
                            require(field.slot == index) { "JVM result encoding changes the retained field order" }
                            require(field.recordRead == null) { "JVM variant result cannot apply a record field conversion" }
                            when (val expected = constructor.fields[index]) {
                                is MirVariantField.Stored -> check(expected.type, field.result)
                                is MirVariantField.Peer -> require(field.result == JvmCommandResult.Peer(expected.classifier)) {
                                    "JVM result encoding changes a mutual family"
                                }
                                MirVariantField.Self -> require(field.result == JvmCommandResult.Self) {
                                    "JVM result encoding changes a recursive field"
                                }
                            }
                        }
                    }
                }
                checkMember(type, result.cases)
                for ((name, cases) in result.block.companions) checkMember(type.peer(name), cases)
            }
            JvmCommandResult.UnitResult -> require(type == MirBuiltinScalars.unitType && layout == JvmDataLayout.UnitData) {
                "JVM result encoding changes the checked Unit result"
            }
            JvmCommandResult.Self, is JvmCommandResult.Peer ->
                throw IllegalArgumentException("JVM result encoding changes a stored field to a recursive field")
        }
    }
    check(type, encoding)
}
