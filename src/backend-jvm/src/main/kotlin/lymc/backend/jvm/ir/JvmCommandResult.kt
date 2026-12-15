package lymc.backend.jvm.ir

import lymc.intrinsic.FixedWidthInteger
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirDataType
import lymc.mir.MirValueType
import lymc.mir.MirVariantField
import lymc.mir.VariantCases

internal data class JvmStringArguments(val type: JvmValueType.Variant, val empty: Int, val cons: Int)

internal enum class JvmCommandScalar {
    BOOL, NAT, INT, SIZE, UINT16, INT32, INT64, TEXT, FLOAT64,
}

internal sealed interface JvmCommandResult {
    data class Scalar(val kind: JvmCommandScalar) : JvmCommandResult

    data class BooleanTag(val whenFalse: String, val whenTrue: String) : JvmCommandResult

    data object UnitResult : JvmCommandResult

    class Record(val format: RecordFormat, fields: List<Field>) : JvmCommandResult {
        val fields: List<Field> = java.util.List.copyOf(fields)
    }

    data class NativeArray(val type: JvmValueType.Array, val element: JvmCommandResult) : JvmCommandResult

    data class Variant(val type: JvmValueType.Variant, val list: ListDisplay?, val block: VariantCases<Case>) : JvmCommandResult {
        constructor(type: JvmValueType.Variant, list: ListDisplay?, cases: List<Case>) : this(type, list, VariantCases(cases))
        val cases: List<Case> get() = block.selected

        fun peer(target: String) = Variant(type.peer(target), null, block.peer(type.classifier, target))
    }

    class Case(val constructor: String, val displayName: String, fields: List<Field>) {
        val fields: List<Field> = java.util.List.copyOf(fields)
    }

    data class ListDisplay(val empty: Int, val cons: Int, val storesHead: Boolean)

    data object Self : JvmCommandResult
    data class Peer(val classifier: String) : JvmCommandResult

    /** A null slot means the record shares its single field's carrier. Even that
     * carrier may need adapting from shared storage to its instantiated type. */
    data class Field(val slot: Int?, val result: JvmCommandResult, val recordRead: JvmValueAdaptation? = null)

    sealed interface RecordFormat {
        data object Pair : RecordFormat
        data class Constructor(val name: String) : RecordFormat
    }
}

internal fun JvmDataLayout.commandScalar(): JvmCommandScalar? = when (this) {
    is JvmDataLayout.BooleanData -> JvmCommandScalar.BOOL.takeUnless { this == canonicalJvmDecidableLayout }
    is JvmDataLayout.NaturalData -> JvmCommandScalar.NAT
    is JvmDataLayout.IntegerData -> JvmCommandScalar.INT
    JvmDataLayout.NativeSize -> JvmCommandScalar.SIZE
    is JvmDataLayout.FixedWidthData -> when (kind) {
        FixedWidthInteger.UINT16 -> JvmCommandScalar.UINT16
        FixedWidthInteger.INT32 -> JvmCommandScalar.INT32
        FixedWidthInteger.INT64 -> JvmCommandScalar.INT64
    }
    is JvmDataLayout.NativeText -> JvmCommandScalar.TEXT
    JvmDataLayout.Float64Data -> JvmCommandScalar.FLOAT64
    else -> null
}

internal fun JvmTargetConfig.stringArguments(type: MirValueType?): JvmStringArguments? {
    val data = type as? MirDataType ?: return null
    val list = data.listDisplay() ?: return null
    val head = checkNotNull(data.variant).constructors[list.cons].fields.first()
    val element = (head as? MirVariantField.Stored)?.type as? MirValueType ?: return null
    if (element != MirBuiltinScalars.textType) return null
    check(layoutOf(element) is JvmDataLayout.NativeText) { "expected the checked JVM String layout" }
    val layout = layoutOf(data) as JvmDataLayout.Variant
    return JvmStringArguments(layout.type, list.empty, list.cons)
}

internal fun MirValueType.hostDescription(): String = when (this) {
    is MirDataType -> "'$classifier'"
    else -> "a function value"
}

internal fun MirDataType.recordFormat(constructor: String): JvmCommandResult.RecordFormat {
    // The launcher has an established display form for the Prelude Pair.
    if (classifier == "lym.core.Pair") return JvmCommandResult.RecordFormat.Pair
    return JvmCommandResult.RecordFormat.Constructor(displayConstructor(constructor))
}

internal fun MirDataType.displayConstructor(constructor: String): String {
    val namespace = classifier.substringBeforeLast('.', "")
    return if (namespace.isEmpty()) constructor else constructor.removePrefix("$namespace.")
}

internal fun MirDataType.listDisplay(): JvmCommandResult.ListDisplay? {
    if (classifier != "lym.core.List") return null
    val cases = checkNotNull(variant).constructors
    val empty = cases.indexOfFirst { it.name == "$classifier.nil" }
    val cons = cases.indexOfFirst { it.name == "$classifier.cons" }
    val fields = cases.getOrNull(cons)?.fields
    require(cases.size == 2 && cases.getOrNull(empty)?.fields?.isEmpty() == true && fields != null &&
        (fields == listOf(MirVariantField.Self) || fields.size == 2 && fields[0] is MirVariantField.Stored &&
            fields[1] == MirVariantField.Self)) { "unsupported JVM layout for Prelude List" }
    return JvmCommandResult.ListDisplay(empty, cons, storesHead = fields.size == 2)
}
