package lymc.backend.jvm.ir

internal sealed interface JvmMatchSelector {
    enum class Scalar : JvmMatchSelector { TRUE, FALSE, ZERO, SUCCESSOR, NON_NEGATIVE, NEGATIVE }
    data class Tag(val index: Int) : JvmMatchSelector
    data object Record : JvmMatchSelector
}

internal sealed interface JvmMatchProjection {
    enum class Scalar : JvmMatchProjection { SUBJECT, PREDECESSOR, NEGATIVE_PREDECESSOR }
    data class RecordField(val index: Int) : JvmMatchProjection
    data class VariantField(val index: Int, val fromErased: JvmResultType? = null) : JvmMatchProjection
}

internal data class JvmMatchBinding(val slot: Int, val projection: JvmMatchProjection)

internal data class JvmMatchField(val type: JvmResultType, val projection: JvmMatchProjection)

internal data class JvmMatchCaseLayout(val selector: JvmMatchSelector, val fields: List<JvmMatchField> = emptyList())

internal fun JvmValueType.Variant.fieldProjection(tag: Int, index: Int): JvmMatchProjection.VariantField {
    val field = constructors[tag].fields[index] as? JvmVariantField.Stored
    return JvmMatchProjection.VariantField(index, field?.fromErased)
}

/** Physical case selectors and field operations provided by a JVM data layout. */
internal fun JvmDataLayout.matchCaseLayouts(recordConstructor: String?): Map<String, JvmMatchCaseLayout> = when (this) {
    is JvmDataLayout.BooleanData -> mapOf(
        falseConstructor to JvmMatchCaseLayout(JvmMatchSelector.Scalar.FALSE),
        trueConstructor to JvmMatchCaseLayout(JvmMatchSelector.Scalar.TRUE),
    )
    is JvmDataLayout.NaturalData -> mapOf(
        zeroConstructor to JvmMatchCaseLayout(JvmMatchSelector.Scalar.ZERO),
        successorConstructor to JvmMatchCaseLayout(JvmMatchSelector.Scalar.SUCCESSOR,
            listOf(JvmMatchField(JvmValueType.Scalar.BIG_INTEGER, JvmMatchProjection.Scalar.PREDECESSOR))),
    )
    is JvmDataLayout.IntegerData -> mapOf(
        nonNegativeConstructor to JvmMatchCaseLayout(JvmMatchSelector.Scalar.NON_NEGATIVE,
            listOf(JvmMatchField(JvmValueType.Scalar.BIG_INTEGER, JvmMatchProjection.Scalar.SUBJECT))),
        negativeSuccessorConstructor to JvmMatchCaseLayout(JvmMatchSelector.Scalar.NEGATIVE,
            listOf(JvmMatchField(JvmValueType.Scalar.BIG_INTEGER, JvmMatchProjection.Scalar.NEGATIVE_PREDECESSOR))),
    )
    is JvmDataLayout.Record -> mapOf(checkNotNull(recordConstructor) to JvmMatchCaseLayout(JvmMatchSelector.Record,
        fields.mapIndexed { index, type -> JvmMatchField(type, JvmMatchProjection.RecordField(index)) }))
    is JvmDataLayout.Variant -> type.constructors.withIndex().associate { (tag, constructor) ->
        constructor.name to JvmMatchCaseLayout(JvmMatchSelector.Tag(tag),
            type.fieldTypes(tag).mapIndexed { index, field ->
                JvmMatchField(field, type.fieldProjection(tag, index))
            })
    }
    else -> throw IllegalArgumentException("no JVM case layout for '$this'")
}
