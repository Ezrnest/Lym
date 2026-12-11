package lymc.translation.validation

import lymc.installation.RuntimeArray
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirValue

/** Match the native construction to its checked declaration. Callers verify the retained operands. */
internal fun matchingConstructionOperands(
    type: MirDataType, constructor: MirConstructor, array: RuntimeArray?, actual: MirValue,
    reportMismatch: (String) -> Unit = {},
): List<MirValue>? {
    fun mismatch(reason: String): List<MirValue>? {
        reportMismatch(reason)
        return null
    }

    val record = type.record
    return when {
        record != null -> {
            if (actual is MirValue.ConstructRecord && actual.type == type && record.constructor == constructor) {
                actual.fields
            } else mismatch("changes a record construction")
        }
        array == null -> {
            if (actual is MirValue.Constructor && actual.type == type && actual.constructor == constructor) {
                actual.fields
            } else mismatch("changes a constructor signature")
        }
        constructor.name == array.empty.value -> {
            if (actual is MirValue.EmptyArray && actual.type == type) emptyList()
            else mismatch("changes the empty array")
        }
        else -> {
            if (constructor.name == array.cons.value && actual is MirValue.PrependArray && actual.type == type) {
                listOf(actual.head, actual.tail)
            } else mismatch("changes an array construction")
        }
    }
}
