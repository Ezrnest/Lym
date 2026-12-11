package lymc.runtime

import java.math.BigInteger

sealed interface RuntimeValue {
    data class IntValue(val value: BigInteger) : RuntimeValue {
        constructor(value: Int) : this(BigInteger.valueOf(value.toLong()))
    }
    data class BoolValue(val value: Boolean) : RuntimeValue
    data class NatValue(val value: BigInteger) : RuntimeValue
    data class SizeValue(val value: BigInteger) : RuntimeValue
    data class UInt16Value(val value: Char) : RuntimeValue
    data class Int32Value(val value: Int) : RuntimeValue
    /** A machine integer in a result field whose logical type has been erased. */
    data class MachineIntValue(val value: Int) : RuntimeValue
    /** An arbitrary-precision integer in a result field whose logical type has been erased. */
    data class ArbitraryIntValue(val value: BigInteger) : RuntimeValue
    data class Int64Value(val value: Long) : RuntimeValue
    data class Float64Value(val value: Double) : RuntimeValue
    data class ListValue(val values: List<RuntimeValue>) : RuntimeValue
    data class ErasedListValue(val size: Int) : RuntimeValue
    data class ArrayValue(val values: List<RuntimeValue>) : RuntimeValue
    data class PairValue(val first: RuntimeValue, val second: RuntimeValue) : RuntimeValue
    @ConsistentCopyVisibility
    data class ErasedPairValue internal constructor(val fields: List<RuntimeValue>) : RuntimeValue
    data class StringValue(val value: String) : RuntimeValue
    data class ConstructorValue(val constructor: String, val fields: List<RuntimeValue>) : RuntimeValue
    data object UnitValue : RuntimeValue
}

fun RuntimeValue.render(): String = buildString {
    val stack = ArrayDeque<RenderFrame>()
    fun fields(prefix: String, values: List<RuntimeValue>, close: Char) {
        append(prefix)
        stack.addLast(RenderFrame(values.iterator(), close))
    }
    fun write(value: RuntimeValue, nested: Boolean) {
        when (value) {
            is RuntimeValue.NatValue -> append(value.value)
            is RuntimeValue.SizeValue -> append(value.value)
            is RuntimeValue.UInt16Value -> append(value.value.code)
            is RuntimeValue.Int32Value -> append(value.value)
            is RuntimeValue.MachineIntValue -> append(value.value)
            is RuntimeValue.ArbitraryIntValue -> append(value.value)
            is RuntimeValue.Int64Value -> append(value.value)
            is RuntimeValue.Float64Value -> append(value.value)
            is RuntimeValue.IntValue -> append(value.value)
            is RuntimeValue.BoolValue -> append(value.value)
            is RuntimeValue.StringValue -> {
                if (nested || value.value.containsUnpairedSurrogate()) appendTextLiteral(value.value)
                else append(value.value)
            }
            is RuntimeValue.ListValue -> fields("[", value.values, ']')
            is RuntimeValue.ErasedListValue -> append("List(length=").append(value.size).append(')')
            is RuntimeValue.ArrayValue -> fields("Array(", value.values, ')')
            is RuntimeValue.PairValue -> fields("(", listOf(value.first, value.second), ')')
            is RuntimeValue.ErasedPairValue -> fields("(", value.fields, ')')
            is RuntimeValue.ConstructorValue -> {
                if (value.fields.isEmpty()) append(value.constructor)
                else fields(value.constructor + "(", value.fields, ')')
            }
            RuntimeValue.UnitValue -> append("unit")
        }
    }
    write(this@render, nested = false)
    while (stack.isNotEmpty()) {
        val frame = stack.last()
        if (frame.values.hasNext()) {
            if (!frame.first) append(", ")
            frame.first = false
            write(frame.values.next(), nested = true)
        } else {
            append(stack.removeLast().close)
        }
    }
}

private class RenderFrame(val values: Iterator<RuntimeValue>, val close: Char, var first: Boolean = true)

private fun StringBuilder.appendTextLiteral(value: String) {
    append('"')
    var index = 0
    while (index < value.length) {
        if (value.hasSurrogatePairAt(index)) {
            append(value[index++])
            append(value[index++])
        } else append(value[index++].literalContent())
    }
    append('"')
}

private fun String.containsUnpairedSurrogate(): Boolean {
    var index = 0
    while (index < length) {
        if (this[index].isSurrogate()) {
            if (!hasSurrogatePairAt(index)) return true
            index++
        }
        index++
    }
    return false
}

private fun String.hasSurrogatePairAt(index: Int): Boolean =
    this[index].isHighSurrogate() && index + 1 < length && this[index + 1].isLowSurrogate()

private fun Char.literalContent(): String = when (this) {
    '\\' -> "\\\\"
    '"' -> "\\\""
    '\'' -> "\\'"
    '\n' -> "\\n"
    '\r' -> "\\r"
    '\t' -> "\\t"
    else -> if (isSurrogate() || isISOControl()) "\\u${code.toString(16).padStart(4, '0')}" else toString()
}

class LymRuntimeException(message: String) : RuntimeException(message)

/** An execution limit outside the checked language's exception carrier. */
class LymExecutionError(message: String, cause: Throwable? = null) : Error(message, cause)
