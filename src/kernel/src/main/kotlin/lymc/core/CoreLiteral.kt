package lymc.core

import java.math.BigInteger

/**
 * Literal value embedded in core syntax.
 *
 * Literal semantics belongs to the core prelude.
 */
sealed interface CoreLiteral {
    /** The immutable sequence of a checked String value's UTF-16 code units. */
    data class TextValue(val value: String) : CoreLiteral

    /** Compact nonnegative value of the environment's registered natural-number family. */
    class NatValue private constructor(val packed: Int, private val wide: BigInteger?) : CoreLiteral {
        constructor(value: BigInteger) : this(-1, concreteBigInteger(value)) {
            require(checkNotNull(wide).signum() >= 0) { "natural literal must be nonnegative" }
        }

        constructor(value: Int) : this(value, null) {
            require(value >= 0) { "natural literal must be nonnegative" }
        }

        val value: BigInteger get() = wide ?: BigInteger.valueOf(packed.toLong())

        /** A negative sentinel denotes a natural value that cannot fit in the signed host word. */
        fun intValueOrNegative(): Int = when {
            wide == null -> packed
            wide.bitLength() < Int.SIZE_BITS -> wide.toInt()
            else -> -1
        }

        override fun equals(other: Any?): Boolean =
            this === other || other is NatValue && if (wide == null || other.wide == null) {
                intValueOrNegative() == other.intValueOrNegative()
            } else wide == other.wide

        override fun hashCode(): Int = wide?.hashCode() ?: packed

        override fun toString(): String = "NatValue(value=$value)"
    }

    sealed interface ScalarValue : CoreLiteral

    data class UInt16Value(val value: Char) : ScalarValue
    data class Int32Value(val value: Int) : ScalarValue
    data class Int64Value(val value: Long) : ScalarValue

    /** The canonical binary64 encoding distinguishes signed zeros and identifies all NaNs. */
    data class Float64Value(val bits: Long) : ScalarValue {
        val value: Double get() = Double.fromBits(bits)

        init { require(bits == value.toBits()) { "floating-point literal must have canonical bits" } }

        companion object {
            fun of(value: Double): Float64Value = Float64Value(value.toBits())
        }
    }

    /** Integer literal. */
    class IntValue(value: BigInteger) : CoreLiteral {
        val value: BigInteger = concreteBigInteger(value)

        override fun equals(other: Any?): Boolean =
            this === other || other is IntValue && value == other.value

        override fun hashCode(): Int = value.hashCode()

        override fun toString(): String = "IntValue(value=$value)"
    }
}

/** Approximate the storage involved in handling a compact literal in 64-bit words. */
fun CoreLiteral.payloadWords(): Int = when (this) {
    is CoreLiteral.ScalarValue -> 1
    is CoreLiteral.TextValue -> (value.length.toLong() + 3).div(4).toInt()
    is CoreLiteral.NatValue -> if (packed >= 0) {
        if (packed == 0) 0 else 1
    } else (value.bitLength().toLong() + 63).div(64).toInt()
    is CoreLiteral.IntValue -> (value.bitLength().toLong() + 64).div(64).toInt()
}

fun CoreLiteral.TextValue.renderSource(): String = buildString {
    append('"')
    for (unit in value) append(when (unit) {
        '\\' -> "\\\\"
        '"' -> "\\\""
        '\n' -> "\\n"
        '\r' -> "\\r"
        '\t' -> "\\t"
        else -> if (unit.isSurrogate() || unit.isISOControl()) "\\u${unit.code.toString(16).padStart(4, '0')}" else unit
    })
    append('"')
}

// BigInteger is immutable. Its public subclasses can override numeric operations and equality.
private fun concreteBigInteger(value: BigInteger): BigInteger =
    if (value.javaClass == BigInteger::class.java) value else BigInteger(value.toByteArray())
