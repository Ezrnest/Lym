package lymc.core

import java.math.BigInteger
import lymc.intrinsic.FixedWidthIntrinsic

/** The legacy JVM compiler consumes the Core view until its production path is retired. */
internal typealias ScalarOpcode = lymc.intrinsic.ScalarOpcode

internal data class CoreScalarOperation(val kind: CoreScalarType, val opcode: ScalarOpcode) {
    val intrinsic: FixedWidthIntrinsic? get() = kind.fixedWidth?.let { FixedWidthIntrinsic(it, opcode) }

    val returnsBoolean: Boolean get() = when (opcode) {
        ScalarOpcode.LESS, ScalarOpcode.LESS_EQUAL, ScalarOpcode.EQUAL -> true
        else -> false
    }

    fun compare(values: List<CoreLiteral>): Boolean {
        if (kind == CoreScalarType.FLOAT64) {
            val left = (values[0] as CoreLiteral.Float64Value).value
            val right = (values[1] as CoreLiteral.Float64Value).value
            return when (opcode) {
                ScalarOpcode.LESS -> left < right
                ScalarOpcode.LESS_EQUAL -> left <= right
                ScalarOpcode.EQUAL -> left == right
                else -> error("not a floating-point predicate: $opcode")
            }
        }
        fun integer(value: CoreLiteral): Long = when (value) {
            is CoreLiteral.UInt16Value -> value.value.code.toLong()
            is CoreLiteral.Int32Value -> value.value.toLong()
            is CoreLiteral.Int64Value -> value.value
            else -> error("unexpected integer comparison operand")
        }
        val left = integer(values[0])
        val right = integer(values[1])
        return when (opcode) {
            ScalarOpcode.LESS -> left < right
            ScalarOpcode.LESS_EQUAL -> left <= right
            ScalarOpcode.EQUAL -> left == right
            else -> error("not a scalar comparison: $opcode")
        }
    }

    fun compute(values: List<CoreLiteral>, product: (LymTerm, LymTerm) -> LymTerm): LymTerm? {
        val lhs = values[0]
        val rhs = values.getOrNull(1)
        if (opcode == ScalarOpcode.WRAP) {
            val exact = (lhs as CoreLiteral.IntValue).value
            return when (kind) {
                CoreScalarType.UINT16 -> CoreLiteral.UInt16Value(exact.toInt().toChar())
                CoreScalarType.INT32 -> CoreLiteral.Int32Value(exact.toInt())
                CoreScalarType.INT64 -> CoreLiteral.Int64Value(exact.toLong())
                CoreScalarType.FLOAT64 -> error("no float wrap")
            }.let(LymTerm::Literal)
        }
        return when (lhs) {
            is CoreLiteral.UInt16Value -> computeInt(lhs.value.code, if (rhs == null) 0 else (rhs as CoreLiteral.UInt16Value).value.code, product)
            is CoreLiteral.Int32Value -> computeInt(lhs.value, if (rhs == null) 0 else (rhs as CoreLiteral.Int32Value).value, product)
            is CoreLiteral.Int64Value -> computeLong(lhs.value, if (rhs == null) 0 else (rhs as CoreLiteral.Int64Value).value, product)
            is CoreLiteral.Float64Value -> computeFloat(lhs.value, if (rhs == null) 0.0 else (rhs as CoreLiteral.Float64Value).value)
            else -> error("unexpected scalar operand")
        }
    }

    private fun computeInt(a: Int, b: Int, product: (LymTerm, LymTerm) -> LymTerm): LymTerm? = when (opcode) {
        ScalarOpcode.ADD -> int(a + b)
        ScalarOpcode.SUBTRACT -> int(a - b)
        ScalarOpcode.MULTIPLY -> int(a * b)
        ScalarOpcode.NEGATE -> int(-a)
        ScalarOpcode.DIVREM -> if (b == 0) null else product(int(a / b), int(a % b))
        ScalarOpcode.TO_EXACT -> if (kind == CoreScalarType.UINT16) CorePrelude.natLiteral(BigInteger.valueOf(a.toLong()))
            else exact(a.toLong())
        else -> error("unsupported ${kind.nameInCore} operation $opcode")
    }

    private fun computeLong(a: Long, b: Long, product: (LymTerm, LymTerm) -> LymTerm): LymTerm? = when (opcode) {
        ScalarOpcode.ADD -> long(a + b)
        ScalarOpcode.SUBTRACT -> long(a - b)
        ScalarOpcode.MULTIPLY -> long(a * b)
        ScalarOpcode.NEGATE -> long(-a)
        ScalarOpcode.DIVREM -> if (b == 0L) null else product(long(a / b), long(a % b))
        ScalarOpcode.TO_EXACT -> exact(a)
        else -> error("unsupported Int64 operation $opcode")
    }

    private fun computeFloat(a: Double, b: Double): LymTerm = when (opcode) {
        ScalarOpcode.ADD -> float(a + b)
        ScalarOpcode.SUBTRACT -> float(a - b)
        ScalarOpcode.MULTIPLY -> float(a * b)
        ScalarOpcode.DIVIDE -> float(a / b)
        ScalarOpcode.NEGATE -> float(-a)
        else -> error("unsupported Float64 operation $opcode")
    }

    private fun int(value: Int) = LymTerm.Literal(
        if (kind == CoreScalarType.UINT16) CoreLiteral.UInt16Value(value.toChar()) else CoreLiteral.Int32Value(value),
    )
    private fun long(value: Long) = LymTerm.Literal(CoreLiteral.Int64Value(value))
    private fun float(value: Double) = LymTerm.Literal(CoreLiteral.Float64Value.of(value))
    private fun exact(value: Long) = LymTerm.Literal(CoreLiteral.IntValue(BigInteger.valueOf(value)))
}
