package lymc.intrinsic

/** Types in intrinsic signatures before a target chooses their runtime representation. */
sealed interface IntrinsicType {
    data object NAT : IntrinsicType
    data object INT : IntrinsicType
    data object BOOL : IntrinsicType
    data object UINT16 : IntrinsicType
    data object INT32 : IntrinsicType
    data object INT64 : IntrinsicType
    data object FLOAT64 : IntrinsicType
    data object FLOAT64_ORDERING : IntrinsicType
    data object FLOAT64_DECIMAL_FAILURE : IntrinsicType
    data object FLOAT64_TRUNCATED_INT : IntrinsicType
    data object FLOAT64_INTEGER_FAILURE : IntrinsicType
    data object CHAR : IntrinsicType
    data object TEXT : IntrinsicType
    data class Pair(val first: IntrinsicType, val second: IntrinsicType) : IntrinsicType
    data class Option(val element: IntrinsicType) : IntrinsicType
    data class Result(val success: IntrinsicType, val failure: IntrinsicType) : IntrinsicType
}

private val twoNaturals: List<IntrinsicType> = java.util.List.of(IntrinsicType.NAT, IntrinsicType.NAT)
private val twoIntegers: List<IntrinsicType> = java.util.List.of(IntrinsicType.INT, IntrinsicType.INT)
private val twoFloats: List<IntrinsicType> = java.util.List.of(IntrinsicType.FLOAT64, IntrinsicType.FLOAT64)
private val twoTexts: List<IntrinsicType> = java.util.List.of(IntrinsicType.TEXT, IntrinsicType.TEXT)
private val textAndIndex: List<IntrinsicType> = java.util.List.of(IntrinsicType.TEXT, IntrinsicType.NAT)
private val naturalPair = IntrinsicType.Pair(IntrinsicType.NAT, IntrinsicType.NAT)

/** A compiler operation whose identity and signature are shared across stages. */
sealed interface IntrinsicOperation {
    val id: String
    val operandTypes: List<IntrinsicType>
    val resultType: IntrinsicType
}

enum class BuiltinIntrinsic(
    override val id: String, override val operandTypes: List<IntrinsicType>, override val resultType: IntrinsicType,
) : IntrinsicOperation {
    NAT_ADD("nat.add", twoNaturals, IntrinsicType.NAT),
    NAT_SUBTRACT("nat.subtract", twoNaturals, IntrinsicType.NAT),
    NAT_MULTIPLY("nat.multiply", twoNaturals, IntrinsicType.NAT),
    NAT_PREDECESSOR("nat.predecessor", listOf(IntrinsicType.NAT), IntrinsicType.NAT),
    NAT_MINIMUM("nat.minimum", twoNaturals, IntrinsicType.NAT),
    NAT_EQUAL("nat.equal", twoNaturals, IntrinsicType.BOOL),
    NAT_LE("nat.less-or-equal", twoNaturals, IntrinsicType.BOOL),
    NAT_DIVIDE("nat.divide", twoNaturals, IntrinsicType.NAT),
    NAT_REMAINDER("nat.remainder", twoNaturals, IntrinsicType.NAT),
    NAT_DIVREM("nat.divrem", twoNaturals, naturalPair),
    NAT_DIVREM_SUCC("nat.divrem-successor", twoNaturals, naturalPair),
    INT_DIFFERENCE("int.natural-difference", twoNaturals, IntrinsicType.INT),
    INT_DIVIDE("int.euclidean-divide", twoIntegers, IntrinsicType.INT),
    INT_REMAINDER("int.euclidean-remainder", twoIntegers, IntrinsicType.INT),
    INT_DIVREM("int.euclidean-divrem", twoIntegers, IntrinsicType.Pair(IntrinsicType.INT, IntrinsicType.NAT)),
    INT_TRUNCATING_DIVREM("int.truncating-divrem", twoIntegers, IntrinsicType.Pair(IntrinsicType.INT, IntrinsicType.INT)),
    FLOAT64_ADD("float64.add", twoFloats, IntrinsicType.FLOAT64),
    FLOAT64_SUBTRACT("float64.subtract", twoFloats, IntrinsicType.FLOAT64),
    FLOAT64_MULTIPLY("float64.multiply", twoFloats, IntrinsicType.FLOAT64),
    FLOAT64_DIVIDE("float64.divide", twoFloats, IntrinsicType.FLOAT64),
    FLOAT64_NEGATE("float64.negate", listOf(IntrinsicType.FLOAT64), IntrinsicType.FLOAT64),
    FLOAT64_COMPARE("float64.compare", twoFloats, IntrinsicType.FLOAT64_ORDERING),
    FLOAT64_EQUAL("float64.equal", twoFloats, IntrinsicType.BOOL),
    FLOAT64_LESS("float64.less", twoFloats, IntrinsicType.BOOL),
    FLOAT64_LE("float64.less-equal", twoFloats, IntrinsicType.BOOL),
    FLOAT64_ZERO("float64.zero", listOf(IntrinsicType.BOOL), IntrinsicType.FLOAT64),
    FLOAT64_INFINITY("float64.infinity", listOf(IntrinsicType.BOOL), IntrinsicType.FLOAT64),
    FLOAT64_FROM_NAT("float64.from-nat", listOf(IntrinsicType.NAT), IntrinsicType.FLOAT64),
    FLOAT64_FROM_INT("float64.from-int", listOf(IntrinsicType.INT), IntrinsicType.FLOAT64),
    FLOAT64_FROM_DECIMAL("float64.from-decimal", listOf(IntrinsicType.BOOL, IntrinsicType.NAT, IntrinsicType.INT),
        IntrinsicType.Result(IntrinsicType.FLOAT64, IntrinsicType.FLOAT64_DECIMAL_FAILURE)),
    FLOAT64_TRUNCATE_TO_INT("float64.truncate-to-int", listOf(IntrinsicType.FLOAT64),
        IntrinsicType.Result(IntrinsicType.FLOAT64_TRUNCATED_INT, IntrinsicType.FLOAT64_INTEGER_FAILURE)),
    FLOAT64_TO_INT_EXACT("float64.to-int-exact", listOf(IntrinsicType.FLOAT64),
        IntrinsicType.Result(IntrinsicType.INT, IntrinsicType.FLOAT64_INTEGER_FAILURE)),
    FLOAT64_TO_NAT_EXACT("float64.to-nat-exact", listOf(IntrinsicType.FLOAT64),
        IntrinsicType.Result(IntrinsicType.NAT, IntrinsicType.FLOAT64_INTEGER_FAILURE)),
    TEXT_LENGTH("text.length", listOf(IntrinsicType.TEXT), IntrinsicType.NAT),
    TEXT_CONCAT("text.concat", twoTexts, IntrinsicType.TEXT),
    TEXT_EQUAL("text.equal", twoTexts, IntrinsicType.BOOL),
    TEXT_TAKE("text.take", textAndIndex, IntrinsicType.TEXT),
    TEXT_DROP("text.drop", textAndIndex, IntrinsicType.TEXT),
    TEXT_GET("text.get", textAndIndex, IntrinsicType.CHAR),
    TEXT_GET_OPTION("text.get-or-none", textAndIndex, IntrinsicType.Option(IntrinsicType.CHAR)),
    TEXT_SUBSTRING("text.substring", listOf(IntrinsicType.TEXT, IntrinsicType.NAT, IntrinsicType.NAT), IntrinsicType.TEXT),
    FLOAT64_VALUE_EQUAL("float64.value-equal", twoFloats, IntrinsicType.BOOL),
}

enum class FixedWidthInteger(
    val sourceName: String, val bits: Int, val signed: Boolean, val type: IntrinsicType, val exactType: IntrinsicType,
) {
    UINT16("UInt16", 16, false, IntrinsicType.UINT16, IntrinsicType.NAT),
    INT32("Int32", 32, true, IntrinsicType.INT32, IntrinsicType.INT),
    INT64("Int64", 64, true, IntrinsicType.INT64, IntrinsicType.INT),
}

enum class ScalarOpcode { ADD, SUBTRACT, MULTIPLY, DIVIDE, NEGATE, LESS, LESS_EQUAL, EQUAL, DIVREM, COMPARE, TO_EXACT, WRAP }

/** The width stays part of the shared operation even when two types use the same JVM carrier. */
data class FixedWidthIntrinsic(val kind: FixedWidthInteger, val opcode: ScalarOpcode) : IntrinsicOperation {
    init {
        require(opcode != ScalarOpcode.DIVIDE && opcode != ScalarOpcode.COMPARE) { "invalid fixed-width operation $opcode" }
    }

    override val id: String = "${kind.sourceName.lowercase()}.${opcode.name.lowercase().replace('_', '-')}"

    override val operandTypes: List<IntrinsicType> = when (opcode) {
        ScalarOpcode.WRAP -> listOf(IntrinsicType.INT)
        ScalarOpcode.NEGATE, ScalarOpcode.TO_EXACT -> listOf(kind.type)
        else -> java.util.List.of(kind.type, kind.type)
    }

    override val resultType: IntrinsicType = when (opcode) {
        ScalarOpcode.TO_EXACT -> kind.exactType
        ScalarOpcode.LESS, ScalarOpcode.LESS_EQUAL, ScalarOpcode.EQUAL -> IntrinsicType.BOOL
        ScalarOpcode.DIVREM -> IntrinsicType.Pair(kind.type, kind.type)
        else -> kind.type
    }
}
