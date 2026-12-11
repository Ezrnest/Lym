package lymc.core

object CorePrelude {
    internal const val PACKAGE = "lym.core"

    internal fun name(member: String): LName = LName("$PACKAGE.$member")

    val NAT = name("Nat")
    val SIZE = name("Size")
    val ZERO = name("Zero")
    val SUCC = name("Succ")
    val INT = name("Int")
    val FLOAT64 = name("Float64")
    val FLOAT64_BITS = name("Float64Bits")
    val FLOAT64_ORDERING = name("Float64Ordering")
    val FLOAT64_DECIMAL_FAILURE = name("Float64DecimalFailure")
    val FLOAT64_TRUNCATED_INT = name("Float64TruncatedInt")
    val FLOAT64_INTEGER_FAILURE = name("Float64IntegerFailure")
    val RESULT = name("Result")
    val NOTHING = name("Nothing")
    val BOOL = name("Bool")
    val TRUE = name("true")
    val FALSE = name("false")
    val UNIT = name("Unit")
    val UNIT_VALUE = name("unit")
    val FALSE_PROP = name("False")
    val EQ = name("Eq")
    val EQ_REFL = name("Eq.refl")
    val EQ_REC = name("Eq.rec")

    fun intType(): LymTerm = LymTerm.Const(INT)

    fun natLiteral(value: java.math.BigInteger): LymTerm.Literal = LymTerm.Literal(CoreLiteral.NatValue(value))

    internal fun natLiteral(value: Int): LymTerm.Literal = LymTerm.Literal(CoreLiteral.NatValue(value))

    fun textLiteral(value: String): LymTerm.Literal = LymTerm.Literal(CoreLiteral.TextValue(value))

    fun boolType(): LymTerm = LymTerm.Const(BOOL)

    fun trueValue(): LymTerm = LymTerm.Const(TRUE)

    fun falseValue(): LymTerm = LymTerm.Const(FALSE)

    fun unitType(): LymTerm = LymTerm.Const(UNIT)

    fun unitValue(): LymTerm = LymTerm.Const(UNIT_VALUE)

    fun falseType(): LymTerm = LymTerm.Const(FALSE_PROP)

    fun eqType(
        type: LymTerm,
        left: LymTerm,
        right: LymTerm,
        sortLevel: CoreLevel = level(1),
    ): LymTerm =
        LymTerm.Const(EQ, listOf(sortLevel)).apps(listOf(type, left, right))

    fun eqRefl(
        type: LymTerm,
        value: LymTerm,
        sortLevel: CoreLevel = level(1),
    ): LymTerm =
        LymTerm.Const(EQ_REFL, listOf(sortLevel)).apps(listOf(type, value))
}
