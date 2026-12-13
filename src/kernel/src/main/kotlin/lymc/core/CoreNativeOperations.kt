package lymc.core

import java.math.BigInteger
import lymc.intrinsic.BuiltinIntrinsic
import lymc.intrinsic.IntrinsicOperation
import lymc.intrinsic.IntrinsicType

internal enum class CoreNativeOperand(val scalar: CoreScalarType? = null) {
    TEXT, NAT, INT, BOOL, UINT16(CoreScalarType.UINT16), INT32(CoreScalarType.INT32),
    INT64(CoreScalarType.INT64), FLOAT64(CoreScalarType.FLOAT64),
}

private val naturalPair = listOf(CoreNativeOperand.NAT, CoreNativeOperand.NAT)
private val integerPair = listOf(CoreNativeOperand.INT, CoreNativeOperand.INT)
private val floatingPair = listOf(CoreNativeOperand.FLOAT64, CoreNativeOperand.FLOAT64)

internal enum class CoreNativeOperation(
    val operands: List<CoreNativeOperand>,
    val arity: Int = operands.size,
    val ruleId: String,
    val scalar: CoreScalarOperation? = null,
    val intrinsic: IntrinsicOperation? = scalar?.intrinsic,
    val reducesInKernel: Boolean = true,
) {
    LENGTH(listOf(CoreNativeOperand.TEXT), ruleId = "text.textLength.v1", intrinsic = BuiltinIntrinsic.TEXT_LENGTH),
    CONCAT(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.TEXT), ruleId = "text.textConcat.v1", intrinsic = BuiltinIntrinsic.TEXT_CONCAT),
    EQUAL(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.TEXT), ruleId = "text.textEqual.v1", intrinsic = BuiltinIntrinsic.TEXT_EQUAL),
    TAKE(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.NAT), ruleId = "text.textTake.v1", intrinsic = BuiltinIntrinsic.TEXT_TAKE),
    DROP(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.NAT), ruleId = "text.textDrop.v1", intrinsic = BuiltinIntrinsic.TEXT_DROP),
    GET(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.NAT), arity = 3, ruleId = "text.textGet.v1", intrinsic = BuiltinIntrinsic.TEXT_GET),
    GET_OPTION(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.NAT), ruleId = "text.textGetOrNone.v1", intrinsic = BuiltinIntrinsic.TEXT_GET_OPTION),
    SUBSTRING(listOf(CoreNativeOperand.TEXT, CoreNativeOperand.NAT, CoreNativeOperand.NAT), arity = 4,
        ruleId = "text.textSubstring.v1", intrinsic = BuiltinIntrinsic.TEXT_SUBSTRING),
    NAT_ADD(naturalPair, ruleId = "nat.add.v1", intrinsic = BuiltinIntrinsic.NAT_ADD),
    NAT_MULTIPLY(naturalPair, ruleId = "nat.multiply.v1", intrinsic = BuiltinIntrinsic.NAT_MULTIPLY),
    NAT_SUBTRACT(naturalPair, ruleId = "nat.subtract.v1", intrinsic = BuiltinIntrinsic.NAT_SUBTRACT),
    NAT_PREDECESSOR(listOf(CoreNativeOperand.NAT), ruleId = "nat.predecessor.v1",
        intrinsic = BuiltinIntrinsic.NAT_PREDECESSOR),
    NAT_MINIMUM(naturalPair, ruleId = "nat.minimum.v1", intrinsic = BuiltinIntrinsic.NAT_MINIMUM),
    NAT_EQUAL(naturalPair, ruleId = "nat.equal.v1", intrinsic = BuiltinIntrinsic.NAT_EQUAL),
    NAT_LE(naturalPair, ruleId = "nat.less-or-equal.v1", intrinsic = BuiltinIntrinsic.NAT_LE),
    INT_DIFFERENCE(naturalPair, ruleId = "int.natural-difference.v1", intrinsic = BuiltinIntrinsic.INT_DIFFERENCE),
    NAT_DIVIDE(naturalPair, arity = 3, ruleId = "nat.divide.v1", intrinsic = BuiltinIntrinsic.NAT_DIVIDE, reducesInKernel = false),
    NAT_REMAINDER(naturalPair, arity = 3, ruleId = "nat.remainder.v1", intrinsic = BuiltinIntrinsic.NAT_REMAINDER, reducesInKernel = false),
    NAT_DIVREM(naturalPair, arity = 3, ruleId = "nat.divrem.v1", intrinsic = BuiltinIntrinsic.NAT_DIVREM),
    NAT_DIVREM_SUCC(naturalPair, ruleId = "nat.divrem-successor.v1", intrinsic = BuiltinIntrinsic.NAT_DIVREM_SUCC),
    INT_DIVIDE(integerPair, arity = 3, ruleId = "int.euclidean-divide.v1", intrinsic = BuiltinIntrinsic.INT_DIVIDE, reducesInKernel = false),
    INT_REMAINDER(integerPair, arity = 3, ruleId = "int.euclidean-remainder.v1",
        intrinsic = BuiltinIntrinsic.INT_REMAINDER, reducesInKernel = false),
    INT_DIVREM(integerPair, arity = 3, ruleId = "int.euclidean-divrem.v1", intrinsic = BuiltinIntrinsic.INT_DIVREM),
    INT_TRUNCATING_DIVREM(integerPair, arity = 3, ruleId = "int.truncating-divrem.v1",
        intrinsic = BuiltinIntrinsic.INT_TRUNCATING_DIVREM),
    UINT16_ADD(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.add.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.ADD)),
    UINT16_SUBTRACT(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.subtract.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.SUBTRACT)),
    UINT16_MULTIPLY(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.multiply.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.MULTIPLY)),
    UINT16_NEGATE(listOf(CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.negate.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.NEGATE)),
    UINT16_LESS(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.less.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.LESS)),
    UINT16_LESS_EQUAL(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.less-equal.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.LESS_EQUAL)),
    UINT16_EQUAL(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.equal.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.EQUAL)),
    UINT16_DIVREM(listOf(CoreNativeOperand.UINT16, CoreNativeOperand.UINT16), arity = 3,
        ruleId = "scalar.uint16.divrem.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.DIVREM)),
    UINT16_TO_EXACT(listOf(CoreNativeOperand.UINT16),
        ruleId = "scalar.uint16.to-exact.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.TO_EXACT)),
    UINT16_WRAP(listOf(CoreNativeOperand.INT),
        ruleId = "scalar.uint16.wrap.v1", scalar = CoreScalarOperation(CoreScalarType.UINT16, ScalarOpcode.WRAP)),
    INT32_ADD(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32),
        ruleId = "scalar.int32.add.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.ADD)),
    INT32_SUBTRACT(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32),
        ruleId = "scalar.int32.subtract.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.SUBTRACT)),
    INT32_MULTIPLY(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32),
        ruleId = "scalar.int32.multiply.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.MULTIPLY)),
    INT32_NEGATE(listOf(CoreNativeOperand.INT32),
        ruleId = "scalar.int32.negate.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.NEGATE)),
    INT32_LESS(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32),
        ruleId = "scalar.int32.less.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.LESS)),
    INT32_LESS_EQUAL(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32),
        ruleId = "scalar.int32.less-equal.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.LESS_EQUAL)),
    INT32_EQUAL(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32),
        ruleId = "scalar.int32.equal.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.EQUAL)),
    INT32_DIVREM(listOf(CoreNativeOperand.INT32, CoreNativeOperand.INT32), arity = 3,
        ruleId = "scalar.int32.divrem.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.DIVREM)),
    INT32_TO_EXACT(listOf(CoreNativeOperand.INT32),
        ruleId = "scalar.int32.to-exact.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.TO_EXACT)),
    INT32_WRAP(listOf(CoreNativeOperand.INT),
        ruleId = "scalar.int32.wrap.v1", scalar = CoreScalarOperation(CoreScalarType.INT32, ScalarOpcode.WRAP)),
    INT64_ADD(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64),
        ruleId = "scalar.int64.add.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.ADD)),
    INT64_SUBTRACT(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64),
        ruleId = "scalar.int64.subtract.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.SUBTRACT)),
    INT64_MULTIPLY(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64),
        ruleId = "scalar.int64.multiply.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.MULTIPLY)),
    INT64_NEGATE(listOf(CoreNativeOperand.INT64),
        ruleId = "scalar.int64.negate.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.NEGATE)),
    INT64_LESS(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64),
        ruleId = "scalar.int64.less.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.LESS)),
    INT64_LESS_EQUAL(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64),
        ruleId = "scalar.int64.less-equal.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.LESS_EQUAL)),
    INT64_EQUAL(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64),
        ruleId = "scalar.int64.equal.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.EQUAL)),
    INT64_DIVREM(listOf(CoreNativeOperand.INT64, CoreNativeOperand.INT64), arity = 3,
        ruleId = "scalar.int64.divrem.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.DIVREM)),
    INT64_TO_EXACT(listOf(CoreNativeOperand.INT64),
        ruleId = "scalar.int64.to-exact.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.TO_EXACT)),
    INT64_WRAP(listOf(CoreNativeOperand.INT),
        ruleId = "scalar.int64.wrap.v1", scalar = CoreScalarOperation(CoreScalarType.INT64, ScalarOpcode.WRAP)),
    FLOAT64_ADD(floatingPair,
        ruleId = "scalar.float64.add.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.ADD),
        intrinsic = BuiltinIntrinsic.FLOAT64_ADD),
    FLOAT64_SUBTRACT(floatingPair,
        ruleId = "scalar.float64.subtract.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.SUBTRACT),
        intrinsic = BuiltinIntrinsic.FLOAT64_SUBTRACT),
    FLOAT64_MULTIPLY(floatingPair,
        ruleId = "scalar.float64.multiply.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.MULTIPLY),
        intrinsic = BuiltinIntrinsic.FLOAT64_MULTIPLY),
    FLOAT64_NEGATE(listOf(CoreNativeOperand.FLOAT64),
        ruleId = "scalar.float64.negate.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.NEGATE),
        intrinsic = BuiltinIntrinsic.FLOAT64_NEGATE),
    FLOAT64_DIVIDE(floatingPair,
        ruleId = "scalar.float64.divide.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.DIVIDE),
        intrinsic = BuiltinIntrinsic.FLOAT64_DIVIDE),
    FLOAT64_COMPARE(floatingPair,
        ruleId = "scalar.float64.compare.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.COMPARE),
        intrinsic = BuiltinIntrinsic.FLOAT64_COMPARE),
    FLOAT64_EQUAL(floatingPair,
        ruleId = "scalar.float64.equal.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.EQUAL),
        intrinsic = BuiltinIntrinsic.FLOAT64_EQUAL),
    FLOAT64_LESS(floatingPair,
        ruleId = "scalar.float64.less.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.LESS),
        intrinsic = BuiltinIntrinsic.FLOAT64_LESS),
    FLOAT64_LE(floatingPair,
        ruleId = "scalar.float64.less-equal.v1", scalar = CoreScalarOperation(CoreScalarType.FLOAT64, ScalarOpcode.LESS_EQUAL),
        intrinsic = BuiltinIntrinsic.FLOAT64_LE),
    FLOAT64_ZERO(listOf(CoreNativeOperand.BOOL),
        ruleId = "scalar.float64.zero.v1", intrinsic = BuiltinIntrinsic.FLOAT64_ZERO),
    FLOAT64_INFINITY(listOf(CoreNativeOperand.BOOL),
        ruleId = "scalar.float64.infinity.v1", intrinsic = BuiltinIntrinsic.FLOAT64_INFINITY),
    FLOAT64_FROM_NAT(listOf(CoreNativeOperand.NAT),
        ruleId = "scalar.float64.from-nat.v1", intrinsic = BuiltinIntrinsic.FLOAT64_FROM_NAT, reducesInKernel = false),
    FLOAT64_FROM_INT(listOf(CoreNativeOperand.INT),
        ruleId = "scalar.float64.from-int.v1", intrinsic = BuiltinIntrinsic.FLOAT64_FROM_INT, reducesInKernel = false),
    FLOAT64_FROM_DECIMAL(listOf(CoreNativeOperand.BOOL, CoreNativeOperand.NAT, CoreNativeOperand.INT),
        ruleId = "scalar.float64.from-decimal.v1", intrinsic = BuiltinIntrinsic.FLOAT64_FROM_DECIMAL, reducesInKernel = false),
    FLOAT64_TRUNCATE_TO_INT(listOf(CoreNativeOperand.FLOAT64),
        ruleId = "scalar.float64.truncate-to-int.v1", intrinsic = BuiltinIntrinsic.FLOAT64_TRUNCATE_TO_INT, reducesInKernel = false),
    FLOAT64_TO_INT_EXACT(listOf(CoreNativeOperand.FLOAT64),
        ruleId = "scalar.float64.to-int-exact.v1", intrinsic = BuiltinIntrinsic.FLOAT64_TO_INT_EXACT, reducesInKernel = false),
    FLOAT64_TO_NAT_EXACT(listOf(CoreNativeOperand.FLOAT64),
        ruleId = "scalar.float64.to-nat-exact.v1", intrinsic = BuiltinIntrinsic.FLOAT64_TO_NAT_EXACT, reducesInKernel = false),
    // Execution only. Logical reduction uses the checked Float64 constructor cases.
    FLOAT64_VALUE_EQUAL(floatingPair, ruleId = "scalar.float64.value-equal.v1",
        intrinsic = BuiltinIntrinsic.FLOAT64_VALUE_EQUAL, reducesInKernel = false),
    ;

    val returnsBoolean: Boolean get() = when (this) {
        EQUAL, NAT_EQUAL, NAT_LE, FLOAT64_VALUE_EQUAL -> true
        else -> scalar?.returnsBoolean == true
    }

    val takesBoolean: Boolean get() = operands.singleOrNull() == CoreNativeOperand.BOOL

    companion object {
        fun forIntrinsic(intrinsic: IntrinsicOperation): CoreNativeOperation = entries.single { it.intrinsic == intrinsic }
    }
}

internal class CoreNativeRule private constructor(
    val operation: CoreNativeOperation,
    val declaration: LDeclaration,
    val dependencies: Map<LName, LDeclaration>,
    private val booleans: CoreNativeBooleanResult?,
    private val pairConstructor: LymTerm?,
    private val optionalCharacter: CoreNativeOptionResult?,
    private val floatingOrdering: CoreNativeFloatOrdering?,
) {
    val fastNaturalBinary get() = operation.reducesInKernel && operation.operands == naturalPair && operation.arity == 2 &&
        operation != CoreNativeOperation.NAT_DIVREM_SUCC
    val arity get() = operation.arity
    val operandCount get() = operation.operands.size
    val takesBoolean get() = operation.takesBoolean

    fun operand(
        index: Int,
        value: LymTerm,
        environment: LymEnvironment,
        expose: (LymTerm) -> LymTerm = { it },
    ): CoreLiteral? = when (operation.operands[index]) {
        CoreNativeOperand.TEXT -> (value as? LymTerm.Literal)?.value as? CoreLiteral.TextValue
            ?: environment.textPrimitives?.decode(value, expose)?.let(CoreLiteral::TextValue)
        CoreNativeOperand.NAT -> (value as? LymTerm.Literal)?.value as? CoreLiteral.NatValue
            ?: environment.natPrimitives?.concreteValue(value) { it }?.let(CoreLiteral::NatValue)
        CoreNativeOperand.INT -> (value as? LymTerm.Literal)?.value as? CoreLiteral.IntValue
        else -> operation.operands[index].scalar?.let(environment.scalars.byType::get)?.read(value) { it }
    }

    fun compute(left: BigInteger, right: BigInteger): LymTerm = when (operation) {
        CoreNativeOperation.NAT_ADD -> CorePrelude.natLiteral(left + right)
        CoreNativeOperation.NAT_MULTIPLY -> CorePrelude.natLiteral(left * right)
        CoreNativeOperation.NAT_SUBTRACT -> CorePrelude.natLiteral((left - right).max(BigInteger.ZERO))
        CoreNativeOperation.NAT_MINIMUM -> CorePrelude.natLiteral(left.min(right))
        CoreNativeOperation.NAT_EQUAL -> boolean(left == right)
        CoreNativeOperation.NAT_LE -> boolean(left <= right)
        CoreNativeOperation.INT_DIFFERENCE -> integer(left - right)
        else -> error("not a binary Nat operation: $operation")
    }

    fun compute(left: Int, right: Int): LymTerm = when (operation) {
        CoreNativeOperation.NAT_ADD -> natural(left.toLong() + right)
        CoreNativeOperation.NAT_MULTIPLY -> natural(left.toLong() * right)
        CoreNativeOperation.NAT_SUBTRACT -> CorePrelude.natLiteral((left - right).coerceAtLeast(0))
        CoreNativeOperation.NAT_MINIMUM -> CorePrelude.natLiteral(minOf(left, right))
        CoreNativeOperation.NAT_EQUAL -> boolean(left == right)
        CoreNativeOperation.NAT_LE -> boolean(left <= right)
        CoreNativeOperation.INT_DIFFERENCE -> integer(BigInteger.valueOf(left.toLong() - right))
        else -> error("not a binary Nat operation: $operation")
    }

    fun compute(operands: List<CoreLiteral>, environment: LymEnvironment): LymTerm? {
        if (floatingOrdering != null) {
            return floatingOrdering.compare((operands[0] as CoreLiteral.Float64Value).value,
                (operands[1] as CoreLiteral.Float64Value).value)
        }
        operation.scalar?.let { scalar ->
            return if (scalar.returnsBoolean) boolean(scalar.compare(operands)) else scalar.compute(operands, ::product)
        }
        if (fastNaturalBinary) return compute((operands[0] as CoreLiteral.NatValue).value, (operands[1] as CoreLiteral.NatValue).value)
        fun text(index: Int) = (operands[index] as CoreLiteral.TextValue).value
        fun natural(index: Int) = (operands[index] as CoreLiteral.NatValue).value
        fun offset(index: Int) = (operands[index] as CoreLiteral.NatValue).intValueOrNegative()
        fun signed(index: Int) = (operands[index] as CoreLiteral.IntValue).value
        fun clip(value: String): Int {
            val index = offset(1)
            return if (index < 0) value.length else minOf(index, value.length)
        }
        return when (operation) {
            CoreNativeOperation.NAT_PREDECESSOR -> CorePrelude.natLiteral((natural(0) - BigInteger.ONE).max(BigInteger.ZERO))
            CoreNativeOperation.LENGTH -> CorePrelude.natLiteral(text(0).length)
            CoreNativeOperation.CONCAT -> CorePrelude.textLiteral(text(0) + text(1))
            CoreNativeOperation.EQUAL -> boolean(text(0) == text(1))
            CoreNativeOperation.TAKE -> text(0).let { CorePrelude.textLiteral(it.substring(0, clip(it))) }
            CoreNativeOperation.DROP -> text(0).let { CorePrelude.textLiteral(it.substring(clip(it))) }
            CoreNativeOperation.GET -> {
                val value = text(0)
                clip(value).takeIf { it < value.length }?.let { environment.textPrimitives?.encodeUnit(value[it]) }
            }
            CoreNativeOperation.GET_OPTION -> {
                val value = text(0)
                val layout = environment.textPrimitives ?: return null
                val index = clip(value)
                checkNotNull(optionalCharacter).construct(if (index >= value.length) null else layout.encodeUnit(value[index]))
            }
            CoreNativeOperation.SUBSTRING -> {
                val value = text(0)
                val start = offset(1)
                val end = offset(2)
                if (start < 0 || end < start || end > value.length) null
                else CorePrelude.textLiteral(value.substring(start, end))
            }
            CoreNativeOperation.NAT_DIVREM, CoreNativeOperation.NAT_DIVREM_SUCC -> {
                val divisor = if (operation == CoreNativeOperation.NAT_DIVREM_SUCC) natural(1) + BigInteger.ONE else natural(1)
                if (divisor.signum() == 0) return null
                val (quotient, remainder) = natural(0).divideAndRemainder(divisor)
                product(CorePrelude.natLiteral(quotient), CorePrelude.natLiteral(remainder))
            }
            CoreNativeOperation.INT_DIVREM, CoreNativeOperation.INT_TRUNCATING_DIVREM -> {
                val divisor = signed(1)
                if (divisor.signum() == 0) return null
                var (quotient, remainder) = signed(0).divideAndRemainder(divisor)
                if (operation == CoreNativeOperation.INT_TRUNCATING_DIVREM) return product(integer(quotient), integer(remainder))
                if (remainder.signum() < 0) {
                    remainder += divisor.abs()
                    quotient -= BigInteger.valueOf(divisor.signum().toLong())
                }
                product(integer(quotient), CorePrelude.natLiteral(remainder))
            }
            else -> error("unhandled native operation $operation")
        }
    }

    fun computeBooleanOperand(operand: LymTerm): LymTerm? {
        val negative = checkNotNull(booleans).read(operand) ?: return null
        val result = when (operation) {
            CoreNativeOperation.FLOAT64_ZERO -> if (negative) -0.0 else 0.0
            CoreNativeOperation.FLOAT64_INFINITY -> if (negative) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
            else -> error("not a unary Boolean operation: $operation")
        }
        return LymTerm.Literal(CoreLiteral.Float64Value.of(result))
    }

    private fun product(first: LymTerm, second: LymTerm): LymTerm = checkNotNull(pairConstructor).app(first).app(second)

    private fun integer(value: BigInteger): LymTerm = LymTerm.Literal(CoreLiteral.IntValue(value))

    private fun natural(value: Long): LymTerm = if (value <= Int.MAX_VALUE) CorePrelude.natLiteral(value.toInt())
        else CorePrelude.natLiteral(BigInteger.valueOf(value))

    private fun boolean(value: Boolean): LymTerm = checkNotNull(booleans).select(value)

    fun availableIn(environment: LymEnvironment): Boolean =
        operation.operands.all { operand ->
            when (operand) {
                CoreNativeOperand.NAT -> environment.natPrimitives != null
                CoreNativeOperand.INT -> environment.intPrimitives != null
                CoreNativeOperand.TEXT -> environment.textPrimitives != null
                CoreNativeOperand.BOOL -> true
                else -> operand.scalar in environment.scalars.byType
            }
        } && (operation.scalar == null || operation.scalar.kind in environment.scalars.byType) &&
            operation.intrinsic?.resultType?.hasRequiredResultLayouts(environment) != false &&
            installedIn(environment.declarationsByName)

    private fun IntrinsicType.hasRequiredResultLayouts(environment: LymEnvironment): Boolean = when (this) {
        IntrinsicType.NAT -> environment.natPrimitives != null
        IntrinsicType.INT, IntrinsicType.FLOAT64_TRUNCATED_INT, IntrinsicType.FLOAT64_INTEGER_FAILURE -> environment.intPrimitives != null
        IntrinsicType.FLOAT64 -> CoreScalarType.FLOAT64 in environment.scalars.byType
        is IntrinsicType.Result -> success.hasRequiredResultLayouts(environment) && failure.hasRequiredResultLayouts(environment)
        else -> true
    }

    fun installedIn(declarations: Map<LName, LDeclaration>): Boolean =
        dependencies.all { (name, implementation) -> declarations[name] === implementation }

    companion object {
        private val PAIR = CorePrelude.name("Pair")
        private val OPTION = CorePrelude.name("Option")
        /** The Prelude producer selects the checked declaration for the intrinsic. */
        fun bindPrelude(environment: LymEnvironment, operation: CoreNativeOperation, declaration: LDeclaration): CoreNativeRule? {
            if (environment.lookup(declaration.name) !== declaration) return null
            if (declaration.kind != LDeclarationKind.CHECKED_DEFINITION || declaration.universeParameters.isNotEmpty()) return null
            if (operation.reducesInKernel && declaration.transparency != CoreTransparency.TRANSPARENT) return null
            val signature = declaration.type.telescope()
            if (signature.parameters.size != operation.arity) return null
            for ((operand, parameter) in operation.operands.zip(signature.parameters)) {
                val type = operandType(environment, operand) ?: return null
                if (parameter.type != type) return null
            }
            val natural = environment.natPrimitives?.type
            val scalar = operation.scalar
            val pairConstructor = when {
                scalar != null && scalar.opcode == ScalarOpcode.DIVREM -> {
                    val type = environment.scalars.byType[scalar.kind]?.type ?: return null
                    checkedPairConstructor(environment, signature.result, type, type) ?: return null
                }
                operation == CoreNativeOperation.NAT_DIVREM || operation == CoreNativeOperation.NAT_DIVREM_SUCC -> {
                    val nat = natural ?: return null
                    checkedPairConstructor(environment, signature.result, nat, nat) ?: return null
                }
                operation == CoreNativeOperation.INT_DIVREM || operation == CoreNativeOperation.INT_TRUNCATING_DIVREM -> {
                    val integer = environment.intPrimitives?.type ?: return null
                    val remainder = if (operation == CoreNativeOperation.INT_TRUNCATING_DIVREM) integer else natural ?: return null
                    checkedPairConstructor(environment, signature.result, integer, remainder) ?: return null
                }
                else -> null
            }
            val optionalCharacter = if (operation == CoreNativeOperation.GET_OPTION) {
                val unit = environment.textPrimitives?.unitType ?: return null
                checkedOptionConstructors(environment, signature.result, unit) ?: return null
            } else null
            val resultMatches = when {
                pairConstructor != null || optionalCharacter != null -> true
                !operation.reducesInKernel -> signature.result == checkedTargetResultType(environment, checkNotNull(operation.intrinsic).resultType)
                else -> signature.result == resultType(environment, operation)
            }
            if (!resultMatches) return null
            val dependencies = bundledCoreDependencies(environment, listOf(declaration.name)) ?: return null
            val booleans = if (operation.returnsBoolean || CoreNativeOperand.BOOL in operation.operands) {
                CoreNativeBooleanResult.checked(environment, dependencies) ?: return null
            } else null
            val ordering = if (operation == CoreNativeOperation.FLOAT64_COMPARE) {
                CoreNativeFloatOrdering.checked(environment, dependencies) ?: return null
            } else null
            return CoreNativeRule(operation, declaration, dependencies, booleans, pairConstructor, optionalCharacter, ordering)
        }

        private fun checkedPairConstructor(
            environment: LymEnvironment, result: LymTerm, first: LymTerm, second: LymTerm,
        ): LymTerm? {
            val (head, arguments) = result.applicationSpine()
            val pair = head as? LymTerm.Const ?: return null
            if (pair.name != PAIR || arguments != listOf(first, second)) return null
            val family = environment.lookupInductive(pair.name) as? LRecordClass ?: return null
            if (family.parameterCount != 2 || family.indexCount != 0 || family.fieldCount != 2 ||
                pair.levels.size != family.universeParameters.size) return null
            val constructor = family.constructors.singleOrNull { it.name == family.constructorName } ?: return null
            if (environment.lookup(pair.name) !== family.declaration || environment.lookup(constructor.name) !== constructor.declaration) return null

            val type = specializedConstructorType(family, constructor, pair.levels, arguments) ?: return null
            if (type != LymTerm.Pi(null, first, LymTerm.Pi(null, second, result))) return null
            return LymTerm.Const(constructor.name, pair.levels).apps(arguments)
        }

        private fun checkedOptionConstructors(environment: LymEnvironment, result: LymTerm, element: LymTerm): CoreNativeOptionResult? {
            val (head, arguments) = result.applicationSpine()
            val option = head as? LymTerm.Const ?: return null
            if (option.name != OPTION || arguments != listOf(element)) return null
            val family = environment.lookupInductive(option.name) ?: return null
            if (family.parameterCount != 1 || family.indexCount != 0 || family.constructors.size != 2 ||
                option.levels.size != family.universeParameters.size || environment.lookup(option.name) !== family.declaration) return null
            val types = family.constructors.associateWith { constructor ->
                if (environment.lookup(constructor.name) !== constructor.declaration) return null
                specializedConstructorType(family, constructor, option.levels, arguments) ?: return null
            }
            val none = types.entries.singleOrNull { it.value == result }?.key ?: return null
            val some = types.entries.singleOrNull { it.value == LymTerm.Pi(null, element, result) }?.key ?: return null
            return CoreNativeOptionResult(LymTerm.Const(none.name, option.levels).apps(arguments),
                LymTerm.Const(some.name, option.levels).apps(arguments))
        }

        private fun checkedTargetResultType(environment: LymEnvironment, intrinsicType: IntrinsicType): LymTerm? {
            val bool = CorePrelude.boolType()
            val integer = environment.intPrimitives?.type
            return when (intrinsicType) {
                IntrinsicType.NAT -> environment.natPrimitives?.type
                IntrinsicType.INT -> integer
                IntrinsicType.BOOL -> bool
                IntrinsicType.FLOAT64 -> environment.scalars.byType[CoreScalarType.FLOAT64]?.type
                IntrinsicType.FLOAT64_DECIMAL_FAILURE -> checkedTargetVariant(environment, CorePrelude.FLOAT64_DECIMAL_FAILURE,
                    listOf("coefficientTooWide" to emptyList(), "overflow" to listOf(bool), "underflow" to listOf(bool)))
                IntrinsicType.FLOAT64_INTEGER_FAILURE -> {
                    if (integer == null) return null
                    checkedTargetVariant(environment, CorePrelude.FLOAT64_INTEGER_FAILURE,
                        listOf("nan" to emptyList(), "infinite" to listOf(bool), "fractional" to listOf(integer), "negative" to listOf(integer)))
                }
                IntrinsicType.FLOAT64_TRUNCATED_INT -> {
                    if (integer == null) return null
                    val record = environment.lookupInductive(CorePrelude.FLOAT64_TRUNCATED_INT) as? LRecordClass ?: return null
                    val result = LymTerm.Const(record.name)
                    if (record.type != type(0) || record.constructorName != record.name.child("intro") || record.fieldCount != 2) return null
                    result.takeIf {
                        matchesConstructors(environment, record, emptyList(), emptyList(),
                            listOf("intro" to LymTerm.Pi(null, integer, LymTerm.Pi(null, bool, result))))
                    }
                }
                is IntrinsicType.Result -> {
                    val success = checkedTargetResultType(environment, intrinsicType.success) ?: return null
                    val failure = checkedTargetResultType(environment, intrinsicType.failure) ?: return null
                    val family = environment.lookupInductive(CorePrelude.RESULT) ?: return null
                    val levels = listOf(level(0), level(0))
                    val arguments = listOf(success, failure)
                    val result = LymTerm.Const(family.name, levels).apps(arguments)
                    result.takeIf {
                        matchesConstructors(environment, family, levels, arguments,
                            listOf("ok" to LymTerm.Pi(null, success, result), "err" to LymTerm.Pi(null, failure, result)))
                    }
                }
                else -> null
            }
        }

        private fun checkedTargetVariant(
            environment: LymEnvironment, name: LName, cases: List<Pair<String, List<LymTerm>>>,
        ): LymTerm? {
            val family = environment.lookupInductive(name) ?: return null
            if (family is LRecordClass || family.type != type(0)) return null
            val result: LymTerm = LymTerm.Const(name)
            val expected = cases.map { (label, fields) ->
                label to fields.foldRight(result) { field, codomain -> LymTerm.Pi(null, field, codomain) }
            }
            return result.takeIf { matchesConstructors(environment, family, emptyList(), emptyList(), expected) }
        }

        private fun matchesConstructors(
            environment: LymEnvironment,
            family: LInductiveClass,
            levels: List<CoreLevel>,
            arguments: List<LymTerm>,
            expected: List<Pair<String, LymTerm>>,
        ): Boolean {
            if (environment.lookup(family.name) !== family.declaration || family.parameterCount != arguments.size ||
                family.indexCount != 0 || family.universeParameters.size != levels.size ||
                family.constructors.size != expected.size) return false
            return family.constructors.zip(expected).all { (constructor, signature) ->
                constructor.name == family.name.child(signature.first) &&
                    environment.lookup(constructor.name) === constructor.declaration &&
                    specializedConstructorType(family, constructor, levels, arguments) == signature.second
            }
        }

        private fun specializedConstructorType(
            family: LInductiveClass, constructor: LConstructor, levels: List<CoreLevel>, arguments: List<LymTerm>,
        ): LymTerm? {
            var type = constructor.type.instantiateLevels(family.universeParameters.zip(levels).toMap())
            for (argument in arguments) {
                val parameter = type as? LymTerm.Pi ?: return null
                type = parameter.codomain.instantiateArguments(listOf(argument))
            }
            return type
        }

        private fun operandType(environment: LymEnvironment, operand: CoreNativeOperand): LymTerm? = when (operand) {
            CoreNativeOperand.NAT -> environment.natPrimitives?.type
            CoreNativeOperand.INT -> environment.intPrimitives?.type
            CoreNativeOperand.TEXT -> environment.textPrimitives?.type
            CoreNativeOperand.BOOL -> CorePrelude.boolType()
            else -> operand.scalar?.let(environment.scalars.byType::get)?.type
        }

        private fun resultType(environment: LymEnvironment, operation: CoreNativeOperation): LymTerm? {
            if (operation.returnsBoolean) return CorePrelude.boolType()
            val nat = LymTerm.Const(CorePrelude.NAT)
            val integer = LymTerm.Const(CorePrelude.INT)
            val scalar = operation.scalar
            if (scalar != null) {
                val type = environment.scalars.byType[scalar.kind]?.type ?: return null
                return when (scalar.opcode) {
                    ScalarOpcode.DIVREM -> null
                    ScalarOpcode.TO_EXACT -> if (scalar.kind == CoreScalarType.UINT16) nat else integer
                    ScalarOpcode.COMPARE -> LymTerm.Const(CorePrelude.name("Float64Ordering"))
                    else -> type
                }
            }
            return when (operation) {
                CoreNativeOperation.LENGTH, CoreNativeOperation.NAT_ADD, CoreNativeOperation.NAT_MULTIPLY,
                CoreNativeOperation.NAT_SUBTRACT, CoreNativeOperation.NAT_PREDECESSOR, CoreNativeOperation.NAT_MINIMUM -> nat
                CoreNativeOperation.INT_DIFFERENCE -> environment.intPrimitives?.type
                CoreNativeOperation.FLOAT64_ZERO, CoreNativeOperation.FLOAT64_INFINITY -> environment.scalars.byType[CoreScalarType.FLOAT64]?.type
                CoreNativeOperation.GET -> environment.textPrimitives?.unitType
                CoreNativeOperation.CONCAT, CoreNativeOperation.TAKE, CoreNativeOperation.DROP,
                CoreNativeOperation.SUBSTRING -> environment.textPrimitives?.type
                else -> null
            }
        }
    }
}

private class CoreNativeOptionResult(private val none: LymTerm, private val some: LymTerm) {
    fun construct(value: LymTerm?): LymTerm = if (value == null) none else some.app(value)
}

/** Float comparisons return one of the checked ordering constructors. */
private class CoreNativeFloatOrdering(
    private val less: LymTerm.Const, private val equal: LymTerm.Const,
    private val greater: LymTerm.Const, private val unordered: LymTerm.Const,
) {
    fun compare(left: Double, right: Double): LymTerm.Const = when {
        left.isNaN() || right.isNaN() -> unordered
        left < right -> less
        left > right -> greater
        else -> equal
    }

    companion object {
        fun checked(environment: LymEnvironment, dependencies: Map<LName, LDeclaration>): CoreNativeFloatOrdering? {
            val name = CorePrelude.name("Float64Ordering")
            val family = environment.lookupInductive(name) ?: return null
            if (family.constructors.size != 4 || dependencies[name] !== family.declaration) return null
            fun constructor(spelling: String): LymTerm.Const? {
                val member = family.constructors.singleOrNull { it.name == name.child(spelling) } ?: return null
                if (member.type != LymTerm.Const(name) || dependencies[member.name] !== member.declaration) return null
                return LymTerm.Const(member.name)
            }
            return CoreNativeFloatOrdering(constructor("less") ?: return null, constructor("equal") ?: return null,
                constructor("greater") ?: return null, constructor("unordered") ?: return null)
        }
    }
}

/** The Boolean constructors in the native rule's authorized definition closure. */
internal class CoreNativeBooleanResult private constructor(
    private val onTrue: LymTerm.Const,
    private val onFalse: LymTerm.Const,
) {
    fun select(value: Boolean): LymTerm.Const = if (value) onTrue else onFalse

    fun read(value: LymTerm): Boolean? = when (value) {
        onTrue -> true
        onFalse -> false
        else -> null
    }

    companion object {
        fun checked(environment: LymEnvironment, dependencies: Map<LName, LDeclaration>): CoreNativeBooleanResult? {
            val family = environment.lookupInductive(CorePrelude.BOOL) ?: return null
            if (family.constructors.size != 2 || dependencies[family.name] !== family.declaration) return null
            fun constructor(spelling: String): LymTerm.Const? {
                val member = family.constructors.singleOrNull { it.name.value.substringAfterLast('.') == spelling } ?: return null
                if (member.type != CorePrelude.boolType() || dependencies[member.name] !== member.declaration) return null
                return LymTerm.Const(member.name)
            }
            return CoreNativeBooleanResult(constructor("true") ?: return null, constructor("false") ?: return null)
        }
    }
}

/** Rebind a bundled rule's support to the installed declarations without comparing reference implementations. */
internal fun bundledCoreDependencies(environment: LymEnvironment, roots: List<LName>): Map<LName, LDeclaration>? {
    val pending = ArrayDeque(roots)
    val declarations = linkedMapOf<LName, LDeclaration>()
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        if (name in declarations) continue
        val declaration = environment.lookup(name) ?: return null
        declarations[name] = declaration
        pending.addAll(termDependencies(declaration.type, declaration.value))
        val family = environment.lookupInductive(name) ?: continue
        pending.addAll(family.recursor.blockInductiveNames)
        pending.addLast(family.recursor.recursorName)
        for (constructor in family.constructors) pending.addLast(constructor.name)
        if (family is LRecordClass) pending.addAll(family.projectionNames)
    }
    return java.util.Map.copyOf(declarations)
}
