package lymc.core

import java.math.BigInteger
import lymc.intrinsic.FixedWidthInteger

internal enum class CoreScalarType(sourceName: String, val fixedWidth: FixedWidthInteger? = null) {
    UINT16(FixedWidthInteger.UINT16),
    INT32(FixedWidthInteger.INT32),
    INT64(FixedWidthInteger.INT64),
    FLOAT64("Float64");

    private constructor(kind: FixedWidthInteger) : this(kind.sourceName, kind)

    val nameInCore = CorePrelude.name(sourceName)
    val ruleId = "scalar.${sourceName.lowercase()}.v1"

    companion object {
        val byName = entries.associateBy { it.nameInCore }

        fun forFixedWidth(kind: FixedWidthInteger): CoreScalarType = entries.single { it.fixedWidth == kind }
    }
}

internal val CoreLiteral.ScalarValue.scalarType: CoreScalarType
    get() = when (this) {
        is CoreLiteral.UInt16Value -> CoreScalarType.UINT16
        is CoreLiteral.Int32Value -> CoreScalarType.INT32
        is CoreLiteral.Int64Value -> CoreScalarType.INT64
        is CoreLiteral.Float64Value -> CoreScalarType.FLOAT64
    }

internal fun CoreLiteral.ScalarValue.renderScalar(): String = when (this) {
    is CoreLiteral.UInt16Value -> value.code.toString()
    is CoreLiteral.Int32Value -> value.toString()
    is CoreLiteral.Int64Value -> value.toString()
    is CoreLiteral.Float64Value -> value.toString()
}

/** Constructor views for scalar literals supplied by the compiler's bundled Prelude. */
internal class CoreScalarPrimitives private constructor(
    val kind: CoreScalarType,
    private val family: LInductiveClass,
    private val packing: BoundedConstructor,
    private val nan: LymTerm.Const?,
    private val rawBits: BoundedConstructor?,
    private val dependencies: Map<LName, LDeclaration>,
    private val naturals: CoreNatPrimitives,
    private val integers: CoreIntPrimitives?,
) {
    val type = LymTerm.Const(family.name)
    val packed get() = packing.head
    val requiredNames get() = dependencies.keys
    val constructorNames get() = listOfNotNull(packed.name, nan?.name)

    fun installedIn(declarations: Map<LName, LDeclaration>, inductives: Map<LName, LInductiveClass>): Boolean =
        inductives[family.name] === family && dependencies.all { (name, declaration) -> declarations[name] === declaration } &&
            naturals.installedIn(declarations, inductives) && integers?.installedIn(declarations, inductives) != false

    fun sameRegistration(other: CoreScalarPrimitives): Boolean = family === other.family

    fun owns(recursor: CoreRecursor): Boolean = family.recursor === recursor

    fun constructorView(literal: CoreLiteral.ScalarValue): LymTermSpine = when (literal) {
        is CoreLiteral.UInt16Value -> packing.view(CorePrelude.natLiteral(BigInteger.valueOf(literal.value.code.toLong())))
        is CoreLiteral.Int32Value -> packing.view(integer(literal.value.toLong()))
        is CoreLiteral.Int64Value -> packing.view(integer(literal.value))
        is CoreLiteral.Float64Value -> {
            if (literal.value.isNaN()) LymTermSpine(checkNotNull(nan), emptyList())
            else {
                val bits = checkNotNull(rawBits).view(CorePrelude.natLiteral(unsigned(literal.bits))).rebuild()
                packing.view(bits)
            }
        }
    }

    fun read(term: LymTerm, expose: (LymTerm) -> LymTerm): CoreLiteral.ScalarValue? {
        val exposed = expose(term)
        val literal = (exposed as? LymTerm.Literal)?.value as? CoreLiteral.ScalarValue
        if (literal != null) return literal.takeIf { it.scalarType == kind }
        val spine = exposed.applicationSpine()
        val head = spine.head as? LymTerm.Const ?: return null
        return fromConstructor(head, spine.arguments, expose)
    }

    fun fromConstructor(head: LymTerm.Const, fields: List<LymTerm>, expose: (LymTerm) -> LymTerm): CoreLiteral.ScalarValue? {
        if (head == nan && fields.isEmpty()) return CoreLiteral.Float64Value.of(Double.NaN)
        if (head != packed || fields.size != 2) return null
        val value = fields[0]
        return when (kind) {
            CoreScalarType.UINT16 -> {
                val raw = naturals.concreteValue(value, expose) ?: return null
                if (raw.bitLength() > Char.SIZE_BITS) null else CoreLiteral.UInt16Value(raw.toInt().toChar())
            }
            CoreScalarType.INT32, CoreScalarType.INT64 -> {
                val signed = exactInteger(expose(value), expose) ?: return null
                if (kind == CoreScalarType.INT32) {
                    if (signed.bitLength() >= Int.SIZE_BITS) null else CoreLiteral.Int32Value(signed.toInt())
                } else {
                    if (signed.bitLength() >= Long.SIZE_BITS) null else CoreLiteral.Int64Value(signed.toLong())
                }
            }
            CoreScalarType.FLOAT64 -> {
                val bits = expose(value).applicationSpine()
                if (bits.head != rawBits?.head || bits.arguments.size != 2) return null
                val raw = naturals.concreteValue(bits.arguments[0], expose) ?: return null
                if (raw.bitLength() > Long.SIZE_BITS) return null
                val float = Double.fromBits(raw.toLong())
                if (float.isNaN()) null else CoreLiteral.Float64Value.of(float)
            }
        }
    }

    private fun exactInteger(value: LymTerm, expose: (LymTerm) -> LymTerm): BigInteger? {
        ((value as? LymTerm.Literal)?.value as? CoreLiteral.IntValue)?.let { return it.value }
        val spine = value.applicationSpine()
        val head = spine.head as? LymTerm.Const ?: return null
        val field = spine.arguments.singleOrNull() ?: return null
        return (checkNotNull(integers).literalFromConstructor(head, field, expose)?.value as? CoreLiteral.IntValue)?.value
    }

    private class BoundedConstructor(val head: LymTerm.Const, private val proof: LymTerm) {
        fun view(value: LymTerm): LymTermSpine = LymTermSpine(head, listOf(value, proof))
    }

    companion object {
        private val floatBitsName = CorePrelude.name("Float64Bits")
        private val unsignedLongMaximum = BigInteger.ONE.shiftLeft(Long.SIZE_BITS).subtract(BigInteger.ONE)

        private fun integer(value: Long): LymTerm = LymTerm.Literal(CoreLiteral.IntValue(BigInteger.valueOf(value)))
        private fun unsigned(value: Long): BigInteger =
            if (value >= 0) BigInteger.valueOf(value) else BigInteger.valueOf(value and Long.MAX_VALUE).setBit(63)

        /** The compiler-owned Prelude provides the range and encoding laws for this literal view. */
        fun bindPrelude(
            environment: LymEnvironment, kind: CoreScalarType, naturalOrder: LName? = null,
            signedRange: LName? = null, floatNaNPredicate: LName? = null,
        ): CoreScalarPrimitives? {
            val naturals = environment.natPrimitives ?: return null
            val fixedWidth = kind.fixedWidth
            val integers = if (fixedWidth?.signed == true) environment.intPrimitives ?: return null else null
            val floating = fixedWidth == null
            val family = closedFamily(environment, kind.nameInCore, if (floating) 2 else 1) ?: return null
            val bool = closedFamily(environment, CorePrelude.BOOL, 2) ?: return null
            val onTrue = bool.checkedConstructor("true", 0)?.takeIf { it.type == CorePrelude.boolType() } ?: return null
            val onFalse = bool.checkedConstructor("false", 0)?.takeIf { it.type == CorePrelude.boolType() } ?: return null

            val packed = family.checkedConstructor(if (floating) "number" else "packed", 2) ?: return null
            val nan = if (floating) {
                val constructor = family.checkedConstructor("nan", 0) ?: return null
                if (constructor.type != LymTerm.Const(family.name)) return null
                LymTerm.Const(constructor.name)
            } else null
            val bitsFamily = if (floating) closedFamily(environment, floatBitsName, 1) ?: return null else null
            val bits = bitsFamily?.let {
                val constructor = it.checkedConstructor("packed", 2) ?: return null
                boundedConstructor(environment, it, constructor, naturals.type, onTrue, naturalOrder ?: return null,
                    unsignedLongMaximum, allowComputedBound = true) ?: return null
            }
            val packing = if (fixedWidth != null) {
                val magnitudeBits = if (fixedWidth.signed) fixedWidth.bits - 1 else fixedWidth.bits
                val maximum = BigInteger.ONE.shiftLeft(magnitudeBits).subtract(BigInteger.ONE)
                val payload = integers?.type ?: naturals.type
                val range = (if (fixedWidth.signed) signedRange else naturalOrder) ?: return null
                boundedConstructor(environment, family, packed, payload, onTrue, range, maximum)
            } else {
                boundedConstructor(environment, family, packed, LymTerm.Const(floatBitsName),
                    onFalse, floatNaNPredicate ?: return null)
            } ?: return null
            val roots = listOfNotNull(family.name, packed.name, nan?.name, bitsFamily?.name, bits?.head?.name,
                bool.name, onTrue.name, onFalse.name, CorePrelude.EQ_REFL)
            val dependencies = bundledCoreDependencies(environment, roots) ?: return null
            return CoreScalarPrimitives(kind, family, packing, nan, bits, dependencies, naturals, integers)
        }

        private fun closedFamily(environment: LymEnvironment, name: LName, constructorCount: Int): LInductiveClass? {
            val family = environment.lookupInductive(name) ?: return null
            val recursor = family.recursor
            val motive = recursor.motiveLevelParameter ?: return null
            return family.takeIf {
                family.origin == LDeclarationOrigin.KERNEL_GENERATED &&
                    family.type == type(0) && family.universeParameters.isEmpty() && family.parameterCount == 0 &&
                    family.constructors.size == constructorCount && environment.lookup(name) === family.declaration &&
                    environment.lookup(recursor.recursorName) === recursor.declaration &&
                    family.constructors.all { environment.lookup(it.name) === it.declaration } &&
                    recursor.inductiveName == name && recursor.blockInductiveNames == listOf(name) &&
                    recursor.parameterCount == 0 && recursor.indexCount == 0 && recursor.universeParameters == listOf(motive) &&
                    recursor.motivePolicy == CoreRecursorMotivePolicy.LARGE && recursor.constructorCases.size == constructorCount
            }
        }

        private fun LInductiveClass.checkedConstructor(member: String, fieldCount: Int): LConstructor? {
            val constructor = constructors.singleOrNull { it.name.value.endsWith(".$member") } ?: return null
            val case = recursor.constructorCaseIndex(constructor.name)?.let(recursor.constructorCases::get) ?: return null
            return constructor.takeIf {
                case.inductiveName == name && case.fieldCount == fieldCount && case.recursiveFields.isEmpty()
            }
        }

        private fun boundedConstructor(
            environment: LymEnvironment,
            family: LInductiveClass,
            constructor: LConstructor,
            payload: LymTerm,
            endpoint: LConstructor,
            predicate: LName,
            maximum: BigInteger? = null,
            allowComputedBound: Boolean = false,
        ): BoundedConstructor? {
            val (fields, result) = constructor.type.telescope()
            if (fields.size != 2 || fields[0].type != payload || result != LymTerm.Const(family.name)) return null
            val bool = CorePrelude.boolType()
            val boundValue = LymTerm.Const(endpoint.name)
            val (head, arguments) = fields[1].type.applicationSpine()
            if (head != LymTerm.Const(CorePrelude.EQ, listOf(level(1))) ||
                arguments.size != 3 || arguments[0] != bool || arguments[2] != boundValue) return null
            val (test, operands) = arguments[1].applicationSpine()
            if (test != LymTerm.Const(predicate) || operands.firstOrNull() != bound(0)) return null
            val naturals = checkNotNull(environment.natPrimitives)
            val predicateResult = if (maximum == null) {
                if (operands.size != 1) return null
                bool
            } else {
                if (operands.size != 2) return null
                val bound = operands[1]
                val literalBound = naturalBound(environment, naturals, bound)
                val matchesBound = if (literalBound != null) literalBound == maximum
                else allowComputedBound && LymKernel.matchesComputedNaturalBound(environment, bound, maximum)
                if (!matchesBound) return null
                LymTerm.Pi(null, naturals.type, bool)
            }
            val definition = environment.lookup(predicate) ?: return null
            if (definition.kind != LDeclarationKind.CHECKED_DEFINITION || definition.transparency != CoreTransparency.TRANSPARENT ||
                definition.universeParameters.isNotEmpty() || definition.type != LymTerm.Pi(null, payload, predicateResult)) return null
            return BoundedConstructor(LymTerm.Const(constructor.name), CorePrelude.eqRefl(bool, boundValue))
        }

        private fun naturalBound(environment: LymEnvironment, naturals: CoreNatPrimitives, bound: LymTerm): BigInteger? {
            val alias = (bound as? LymTerm.Const)?.let { environment.lookup(it.name) }
            val value = alias?.takeIf { it.type == naturals.type && it.transparency == CoreTransparency.TRANSPARENT }?.value
            return naturals.concreteValue(value ?: bound) { it }
        }
    }
}

internal class CoreScalarRegistry(layouts: Map<CoreScalarType, CoreScalarPrimitives>) {
    val byType: Map<CoreScalarType, CoreScalarPrimitives> = java.util.Map.copyOf(layouts)
    val byConstructor: Map<LName, CoreScalarPrimitives> = java.util.Map.copyOf(buildMap {
        for (layout in byType.values) for (constructor in layout.constructorNames) put(constructor, layout)
    })

    companion object {
        val EMPTY = CoreScalarRegistry(emptyMap())
    }
}
