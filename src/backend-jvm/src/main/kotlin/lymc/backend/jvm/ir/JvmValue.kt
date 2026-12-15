package lymc.backend.jvm.ir

import java.math.BigInteger
import lymc.intrinsic.FixedWidthInteger
import lymc.intrinsic.IntrinsicOperation
import lymc.intrinsic.IntrinsicType
import lymc.mir.MirArray
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirDataType
import lymc.mir.MirEffectType
import lymc.mir.MirErasedType
import lymc.mir.MirFunction
import lymc.mir.MirNominalType
import lymc.mir.MirResultType
import lymc.mir.MirTypeParameter
import lymc.mir.MirValueType
import lymc.mir.MirVariant
import lymc.mir.MirVariantConstructor
import lymc.mir.MirVariantField
import lymc.mir.VariantCases

sealed interface JvmResultType

/** Record slots use the physical carrier, while projections retain their instantiated type. */
internal fun JvmResultType.recordStorage(): JvmValueType = when (this) {
    is JvmValueType.Variant -> carrierLayout
    is JvmValueType -> this
    is JvmEffectType.Nominal -> JvmValueType.Erased
}

sealed interface JvmValueType : JvmResultType {
    enum class Scalar : JvmValueType { BOOLEAN, BIG_INTEGER, SIGNED_BIG_INTEGER, INT, UINT16, INT32, INT64, TEXT, FLOAT64 }
    data object Unit : JvmValueType
    /** A non-null Object carrying a value for an abstract type parameter. */
    data object Erased : JvmValueType
    data class Array(val element: JvmResultType) : JvmValueType
    data class Callable(val parameter: JvmResultType?, val result: JvmResultType) : JvmValueType

    /** An immutable carrier, keyed by its ordered physical field types. */
    class Product(fields: List<JvmValueType>) : JvmValueType {
        val fields: List<JvmValueType> = java.util.List.copyOf(fields)

        init { require(this.fields.size > 1) { "a JVM product needs multiple retained fields" } }

        override fun equals(other: Any?): Boolean = other is Product && fields == other.fields
        override fun hashCode(): Int = fields.hashCode()
    }

    /** A carrier whose fields can refer back to this instance without expanding it. */
    class Variant(
        val classifier: String, val cases: VariantCases<JvmVariantConstructor>, val specialized: Boolean = false,
    ) : JvmValueType {
        constructor(classifier: String, constructors: List<JvmVariantConstructor>, specialized: Boolean = false) :
            this(classifier, VariantCases(constructors), specialized)
        val constructors: List<JvmVariantConstructor> get() = cases.selected
        val companions: Set<String> get() = cases.companions.keys

        fun peer(target: String) = Variant(target, cases.peer(classifier, target))

        internal val carrierLayout: Variant by lazy {
            if (cases.allConstructors.none { it.fields.any { field -> field is JvmVariantField.Stored && field.needsErasure } }) {
                this
            } else Variant(classifier, cases.map { constructor ->
                JvmVariantConstructor(constructor.name, constructor.fields.map { field ->
                    when (field) {
                        is JvmVariantField.Stored -> JvmVariantField.Stored(field.storageType)
                        JvmVariantField.Self, is JvmVariantField.Peer -> field
                    }
                })
            }, specialized)
        }

        init {
            require(!specialized || cases.companions.isEmpty()) { "mutual JVM variants need uniform layouts" }
            cases.validate(classifier, JvmVariantConstructor::name) { constructor ->
                constructor.fields.mapNotNull { (it as? JvmVariantField.Peer)?.classifier }
            }
        }

        fun fieldTypes(tag: Int): List<JvmResultType> {
            val constructor = requireNotNull(constructors.getOrNull(tag)) { "unknown JVM variant constructor tag" }
            return constructor.fields.map { field ->
                when (field) {
                    is JvmVariantField.Stored -> field.type
                    JvmVariantField.Self -> this
                    is JvmVariantField.Peer -> peer(field.classifier)
                }
            }
        }

        override fun equals(other: Any?): Boolean =
            other is Variant && classifier == other.classifier && cases == other.cases && specialized == other.specialized

        override fun hashCode(): Int = 31 * (31 * classifier.hashCode() + cases.hashCode()) + specialized.hashCode()
    }
}

internal val JvmValueType.Scalar.jvmDescriptor: String get() = when (this) {
    JvmValueType.Scalar.BOOLEAN -> "Z"
    JvmValueType.Scalar.INT, JvmValueType.Scalar.INT32 -> "I"
    JvmValueType.Scalar.UINT16 -> "C"
    JvmValueType.Scalar.INT64 -> "J"
    JvmValueType.Scalar.FLOAT64 -> "D"
    JvmValueType.Scalar.TEXT -> "Ljava/lang/String;"
    JvmValueType.Scalar.BIG_INTEGER, JvmValueType.Scalar.SIGNED_BIG_INTEGER -> "Ljava/math/BigInteger;"
}

internal val FixedWidthInteger.jvmScalar: JvmValueType.Scalar get() = checkNotNull(type.scalarJvmCarrier)

private val FixedWidthInteger.jvmExactScalar: JvmValueType.Scalar get() = checkNotNull(exactType.scalarJvmCarrier)

internal val FixedWidthInteger.mirType: MirDataType get() = checkNotNull(type.scalarMirType)

internal val FixedWidthInteger.mirExactType: MirDataType get() = checkNotNull(exactType.scalarMirType)

private val IntrinsicType.scalarJvmCarrier: JvmValueType.Scalar? get() = when (this) {
    IntrinsicType.NAT -> JvmValueType.Scalar.BIG_INTEGER
    IntrinsicType.BOOL -> JvmValueType.Scalar.BOOLEAN
    IntrinsicType.INT -> JvmValueType.Scalar.SIGNED_BIG_INTEGER
    IntrinsicType.UINT16, IntrinsicType.CHAR -> JvmValueType.Scalar.UINT16
    IntrinsicType.INT32 -> JvmValueType.Scalar.INT32
    IntrinsicType.INT64 -> JvmValueType.Scalar.INT64
    IntrinsicType.FLOAT64 -> JvmValueType.Scalar.FLOAT64
    IntrinsicType.TEXT -> JvmValueType.Scalar.TEXT
    IntrinsicType.FLOAT64_ORDERING, IntrinsicType.FLOAT64_DECIMAL_FAILURE,
    IntrinsicType.FLOAT64_TRUNCATED_INT, IntrinsicType.FLOAT64_INTEGER_FAILURE,
    is IntrinsicType.Pair, is IntrinsicType.Option, is IntrinsicType.Result -> null
}

private fun IntrinsicType.acceptsJvmCarrier(type: JvmResultType): Boolean = when (this) {
    IntrinsicType.FLOAT64_ORDERING -> type == float64OrderingLayout.type
    IntrinsicType.FLOAT64_DECIMAL_FAILURE -> type == float64DecimalFailureLayout.type
    IntrinsicType.FLOAT64_TRUNCATED_INT -> type == float64TruncatedIntLayout.type
    IntrinsicType.FLOAT64_INTEGER_FAILURE -> type == float64IntegerFailureLayout.type
    is IntrinsicType.Pair -> type is JvmValueType.Product && type.fields.size == 2 &&
        (type.fields.all { it == JvmValueType.Erased } ||
            first.acceptsJvmCarrier(type.fields[0]) && second.acceptsJvmCarrier(type.fields[1]))
    is IntrinsicType.Option -> {
        if (type !is JvmValueType.Variant || type.classifier != MirBuiltinScalars.optionClassifier ||
            type.constructors.size != 2) false
        else {
            val (none, some) = type.constructors
            val payload = some.fields.singleOrNull() as? JvmVariantField.Stored
            none.name == MirBuiltinScalars.optionNoneConstructor && none.fields.isEmpty() &&
                some.name == MirBuiltinScalars.optionSomeConstructor && payload != null && element.acceptsJvmCarrier(payload.type)
        }
    }
    is IntrinsicType.Result -> type is JvmValueType.Variant &&
        type.classifier == MirBuiltinScalars.resultClassifier && type.constructors.size == 2 &&
        type.constructors[0].matchesPayload(MirBuiltinScalars.resultOkConstructor, success) &&
        type.constructors[1].matchesPayload(MirBuiltinScalars.resultErrConstructor, failure)
    else -> type == scalarJvmCarrier
}

private fun JvmVariantConstructor.matchesPayload(constructor: String, payload: IntrinsicType): Boolean =
    name == constructor && (fields.singleOrNull() as? JvmVariantField.Stored)?.let {
        payload.acceptsJvmCarrier(it.type)
    } == true

private val IntrinsicType.scalarMirType: MirDataType? get() = when (this) {
    IntrinsicType.NAT -> MirBuiltinScalars.naturalType
    IntrinsicType.BOOL -> MirBuiltinScalars.booleanType
    IntrinsicType.INT -> MirBuiltinScalars.integerType
    IntrinsicType.UINT16 -> MirBuiltinScalars.uint16Type
    IntrinsicType.INT32 -> MirBuiltinScalars.int32Type
    IntrinsicType.INT64 -> MirBuiltinScalars.int64Type
    IntrinsicType.FLOAT64 -> MirBuiltinScalars.float64Type
    IntrinsicType.CHAR -> MirBuiltinScalars.charType
    IntrinsicType.TEXT -> MirBuiltinScalars.textType
    IntrinsicType.FLOAT64_ORDERING, IntrinsicType.FLOAT64_DECIMAL_FAILURE,
    IntrinsicType.FLOAT64_TRUNCATED_INT, IntrinsicType.FLOAT64_INTEGER_FAILURE,
    is IntrinsicType.Pair, is IntrinsicType.Option, is IntrinsicType.Result -> null
}

private fun IntrinsicType.usesCanonicalJvmScalars(layoutOf: (MirValueType) -> JvmDataLayout): Boolean =
    when (this) {
        IntrinsicType.FLOAT64_ORDERING -> layoutOf(MirBuiltinScalars.float64OrderingType) == float64OrderingLayout
        IntrinsicType.FLOAT64_DECIMAL_FAILURE -> layoutOf(MirBuiltinScalars.float64DecimalFailureType) == float64DecimalFailureLayout
        IntrinsicType.FLOAT64_TRUNCATED_INT -> layoutOf(MirBuiltinScalars.float64TruncatedIntType) == float64TruncatedIntLayout
        IntrinsicType.FLOAT64_INTEGER_FAILURE -> layoutOf(MirBuiltinScalars.float64IntegerFailureType) == float64IntegerFailureLayout
        is IntrinsicType.Pair -> first.usesCanonicalJvmScalars(layoutOf) && second.usesCanonicalJvmScalars(layoutOf)
        is IntrinsicType.Option -> element.usesCanonicalJvmScalars(layoutOf)
        is IntrinsicType.Result -> success.usesCanonicalJvmScalars(layoutOf) && failure.usesCanonicalJvmScalars(layoutOf)
        else -> {
            val scalar = checkNotNull(scalarMirType)
            layoutOf(scalar) == canonicalJvmScalarLayouts.getValue(scalar)
        }
    }

internal fun IntrinsicOperation.jvmResultCarrier(
    source: MirDataType, layoutOf: (MirValueType) -> JvmDataLayout,
): JvmValueType? {
    if (!operandTypes.all { it.usesCanonicalJvmScalars(layoutOf) }) return null
    val layout = layoutOf(source)
    val matchesLayout = when (val result = resultType) {
        IntrinsicType.FLOAT64_ORDERING -> source == MirBuiltinScalars.float64OrderingType && layout == float64OrderingLayout
        IntrinsicType.FLOAT64_DECIMAL_FAILURE -> source == MirBuiltinScalars.float64DecimalFailureType && layout == float64DecimalFailureLayout
        IntrinsicType.FLOAT64_TRUNCATED_INT -> source == MirBuiltinScalars.float64TruncatedIntType && layout == float64TruncatedIntLayout
        IntrinsicType.FLOAT64_INTEGER_FAILURE ->
            source == MirBuiltinScalars.float64IntegerFailureType && layout == float64IntegerFailureLayout
        // A shared product stores both components as Object. Check their
        // actual types before accepting the erased carrier for this operation.
        is IntrinsicType.Pair -> layout is JvmDataLayout.Product && layout.fields.size == 2 &&
            result.first.acceptsJvmCarrier(layout.fields[0]) && result.second.acceptsJvmCarrier(layout.fields[1]) &&
            result.usesCanonicalJvmScalars(layoutOf)
        is IntrinsicType.Option, is IntrinsicType.Result -> layout is JvmDataLayout.Variant && result.usesCanonicalJvmScalars(layoutOf)
        else -> {
            val scalar = checkNotNull(result.scalarMirType)
            source == scalar && layout == canonicalJvmScalarLayouts.getValue(scalar)
        }
    }
    return layout.type.takeIf { matchesLayout && resultType.acceptsJvmCarrier(it) }
}

sealed interface JvmVariantField {
    data class Stored(val type: JvmResultType, val erasedByFamily: Boolean = false) : JvmVariantField {
        init { require(erasedByFamily || type is JvmValueType) { "a JVM variant object field needs erased family storage" } }

        // A nested variant already has the right JVM class. Only an Object slot needs a read conversion.
        internal val storageType: JvmValueType get() = if (erasedByFamily) JvmValueType.Erased else type.recordStorage()
        internal val needsErasure: Boolean get() = erasedByFamily || type !== storageType
        internal val fromErased: JvmResultType? get() = type.takeIf { erasedByFamily && it != JvmValueType.Erased }
    }
    data object Self : JvmVariantField
    data class Peer(val classifier: String) : JvmVariantField
}

class JvmVariantConstructor(val name: String, fields: List<JvmVariantField>) {
    val fields: List<JvmVariantField> = java.util.List.copyOf(fields)

    override fun equals(other: Any?): Boolean =
        other is JvmVariantConstructor && name == other.name && fields == other.fields

    override fun hashCode(): Int = 31 * name.hashCode() + fields.hashCode()
}

data class JvmStaticMethod(val className: String, val methodName: String) {
    init {
        require(className.split('.').all(::validIdentifier)) { "invalid JVM class name '$className'" }
        require(validIdentifier(methodName)) { "invalid JVM method name '$methodName'" }
    }

    private fun validIdentifier(name: String): Boolean =
        name.matches(Regex("""[\p{L}_$][\p{L}\p{Nd}_$]*""")) && name.any { it != '_' }
}

/** Requested ABI layout, expressed in terms of actual source constructors. */
sealed interface JvmDataLayout {
    val type: JvmValueType

    data object UnitData : JvmDataLayout {
        override val type get() = JvmValueType.Unit
    }

    data object ErasedData : JvmDataLayout {
        override val type get() = JvmValueType.Erased
    }

    data class BooleanData(val falseConstructor: String, val trueConstructor: String) : JvmDataLayout {
        override val type get() = JvmValueType.Scalar.BOOLEAN
    }

    data class NaturalData(val zeroConstructor: String, val successorConstructor: String) : JvmDataLayout {
        override val type get() = JvmValueType.Scalar.BIG_INTEGER
    }

    data class IntegerData(val nonNegativeConstructor: String, val negativeSuccessorConstructor: String) : JvmDataLayout {
        override val type get() = JvmValueType.Scalar.SIGNED_BIG_INTEGER
    }

    data object Float64Data : JvmDataLayout {
        override val type get() = JvmValueType.Scalar.FLOAT64
    }

    sealed interface Record : JvmDataLayout {
        val fields: List<JvmResultType>
        val storageFields: List<JvmValueType>
    }

    sealed interface NativeRecord : Record {
        override val fields: List<JvmValueType>
        override val storageFields: List<JvmValueType> get() = fields
    }

    data object NativeSize : NativeRecord {
        override val type get() = JvmValueType.Scalar.INT
        override val fields = listOf(JvmValueType.Scalar.BIG_INTEGER)
    }

    data class FixedWidthData(val kind: FixedWidthInteger) : NativeRecord {
        override val type get() = kind.jvmScalar
        override val fields = listOf(kind.jvmExactScalar)
    }

    data class NativeText(val units: JvmValueType.Variant, val nilTag: Int, val consTag: Int) : NativeRecord {
        override val type get() = JvmValueType.Scalar.TEXT
        override val fields = listOf(units)
    }

    /** A record whose checked fields all erase shares Unit storage and keeps its own constructor. */
    data object EmptyRecord : Record {
        override val type get() = JvmValueType.Unit
        override val fields = emptyList<JvmResultType>()
        override val storageFields = emptyList<JvmValueType>()
    }

    data class SingleField(override val type: JvmValueType, val field: JvmResultType = type) : Record {
        override val fields = listOf(field)
        override val storageFields = listOf(type)
    }

    class Product(override val type: JvmValueType.Product, fields: List<JvmResultType> = type.fields) : Record {
        override val fields: List<JvmResultType> = java.util.List.copyOf(fields)
        override val storageFields get() = type.fields

        init { require(this.fields.size == storageFields.size) { "a JVM record needs one storage type per retained field" } }

        override fun equals(other: Any?): Boolean = other is Product && type == other.type && fields == other.fields
        override fun hashCode(): Int = 31 * type.hashCode() + fields.hashCode()
    }

    data class Variant(override val type: JvmValueType.Variant) : JvmDataLayout

    sealed interface ArrayLayout : JvmDataLayout {
        val element: JvmResultType
    }

    data class ArrayData(override val element: JvmResultType) : ArrayLayout {
        override val type get() = JvmValueType.Array(element)
    }

    /** A raw array reference. Mutable arrays use this carrier across all calls and local joins. */
    data class ErasedArray(override val element: JvmResultType, val mutable: Boolean = false) : ArrayLayout {
        override val type get() = JvmValueType.Erased
    }

    data class Function(override val type: JvmValueType.Callable) : JvmDataLayout
}

/** Adapt one exact retained field to the type of its declaration's JVM storage slot. */
internal fun JvmDataLayout.Record.fieldStorageAdapter(slot: Int): JvmValueAdaptation? =
    JvmValueAdaptation.between(fields[slot], storageFields[slot])

internal fun MirArray.jvmLayout(element: JvmResultType): JvmDataLayout =
    if (mutable || hasOpenElement) JvmDataLayout.ErasedArray(element, mutable) else JvmDataLayout.ArrayData(element)

private val canonicalCharLayout = JvmDataLayout.SingleField(JvmValueType.Scalar.UINT16)

private val canonicalTextLayout = run {
    val units = MirBuiltinScalars.charListType.nativeVariantLayout { field ->
        check(field == MirBuiltinScalars.charType) { "a String code unit must be a Char" }
        canonicalCharLayout.type
    }.type
    JvmDataLayout.NativeText(units,
        nilTag = units.constructors.indexOfFirst { it.name == MirBuiltinScalars.listNilConstructor },
        consTag = units.constructors.indexOfFirst { it.name == MirBuiltinScalars.listConsConstructor })
}

internal val canonicalJvmDecidableLayout = JvmDataLayout.BooleanData(
    "lym.logic.Decidable.isFalse", "lym.logic.Decidable.isTrue",
)
internal val canonicalJvmDecidableType = MirDataType("lym.logic.Decidable", MirVariant(listOf(
    MirVariantConstructor(canonicalJvmDecidableLayout.trueConstructor, emptyList()),
    MirVariantConstructor(canonicalJvmDecidableLayout.falseConstructor, emptyList()),
), specialized = true))

internal val canonicalJvmScalarLayouts: Map<MirDataType, JvmDataLayout> = mapOf(
    MirBuiltinScalars.unitType to JvmDataLayout.UnitData,
    MirBuiltinScalars.booleanType to JvmDataLayout.BooleanData(
        MirBuiltinScalars.falseConstructor, MirBuiltinScalars.trueConstructor,
    ),
    canonicalJvmDecidableType to canonicalJvmDecidableLayout,
    MirBuiltinScalars.naturalType to JvmDataLayout.NaturalData(
        MirBuiltinScalars.zeroConstructor, MirBuiltinScalars.successorConstructor,
    ),
    MirBuiltinScalars.integerType to JvmDataLayout.IntegerData(
        MirBuiltinScalars.nonNegativeConstructor, MirBuiltinScalars.negativeSuccessorConstructor,
    ),
    MirBuiltinScalars.charType to canonicalCharLayout,
    MirBuiltinScalars.textType to canonicalTextLayout,
    MirBuiltinScalars.float64Type to JvmDataLayout.Float64Data,
) + FixedWidthInteger.entries.associate { it.mirType to JvmDataLayout.FixedWidthData(it) }

private fun MirDataType.nativeVariantLayout(fieldType: (MirResultType) -> JvmResultType): JvmDataLayout.Variant {
    val shape = checkNotNull(variant)
    val constructors = shape.cases.map { constructor ->
        JvmVariantConstructor(constructor.name, constructor.fields.map { field ->
            when (field) {
                is MirVariantField.Stored -> JvmVariantField.Stored(fieldType(field.type), field.familyParameter != null)
                MirVariantField.Self -> JvmVariantField.Self
                is MirVariantField.Peer -> JvmVariantField.Peer(field.classifier)
            }
        })
    }
    return JvmDataLayout.Variant(JvmValueType.Variant(classifier, constructors, shape.specialized))
}

private fun MirDataType.canonicalScalarVariantLayout(): JvmDataLayout.Variant =
    nativeVariantLayout { field -> canonicalJvmScalarLayouts.getValue(field as MirDataType).type }

private val float64OrderingLayout = MirBuiltinScalars.float64OrderingType.canonicalScalarVariantLayout()
private val float64DecimalFailureLayout = MirBuiltinScalars.float64DecimalFailureType.canonicalScalarVariantLayout()
private val float64IntegerFailureLayout = MirBuiltinScalars.float64IntegerFailureType.canonicalScalarVariantLayout()
internal val float64TruncatedIntLayout = JvmDataLayout.Product(JvmValueType.Product(
    checkNotNull(MirBuiltinScalars.float64TruncatedIntType.record).fields.map {
        canonicalJvmScalarLayouts.getValue(it as MirDataType).type
    },
))

class JvmMethodSignature(val method: JvmStaticMethod, parameters: List<JvmValueType>, val result: JvmValueType) {
    val parameters: List<JvmValueType> = java.util.List.copyOf(parameters)

    override fun equals(other: Any?): Boolean = other is JvmMethodSignature &&
        method == other.method && parameters == other.parameters && result == other.result

    override fun hashCode(): Int = 31 * (31 * method.hashCode() + parameters.hashCode()) + result.hashCode()

    internal fun physicalSignature(): JvmPhysicalMethodSignature =
        JvmPhysicalMethodSignature(method, parameters.map { JvmEffectType.Data(it) }, result, exceptionLayout = null)
}

class JvmTargetConfig internal constructor(
    ordinaryImports: Map<Int, JvmPhysicalMethodSignature>,
    private val entryMethod: JvmStaticMethod?,
    layouts: Map<MirDataType, JvmDataLayout>,
    exportMethods: Map<Int, JvmStaticMethod> = emptyMap(),
    nativeBridges: Map<Int, JvmNativeBridge> = emptyMap(),
) {
    val method: JvmStaticMethod get() = checkNotNull(entryMethod) { "JVM target has no callable entry" }
    val layouts: Map<MirDataType, JvmDataLayout> = java.util.Map.copyOf(layouts)
    internal val ordinaryImports = java.util.Map.copyOf(ordinaryImports.mapValues { (_, signature) ->
        signature.copy(parameters = java.util.List.copyOf(signature.parameters))
    })
    val externals: Map<Int, JvmMethodSignature> = java.util.Map.copyOf(this.ordinaryImports.mapNotNull { (index, signature) ->
        signature.valueSignature()?.let { index to it }
    }.toMap())
    internal val exportMethods: Map<Int, JvmStaticMethod> = java.util.Map.copyOf(exportMethods)
    internal val nativeBridges: Map<Int, JvmNativeBridge> = java.util.Map.copyOf(nativeBridges)

    constructor(
        method: JvmStaticMethod, layouts: Map<MirDataType, JvmDataLayout>,
        externals: Map<Int, JvmMethodSignature> = emptyMap(), exportMethods: Map<Int, JvmStaticMethod> = emptyMap(),
    ) : this(externals.mapValues { it.value.physicalSignature() }, method, layouts, exportMethods)

    init {
        require(entryMethod != null || this.ordinaryImports.isEmpty() && this.exportMethods.isEmpty() && this.nativeBridges.isEmpty()) {
            "a JVM target without an entry cannot bind methods"
        }
        require(this.ordinaryImports.keys.all { it > 0 }) { "the JVM entry must have a local implementation" }
        val owners = this.exportMethods.values.mapTo(hashSetOf()) { it.className }
        entryMethod?.let { owners.add(it.className) }
        require(this.ordinaryImports.values.all { it.method.className !in owners && it.exceptionLayout == null && it.result != null }) {
            "an external JVM method needs a distinct owner"
        }
        require(this.exportMethods.all { (index, export) ->
            index !in this.ordinaryImports && (index != 0 || export == entryMethod)
        }) { "JVM exports must have local implementations" }
        require(this.nativeBridges.keys.none(this.ordinaryImports::containsKey)) {
            "a native JVM bridge must be a local worker"
        }
    }

    internal fun withNativeBridges(bridges: Map<Int, JvmNativeBridge>): JvmTargetConfig =
        JvmTargetConfig(ordinaryImports, entryMethod, layouts, exportMethods, bridges)

    fun layoutOf(type: MirValueType): JvmDataLayout = layoutOf(type, emptyMap())

    /** A descriptor can hide a concrete payload behind a record slot or a boxed array. */
    internal fun boundaryPayloads(function: MirFunction, classSlots: Map<MirNominalType, Int>): Set<JvmResultType> = buildSet {
        fun retain(type: JvmResultType) {
            if (type !is JvmValueType.Scalar && type != JvmValueType.Erased && type != JvmValueType.Unit) add(type)
        }
        for (parameter in function.parameterTypes) {
            if (parameter is MirEffectType.Value) layoutOf(parameter.type, classSlots, ::retain)
        }
        (function.returnType as? MirValueType)?.let { layoutOf(it, classSlots, ::retain) }
    }

    internal fun layoutOf(type: MirValueType, classSlots: Map<MirNominalType, Int>): JvmDataLayout =
        layoutOf(type, classSlots, null)

    private fun layoutOf(
        type: MirValueType, classSlots: Map<MirNominalType, Int>, retain: ((JvmResultType) -> Unit)?,
    ): JvmDataLayout = when (type) {
        is MirTypeParameter -> JvmDataLayout.ErasedData
        MirErasedType -> JvmDataLayout.UnitData
        is MirCallable -> JvmDataLayout.Function(type.jvmCallableType(classSlots) { layoutOf(it, classSlots, retain) })
        is MirDataType -> layouts[type] ?: type.record?.let { record ->
            val fields = record.fields.map { it.jvmType(classSlots) { field -> layoutOf(field, classSlots, retain) } }
            val storage = record.storageTypes?.map { layoutOf(it, classSlots).type.recordStorage() } ?: fields.map { it.recordStorage() }
            if (retain != null) for (slot in fields.indices) {
                if (fields[slot] != storage[slot]) retain(fields[slot])
            }
            when (fields.size) {
                0 -> JvmDataLayout.EmptyRecord
                1 -> JvmDataLayout.SingleField(storage.single(), fields.single())
                else -> JvmDataLayout.Product(JvmValueType.Product(storage), fields)
            }
        }
        ?: type.array?.let { array ->
            val layout = array.jvmLayout(array.element.jvmType(classSlots) { layoutOf(it, classSlots, retain) })
            if (layout is JvmDataLayout.ErasedArray) retain?.invoke(layout.element)
            layout
        }
        ?: type.variant?.let { type.nativeVariantLayout { field -> field.jvmType(classSlots) { layoutOf(it, classSlots, retain) } } }
            ?: throw IllegalArgumentException("no JVM layout for '${type.classifier}'")
    }

    fun methodFor(functionIndex: Int): JvmStaticMethod = ordinaryImports[functionIndex]?.method ?: localMethodFor(functionIndex)

    internal fun localMethodFor(functionIndex: Int): JvmStaticMethod = when (functionIndex) {
        0 -> method
        else -> JvmStaticMethod(method.className, "${method.methodName}_lym_$functionIndex")
    }
}

sealed interface JvmValue {
    data class Parameter(val slot: Int) : JvmValue
    data class Local(val slot: Int) : JvmValue
    data object UnitValue : JvmValue
    data class Unreachable(val type: JvmValueType) : JvmValue
    data class ToErased(val from: JvmResultType, val value: JvmValue) : JvmValue
    data class FromErased(val to: JvmResultType, val value: JvmValue) : JvmValue
    data class VariantReference(val from: JvmValueType.Variant, val to: JvmValueType.Variant, val value: JvmValue) : JvmValue
    class Adapt internal constructor(internal val adaptation: JvmValueAdaptation, val value: JvmValue) : JvmValue {
        val from: JvmResultType get() = adaptation.from
        val to: JvmResultType get() = adaptation.to
    }
    data class Let(val type: JvmResultType, val initializer: JvmValue, val body: JvmValue) : JvmValue
    /** A local control-flow region evaluated in place, with explicit inputs from the enclosing expression. */
    class Region internal constructor(internal val body: JvmFunction, arguments: List<JvmValue>) : JvmValue {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
    }
    data class Lambda(val type: JvmValueType.Callable, val body: JvmValue) : JvmValue

    /** Evaluate these values in the enclosing frame before introducing the closure's lexical slots. */
    class CapturedClosure(captures: List<JvmValue>, val body: JvmValue.Lambda) : JvmValue {
        val captures: List<JvmValue> = java.util.List.copyOf(captures)
    }
    class Invoke(val type: JvmValueType.Callable, val steps: Int, val function: JvmValue, arguments: List<JvmValue>) : JvmValue {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)

        init { require(steps > 0) { "JVM application needs at least one step" } }
    }
    data class BooleanMatch(val subject: JvmValue, val whenTrue: JvmValue, val whenFalse: JvmValue) : JvmValue
    data class NaturalMatch(val subject: JvmValue, val zero: JvmValue, val successor: JvmValue) : JvmValue
    data class IntegerMatch(val subject: JvmValue, val nonNegative: JvmValue, val negativeSuccessor: JvmValue) : JvmValue
    /** Evaluate the subject once, then bind it and its retained fields in order. */
    data class RecordMatch(val layout: JvmDataLayout.Record, val subject: JvmValue, val body: JvmValue) : JvmValue

    /** Evaluate the retained fields in constructor order. */
    class ConstructRecord(val type: JvmValueType.Product, fields: List<JvmValue>) : JvmValue {
        val fields: List<JvmValue> = java.util.List.copyOf(fields)
    }

    data class ReadRecordField(val receiver: JvmValue, val slot: Int) : JvmValue

    data class ReadStableField(val layout: Int, val slot: Int, val receiver: JvmValue) : JvmValue
    data class NominalUpcast(val sourceLayout: Int, val targetLayout: Int, val receiver: JvmValue) : JvmValue
    data class ReferenceEquals(val left: JvmValue, val right: JvmValue) : JvmValue
    data class PackText(val layout: JvmDataLayout.NativeText, val units: JvmValue) : JvmValue
    data class TextUnits(val layout: JvmDataLayout.NativeText, val text: JvmValue) : JvmValue

    class ConstructVariant(val type: JvmValueType.Variant, val tag: Int, fields: List<JvmValue>) : JvmValue {
        val fields: List<JvmValue> = java.util.List.copyOf(fields)
    }

    /** Evaluate the subject once, then bind it and the selected case's stored fields. */
    class VariantMatch(val type: JvmValueType.Variant, val subject: JvmValue, cases: List<JvmValue>) : JvmValue {
        val cases: List<JvmValue> = java.util.List.copyOf(cases)
    }

    data class BooleanValue(val value: Boolean) : JvmValue
    data class Natural(val value: BigInteger) : JvmValue {
        init { require(value.signum() >= 0) { "negative JVM natural" } }
    }

    data class NaturalSuccessor(val operand: JvmValue) : JvmValue

    data class IntegerConstructor(val operand: JvmValue, val negativeSuccessor: Boolean) : JvmValue
    data class Text(val value: String) : JvmValue
    data class Float64(val bits: Long) : JvmValue {
        init { require(Double.fromBits(bits).toBits() == bits) { "noncanonical JVM Float64 literal" } }
    }
    data class FixedWidthFromExact(val kind: FixedWidthInteger, val operand: JvmValue) : JvmValue
    data class FixedWidthToExact(val kind: FixedWidthInteger, val operand: JvmValue) : JvmValue

    class Intrinsic(val operation: IntrinsicOperation, val type: JvmValueType, operands: List<JvmValue>) : JvmValue {
        val operands: List<JvmValue> = java.util.List.copyOf(operands)

        init {
            require(this.operands.size == operation.operandTypes.size) { "wrong JVM operand count for '${operation.id}'" }
        }
    }

    data class SizeFromNatural(val operand: JvmValue) : JvmValue
    data class SizeToNatural(val operand: JvmValue) : JvmValue

    /** Evaluate these elements in order, then evaluate and append the optional existing tail. */
    class BuildArray(val type: JvmValueType.Array, elements: List<JvmValue>, val tail: JvmValue?) : JvmValue {
        val elements: List<JvmValue> = java.util.List.copyOf(elements)
    }

    /** A fresh shallow copy. A closed immutable result can request a particular component layout. */
    data class CopyArray(
        val receiver: JvmValue, val source: JvmDataLayout.ArrayLayout, val result: JvmDataLayout.ArrayLayout,
    ) : JvmValue

    data class ReadArray(val receiver: JvmValue, val index: JvmValue, val erasedLayout: JvmDataLayout.ErasedArray? = null) : JvmValue

    /** The natural index is narrowed after all three source operands have been evaluated. */
    data class UpdateArray(
        val receiver: JvmValue, val index: JvmValue, val replacement: JvmValue, val erasedLayout: JvmDataLayout.ErasedArray? = null,
    ) : JvmValue

    data class ArrayLength(val receiver: JvmValue, val erasedLayout: JvmDataLayout.ErasedArray? = null) : JvmValue

    data class Tabulate(val layout: JvmDataLayout.ArrayLayout, val length: JvmValue, val callback: JvmValue) : JvmValue

    class Call(val method: JvmStaticMethod, arguments: List<JvmValue>) : JvmValue {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
    }
}

private fun arrayElement(receiver: JvmResultType, erasedLayout: JvmDataLayout.ErasedArray?): JvmResultType {
    if (erasedLayout != null) {
        require(receiver == erasedLayout.type) { "JVM erased array operation needs an Object operand" }
        return erasedLayout.element
    }
    require(receiver is JvmValueType.Array) { "JVM array operation needs a native array operand" }
    return receiver.element
}

/** Check returned expressions in the common function table, with their lexical value scopes. */
internal class JvmReturnExpressionTypes(
    functions: List<JvmFunction>, externals: List<JvmPhysicalMethodSignature>, private val layouts: List<JvmNominalLayout>,
) {
    private val byMethod = buildMap {
        for (function in functions) {
            val signature = function.physicalSignature()
            if (signature.result == null || signature.exceptionLayout != null) continue
            require(putIfAbsent(function.method, signature) == null) { "duplicate JVM method" }
        }
        for (external in externals) {
            require(putIfAbsent(external.method, external) == null) { "duplicate external JVM method '${external.method}'" }
        }
    }

    init {
        for (function in functions) {
            val returned = function.returnExpression ?: continue
            val signature = function.physicalSignature()
            if (signature.result == null || signature.exceptionLayout != null) continue
            require(typeOf(signature, returned, emptyList()) == signature.result) {
                "JVM return value has the wrong physical type"
            }
        }
    }

    private fun typeOf(function: JvmPhysicalMethodSignature, value: JvmValue, locals: List<JvmResultType>): JvmResultType = when (value) {
        is JvmValue.Parameter -> requireNotNull(function.parameters.getOrNull(value.slot)) {
            "JVM operand is outside the parameter list"
        }.resultType()
        is JvmValue.Local -> requireNotNull(locals.getOrNull(value.slot)) { "JVM local operand is outside its binding" }
        JvmValue.UnitValue -> JvmValueType.Unit
        is JvmValue.Unreachable -> value.type
        is JvmValue.ToErased -> {
            require(value.from != JvmValueType.Erased && typeOf(function, value.value, locals) == value.from) {
                "JVM erased argument changes the operand's physical type"
            }
            JvmValueType.Erased
        }
        is JvmValue.FromErased -> {
            require(value.to != JvmValueType.Erased && typeOf(function, value.value, locals) == JvmValueType.Erased) {
                "JVM erased result needs an Object operand and a concrete result type"
            }
            value.to
        }
        is JvmValue.VariantReference -> {
            require(value.from.carrierLayout == value.to.carrierLayout && typeOf(function, value.value, locals) == value.from) {
                "JVM variant reference changes the carrier or operand type"
            }
            value.to
        }
        is JvmValue.Adapt -> {
            require(typeOf(function, value.value, locals) == value.from) { "JVM value adapter has the wrong carrier" }
            value.to
        }
        is JvmValue.Let -> {
            require(typeOf(function, value.initializer, locals) == value.type) { "JVM local initializer has the wrong physical type" }
            typeOf(function, value.body, locals + value.type)
        }
        is JvmValue.Region -> {
            require(value.arguments.map { typeOf(function, it, locals) } == value.body.parameters.map { it.resultType() }) {
                "JVM expression region has ill-typed inputs"
            }
            checkNotNull(value.body.result)
        }
        is JvmValue.Lambda -> {
            val scope = value.type.parameter?.let { locals + it } ?: locals
            require(typeOf(function, value.body, scope) == value.type.result) { "JVM lambda body has the wrong physical type" }
            value.type
        }
        is JvmValue.CapturedClosure -> typeOf(function, value.body, value.captures.map { typeOf(function, it, locals) })
        is JvmValue.Invoke -> {
            require(typeOf(function, value.function, locals) == value.type) { "JVM application has the wrong callable type" }
            var result: JvmResultType = value.type
            var operand = 0
            repeat(value.steps) {
                val callable = requireNotNull(result as? JvmValueType.Callable) { "JVM application exceeds the callable type" }
                callable.parameter?.let { expected ->
                    val argument = requireNotNull(value.arguments.getOrNull(operand++)) { "JVM application is missing an argument" }
                    require(typeOf(function, argument, locals) == expected) { "JVM application has an ill-typed argument" }
                }
                result = callable.result
            }
            require(operand == value.arguments.size) { "JVM application has extra arguments" }
            result
        }
        is JvmValue.ReferenceEquals -> {
            fun reference(type: JvmResultType): Boolean = type is JvmEffectType.Nominal || type == JvmValueType.Erased
            require(reference(typeOf(function, value.left, locals)) && reference(typeOf(function, value.right, locals))) {
                "JVM identity comparison needs two reference operands"
            }
            JvmValueType.Scalar.BOOLEAN
        }
        is JvmValue.BooleanMatch -> {
            val type = JvmValueType.Scalar.BOOLEAN
            require(typeOf(function, value.subject, locals) == type) { "JVM Boolean match needs a Boolean subject" }
            val scope = locals + type
            val result = typeOf(function, value.whenTrue, scope)
            require(result == typeOf(function, value.whenFalse, scope)) { "JVM Boolean cases have different result types" }
            result
        }
        is JvmValue.NaturalMatch -> {
            val type = JvmValueType.Scalar.BIG_INTEGER
            require(typeOf(function, value.subject, locals) == type) { "JVM natural match needs a natural subject" }
            val scope = locals + type
            val result = typeOf(function, value.zero, scope)
            require(result == typeOf(function, value.successor, scope + type)) { "JVM natural cases have different result types" }
            result
        }
        is JvmValue.IntegerMatch -> {
            val signed = JvmValueType.Scalar.SIGNED_BIG_INTEGER
            require(typeOf(function, value.subject, locals) == signed) { "JVM integer match needs a signed integer subject" }
            val branchLocals = locals + signed + JvmValueType.Scalar.BIG_INTEGER
            val result = typeOf(function, value.nonNegative, branchLocals)
            require(typeOf(function, value.negativeSuccessor, branchLocals) == result) {
                "JVM integer cases have different result types"
            }
            result
        }
        is JvmValue.RecordMatch -> {
            require(typeOf(function, value.subject, locals) == value.layout.type) { "JVM record match has the wrong subject type" }
            typeOf(function, value.body, locals + value.layout.type + value.layout.fields)
        }
        is JvmValue.ConstructRecord -> {
            require(value.fields.size == value.type.fields.size) { "JVM record construction has the wrong field count" }
            for ((operand, expected) in value.fields.zip(value.type.fields)) {
                require(typeOf(function, operand, locals) == expected) { "JVM record construction has an ill-typed field" }
            }
            value.type
        }
        is JvmValue.ReadRecordField -> {
            val record = typeOf(function, value.receiver, locals) as? JvmValueType.Product
                ?: throw IllegalArgumentException("JVM record projection needs a product operand")
            requireNotNull(record.fields.getOrNull(value.slot)) { "unknown JVM stored field slot" }
        }
        is JvmValue.ReadStableField -> {
            val receiver = typeOf(function, value.receiver, locals) as? JvmEffectType.Nominal
            require(receiver != null && layouts.parentChain(receiver.layout).any { it == value.layout }) {
                "JVM stable projection has the wrong nominal receiver"
            }
            val owner = layouts[value.layout]
            if (owner.readsNativeMessage(value.slot)) JvmValueType.Scalar.TEXT
            else requireNotNull(owner.stableFields.getOrNull(value.slot)) {
                "unknown JVM stable field slot"
            }.type.resultType()
        }
        is JvmValue.NominalUpcast -> {
            require(typeOf(function, value.receiver, locals) == JvmEffectType.Nominal(value.sourceLayout) &&
                layouts.parentChain(value.sourceLayout).drop(1).any { it == value.targetLayout }) {
                "JVM nominal upcast needs its actual receiver and an ancestor layout"
            }
            JvmEffectType.Nominal(value.targetLayout)
        }
        is JvmValue.PackText -> {
            require(typeOf(function, value.units, locals) == value.layout.units) { "JVM text packing needs a code unit list" }
            value.layout.type
        }
        is JvmValue.TextUnits -> {
            require(typeOf(function, value.text, locals) == value.layout.type) { "JVM code unit projection needs text" }
            value.layout.units
        }
        is JvmValue.ConstructVariant -> {
            val fields = value.type.fieldTypes(value.tag)
            require(value.fields.size == fields.size) { "JVM variant constructor has the wrong field count" }
            for ((operand, expected) in value.fields.zip(fields)) {
                require(typeOf(function, operand, locals) == expected) { "JVM variant constructor has an ill-typed field" }
            }
            value.type
        }
        is JvmValue.VariantMatch -> {
            require(typeOf(function, value.subject, locals) == value.type) { "JVM variant match has the wrong subject type" }
            require(value.cases.size == value.type.constructors.size) { "JVM variant match has the wrong case count" }
            val types = value.cases.mapIndexed { tag, body ->
                typeOf(function, body, locals + value.type + value.type.fieldTypes(tag))
            }
            require(types.all { it == types.first() }) { "JVM variant cases have different result types" }
            types.first()
        }
        is JvmValue.BooleanValue -> JvmValueType.Scalar.BOOLEAN
        is JvmValue.Natural -> JvmValueType.Scalar.BIG_INTEGER
        is JvmValue.NaturalSuccessor -> {
            val type = JvmValueType.Scalar.BIG_INTEGER
            require(typeOf(function, value.operand, locals) == type) { "JVM natural successor needs a natural operand" }
            type
        }
        is JvmValue.IntegerConstructor -> {
            require(typeOf(function, value.operand, locals) == JvmValueType.Scalar.BIG_INTEGER) {
                "JVM integer construction needs a natural payload"
            }
            JvmValueType.Scalar.SIGNED_BIG_INTEGER
        }
        is JvmValue.Text -> JvmValueType.Scalar.TEXT
        is JvmValue.Float64 -> JvmValueType.Scalar.FLOAT64
        is JvmValue.FixedWidthFromExact -> {
            require(typeOf(function, value.operand, locals) == value.kind.jvmExactScalar) {
                "JVM ${value.kind.mirType.classifier} construction changes the checked payload type"
            }
            value.kind.jvmScalar
        }
        is JvmValue.FixedWidthToExact -> {
            require(typeOf(function, value.operand, locals) == value.kind.jvmScalar) {
                "JVM ${value.kind.mirType.classifier} projection changes the checked receiver type"
            }
            value.kind.jvmExactScalar
        }
        is JvmValue.Intrinsic -> {
            for ((operand, expected) in value.operands.zip(value.operation.operandTypes)) {
                val type = typeOf(function, operand, locals) as? JvmValueType
                require(type != null && expected.acceptsJvmCarrier(type)) {
                    "wrong JVM operand type for '${value.operation.id}'"
                }
            }
            require(value.operation.resultType.acceptsJvmCarrier(value.type)) { "wrong JVM result type for '${value.operation.id}'" }
            value.type
        }
        is JvmValue.SizeFromNatural -> {
            require(typeOf(function, value.operand, locals) == JvmValueType.Scalar.BIG_INTEGER) { "JVM Size construction needs a natural" }
            JvmValueType.Scalar.INT
        }
        is JvmValue.SizeToNatural -> {
            require(typeOf(function, value.operand, locals) == JvmValueType.Scalar.INT) { "JVM Size projection needs an Int carrier" }
            JvmValueType.Scalar.BIG_INTEGER
        }
        is JvmValue.BuildArray -> {
            for (element in value.elements) {
                require(typeOf(function, element, locals) == value.type.element) { "JVM array has an ill-typed element" }
            }
            value.tail?.let { require(typeOf(function, it, locals) == value.type) { "JVM array has an ill-typed tail" } }
            value.type
        }
        is JvmValue.CopyArray -> {
            require(typeOf(function, value.receiver, locals) == value.source.type &&
                value.source.element == value.result.element) { "JVM array copy changes its receiver or element type" }
            value.result.type
        }
        is JvmValue.ReadArray -> {
            val element = arrayElement(typeOf(function, value.receiver, locals), value.erasedLayout)
            require(value.erasedLayout == null || element == JvmValueType.Erased) { "JVM erased read needs a shared element carrier" }
            require(typeOf(function, value.index, locals) == JvmValueType.Scalar.INT) { "JVM array read needs an Int index" }
            element
        }
        is JvmValue.UpdateArray -> {
            val array = typeOf(function, value.receiver, locals)
            val element = arrayElement(array, value.erasedLayout)
            require(value.erasedLayout == null || element == JvmValueType.Erased) { "JVM erased update needs a shared element carrier" }
            require(typeOf(function, value.index, locals) == JvmValueType.Scalar.BIG_INTEGER &&
                typeOf(function, value.replacement, locals) == element) { "JVM array update has an ill-typed operand" }
            array
        }
        is JvmValue.ArrayLength -> {
            arrayElement(typeOf(function, value.receiver, locals), value.erasedLayout)
            JvmValueType.Scalar.INT
        }
        is JvmValue.Tabulate -> {
            require((value.layout as? JvmDataLayout.ErasedArray)?.mutable != true &&
                typeOf(function, value.length, locals) == JvmValueType.Scalar.INT &&
                typeOf(function, value.callback, locals) == JvmValueType.Callable(JvmValueType.Scalar.INT, value.layout.element)) {
                "JVM tabulation has an ill-typed layout or operand"
            }
            value.layout.type
        }
        is JvmValue.Call -> {
            val callee = requireNotNull(byMethod[value.method]) { "unknown JVM call target '${value.method}'" }
            require(value.arguments.size == callee.parameters.size) { "JVM call to '${value.method}' has the wrong arity" }
            for ((operand, expected) in value.arguments.zip(callee.parameters)) {
                require(typeOf(function, operand, locals) == expected.resultType()) { "JVM call to '${value.method}' has an ill-typed argument" }
            }
            requireNotNull(callee.result)
        }
    }
}
