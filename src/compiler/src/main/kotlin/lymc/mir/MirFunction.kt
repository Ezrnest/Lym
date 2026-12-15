package lymc.mir

import java.math.BigInteger
import lymc.intrinsic.IntrinsicOperation
import lymc.intrinsic.IntrinsicType

sealed interface MirResultType

sealed interface MirValueType : MirResultType

/** Instantiation of an open value position with an erased source type. */
data object MirErasedType : MirValueType

/** An ordinary runtime value whose type comes from a source type binder. */
data class MirTypeParameter(val index: Int) : MirValueType {
    init { require(index >= 0) { "negative MIR type parameter index" } }
}

fun MirResultType.instantiateTypeParameters(
    typeArguments: Map<Int, MirResultType>, nominalInstantiations: Map<MirNominalType, MirNominalType> = emptyMap(),
): MirResultType {
    if (typeArguments.isEmpty() && nominalInstantiations.isEmpty() && this !is MirTypeParameter) return this
    return when (this) {
        is MirTypeParameter -> requireNotNull(typeArguments[index]) { "missing MIR type argument for binder $index" }
        MirErasedType -> this
        is MirNominalType -> nominalInstantiations[this] ?: this
        is MirCallable -> {
            if (effectApplications > 0) {
                val (parameters, result) = applicationType(effectApplications)
                val retained = parameters.map { it.instantiateTypeParameters(typeArguments, nominalInstantiations) }
                    .filter { it != MirErasedType }
                return MirCallable.effect(retained, result.instantiateTypeParameters(typeArguments, nominalInstantiations))
            }
            val instantiatedResult = result.instantiateTypeParameters(typeArguments, nominalInstantiations)
            if (instantiatedResult == MirErasedType) MirErasedType else copy(
                parameter = parameter?.instantiateTypeParameters(typeArguments, nominalInstantiations)?.takeUnless { it == MirErasedType },
                result = instantiatedResult,
            )
        }
        is MirDataType -> when (val layout = shape) {
            is MirArray -> {
                val element = layout.element.instantiateTypeParameters(typeArguments, nominalInstantiations)
                if (element == layout.element) this else copy(shape = layout.copy(element = element))
            }
            is MirRecord -> {
                val record = layout.instantiate(typeArguments, nominalInstantiations)
                if (record === layout) this else copy(shape = record)
            }
            is MirVariant -> if (!layout.hasOpenField && nominalInstantiations.isEmpty()) this
            else copy(shape = layout.instantiate(typeArguments, nominalInstantiations))
            else -> this
        }
    }
}

data class MirCallable(
    val parameter: MirResultType?, val result: MirResultType, val effectApplications: Int = 0,
) : MirValueType {
    init {
        require(effectApplications >= 0)
        if (effectApplications > 1) {
            require(parameter != null && result is MirCallable && result.effectApplications == effectApplications - 1) {
                "MIR effect callback has inconsistent application stages"
            }
        }
    }

    companion object {
        fun effect(parameters: List<MirResultType>, result: MirResultType): MirCallable {
            if (parameters.isEmpty()) return MirCallable(null, result, effectApplications = 1)
            var callable = MirCallable(parameters.last(), result, effectApplications = 1)
            for (index in parameters.lastIndex - 1 downTo 0) {
                callable = MirCallable(parameters[index], callable, callable.effectApplications + 1)
            }
            return callable
        }
    }
}

internal fun MirResultType.typeParameterIndices(): Sequence<Int> = when (this) {
    is MirTypeParameter -> sequenceOf(index)
    MirErasedType -> emptySequence()
    is MirNominalType -> typeArguments.asSequence().flatMap(MirResultType::typeParameterIndices)
    is MirCallable -> parameter?.typeParameterIndices().orEmpty() + result.typeParameterIndices()
    is MirDataType -> when (val layout = shape) {
        is MirArray -> layout.element.typeParameterIndices()
        is MirRecord -> layout.fields.asSequence().flatMap(MirResultType::typeParameterIndices)
        is MirVariant -> layout.typeParameterIndices()
        else -> emptySequence()
    }
}

fun MirResultType.nominalReferences(): Sequence<MirNominalType> = when (this) {
    is MirNominalType -> sequenceOf(this)
    is MirCallable -> parameter?.nominalReferences().orEmpty() + result.nominalReferences()
    is MirTypeParameter, MirErasedType -> emptySequence()
    is MirDataType -> when (val layout = shape) {
        is MirArray -> layout.element.nominalReferences()
        is MirRecord -> (layout.fields.asSequence() + layout.storageTypes.orEmpty().asSequence())
            .distinct().flatMap(MirResultType::nominalReferences)
        is MirVariant -> layout.cases.allConstructors.flatMap { it.fields.asSequence() }
            .filterIsInstance<MirVariantField.Stored>().flatMap { it.type.nominalReferences() }
        null -> emptySequence()
    }
}

/** Count all callable steps, retaining the parameter only when the step has a runtime argument. */
fun MirCallable.applicationType(steps: Int): Pair<List<MirResultType>, MirResultType> {
    var type: MirResultType = this
    val parameters = buildList {
        repeat(steps) {
            val callable = requireNotNull(type as? MirCallable) { "MIR application exceeds the callable type" }
            callable.parameter?.let(::add)
            type = callable.result
        }
    }
    return parameters to type
}

/** Nominal runtime data identity. Layout and calling conventions are determined by the target. */
data class MirDataType(val classifier: String, val shape: MirDataShape? = null) : MirValueType {
    val record: MirRecord? get() = shape as? MirRecord
    val array: MirArray? get() = shape as? MirArray
    val variant: MirVariant? get() = shape as? MirVariant

    init {
        require(classifier.isNotBlank()) { "empty MIR data classifier" }
        variant?.cases?.takeIf { it.companions.isNotEmpty() }?.validate(classifier, MirVariantConstructor::name) { constructor ->
            constructor.fields.mapNotNull { (it as? MirVariantField.Peer)?.classifier }
        }
    }

    fun variantConstructors(): List<MirConstructor>? = variant?.constructors?.map { constructor ->
        MirConstructor(constructor.name, constructor.fields.map { field ->
            when (field) {
                is MirVariantField.Stored -> field.type
                MirVariantField.Self -> this
                is MirVariantField.Peer -> peer(field.classifier)
            }
        })
    }

    fun peer(target: String): MirDataType =
        MirDataType(target, MirVariant(checkNotNull(variant).cases.peer(classifier, target)))
}

sealed interface MirDataShape

/** Prelude types and constructor roles used by specialized MIR operations. */
object MirBuiltinScalars {
    val naturalType = MirDataType("lym.core.Nat")
    val integerType = MirDataType("lym.core.Int")
    val booleanType = MirDataType("lym.core.Bool")
    val float64Type = MirDataType("lym.core.Float64")
    val unitType = MirDataType("lym.core.Unit")
    val sizeType = MirDataType("lym.core.Size", MirRecord(MirConstructor("lym.core.Size.intro", listOf(naturalType))))
    val zeroConstructor = "${naturalType.classifier}.Zero"
    val successorConstructor = "${naturalType.classifier}.Succ"
    val nonNegativeConstructor = "${integerType.classifier}.NonNeg"
    val negativeSuccessorConstructor = "${integerType.classifier}.NegSucc"
    val falseConstructor = "${booleanType.classifier}.false"
    val trueConstructor = "${booleanType.classifier}.true"
    val unitConstructor = "${unitType.classifier}.unit"

    const val uint16PackedConstructor = "lym.core.UInt16.packed"
    const val int32PackedConstructor = "lym.core.Int32.packed"
    const val int64PackedConstructor = "lym.core.Int64.packed"
    const val charConstructor = "lym.core.Char.intro"
    const val pairClassifier = "lym.core.Pair"
    const val pairConstructor = "$pairClassifier.intro"
    const val listNilConstructor = "lym.core.List.nil"
    const val listConsConstructor = "lym.core.List.cons"
    const val textConstructor = "lym.core.String.intro"
    const val optionClassifier = "lym.core.Option"
    const val optionNoneConstructor = "$optionClassifier.none"
    const val optionSomeConstructor = "$optionClassifier.some"
    const val resultClassifier = "lym.core.Result"
    const val resultOkConstructor = "$resultClassifier.ok"
    const val resultErrConstructor = "$resultClassifier.err"

    val uint16Type = MirDataType("lym.core.UInt16", MirRecord(MirConstructor(uint16PackedConstructor, listOf(naturalType))))
    val int32Type = MirDataType("lym.core.Int32", MirRecord(MirConstructor(int32PackedConstructor, listOf(integerType))))
    val int64Type = MirDataType("lym.core.Int64", MirRecord(MirConstructor(int64PackedConstructor, listOf(integerType))))
    val charType = MirDataType("lym.core.Char", MirRecord(MirConstructor(charConstructor, listOf(uint16Type))))
    val charListType = MirDataType("lym.core.List", MirVariant(listOf(
        MirVariantConstructor(listNilConstructor, emptyList()),
        MirVariantConstructor(listConsConstructor, listOf(MirVariantField.Stored(charType, familyParameter = 0), MirVariantField.Self)),
    )))
    val textType = MirDataType("lym.core.String", MirRecord(MirConstructor(textConstructor, listOf(charListType))))
    val float64OrderingType = MirDataType("lym.core.Float64Ordering", MirVariant(
        listOf("less", "equal", "greater", "unordered").map { MirVariantConstructor("lym.core.Float64Ordering.$it", emptyList()) },
    ))
    private const val float64DecimalFailure = "lym.core.Float64DecimalFailure"
    val float64DecimalFailureType = MirDataType(float64DecimalFailure, MirVariant(listOf(
        MirVariantConstructor("$float64DecimalFailure.coefficientTooWide", emptyList()),
        MirVariantConstructor("$float64DecimalFailure.overflow", listOf(MirVariantField.Stored(booleanType))),
        MirVariantConstructor("$float64DecimalFailure.underflow", listOf(MirVariantField.Stored(booleanType))),
    )))
    val float64TruncatedIntType = MirDataType("lym.core.Float64TruncatedInt",
        MirRecord(MirConstructor("lym.core.Float64TruncatedInt.intro", listOf(integerType, booleanType))))
    private const val float64IntegerFailure = "lym.core.Float64IntegerFailure"
    val float64IntegerFailureType = MirDataType(float64IntegerFailure, MirVariant(listOf(
        MirVariantConstructor("$float64IntegerFailure.nan", emptyList()),
        MirVariantConstructor("$float64IntegerFailure.infinite", listOf(MirVariantField.Stored(booleanType))),
        MirVariantConstructor("$float64IntegerFailure.fractional", listOf(MirVariantField.Stored(integerType))),
        MirVariantConstructor("$float64IntegerFailure.negative", listOf(MirVariantField.Stored(integerType))),
    )))

    internal val constructors = mapOf(
        naturalType to listOf(MirConstructor(zeroConstructor), MirConstructor(successorConstructor, listOf(naturalType))),
        integerType to listOf(MirConstructor(nonNegativeConstructor, listOf(naturalType)),
            MirConstructor(negativeSuccessorConstructor, listOf(naturalType))),
        booleanType to listOf(MirConstructor(falseConstructor), MirConstructor(trueConstructor)),
        unitType to listOf(MirConstructor(unitConstructor)),
    )
}

data class MirArray(val element: MirResultType, val mutable: Boolean = false) : MirDataShape {
    val hasOpenElement: Boolean get() = element.typeParameterIndices().any()
}

/** A constructor and the types of its retained fields in order. */
class MirConstructor(val name: String, fields: List<MirResultType> = emptyList()) {
    val fields: List<MirResultType> = java.util.List.copyOf(fields)

    override fun equals(other: Any?): Boolean =
        other is MirConstructor && name == other.name && fields == other.fields

    override fun hashCode(): Int = 31 * name.hashCode() + fields.hashCode()
}

/** Retained logical fields and the fixed storage of a shared record declaration. */
class MirRecord(val constructor: MirConstructor, storageTypes: List<MirValueType>? = null) : MirDataShape {
    val storageTypes: List<MirValueType>? = storageTypes?.let { java.util.List.copyOf(it) }

    init {
        require(storageTypes == null || storageTypes.size == constructor.fields.size) {
            "MIR record storage needs a type for each retained field"
        }
        require(this.storageTypes == null || fields.indices.all { fields[it] !is MirNominalType || this.storageTypes[it] is MirTypeParameter }) {
            "a nominal MIR record field needs erased storage"
        }
    }

    val fields: List<MirResultType> get() = constructor.fields

    internal fun instantiate(
        arguments: Map<Int, MirResultType>, nominals: Map<MirNominalType, MirNominalType>,
    ): MirRecord {
        val instantiated = fields.map { it.instantiateTypeParameters(arguments, nominals) }
        return if (instantiated == fields) this else MirRecord(MirConstructor(constructor.name, instantiated), storageTypes)
    }

    override fun equals(other: Any?): Boolean =
        other is MirRecord && constructor == other.constructor && storageTypes == other.storageTypes

    override fun hashCode(): Int = 31 * constructor.hashCode() + storageTypes.hashCode()
}

/** An ordered field layout remains finite even when a constructor stores its own type. */
sealed interface MirVariantField {
    /** A direct family parameter selects the same erased storage in every logical instance. */
    data class Stored(val type: MirResultType, val familyParameter: Int? = null) : MirVariantField {
        init {
            require(familyParameter == null || familyParameter >= 0) { "negative MIR variant family parameter" }
            require(type !is MirNominalType || familyParameter != null) { "a nominal MIR variant field needs erased family storage" }
        }
    }
    data object Self : MirVariantField
    data class Peer(val classifier: String) : MirVariantField
}

class MirVariantConstructor(val name: String, fields: List<MirVariantField>) {
    val fields: List<MirVariantField> = java.util.List.copyOf(fields)

    override fun equals(other: Any?): Boolean =
        other is MirVariantConstructor && name == other.name && fields == other.fields

    override fun hashCode(): Int = 31 * name.hashCode() + fields.hashCode()
}

class MirVariant(
    val cases: VariantCases<MirVariantConstructor>, val opaque: Boolean = false, val specialized: Boolean = false,
) : MirDataShape {
    constructor(constructors: List<MirVariantConstructor>, opaque: Boolean = false, specialized: Boolean = false) :
        this(VariantCases(constructors), opaque, specialized)
    val constructors: List<MirVariantConstructor> get() = cases.selected
    val hasOpenField: Boolean get() = typeParameterIndices().any()

    internal fun typeParameterIndices(): Sequence<Int> = cases.allConstructors.flatMap { it.fields.asSequence() }
        .filterIsInstance<MirVariantField.Stored>().flatMap { it.type.typeParameterIndices() }

    internal fun instantiate(
        arguments: Map<Int, MirResultType>, nominals: Map<MirNominalType, MirNominalType>,
    ): MirVariant = MirVariant(cases.map { constructor ->
        val fields = constructor.fields.map { field ->
            if (field !is MirVariantField.Stored) field else {
                val type = field.type.instantiateTypeParameters(arguments, nominals)
                if (type == field.type) field else field.copy(type = type)
            }
        }
        if (fields == constructor.fields) constructor else MirVariantConstructor(constructor.name, fields)
    }, opaque, specialized)

    init {
        if (cases.companions.isEmpty()) {
            require(constructors.isNotEmpty() && constructors.distinctBy { it.name }.size == constructors.size) {
                "a MIR variant needs distinct constructors"
            }
            require(constructors.none { c -> c.fields.any { it is MirVariantField.Peer } }) { "missing MIR variant peer" }
        } else {
            require(!specialized && !opaque) { "mutual MIR variants need uniform public layouts" }
        }
    }

    override fun equals(other: Any?): Boolean =
        other is MirVariant && cases == other.cases && opaque == other.opaque && specialized == other.specialized

    override fun hashCode(): Int = 31 * (31 * cases.hashCode() + opaque.hashCode()) + specialized.hashCode()
}

class MirCase(val constructor: MirConstructor, val body: MirValue)

/** Runtime values. Operands are evaluated in list order. */
sealed interface MirValue {
    /** A value operation has a result type determined by its checked operands and metadata. */
    sealed interface Operation : MirValue

    data class Parameter(val slot: Int) : MirValue

    /** A checked erased operand at a retained generic call slot. */
    data object ErasedOperand : Operation

    /** A slot bound by the surrounding expression, such as a match or a lambda. */
    data class Local(val slot: Int) : MirValue

    /** A slot defined by a block parameter or instruction in the control-flow graph. */
    data class BlockLocal(val slot: Int) : MirValue

    /** A checked impossible expression. It evaluates no operands and has no normal result. */
    data class Unreachable(val type: MirValueType) : Operation

    /** Evaluate the initializer before the body, even if the body never reads the slot. */
    data class Let(val type: MirResultType, val initializer: MirValue, val body: MirValue) : MirValue

    /** Run a checked loop, then enter its continuation with the final values of its carried slots. */
    class While(
        captures: List<MirLoopCapture>,
        val parameterCount: Int,
        val loop: MirLoopRegion,
        val continuation: MirValue,
        val result: MirResultType,
    ) : MirValue {
        val captures: List<MirLoopCapture> = java.util.List.copyOf(captures)
    }

    /** A closure captures its outer value references. Its body runs only when invoked. */
    data class Lambda(val type: MirCallable, val body: MirValue) : MirValue

    /** Evaluate the callee and retained arguments before applying the checked steps. */
    class Invoke(val type: MirCallable, val steps: Int, val function: MirValue, arguments: List<MirValue>) : Operation {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)

        init { require(steps > 0) { "MIR application needs at least one step" } }
    }

    /** Evaluate the subject once, then bind it and the selected case's stored fields in its body. */
    class Match(val subjectType: MirDataType, val subject: MirValue, val result: MirResultType, cases: List<MirCase>) : MirValue {
        val cases: List<MirCase> = java.util.List.copyOf(cases)

        init {
            require(this.cases.isNotEmpty()) { "MIR match needs a case" }
            require(this.cases.distinctBy { it.constructor.name }.size == this.cases.size) { "duplicate MIR match case" }
        }
    }

    data class Natural(val type: MirDataType, val value: BigInteger) : Operation {
        init { require(value.signum() >= 0) { "negative MIR natural" } }
    }

    data class Text(val value: String) : Operation

    data class Float64(val bits: Long) : Operation {
        init { require(Double.fromBits(bits).toBits() == bits) { "noncanonical MIR Float64 NaN" } }
    }

    class Intrinsic(val operation: IntrinsicOperation, val type: MirDataType, operands: List<MirValue>) : Operation {
        val operands: List<MirValue> = java.util.List.copyOf(operands)
    }

    class Constructor(val type: MirDataType, val constructor: MirConstructor, fields: List<MirValue> = emptyList()) : Operation {
        val fields: List<MirValue> = java.util.List.copyOf(fields)
    }

    class ConstructRecord(val type: MirDataType, fields: List<MirValue>) : Operation {
        val fields: List<MirValue> = java.util.List.copyOf(fields)
    }

    data class ReadField(val receiverType: MirDataType, val slot: Int, val receiver: MirValue) : Operation

    data class ReadStableField(val owner: MirNominalType, val slot: Int, val receiver: MirValue) : MirValue

    /** Use the proper ancestor type of the same reference. */
    data class NominalUpcast(val source: MirNominalType, val target: MirNominalType, val receiver: MirValue) : MirValue

    /** Evaluate both object references in order, then observe their allocation identity. */
    data class SameRef(val left: MirValue, val right: MirValue) : Operation

    data class IsVariant(val type: MirDataType, val value: MirValue, val constructor: String) : Operation

    data class EmptyArray(val type: MirDataType) : Operation

    /** Evaluate the head before the tail and construct the sequence in that order. */
    data class PrependArray(val type: MirDataType, val head: MirValue, val tail: MirValue) : Operation

    data class ReadArray(
        val receiverType: MirDataType,
        val receiver: MirValue,
        val indexType: MirDataType,
        val index: MirValue,
    ) : Operation

    /** Evaluate array, index and replacement in order, then replace one slot in a copy. */
    data class UpdateArray(
        val type: MirDataType,
        val receiver: MirValue,
        val indexType: MirDataType,
        val index: MirValue,
        val replacement: MirValue,
    ) : Operation

    data class ArrayLength(val receiverType: MirDataType, val receiver: MirValue, val type: MirDataType) : Operation

    data class Tabulate(
        val type: MirDataType,
        val lengthType: MirDataType,
        val length: MirValue,
        val callable: MirCallable,
        val callback: MirValue,
    ) : Operation

    /** A direct ordinary call to a pure function at an index in the containing program. */
    class Call(
        val target: Int, arguments: List<MirValue>, typeArguments: Map<Int, MirResultType> = emptyMap(),
        nominalInstantiations: Map<MirNominalType, MirNominalType> = emptyMap(),
    ) : MirValue {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
        val typeArguments: Map<Int, MirResultType> = java.util.Map.copyOf(typeArguments)
        val nominalInstantiations: Map<MirNominalType, MirNominalType> = java.util.Map.copyOf(nominalInstantiations)
    }
}

/** Effectful calls carry control edges even when the worker has a purity certificate. */
enum class MirCallConvention { ORDINARY, EFFECTFUL }

/** A function with typed blocks or an imported signature, and an explicitly checked call convention. */
class MirFunction(
    val name: String,
    parameterTypes: List<MirEffectType>,
    val returnType: MirResultType,
    blocks: List<MirEffectBlock>,
    val exceptionType: MirNominalType? = null,
    val convention: MirCallConvention = MirCallConvention.EFFECTFUL,
    val mayEscape: Boolean = exceptionType != null,
    val publicExceptionType: MirNominalType? = exceptionType,
    val importedInterface: Boolean = false,
    typeBinders: Set<Int>? = null,
) {
    val parameterTypes: List<MirEffectType> = java.util.List.copyOf(parameterTypes)
    val blocks: List<MirEffectBlock> = java.util.List.copyOf(blocks)
    internal val retainedTypeBinders: Set<Int> = java.util.Set.copyOf(
        (this.parameterTypes.mapNotNull { it.valueType() } + returnType)
            .asSequence().flatMap(MirResultType::typeParameterIndices).toSet(),
    )

    /** Authored type slots available in this worker, including slots used only in its body. */
    val typeBinders: Set<Int> = java.util.Set.copyOf(typeBinders ?: retainedTypeBinders)

    init {
        require(this.typeBinders.all { it >= 0 } && this.typeBinders.containsAll(retainedTypeBinders)) {
            "MIR function '$name' has an invalid type binder scope"
        }
        require(!mayEscape || (exceptionType != null && publicExceptionType != null)) { "an escaping exception needs a MIR carrier" }
        require(!importedInterface || (this.blocks.isEmpty() && exceptionType == publicExceptionType)) {
            "an imported interface has a public signature and no MIR body"
        }
    }

    /** The outgoing exception carrier. Local throws and handlers still use [exceptionType]. */
    val escapingExceptionType: MirNominalType?
        get() = exceptionType.takeIf { mayEscape }

    constructor(
        name: String,
        parameterTypes: List<MirResultType>,
        returnType: MirResultType,
        returned: MirValue,
        typeBinders: Set<Int>? = null,
    ) : this(
        name, parameterTypes.map(::ordinaryParameter), returnType,
        listOf(MirEffectBlock(0, emptyList(), emptyList(), MirEffectTerminator.Return(returned))),
        convention = MirCallConvention.ORDINARY, typeBinders = typeBinders,
    )

    val ordinaryParameterTypes: List<MirResultType>
        get() {
            require(convention == MirCallConvention.ORDINARY) { "MIR function '$name' needs an ordinary signature" }
            return parameterTypes.map { parameter ->
                requireNotNull(parameter.valueType()) { "MIR function '$name' needs ordinary value parameters" }
            }
        }

    val ordinaryReturnType: MirResultType
        get() {
            require(convention == MirCallConvention.ORDINARY) { "MIR function '$name' needs an ordinary signature" }
            return returnType
        }

    val returnExpression: MirValue?
        get() {
            val entry = blocks.singleOrNull() ?: return null
            if (entry.id != 0 || entry.parameters.isNotEmpty() || entry.instructions.isNotEmpty()) return null
            return (entry.terminator as? MirEffectTerminator.Return)?.value
        }

    internal fun checkTypeArguments(
        caller: MirFunction, arguments: Map<Int, MirResultType>, layouts: Map<MirNominalType, MirNominalLayout>,
        nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    ) {
        require(arguments.keys == retainedTypeBinders) { "MIR call to '$name' has the wrong type argument binders" }
        for (argument in arguments.values) {
            require(argument.nominalReferences().all { it in layouts }) { "MIR call to '$name' needs its nominal type argument layouts" }
            require(argument.typeParameterIndices().all { it in caller.typeBinders }) {
                "MIR call to '$name' uses an undeclared type binder in '${caller.name}'"
            }
        }
        if (nominalInstantiations == null || arguments.isEmpty() && nominalInstantiations.isEmpty()) return
        val open = (parameterTypes.asSequence().mapNotNull { it.valueType() } + returnType)
            .flatMap(MirResultType::nominalReferences).filter { it.hasOpenArguments }.toSet()
        require(open.containsAll(nominalInstantiations.keys)) { "MIR call to '$name' has an unrelated nominal instantiation" }
        for (authored in open) {
            val actual = nominalInstantiations[authored] ?: authored
            require(actual in layouts && authored.matchesInstantiation(actual, arguments, nominalInstantiations) &&
                actual.typeParameterIndices().all { it in caller.typeBinders }) {
                "MIR call to '$name' has an invalid nominal instantiation"
            }
        }
    }

    init {
        require(name.isNotBlank()) { "empty MIR function name" }
    }

    internal companion object {
        fun importedPure(name: String, parameters: List<MirResultType>, result: MirResultType, typeBinders: Set<Int>): MirFunction =
            MirFunction(name, parameters.map(::ordinaryParameter), result, emptyList(),
                convention = MirCallConvention.ORDINARY, importedInterface = true, typeBinders = typeBinders)

        internal fun ordinaryParameter(type: MirResultType): MirEffectType = when (type) {
            is MirDataType -> MirEffectType.Data(type)
            is MirCallable -> MirEffectType.Callable(type)
            is MirTypeParameter -> MirEffectType.TypeParameter(type)
            is MirNominalType -> MirEffectType.Nominal(type)
            MirErasedType -> MirEffectType.Erased
        }
    }
}

/** Calls target indices in a common table. A standalone entry occupies index zero. */
class MirProgram(
    functions: List<MirFunction>, layouts: List<MirNominalLayout> = emptyList(),
    roots: List<Int> = listOf(0),
    nominalTemplates: List<MirNominalClassTemplate> = emptyList(),
) {
    val functions: List<MirFunction> = java.util.List.copyOf(functions)
    val layouts: List<MirNominalLayout> = java.util.List.copyOf(layouts)
    val roots: List<Int> = java.util.List.copyOf(roots)
    val nominalTemplates: List<MirNominalClassTemplate> = java.util.List.copyOf(nominalTemplates)
    val virtualWorkers: Set<Int> = java.util.Set.copyOf(this.layouts.flatMap { layout ->
        layout.virtualMembers.mapNotNull { it.worker }
    })

    init {
        val classesOnly = this.roots.isEmpty() && (this.layouts.isNotEmpty() || this.nominalTemplates.isNotEmpty()) &&
            (this.functions.isEmpty() || virtualWorkers.isNotEmpty())
        require(classesOnly || (this.roots.firstOrNull() == 0 && this.roots.distinct().size == this.roots.size)) {
            "missing or duplicate MIR entry function"
        }
        require(this.roots.all { this.functions.getOrNull(it)?.importedInterface == false }) { "a MIR entry needs a local body" }
        require(this.roots.none { it in virtualWorkers }) { "a MIR virtual worker cannot be an entry root" }
        val pureFunctions = this.functions.filter { it.convention == MirCallConvention.ORDINARY }
        val hasEffects = pureFunctions.size != this.functions.size
        if (hasEffects || this.layouts.isNotEmpty()) MirEffectFunctionTypes(this.functions, this.layouts).check()
        val functionAt = this.functions::getOrNull
        val classes = this.layouts.associateBy { it.nominal }
        require(this.nominalTemplates.map { it.owner }.toSet().size == this.nominalTemplates.size) {
            "duplicate public MIR nominal class template"
        }
        for (template in this.nominalTemplates) for (argument in template.constructorStorage) {
            val type = (argument as? MirNominalArgumentStorage.Fixed)?.type ?: continue
            require(type !is MirEffectType.Nominal || type.nominal in classes) {
                "MIR template '${template.owner}' needs the layout of its fixed nominal argument"
            }
        }
        for (function in pureFunctions) checkReturnExpression(function, functionAt, classes)
        if (hasEffects) {
            require(reachableFrom(this.roots).size == this.functions.size) { "effect MIR contains an unreachable function" }
        }
    }
}

/** Check returned expressions using lexical binders and the actual function table. */
private fun checkReturnExpression(
    function: MirFunction, functionAt: (Int) -> MirFunction?, layouts: Map<MirNominalType, MirNominalLayout>,
) {
    require(function.exceptionType == null && function.publicExceptionType == null) {
        "ordinary MIR function '${function.name}' has an exception carrier"
    }
    val parameters = function.ordinaryParameterTypes
    val result = function.ordinaryReturnType
    require((parameters + result).asSequence().flatMap(MirResultType::nominalReferences).all { it in layouts }) {
        "ordinary MIR function '${function.name}' needs its nominal signature layouts"
    }
    if (function.importedInterface) return
    val returned = requireNotNull(function.returnExpression) {
        "ordinary MIR function '${function.name}' needs a single expression return in its entry block"
    }

    fun typeOf(value: MirValue, locals: List<MirResultType>): MirResultType = when (value) {
        is MirValue.Parameter -> requireNotNull(parameters.getOrNull(value.slot)) {
            "MIR function '${function.name}' uses a parameter outside its entry block"
        }
        is MirValue.Local -> requireNotNull(locals.getOrNull(value.slot)) { "MIR local operand is outside its binding" }
        is MirValue.BlockLocal -> throw IllegalArgumentException("MIR expression uses a block slot outside its definition")
        is MirValue.ReadStableField -> value.fieldType(typeOf(value.receiver, locals), layouts).valueType()
            ?: throw IllegalArgumentException("MIR stable field needs an ordinary result")
        is MirValue.NominalUpcast -> value.resultType(typeOf(value.receiver, locals), layouts)
        is MirValue.Let -> {
            require(typeOf(value.initializer, locals) == value.type) { "MIR local initializer has the wrong type" }
            typeOf(value.body, locals + value.type)
        }
        is MirValue.While -> {
            require(value.parameterCount == parameters.size && value.captures.map { it.type } == parameters + locals &&
                value.captures.all { typeOf(it.operand, locals) == it.type }) { "MIR loop has ill-typed captures" }
            value.loop.checkTypes(locals, ::typeOf)
            require(typeOf(value.continuation, locals + value.loop.carried) == value.result) {
                "MIR loop continuation has the wrong type"
            }
            value.result
        }
        is MirValue.Lambda -> {
            require(value.type.nominalReferences().all { it in layouts }) { "MIR lambda needs its nominal signature layouts" }
            require(value.type.typeParameterIndices().all { it in function.typeBinders }) {
                "MIR lambda uses an undeclared type binder in '${function.name}'"
            }
            val scope = value.type.parameter?.let { locals + it } ?: locals
            require(typeOf(value.body, scope) == value.type.result) { "MIR lambda body has the wrong type" }
            value.type
        }
        is MirValue.Match -> {
            require(typeOf(value.subject, locals) == value.subjectType) { "MIR match has the wrong subject type" }
            value.subjectType.variantConstructors()?.let { constructors ->
                require(value.cases.map { it.constructor } == constructors) { "MIR match changes the variant cases" }
            }
            for (branch in value.cases) {
                val scope = locals + value.subjectType + branch.constructor.fields
                require(typeOf(branch.body, scope) == value.result) { "MIR match case has the wrong result type" }
            }
            value.result
        }
        is MirValue.Operation -> value.typeFrom { typeOf(it, locals) }
        is MirValue.Call -> value.typeFrom(function, functionAt, layouts) { typeOf(it, locals) }
    }
    require(typeOf(returned, emptyList()) == result) {
        "MIR function '${function.name}' returns a value of the wrong type"
    }
}

internal fun MirValue.Call.typeFrom(
    caller: MirFunction, functionAt: (Int) -> MirFunction?, layouts: Map<MirNominalType, MirNominalLayout>,
    typeOf: (MirValue) -> MirResultType?,
): MirResultType {
    val callee = requireNotNull(functionAt(target)?.takeIf { it.convention == MirCallConvention.ORDINARY }) {
        "MIR function '${caller.name}' calls an unknown function index $target"
    }
    val parameters = callee.ordinaryParameterTypes
    val result = callee.ordinaryReturnType
    callee.checkTypeArguments(caller, typeArguments, layouts, nominalInstantiations)
    require(arguments.size == parameters.size) { "MIR call to '${callee.name}' has the wrong arity" }
    for (index in arguments.indices) {
        require(typeOf(arguments[index]) == parameters[index].instantiateTypeParameters(typeArguments, nominalInstantiations)) {
            "MIR call to '${callee.name}' has an ill-typed argument at slot ${index + 1}"
        }
    }
    return result.instantiateTypeParameters(typeArguments, nominalInstantiations)
}

internal fun MirValue.Operation.typeFrom(typeOf: (MirValue) -> MirResultType): MirResultType =
    when (val value = this) {
        is MirValue.Unreachable -> value.type
        is MirValue.Invoke -> {
            require(typeOf(value.function) == value.type) { "MIR application has the wrong callable type" }
            val (parameters, result) = value.type.applicationType(value.steps)
            require(value.arguments.size == parameters.size) { "MIR application has the wrong number of operands" }
            for ((argument, expected) in value.arguments.zip(parameters)) {
                require(typeOf(argument) == expected) { "MIR application has an ill-typed argument" }
            }
            result
        }
        MirValue.ErasedOperand -> MirErasedType
        is MirValue.Natural -> value.type.also { require(it.shape == null) { "a MIR natural needs a scalar type" } }
        is MirValue.Text -> MirBuiltinScalars.textType
        is MirValue.Float64 -> MirBuiltinScalars.float64Type
        is MirValue.Intrinsic -> {
            val operation = value.operation
            require(value.operands.size == operation.operandTypes.size) {
                "MIR intrinsic '${operation.id}' has the wrong operand count"
            }
            for (index in value.operands.indices) {
                require(operation.operandTypes[index].accepts(typeOf(value.operands[index]))) {
                    "MIR intrinsic '${operation.id}' has an ill-typed operand"
                }
            }
            require(operation.resultType.accepts(value.type)) { "MIR intrinsic '${operation.id}' has an ill-typed result" }
            value.type
        }
        is MirValue.Constructor -> {
            val constructors = value.type.variantConstructors() ?: MirBuiltinScalars.constructors[value.type]
            require(if (constructors == null) value.type.shape == null else value.constructor in constructors) {
                "MIR construction needs an exact nominal constructor"
            }
            checkFields(value.constructor.fields, value.fields, typeOf)
            value.type
        }
        is MirValue.ConstructRecord -> {
            val record = requireNotNull(value.type.record) { "MIR record construction needs a record type" }
            checkFields(record.fields, value.fields, typeOf)
            value.type
        }
        is MirValue.ReadField -> {
            require(typeOf(value.receiver) == value.receiverType) { "MIR read has the wrong receiver type" }
            requireNotNull(value.receiverType.record?.fields?.getOrNull(value.slot)) { "unknown MIR runtime field slot" }
        }
        is MirValue.SameRef -> {
            fun admitsIdentity(type: MirResultType): Boolean = type is MirNominalType || (type as? MirDataType)?.array?.mutable == true
            require(admitsIdentity(typeOf(value.left)) && admitsIdentity(typeOf(value.right))) {
                "MIR identity comparison needs two object references"
            }
            MirBuiltinScalars.booleanType
        }
        is MirValue.IsVariant -> {
            require(value.type.variant?.constructors?.any { it.name == value.constructor } == true) {
                "MIR tag test needs a constructor of its variant type"
            }
            require(typeOf(value.value) == value.type) { "MIR tag test has the wrong subject type" }
            MirBuiltinScalars.booleanType
        }
        is MirValue.EmptyArray -> value.type.also {
            require(it.array?.mutable == false) { "MIR empty array needs an immutable array type" }
        }
        is MirValue.PrependArray -> {
            val array = requireNotNull(value.type.array?.takeUnless(MirArray::mutable)) { "MIR prepend needs an immutable array type" }
            require(typeOf(value.head) == array.element) { "MIR array has an ill-typed element" }
            require(typeOf(value.tail) == value.type) { "MIR array construction has the wrong tail type" }
            value.type
        }
        is MirValue.ReadArray -> {
            val array = requireNotNull(value.receiverType.array?.takeUnless(MirArray::mutable)) {
                "MIR pure array read needs an immutable array type"
            }
            require(typeOf(value.receiver) == value.receiverType) { "MIR read has the wrong array operand type" }
            require(value.indexType.shape == null && typeOf(value.index) == value.indexType) {
                "MIR read has the wrong array index type"
            }
            array.element
        }
        is MirValue.UpdateArray -> {
            val array = requireNotNull(value.type.array?.takeUnless(MirArray::mutable)) { "MIR update needs an immutable array type" }
            require(typeOf(value.receiver) == value.type &&
                value.indexType.shape == null && typeOf(value.index) == value.indexType &&
                typeOf(value.replacement) == array.element) { "MIR array update has an ill-typed operand" }
            value.type
        }
        is MirValue.ArrayLength -> {
            require(value.receiverType.array != null && typeOf(value.receiver) == value.receiverType) {
                "MIR length has the wrong array operand type"
            }
            require(value.type == MirBuiltinScalars.sizeType) {
                "MIR array length needs a Size result"
            }
            value.type
        }
        is MirValue.Tabulate -> {
            val array = requireNotNull(value.type.array?.takeUnless(MirArray::mutable)) { "MIR tabulation needs an immutable array type" }
            val index = value.callable.parameter as? MirDataType
            require(typeOf(value.length) == value.lengthType &&
                typeOf(value.callback) == value.callable && value.callable.result == array.element &&
                index?.record?.constructor?.fields == listOf(value.lengthType)) { "MIR tabulation has an ill-typed operand" }
            value.type
        }
    }

private fun IntrinsicType.accepts(type: MirResultType): Boolean = when (this) {
    IntrinsicType.NAT -> type == MirBuiltinScalars.naturalType
    IntrinsicType.INT -> type == MirBuiltinScalars.integerType
    IntrinsicType.BOOL -> type == MirBuiltinScalars.booleanType
    IntrinsicType.FLOAT64 -> type == MirBuiltinScalars.float64Type
    IntrinsicType.FLOAT64_ORDERING -> type == MirBuiltinScalars.float64OrderingType
    IntrinsicType.FLOAT64_DECIMAL_FAILURE -> type == MirBuiltinScalars.float64DecimalFailureType
    IntrinsicType.FLOAT64_TRUNCATED_INT -> type == MirBuiltinScalars.float64TruncatedIntType
    IntrinsicType.FLOAT64_INTEGER_FAILURE -> type == MirBuiltinScalars.float64IntegerFailureType
    IntrinsicType.UINT16 -> type == MirBuiltinScalars.uint16Type
    IntrinsicType.INT32 -> type == MirBuiltinScalars.int32Type
    IntrinsicType.INT64 -> type == MirBuiltinScalars.int64Type
    IntrinsicType.CHAR -> type == MirBuiltinScalars.charType
    IntrinsicType.TEXT -> type == MirBuiltinScalars.textType
    is IntrinsicType.Pair -> {
        val pair = (type as? MirDataType)?.takeIf { it.classifier == MirBuiltinScalars.pairClassifier }?.record?.constructor
        pair != null && pair.name == MirBuiltinScalars.pairConstructor && pair.fields.size == 2 &&
            first.accepts(pair.fields[0]) && second.accepts(pair.fields[1])
    }
    is IntrinsicType.Option -> {
        val data = type as? MirDataType
        val constructors = data?.variant?.constructors
        if (data?.classifier != MirBuiltinScalars.optionClassifier || constructors?.size != 2) false else {
            val (none, some) = constructors
            none.name == MirBuiltinScalars.optionNoneConstructor && none.fields.isEmpty() &&
                some.stores(MirBuiltinScalars.optionSomeConstructor, element)
        }
    }
    is IntrinsicType.Result -> {
        val data = type as? MirDataType
        val constructors = data?.variant?.constructors
        if (data?.classifier != MirBuiltinScalars.resultClassifier || constructors?.size != 2) false else {
            val (ok, err) = constructors
            ok.stores(MirBuiltinScalars.resultOkConstructor, success) && err.stores(MirBuiltinScalars.resultErrConstructor, failure)
        }
    }
}

private fun MirVariantConstructor.stores(constructor: String, payload: IntrinsicType): Boolean =
    name == constructor && (fields.singleOrNull() as? MirVariantField.Stored)?.let { payload.accepts(it.type) } == true

private fun checkFields(expected: List<MirResultType>, operands: List<MirValue>, typeOf: (MirValue) -> MirResultType) {
    require(operands.size == expected.size) { "MIR construction has the wrong field count" }
    for ((operand, type) in operands.zip(expected)) {
        require(typeOf(operand) == type) { "MIR construction has an ill-typed field" }
    }
}
