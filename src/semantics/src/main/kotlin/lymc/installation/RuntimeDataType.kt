package lymc.installation

import java.util.Optional
import java.util.concurrent.ConcurrentHashMap
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LConstructor
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.PROP_SORT_LEVEL
import lymc.core.dataUniverse
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.isTypeBinding
import lymc.core.normalize
import lymc.core.substituteParams
import lymc.core.weaken
import lymc.intrinsic.FixedWidthInteger
import lymc.sir.EffectCallbackType
import lymc.sir.RecordFieldBinding
import lymc.sir.SirValue
import lymc.sir.matchCases

sealed interface RuntimeValueType

/** An instantiated proof or type at a value position retained by a generic entry. */
data object RuntimeErasedType : RuntimeValueType

/** An abstract runtime type tied to a type parameter in the checked source telescope. */
data class RuntimeTypeParameter(val index: Int) : RuntimeValueType {
    init { require(index >= 0) }
}

internal fun RuntimeDataType.retainedProjection(family: LRecordClass, field: RecordFieldBinding): RuntimeProjection? {
    if (name != family.name || name != field.family) return null
    val sourceIndex = family.projectionNames.indexOf(field.projection)
    val slot = record?.fields?.indexOfFirst { it.sourceIndex == sourceIndex } ?: return null
    return if (slot < 0) null else RuntimeProjection(this, slot)
}

private val preludeTextType = LName("lym.core.String")
private val runtimeScalars = setOf(CorePrelude.NAT, CorePrelude.INT, CorePrelude.BOOL, CorePrelude.UNIT, CorePrelude.FLOAT64)

internal val FixedWidthInteger.preludeFamily: LName get() = LName("lym.core.$sourceName")

internal val preludeFixedWidthKinds = FixedWidthInteger.entries.associateBy { it.preludeFamily }

/** Checked source bindings used to determine which constructor operands have runtime slots. */
internal class RuntimeTypeBindings(
    val arrays: Map<LName, CheckedArrayLayout>,
    private val ghostParameters: Map<LName, Set<Int>>,
    val nominalLayouts: RuntimeNominalLayouts,
    private val publication: LymKernel,
    val indexedArray: LName? = null,
    private val constructorParameters: Map<LName, Int> = emptyMap(),
) {
    private val recordStorage = ConcurrentHashMap<LRecordClass, Optional<List<RuntimeField>>>()

    fun constructorPrefix(family: LInductiveClass, constructor: LName): Int =
        (constructorParameters[constructor] ?: family.parameterCount) - family.parameterCount

    fun ghostsOf(constructor: LName): Set<Int> = ghostParameters[constructor].orEmpty()

    fun withNominalLayouts(layouts: RuntimeNominalLayouts): RuntimeTypeBindings =
        if (nominalLayouts === layouts) this else RuntimeTypeBindings(arrays, ghostParameters, layouts, publication, indexedArray, constructorParameters)

    fun recordStorageOf(family: LRecordClass): List<RuntimeField>? {
        if (family.parameterCount == 0 || family.indexCount != 0) return null
        recordStorage[family]?.let { return it.orElse(null) }
        // Computing one declaration may traverse another storage layout; do so outside the cache update.
        val template = Optional.ofNullable(publication.copy().recordStorageTemplate(family, this))
        return (recordStorage.putIfAbsent(family, template) ?: template).orElse(null)
    }
}

/** One checked application. Proof and type parameters have no runtime operand. */
data class RuntimeCallable(
    val parameter: RuntimeValueType?, val result: RuntimeValueType,
    /** Application steps through the effectful reply. Zero denotes an ordinary function. */
    val effectApplications: Int = 0,
) : RuntimeValueType

internal fun runtimeEffectCallable(parameters: List<RuntimeValueType>, result: RuntimeValueType): RuntimeCallable {
    if (parameters.isEmpty()) return RuntimeCallable(null, result, effectApplications = 1)
    var callable = RuntimeCallable(parameters.last(), result, effectApplications = 1)
    for (index in parameters.lastIndex - 1 downTo 0) {
        callable = RuntimeCallable(parameters[index], callable, callable.effectApplications + 1)
    }
    return callable
}

/** Interpret a checked callback shape with the runtime types available in its actual scope. */
internal fun LymKernel.runtimeCallbackLayout(
    context: CoreContext, signature: EffectCallbackType.Shape, layout: (CoreContext, LymTerm) -> RuntimeValueType?,
): RuntimeCallable? {
    var scope = context
    val parameters = buildList {
        for (domain in signature.parameterTypes) {
            if (!isErasedRuntimeBinding(scope, domain)) add(layout(scope, domain) ?: return null)
            scope = scope.extend(null, domain)
        }
    }
    val count = signature.parameterTypes.size
    val arguments = (count - 1 downTo 0).map(::bound)
    val result = signature.weaken(count).resultFor(arguments)
    val runtimeResult = if (isErasedRuntimeBinding(scope, result)) RuntimeErasedType else layout(scope, result) ?: return null
    return runtimeEffectCallable(parameters, runtimeResult)
}

/** Nominal layouts reachable through a checked runtime type. */
fun RuntimeValueType.nominalReferences(): Sequence<RuntimeNominalType> = when (this) {
    is RuntimeNominalType -> sequenceOf(this)
    is RuntimeCallable -> parameter?.nominalReferences().orEmpty() + result.nominalReferences()
    is RuntimeTypeParameter, RuntimeErasedType -> emptySequence()
    is RuntimeDataType -> when (val layout = shape) {
        is RuntimeArray -> layout.element.nominalReferences()
        is RuntimeIndexedArray -> layout.element.nominalReferences()
        is RuntimeRecord -> (layout.fields.asSequence().map(RuntimeField::type) + layout.storageTypes.orEmpty().asSequence())
            .distinct().flatMap(RuntimeValueType::nominalReferences)
        is RuntimeVariant -> layout.storedFields().flatMap { it.type.nominalReferences() }
        null -> emptySequence()
    }
}

/** Runtime type parameters in retained types, including stored variant fields. */
internal fun runtimeTypeParametersOf(types: Iterable<RuntimeValueType?>): Set<Int> = buildSet {
    fun collect(type: RuntimeValueType?) {
        when (type) {
            is RuntimeTypeParameter -> add(type.index)
            is RuntimeNominalType -> type.typeArguments.forEach(::collect)
            is RuntimeCallable -> {
                collect(type.parameter)
                collect(type.result)
            }
            is RuntimeDataType -> when (val layout = type.shape) {
                is RuntimeArray -> collect(layout.element)
                is RuntimeIndexedArray -> collect(layout.element)
                is RuntimeRecord -> layout.fields.forEach { collect(it.type) }
                is RuntimeVariant -> layout.storedFields().forEach { collect(it.type) }
                else -> Unit
            }
            else -> Unit
        }
    }
    types.forEach(::collect)
}

internal fun RuntimeValueType.instantiateRuntimeTypeParameters(
    arguments: Map<Int, RuntimeValueType>, nominals: Map<RuntimeNominalType, RuntimeNominalType> = emptyMap(),
): RuntimeValueType =
    when (this) {
        is RuntimeTypeParameter -> arguments.getValue(index)
        RuntimeErasedType -> this
        is RuntimeNominalType -> nominals[this] ?: this
        is RuntimeCallable -> if (effectApplications > 0) {
            val (parameters, result) = effectSignature()
            val retained = parameters.map { it.instantiateRuntimeTypeParameters(arguments, nominals) }
                .filter { it != RuntimeErasedType }
            runtimeEffectCallable(retained, result.instantiateRuntimeTypeParameters(arguments, nominals))
        } else {
            val input = parameter?.instantiateRuntimeTypeParameters(arguments, nominals)?.takeUnless { it == RuntimeErasedType }
            val output = result.instantiateRuntimeTypeParameters(arguments, nominals)
            when {
                output == RuntimeErasedType -> RuntimeErasedType
                input === parameter && output === result -> this
                else -> copy(parameter = input, result = output)
            }
        }
        is RuntimeDataType -> when (val layout = shape) {
            is RuntimeArray -> {
                val element = layout.element.instantiateRuntimeTypeParameters(arguments, nominals)
                if (element === layout.element) this else copy(shape = layout.copy(element = element))
            }
            is RuntimeIndexedArray -> {
                val element = layout.element.instantiateRuntimeTypeParameters(arguments, nominals)
                if (element === layout.element) this else copy(shape = layout.copy(element = element))
            }
            is RuntimeRecord -> {
                if (arguments.isEmpty() && nominals.isEmpty()) this else {
                    val fields = layout.fields.map { field ->
                        val type = field.type.instantiateRuntimeTypeParameters(arguments, nominals)
                        if (type === field.type) field else field.copy(type = type)
                    }
                    if (fields == layout.fields) this else copy(shape = RuntimeRecord(layout.constructor, fields, layout.storageTypes))
                }
            }
            is RuntimeVariant -> {
                if (arguments.isEmpty() && nominals.isEmpty()) this else copy(shape = layout.instantiateTypes(arguments, nominals))
            }
            else -> this
        }
    }

private fun RuntimeCallable.effectSignature(): Pair<List<RuntimeValueType>, RuntimeValueType> {
    var result: RuntimeValueType = this
    val parameters = buildList {
        repeat(effectApplications) {
            val stage = result as RuntimeCallable
            stage.parameter?.let(::add)
            result = stage.result
        }
    }
    return parameters to result
}

/** Record exact nominal leaves from the checked application, including those under erased storage. */
internal fun RuntimeValueType.visitNominalInstantiations(
    actual: RuntimeValueType, arguments: Map<Int, RuntimeValueType>, visit: (RuntimeNominalType, RuntimeNominalType) -> Unit,
) {
    if (this == actual) return
    when (this) {
        is RuntimeNominalType -> if (hasOpenArguments && actual is RuntimeNominalType) visit(this, actual)
        is RuntimeCallable -> if (actual is RuntimeCallable) {
            if (effectApplications > 0) {
                val (parameters, result) = effectSignature()
                val (actualParameters, actualResult) = actual.effectSignature()
                val retained = parameters.filter { it.instantiateRuntimeTypeParameters(arguments) != RuntimeErasedType }
                require(retained.size == actualParameters.size)
                retained.zip(actualParameters).forEach { (authored, value) ->
                    authored.visitNominalInstantiations(value, arguments, visit)
                }
                result.visitNominalInstantiations(actualResult, arguments, visit)
            } else {
                if (parameter != null && actual.parameter != null) parameter.visitNominalInstantiations(actual.parameter, arguments, visit)
                result.visitNominalInstantiations(actual.result, arguments, visit)
            }
        }
        is RuntimeDataType -> if (actual is RuntimeDataType && actual.name == name) {
            val element = actual.array?.element ?: actual.indexedArray?.element
            if (element != null) (array?.element ?: indexedArray?.element)?.visitNominalInstantiations(element, arguments, visit)
            val recordFields = actual.record?.fields
            if (recordFields != null) record?.fields?.zip(recordFields)?.forEach { (field, instantiated) ->
                if (field.sourceIndex == instantiated.sourceIndex) field.type.visitNominalInstantiations(instantiated.type, arguments, visit)
            }
            val actualFields = actual.variant?.storedFields()
            if (actualFields != null) variant?.storedFields()?.zip(actualFields)?.forEach { (field, instantiated) ->
                field.type.visitNominalInstantiations(instantiated.type, arguments, visit)
            }
        }
        is RuntimeTypeParameter, RuntimeErasedType -> Unit
    }
}

data class RuntimeDataType(val name: LName, val shape: RuntimeDataShape? = null) : RuntimeValueType {
    val record: RuntimeRecord? get() = shape as? RuntimeRecord
    val array: RuntimeArray? get() = shape as? RuntimeArray
    val indexedArray: RuntimeIndexedArray? get() = shape as? RuntimeIndexedArray
    val variant: RuntimeVariant? get() = shape as? RuntimeVariant
}

sealed interface RuntimeDataShape

@ConsistentCopyVisibility
data class RuntimeArray internal constructor(
    val element: RuntimeValueType,
    val empty: LName,
    val cons: LName,
) : RuntimeDataShape

/** A checked identity-bearing indexed object, without immutable constructor operations. */
@ConsistentCopyVisibility
data class RuntimeIndexedArray internal constructor(val element: RuntimeValueType) : RuntimeDataShape

data class RuntimeField(val sourceIndex: Int, val type: RuntimeValueType)

class RuntimeConstructorShape internal constructor(val name: LName, fields: List<RuntimeField>) {
    val fields: List<RuntimeField> = java.util.List.copyOf(fields)
}

/** Runtime layout and retained source operands of a checked constructor application. */
class RuntimeConstruction internal constructor(
    val type: RuntimeDataType,
    val constructor: RuntimeConstructorShape,
    operands: List<SirValue>,
) {
    val operands: List<SirValue> = java.util.List.copyOf(operands)
}

internal fun runtimeConstruction(
    value: SirValue.Constructor, type: RuntimeDataType, constructor: RuntimeConstructorShape,
): RuntimeConstruction? {
    if (value.family != type.name || value.name != constructor.name) return null
    var constructorPrefix = 0
    when (val shape = type.shape) {
        is RuntimeArray -> {
            val staticCount = if (constructor.name == shape.empty) 1 else 2
            if (value.genericArguments.size != staticCount || value.fields.size != constructor.fields.size) return null
        }
        is RuntimeIndexedArray -> return null
        is RuntimeVariant -> {
            constructorPrefix = shape.constructors.singleOrNull { it.name == value.name }?.staticFieldCount ?: return null
            if (value.genericArguments.size != shape.parameterCount + constructorPrefix) return null
        }
        is RuntimeRecord -> Unit // Correspondence already checked the parameter boundary.
        null -> if (value.genericArguments.isNotEmpty() || value.universes.isNotEmpty()) return null
    }
    val operands = constructor.fields.map { value.fields.getOrNull(it.sourceIndex - constructorPrefix) ?: return null }
    return RuntimeConstruction(type, constructor, operands)
}

/** Record parameters and proof fields have no slots in this shape. */
class RuntimeRecord internal constructor(
    val constructor: LName, fields: List<RuntimeField>, storageTypes: List<RuntimeValueType>? = null,
) : RuntimeDataShape {
    val fields: List<RuntimeField> = java.util.List.copyOf(fields)
    /** A declaration-owned storage plan, in retained field order. */
    val storageTypes: List<RuntimeValueType>? = storageTypes?.let { java.util.List.copyOf(it) }

    init {
        require(this.storageTypes == null || this.storageTypes.size == this.fields.size) { "record storage must match the retained fields" }
        require(this.storageTypes.orEmpty().none { it is RuntimeNominalType } &&
            (this.storageTypes == null || this.fields.indices.all {
                this.fields[it].type !is RuntimeNominalType || this.storageTypes[it] is RuntimeTypeParameter
            })) {
            "record '$constructor' needs erased storage for a direct nominal field"
        }
    }

    override fun equals(other: Any?): Boolean =
        other is RuntimeRecord && constructor == other.constructor && fields == other.fields && storageTypes == other.storageTypes

    override fun hashCode(): Int = 31 * (31 * constructor.hashCode() + fields.hashCode()) + storageTypes.hashCode()
}

/** A finite constructor layout. An opaque layout keeps its fields internal to checked lowering. */
class RuntimeVariant internal constructor(
    val parameterCount: Int,
    constructors: List<RuntimeVariantConstructor>,
    val opaque: Boolean = false,
    /** A parameterized family whose storage was determined from this instance rather than a shared template. */
    val specialized: Boolean = false,
    companions: Map<LName, List<RuntimeVariantConstructor>> = emptyMap(),
) : RuntimeDataShape {
    val constructors: List<RuntimeVariantConstructor> = java.util.List.copyOf(constructors)
    val companions: Map<LName, List<RuntimeVariantConstructor>> = if (companions.isEmpty()) emptyMap() else
        java.util.Collections.unmodifiableMap(companions.toSortedMap(compareBy { it.value }).mapValues { java.util.List.copyOf(it.value) })

    internal fun peer(owner: LName, target: LName): RuntimeDataType =
        RuntimeDataType(target, RuntimeVariant(parameterCount, companions.getValue(target),
            companions = companions - target + (owner to constructors)))

    override fun equals(other: Any?): Boolean =
        other is RuntimeVariant && parameterCount == other.parameterCount && constructors == other.constructors &&
            opaque == other.opaque && specialized == other.specialized && companions == other.companions

    override fun hashCode(): Int =
        31 * (31 * (31 * (31 * parameterCount + constructors.hashCode()) + opaque.hashCode()) + specialized.hashCode()) + companions.hashCode()
}

class RuntimeVariantConstructor internal constructor(
    val name: LName, fields: List<RuntimeVariantField>, val staticFieldCount: Int = 0,
) {
    val fields: List<RuntimeVariantField> = java.util.List.copyOf(fields)

    override fun equals(other: Any?): Boolean =
        other is RuntimeVariantConstructor && name == other.name && fields == other.fields && staticFieldCount == other.staticFieldCount

    override fun hashCode(): Int = 31 * (31 * name.hashCode() + fields.hashCode()) + staticFieldCount
}

private fun RuntimeVariant.storedFields(): Sequence<RuntimeVariantField.Stored> =
    (constructors.asSequence() + companions.values.asSequence().flatten())
        .flatMap { it.fields.asSequence() }.filterIsInstance<RuntimeVariantField.Stored>()

private fun RuntimeVariant.instantiateTypes(
    arguments: Map<Int, RuntimeValueType>, nominals: Map<RuntimeNominalType, RuntimeNominalType> = emptyMap(),
): RuntimeVariant {
    fun instantiate(constructor: RuntimeVariantConstructor) =
        RuntimeVariantConstructor(constructor.name, constructor.fields.map { field ->
            when (field) {
                is RuntimeVariantField.Stored -> field.copy(type = field.type.instantiateRuntimeTypeParameters(arguments, nominals))
                is RuntimeVariantField.Self, is RuntimeVariantField.Peer -> field
            }
        }, constructor.staticFieldCount)
    return RuntimeVariant(parameterCount, constructors.map(::instantiate), opaque, specialized,
        companions.mapValues { (_, cases) -> cases.map(::instantiate) })
}

sealed interface RuntimeVariantField {
    val sourceIndex: Int

    /** A direct family parameter keeps one erased storage slot at all logical instantiations. */
    data class Stored(
        override val sourceIndex: Int,
        val type: RuntimeValueType,
        val familyParameter: Int? = null,
    ) : RuntimeVariantField

    /** Refers to the enclosing variant instance without expanding its constructors. */
    data class Self(override val sourceIndex: Int) : RuntimeVariantField

    /** Shares the uniform parameter telescope, with its own constructor tags and erased indices. */
    data class Peer(override val sourceIndex: Int, val family: LName) : RuntimeVariantField
}

internal fun LymKernel.isProposition(context: CoreContext, type: LymTerm): Boolean =
    (whnf(context, infer(context, type)) as? LymTerm.Sort)?.level?.equivalentTo(PROP_SORT_LEVEL) == true

internal fun LymKernel.isErasedRuntimeBinding(context: CoreContext, type: LymTerm): Boolean =
    isProposition(context, type) || isTypeBinding(context, type)

internal fun LymKernel.isAbstractRuntimeTypeBinder(context: CoreContext, domain: LymTerm): Boolean =
    (whnf(context, domain) as? LymTerm.Sort)?.level?.normalize()?.dataUniverse() != null

/** A function's abstract type binder can select data or a proposition by cumulativity. */
internal fun LymKernel.isGenericRuntimeTypeBinder(context: CoreContext, domain: LymTerm): Boolean =
    (whnf(context, domain) as? LymTerm.Sort)?.level?.let { !it.equivalentTo(PROP_SORT_LEVEL) } == true

internal fun LymKernel.runtimeTypeArgument(
    context: CoreContext, type: LymTerm, bindings: RuntimeTypeBindings, typeParameters: Map<Int, Int> = emptyMap(),
    nominalSlots: Map<Int, Int> = typeParameters,
): RuntimeValueType? = runtimeType(context, type, bindings, typeParameters, nominalSlots)
    ?: RuntimeErasedType.takeIf { isErasedRuntimeBinding(context, type) }

internal fun LymKernel.runtimeType(
    context: CoreContext,
    type: LymTerm,
    bindings: RuntimeTypeBindings,
    typeParameters: Map<Int, Int> = emptyMap(),
    nominalSlots: Map<Int, Int> = typeParameters,
): RuntimeValueType? = runtimeType(context, type, bindings, emptySet(), admitsNominal = true, typeParameters, nominalSlots)

private fun LymKernel.runtimeType(
    context: CoreContext,
    type: LymTerm,
    bindings: RuntimeTypeBindings,
    enclosingTypes: Set<LymTerm>,
    admitsNominal: Boolean = false,
    typeParameters: Map<Int, Int> = emptyMap(),
    nominalSlots: Map<Int, Int> = typeParameters,
): RuntimeValueType? {
    val normalized = whnf(context, type)
    if (normalized is LymTerm.BVar) {
        val coreSlot = context.size - 1 - normalized.index
        return typeParameters[coreSlot]?.let(::RuntimeTypeParameter)
    }
    if (normalized in enclosingTypes) return null
    val nestedTypes = enclosingTypes + normalized
    if (normalized is LymTerm.Pi) {
        val domain = normalized.domain
        val parameter = if (isErasedRuntimeBinding(context, domain)) null else {
            runtimeType(context, domain, bindings, nestedTypes, admitsNominal, typeParameters, nominalSlots) ?: return null
        }
        val result = runtimeType(context.extend(normalized.nameHint, domain), normalized.codomain, bindings, nestedTypes,
            admitsNominal, typeParameters, nominalSlots)
            ?: return null
        return RuntimeCallable(parameter, result)
    }

    val (head, arguments) = normalized.constantApplication() ?: return null
    environment.quotientConstructorOf(head.name)?.let { constructor ->
        val sort = head.levels.singleOrNull() ?: return null
        if (arguments.size != 2 || sort.equivalentTo(PROP_SORT_LEVEL)) return null
        val representative = runtimeType(context, arguments.first(), bindings, nestedTypes,
            admitsNominal = true, typeParameters, nominalSlots) ?: return null
        val stored = RuntimeVariantField.Stored(sourceIndex = 0, type = representative, familyParameter = 0)
        val variant = RuntimeVariant(arguments.size, listOf(RuntimeVariantConstructor(constructor.name, listOf(stored))), opaque = true)
        return RuntimeDataType(head.name, variant)
    }
    // The source packet determines the callable ABI. The sealed Core handle has no runtime fields.
    if (head.name == EffectCallbackType.handle) {
        val signature = EffectCallbackType.shape(normalized) ?: return null
        return runtimeCallbackLayout(context, signature) { scope, type ->
            runtimeType(scope, type, bindings, nestedTypes, admitsNominal = true, typeParameters, nominalSlots)
        }
    }
    if (head.name == bindings.indexedArray && arguments.size == 2) {
        val element = runtimeType(context, arguments[0], bindings, nestedTypes, admitsNominal = true, typeParameters, nominalSlots)
            ?: return null
        return RuntimeDataType(head.name, RuntimeIndexedArray(element))
    }
    if (bindings.nominalLayouts.contains(head.name)) {
        if (!admitsNominal) return null
        return if (normalized.maxLooseBVarIndex < 0) bindings.nominalLayouts.resolve(normalized)
        else if (nominalSlots.isNotEmpty()) bindings.nominalLayouts.resolveScoped(context, normalized, nominalSlots)
        else null
    }
    val family = environment.lookupInductive(head.name) ?: return null
    if (family.name == preludeTextType && (family !is LRecordClass || !environment.isRegisteredText(family))) return null
    if (family.name == CorePrelude.FLOAT64 && !environment.isRegisteredFloat64(family)) return null
    val fixedWidth = preludeFixedWidthKinds[family.name]
    if (fixedWidth != null && (family !is LRecordClass || !environment.isRegisteredFixedWidth(fixedWidth, family))) return null
    if (family.familyArity != arguments.size || family.universeParameters.size != head.levels.size) return null
    val levels = family.universeParameters.zip(head.levels).toMap()
    val familySort = family.info().familySort.level
    if (familySort.substituteParams(levels).equivalentTo(PROP_SORT_LEVEL)) return null
    bindings.arrays[family.name]?.let { layout ->
        val element = runtimeType(
            context, arguments.first(), bindings, nestedTypes, admitsNominal = true, typeParameters, nominalSlots,
        ) ?: return null
        return RuntimeDataType(family.name, RuntimeArray(element, layout.empty, layout.cons))
    }
    if (family !is LRecordClass) {
        val closedFamily = arguments.isEmpty() && head.levels.isEmpty()
        if (closedFamily && family.name in runtimeScalars) {
            if (family.name == CorePrelude.INT && !environment.isRegisteredInteger(family)) return null
            return RuntimeDataType(family.name)
        }
        val shape = runtimeVariant(
            context, family, familySort, normalized, arguments, levels, bindings, nestedTypes, typeParameters, nominalSlots,
        )
        // A scalar adapter describes just one closed family. It cannot certify
        // recursive edges into a block whose other members have no layout.
        if (shape == null && (!closedFamily || family.recursor.blockInductiveNames.size != 1)) return null
        return RuntimeDataType(family.name, shape)
    }

    val constructor = family.constructors.single()
    val telescope = constructor.type.instantiateLevels(levels).applyRuntimeParameters(arguments) ?: return null
    val template = bindings.recordStorageOf(family)
    val fields = runtimeFields(context, telescope, bindings, nestedTypes, bindings.ghostsOf(constructor.name), family.parameterCount,
        typeParameters = typeParameters, admitsNominalEndpoints = true,
        nominalSlots = if (template == null) emptyMap() else nominalSlots)
        ?: return null
    // A Sort parameter can be instantiated by a proposition or a type.
    // In that case the checked telescope has no operand for the slot. Only
    // direct parameter fields may disappear from the original template.
    val storage = if (template == null || template.size == fields.size) template else {
        val retained = fields.mapTo(mutableSetOf()) { it.sourceIndex }
        val projected = template.filter { it.sourceIndex in retained || it.type !is RuntimeTypeParameter }
        if (projected.size != fields.size) return null
        projected.takeUnless { it.singleOrNull()?.type is RuntimeTypeParameter }
    }
    // A single retained field is its own carrier. A generic call adapts that
    // carrier at the boundary, just as it does for a bare type parameter.
    // A product, in contrast, needs a shared plan for the individual slots.
    if (storage == null && fields.size > 1 && fields.any { it.type is RuntimeTypeParameter }) return null
    if (storage != null && (storage.size != fields.size || storage.indices.any { storage[it].sourceIndex != fields[it].sourceIndex })) {
        return null
    }
    if (storage != null && fields.indices.any { fields[it].type is RuntimeNominalType && storage[it].type !is RuntimeTypeParameter }) return null
    return RuntimeDataType(family.name, RuntimeRecord(constructor.name, fields, storage?.map(RuntimeField::type)))
}

/** Use the published constructor telescope, even when called with a closed instance. */
private fun LymKernel.recordStorageTemplate(family: LRecordClass, bindings: RuntimeTypeBindings): List<RuntimeField>? {
    var scope = CoreContext.empty
    var hasValueIndex = false
    val typeParameters = buildMap {
        for ((slot, binding) in family.parameterBinders.withIndex()) {
            if (isGenericRuntimeTypeBinder(scope, binding.type)) put(slot, slot)
            else if (!isErasedRuntimeBinding(scope, binding.type)) hasValueIndex = true
            scope = scope.extend(binding.nameHint, binding.type)
        }
    }
    if (typeParameters.isEmpty()) return null
    val constructor = family.constructors.single()
    var telescope = constructor.type
    repeat(family.parameterCount) { telescope = (telescope as LymTerm.Pi).codomain }
    val fields = runtimeFields(scope, telescope, bindings, emptySet(), bindings.ghostsOf(constructor.name), family.parameterCount,
        typeParameters, admitsNominalEndpoints = true) ?: return null
    if (fields.any { it.type is RuntimeNominalType }) return null
    // A parent record can carry the callable while the outer record supplies its operands.
    // Retain a single storage plan across that boundary, including the outer data slots.
    val needsTemplate = fields.any { field ->
        val type = field.type
        val shared = hasValueIndex || type is RuntimeCallable || fields.size > 1 && type is RuntimeTypeParameter ||
            type is RuntimeDataType && type.record?.storageTypes != null
        shared && runtimeTypeParametersOf(listOf(type)).isNotEmpty()
    }
    return if (needsTemplate) java.util.List.copyOf(fields) else null
}

private fun LymKernel.runtimeVariant(
    context: CoreContext,
    family: LInductiveClass,
    familySort: CoreLevel,
    instance: LymTerm,
    arguments: List<LymTerm>,
    levels: Map<Int, CoreLevel>,
    bindings: RuntimeTypeBindings,
    enclosingTypes: Set<LymTerm>,
    typeParameters: Map<Int, Int>,
    nominalSlots: Map<Int, Int>,
): RuntimeVariant? {
    val recursor = family.recursor
    if (family.constructors.isEmpty()) return null
    val mutual = recursor.blockInductiveNames.size != 1
    val closedInstance = instance.maxLooseBVarIndex < 0 && instance.maxUniverseParameterId < 0
    if ((mutual || family.parameterCount > 0 || family.indexCount > 0) && familySort.normalize().dataUniverse() != null) {
        val template = runtimeVariantTemplate(family, bindings, enclosingTypes)
        if (template != null) {
            val retainedParameters = runtimeTypeParametersOf(template.storedFields().map { it.type }.asIterable())
            val runtimeArguments = buildMap {
                for (index in retainedParameters) {
                    val argument = arguments[index]
                    val type = runtimeType(context, argument, bindings, enclosingTypes, admitsNominal = true,
                        typeParameters, nominalSlots)
                    if (type != null) put(index, type)
                    else if (!closedInstance || !isErasedRuntimeBinding(context, argument)) return null
                }
            }
            // A closed proposition or type argument may erase a field entirely in the specialized layout.
            if (runtimeArguments.size == retainedParameters.size) {
                return if (runtimeArguments.isEmpty()) template else template.instantiateTypes(runtimeArguments)
            }
        }
    }
    // A single representation for every index must follow from the declaration's retained fields.
    if (mutual || family.indexCount != 0) return null
    val recursiveFamily = recursor.constructorCases.any { it.recursiveFields.isNotEmpty() }
    if (levels.values.any { it.maxParameterId >= 0 } || recursiveFamily && !closedInstance) return null

    val cases = family.variantConstructors(bindings) { declaration, recursive, _ ->
        val telescope = declaration.type.instantiateLevels(levels).applyRuntimeParameters(arguments)
            ?: return@variantConstructors null
        retainedFields(context, telescope, bindings.ghostsOf(declaration.name), family.parameterCount) { scope, index, domain ->
            when {
                index in recursive -> if (isDefEq(scope, domain, instance.weaken(index))) RuntimeVariantField.Self(index) else null
                else -> runtimeType(scope, domain, bindings, enclosingTypes)?.let { RuntimeVariantField.Stored(index, it) }
            }
        }
    } ?: return null
    return RuntimeVariant(family.parameterCount, cases, specialized = family.parameterCount > 0)
}

/** Inspect authored domains so fixed slots and parameter slots agree for every admissible instance. */
private fun LymKernel.runtimeVariantTemplate(
    family: LInductiveClass,
    bindings: RuntimeTypeBindings,
    enclosingTypes: Set<LymTerm>,
): RuntimeVariant? {
    var parameters = CoreContext.empty
    // A uniform value parameter (for example the order of a tree) is part of
    // the family identity, but never a slot from which to choose a carrier.
    val typeSlots = mutableMapOf<Int, Int>()
    for ((slot, binding) in family.parameterBinders.withIndex()) {
        if (isAbstractRuntimeTypeBinder(parameters, binding.type)) typeSlots[slot] = slot
        else if (isErasedRuntimeBinding(parameters, binding.type)) return null
        parameters = parameters.extend(binding.nameHint, binding.type)
    }
    val names = family.recursor.blockInductiveNames
    if (names.size == 1) {
        val cases = variantMemberTemplate(family, parameters, typeSlots, bindings, enclosingTypes, mapOf(family.name to family)) ?: return null
        return RuntimeVariant(family.parameterCount, cases)
    }
    val members = names.associateWith { name ->
        val member = environment.lookupInductive(name) ?: return null
        if (member.constructors.isEmpty() || member.info().familySort.level.normalize().dataUniverse() == null) return null
        member
    }
    val layouts = members.mapValues { (_, member) ->
        variantMemberTemplate(member, parameters, typeSlots, bindings, enclosingTypes, members) ?: return null
    }
    return RuntimeVariant(family.parameterCount, layouts.getValue(family.name), companions = layouts - family.name)
}

private fun LymKernel.variantMemberTemplate(
    family: LInductiveClass, parameters: CoreContext, typeSlots: Map<Int, Int>, bindings: RuntimeTypeBindings,
    enclosingTypes: Set<LymTerm>, members: Map<LName, LInductiveClass>,
): List<RuntimeVariantConstructor>? {
    // An indexed constructor can carry a second family at one of its local
    // indices. Only the outer family's uniform type parameters may escape
    // through that field. Never choose a carrier by inspecting an index.
    fun nestedVariant(scope: CoreContext, domain: LymTerm): RuntimeDataType? {
        if (family.indexCount == 0) return null
        val (head, arguments) = domain.constantApplication() ?: return null
        val nested = environment.lookupInductive(head.name) ?: return null
        if (nested is LRecordClass || nested.name in members) return null
        for (argument in arguments.take(nested.parameterCount)) {
            if (argument.maxLooseBVarIndex < 0 && argument.maxUniverseParameterId < 0) continue
            if (argument !is LymTerm.BVar || scope.size - 1 - argument.index !in typeSlots) return null
        }
        val data = runtimeType(scope, domain, bindings, enclosingTypes, typeParameters = typeSlots) as? RuntimeDataType
            ?: return null
        val layout = data.variant ?: return null
        return data.takeUnless { layout.specialized || layout.opaque }
    }
    return family.variantConstructors(bindings, members) { declaration, recursive, prefix ->
        var telescope = declaration.type
        repeat(parameters.size) { telescope = (telescope as LymTerm.Pi).codomain }
        retainedFields(parameters, telescope, bindings.ghostsOf(declaration.name), parameters.size, prefix) { scope, index, domain ->
            val target = recursive[index]
            if (target != null) {
                if (target == family.name) RuntimeVariantField.Self(index) else RuntimeVariantField.Peer(index, target)
            } else {
                val authored = whnf(scope, domain)
                val parameter = (authored as? LymTerm.BVar)?.let { scope.size - 1 - it.index }
                when {
                    parameter != null && parameter in typeSlots ->
                        RuntimeVariantField.Stored(index, RuntimeTypeParameter(parameter), parameter)
                    authored.maxLooseBVarIndex < 0 && authored.maxUniverseParameterId < 0 ->
                        runtimeType(CoreContext.empty, authored, bindings, enclosingTypes)
                            ?.let { RuntimeVariantField.Stored(index, it) }
                    else -> nestedVariant(scope, authored)?.let { RuntimeVariantField.Stored(index, it) }
                }
            }
        }
    }
}

private inline fun LInductiveClass.variantConstructors(
    bindings: RuntimeTypeBindings,
    members: Map<LName, LInductiveClass> = mapOf(name to this),
    fieldsOf: (LConstructor, Map<Int, LName>, Int) -> List<RuntimeVariantField>?,
): List<RuntimeVariantConstructor>? {
    val declarations = constructors.associateBy { it.name }
    return recursor.matchCases.map { case ->
        if (case.recursiveFields.any {
            it.higherOrderBinders.isNotEmpty() || it.indexTerms.size != members[it.inductiveName]?.indexCount
        }) return null
        val declaration = declarations.getValue(case.constructorName)
        val recursive = case.recursiveFields.associate { it.fieldOffset to it.inductiveName }
        val prefix = bindings.constructorPrefix(this, declaration.name)
        val fields = fieldsOf(declaration, recursive, prefix) ?: return null
        RuntimeVariantConstructor(declaration.name, fields, prefix)
    }
}

private fun LymTerm.applyRuntimeParameters(arguments: List<LymTerm>): LymTerm? {
    var telescope = this
    for (argument in arguments) {
        val binder = telescope as? LymTerm.Pi ?: return null
        telescope = binder.codomain.instantiateArguments(listOf(argument))
    }
    return telescope
}

/** Read the stored fields of a constructor in a checked runtime type. */
internal fun LymKernel.runtimeConstructorFields(
    type: RuntimeDataType,
    name: LName,
    bindings: RuntimeTypeBindings,
): List<RuntimeField>? {
    return when (val shape = type.shape) {
        is RuntimeRecord -> shape.fields.takeIf { name == shape.constructor }
        is RuntimeVariant -> shape.constructors.find { it.name == name }?.fields?.map { field ->
            when (field) {
                is RuntimeVariantField.Stored -> RuntimeField(field.sourceIndex, field.type)
                is RuntimeVariantField.Self -> RuntimeField(field.sourceIndex, type)
                is RuntimeVariantField.Peer -> RuntimeField(field.sourceIndex, shape.peer(type.name, field.family))
            }
        }
        is RuntimeArray -> when (name) {
            shape.empty -> emptyList()
            shape.cons -> listOf(RuntimeField(0, shape.element), RuntimeField(1, type))
            else -> null
        }
        is RuntimeIndexedArray -> null
        null -> {
            val family = environment.lookupInductive(type.name) ?: return null
            if (family.familyArity != 0 || family.universeParameters.isNotEmpty()) return null
            val constructor = family.constructors.singleOrNull { it.name == name } ?: return null
            runtimeFields(CoreContext.empty, constructor.type, bindings, emptySet(), bindings.ghostsOf(name), 0)
        }
    }
}

private fun LymKernel.runtimeFields(
    context: CoreContext,
    type: LymTerm,
    bindings: RuntimeTypeBindings,
    enclosingTypes: Set<LymTerm>,
    ghostPositions: Set<Int>,
    parameterCount: Int,
    typeParameters: Map<Int, Int> = emptyMap(),
    admitsNominalEndpoints: Boolean = false,
    nominalSlots: Map<Int, Int> = typeParameters,
): List<RuntimeField>? = retainedFields(context, type, ghostPositions, parameterCount) { scope, index, domain ->
    runtimeType(scope, domain, bindings, enclosingTypes, admitsNominalEndpoints, typeParameters, nominalSlots)?.let { RuntimeField(index, it) }
}

private inline fun <F> LymKernel.retainedFields(
    context: CoreContext,
    type: LymTerm,
    ghostPositions: Set<Int>,
    parameterCount: Int,
    staticFieldCount: Int = 0,
    retained: (CoreContext, Int, LymTerm) -> F?,
): List<F>? {
    var scope = context
    var telescope = type
    val fields = mutableListOf<F>()
    while (telescope is LymTerm.Pi) {
        val index = scope.size - context.size
        if (index >= staticFieldCount && parameterCount + index !in ghostPositions &&
            !isErasedRuntimeBinding(scope, telescope.domain)) {
            fields += retained(scope, index, telescope.domain) ?: return null
        }
        scope = scope.extend(telescope.nameHint, telescope.domain)
        telescope = telescope.codomain
    }
    return fields
}
