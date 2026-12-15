package lymc.backend.jvm.ir

import lymc.mir.CleanupLoopTransfer
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallConvention
import lymc.mir.MirCallable
import lymc.mir.MirEffectType
import lymc.mir.MirErasedType
import lymc.mir.MirExceptionMessage
import lymc.mir.MirFunction
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalOrigin
import lymc.mir.MirNominalType
import lymc.mir.MirProgram
import lymc.mir.MirParentConstructor
import lymc.mir.MirResultType
import lymc.mir.MirValue
import lymc.mir.MirValueType
import lymc.mir.MirVirtualMemberKind
import lymc.mir.builtinExceptionOf
import lymc.mir.instantiateTypeParameters

/** An open worker and concrete instances of the same declaration must share the JVM class. */
internal fun MirProgram.sharedGenericNominalSlots(): Set<Int> {
    val ownerCounts = layouts.groupingBy { it.nominal.owner }.eachCount()
    return layouts.indices.filterTo(linkedSetOf()) { slot ->
        val nominal = layouts[slot].nominal
        layouts[slot].virtualDeclaration != null || nominal.hasOpenArguments && ownerCounts.getValue(nominal.owner) > 1
    }
}

/** A Unit or erased return has a JVM void descriptor and no runtime operand. */
private fun JvmTargetConfig.effectResult(type: MirResultType, classSlots: Map<MirNominalType, Int>): JvmResultType? = when (type) {
    is MirNominalType -> JvmEffectType.Nominal(classSlots.getValue(type))
    is MirValueType -> if (type == MirBuiltinScalars.unitType || type == MirErasedType) null else canonicalValueLayout(type, classSlots).type
}

internal sealed interface JvmEffectType {
    data class Data(val type: JvmValueType) : JvmEffectType
    data class Nominal(val layout: Int) : JvmEffectType, JvmResultType
}

internal fun JvmResultType.parameterType(): JvmEffectType = when (this) {
    is JvmValueType -> JvmEffectType.Data(this)
    is JvmEffectType.Nominal -> this
}

internal fun JvmEffectType.resultType(): JvmResultType = when (this) {
    is JvmEffectType.Data -> type
    is JvmEffectType.Nominal -> this
}

internal fun JvmResultType.visitNominalSlots(use: (Int) -> Unit) {
    when (this) {
        is JvmEffectType.Nominal -> use(layout)
        is JvmValueType.Callable -> {
            parameter?.visitNominalSlots(use)
            result.visitNominalSlots(use)
        }
        is JvmValueType.Array -> element.visitNominalSlots(use)
        is JvmValueType.Product -> fields.forEach { it.visitNominalSlots(use) }
        is JvmValueType.Variant -> cases.allConstructors.forEach { constructor ->
            constructor.fields.forEach { field -> (field as? JvmVariantField.Stored)?.type?.visitNominalSlots(use) }
        }
        is JvmValueType.Scalar, JvmValueType.Erased, JvmValueType.Unit -> Unit
    }
}

internal fun nominalBoundary(parameters: List<JvmEffectType>, result: JvmResultType?, exception: Int?): Set<Int> = buildSet {
    for (type in parameters) type.resultType().visitNominalSlots { add(it) }
    result?.visitNominalSlots { add(it) }
    exception?.let(::add)
}

internal fun MirResultType.jvmType(classSlots: Map<MirNominalType, Int>, layoutOf: (MirValueType) -> JvmDataLayout): JvmResultType =
    when (this) {
        is MirNominalType -> JvmEffectType.Nominal(classSlots.getValue(this))
        is MirValueType -> layoutOf(this).type
    }

internal fun MirCallable.jvmCallableType(
    classSlots: Map<MirNominalType, Int>, layoutOf: (MirValueType) -> JvmDataLayout,
): JvmValueType.Callable = JvmValueType.Callable(parameter?.jvmType(classSlots, layoutOf), result.jvmType(classSlots, layoutOf))

/** Conversion from a caller's instantiated carrier to the declared method's carrier. */
internal fun MirResultType.callArgumentAdapter(
    arguments: Map<Int, MirResultType>, classSlots: Map<MirNominalType, Int>, layoutOf: (MirValueType) -> JvmDataLayout,
    nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    actualNominal: () -> MirNominalType? = { null },
): JvmValueAdaptation? {
    if (arguments.isEmpty() && nominalInstantiations.isNullOrEmpty()) return null
    if (this is MirNominalType && hasOpenArguments) {
        val actual = if (nominalInstantiations != null) {
            instantiateTypeParameters(arguments, nominalInstantiations) as MirNominalType
        } else {
            requireNotNull(actualNominal()) { "missing checked JVM operand layout for '$owner'" }
        }
        if (actual == this) return null
        return JvmValueAdaptation.NominalReference(JvmEffectType.Nominal(classSlots.getValue(actual)),
            JvmEffectType.Nominal(classSlots.getValue(this)))
    }
    val specialize: (MirResultType) -> MirResultType = { it.instantiateTypeParameters(arguments, nominalInstantiations.orEmpty()) }
    val instantiated = specialize(this)
    if (instantiated == this) return null
    val actual = instantiated.jvmType(classSlots, layoutOf)
    val declared = jvmType(classSlots, layoutOf)
    return JvmValueAdaptation.between(actual, declared, instantiated, this, specialize) { from, to ->
        nominalInstantiations?.any { (template, instance) ->
            val templateSlot = classSlots.getValue(template)
            val instanceSlot = classSlots.getValue(instance)
            (from.layout == templateSlot && to.layout == instanceSlot) ||
                (from.layout == instanceSlot && to.layout == templateSlot)
        } == true
    }
}

internal fun MirEffectType.callArgumentAdapter(
    arguments: Map<Int, MirResultType>, classSlots: Map<MirNominalType, Int>, layoutOf: (MirValueType) -> JvmDataLayout,
    nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
    actualNominal: () -> MirNominalType? = { null },
): JvmValueAdaptation? = when (this) {
    is MirEffectType.Value -> type.callArgumentAdapter(arguments, classSlots, layoutOf, nominalInstantiations)
    is MirEffectType.Nominal -> nominal.callArgumentAdapter(arguments, classSlots, layoutOf, nominalInstantiations, actualNominal)
    is MirEffectType.BoundMethod -> null
}

internal fun MirResultType.callNormalResultAdapter(
    arguments: Map<Int, MirResultType>, classSlots: Map<MirNominalType, Int>, layoutOf: (MirValueType) -> JvmDataLayout,
    actualNominal: MirNominalType? = null,
    nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
): JvmValueAdaptation? = callArgumentAdapter(arguments, classSlots, layoutOf, nominalInstantiations) { actualNominal }?.reverse()

internal fun JvmTargetConfig.effectType(
    type: MirEffectType, classSlots: Map<MirNominalType, Int>,
    layoutOf: (MirValueType) -> JvmDataLayout = { canonicalValueLayout(it, classSlots) },
): JvmEffectType = when (type) {
    is MirEffectType.Value -> JvmEffectType.Data(layoutOf(type.type).type)
    is MirEffectType.Nominal -> JvmEffectType.Nominal(classSlots.getValue(type.nominal))
    is MirEffectType.BoundMethod -> throw IllegalArgumentException("a bound effect method is local to its worker")
}

internal enum class JvmNominalPlacement { STRUCTURAL, PROVIDER_STORAGE, IMPORTED_REFERENCE }

internal fun MirNominalOrigin.jvmPlacement(): JvmNominalPlacement = when (this) {
    MirNominalOrigin.STRUCTURAL -> JvmNominalPlacement.STRUCTURAL
    MirNominalOrigin.PROVIDER_STORAGE -> JvmNominalPlacement.PROVIDER_STORAGE
    MirNominalOrigin.IMPORTED_REFERENCE -> JvmNominalPlacement.IMPORTED_REFERENCE
}

/** Instance value types and the owning class's erased constructor storage slots. */
internal class JvmNominalLayout(
    val owner: String, fields: List<Field>, val exceptionMessage: JvmExceptionMessage? = null, val instance: Int? = null,
    erasedStorage: Map<Int, Int>? = if (instance == null) emptyMap() else null,
    val parent: Int? = null,
    val open: Boolean = false,
    stableFields: List<StableField> = emptyList(),
    val parentConstructor: JvmParentConstructor? = null,
    constructorParameters: List<JvmEffectType>? = null,
    mutableArguments: List<Int>? = null,
    virtualSlots: List<JvmVirtualSlot> = emptyList(),
    val importedGenericClass: Boolean = false,
    val placement: JvmNominalPlacement = JvmNominalPlacement.STRUCTURAL,
    val virtualDeclaration: Int? = null,
    val referenceProtocol: Boolean = false,
    callableStorage: Map<Int, JvmValueType.Callable> = emptyMap(),
) {
    val callableStorage: Map<Int, JvmValueType.Callable> = java.util.Map.copyOf(callableStorage)
    val fields: List<Field> = java.util.List.copyOf(fields)
    val stableFields: List<StableField> = java.util.List.copyOf(stableFields)
    val virtualSlots: List<JvmVirtualSlot> = java.util.List.copyOf(virtualSlots)
    val erasedStorage: Map<Int, Int>? = erasedStorage?.let { java.util.Map.copyOf(it) }
    val erasedArguments: Map<Int, Int> get() = erasedStorage.orEmpty()
    val constructorParameters: List<JvmEffectType> = java.util.List.copyOf(constructorParameters ?: buildList {
        addAll(this@JvmNominalLayout.fields.map(Field::type))
        val message = exceptionMessage as? JvmExceptionMessage.Argument
        if (message != null) {
            require(message.slot in 0..size) { "exception message is outside the JVM constructor parameters" }
            add(message.slot, JvmEffectType.Data(JvmValueType.Scalar.TEXT))
        }
        for (field in this@JvmNominalLayout.stableFields) {
            require(field.argumentSlot in 0..size) { "stable field is outside the JVM constructor parameters" }
            add(field.argumentSlot, field.type)
        }
    })
    val mutableArguments: List<Int> = java.util.List.copyOf(mutableArguments ?: run {
        val message = (exceptionMessage as? JvmExceptionMessage.Argument)?.slot
        val stable = this.stableFields.map { it.argumentSlot }.toSet()
        this.constructorParameters.indices.filter { it != message && it !in stable }
    })
    val nativeException: String? = builtinExceptionOf(owner)?.let { "java.lang.${it.sourceName}" }
    fun readsNativeMessage(slot: Int): Boolean = builtinExceptionOf(owner)?.messageFieldSlot == slot
    val constructorTakesExceptionMessage: Boolean get() = nativeException != null || exceptionMessage is JvmExceptionMessage.Argument

    fun argumentSlotForField(fieldSlot: Int): Int = mutableArguments[fieldSlot]

    fun storageType(slot: Int): JvmEffectType =
        callableStorage[slot]?.let { JvmEffectType.Data(it) } ?: constructorParameters[slot]

    fun storageAdapter(slot: Int): JvmValueAdaptation? = callableStorage[slot]?.let {
        JvmValueAdaptation.between(constructorParameters[slot].resultType(), it)
    }

    val hasGenericSignature: Boolean get() = placement == JvmNominalPlacement.STRUCTURAL && erasedArguments.isNotEmpty()

    fun typeArguments(): List<JvmEffectType> = if (!hasGenericSignature) emptyList() else
        erasedArguments.entries.groupBy { it.value }.toSortedMap().values.map {
            storageType(it.first().key)
        }

    data class Field(val name: String, val type: JvmEffectType, val guardSlot: Int? = null)
    data class StableField(val name: String, val type: JvmEffectType, val argumentSlot: Int)
}

/** A public constructor's storage before choosing any instance of its source type parameters. */
internal class JvmNominalClassTemplate(
    val owner: String, constructorStorage: List<JvmNominalArgumentStorage>, fields: List<Field>,
    val open: Boolean = false,
) {
    val constructorStorage: List<JvmNominalArgumentStorage> = java.util.List.copyOf(constructorStorage)
    val fields: List<Field> = java.util.List.copyOf(fields)

    data class Field(val spelling: String, val argumentSlot: Int, val stable: Boolean, val guard: Boolean = false)
}

internal sealed interface JvmNominalArgumentStorage {
    data class Fixed(val type: JvmEffectType) : JvmNominalArgumentStorage
    data class Erased(val slot: Int) : JvmNominalArgumentStorage
}

/** A class declaration of an instance slot, with a body only in its owning compilation. */
internal class JvmVirtualSlot(
    val slot: String,
    parameters: List<JvmEffectType>,
    val result: JvmResultType?,
    val overrides: Boolean,
    val open: Boolean,
    val worker: Int?,
) {
    val parameters: List<JvmEffectType> = java.util.List.copyOf(parameters)
}

internal sealed interface JvmParentConstructor {
    class Local(arguments: List<JvmValue>) : JvmParentConstructor {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
    }

    data object Imported : JvmParentConstructor
}

internal fun List<JvmNominalLayout>.parentChain(start: Int): Sequence<Int> = sequence {
    val visited = mutableSetOf<Int>()
    var slot = start
    while (true) {
        require(visited.add(slot)) { "cyclic JVM nominal parent chain" }
        val layout = requireNotNull(getOrNull(slot)) { "unknown JVM nominal class slot $slot" }
        yield(slot)
        slot = layout.parent ?: break
    }
}

internal const val guardPropertyPrefix = "guard"

internal fun List<JvmNominalLayout>.nominalPropertyName(layout: Int, slot: Int, stable: Boolean): String {
    if (!stable) this[layout].fields[slot].guardSlot?.let { return "$guardPropertyPrefix$it" }
    val inherited = parentChain(layout).drop(1).sumOf { parent ->
        if (stable) this[parent].stableFields.size else this[parent].fields.size
    }
    val prefix = if (stable) "s" else "f"
    return "$prefix${slot + inherited}"
}

internal sealed interface JvmExceptionMessage {
    data class Constant(val value: String) : JvmExceptionMessage
    data class Argument(val slot: Int) : JvmExceptionMessage
}

/** Physical class and field slots in the target application. */
internal data class JvmFieldSlot(val layout: Int, val field: Int)

internal sealed interface JvmEffectInstruction {
    data class Bind(val target: Int, val value: JvmValue) : JvmEffectInstruction
    data class Evaluate(val value: JvmValue) : JvmEffectInstruction
    class Allocate(val target: Int, val layout: Int, arguments: List<JvmValue>) : JvmEffectInstruction {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
    }

    data class Read(val target: Int, val field: JvmFieldSlot, val receiver: JvmValue) : JvmEffectInstruction

    data class Write(val field: JvmFieldSlot, val receiver: JvmValue, val value: JvmValue) : JvmEffectInstruction

    data class ReadArrayField(
        val target: Int, val field: JvmFieldSlot, val receiver: JvmValue, val index: JvmValue,
        val erasedLayout: JvmDataLayout.ErasedArray? = null,
    ) : JvmEffectInstruction

    /** Read this field's array, update a copy, and write the copy back to the same field. */
    data class UpdateArrayField(
        val field: JvmFieldSlot, val receiver: JvmValue, val index: JvmValue, val replacement: JvmValue,
        val erasedLayout: JvmDataLayout.ErasedArray? = null,
    ) : JvmEffectInstruction

    /** Store the actual value at a single slot of the same array carrier. */
    data class WriteIndexed(
        val receiver: JvmValue, val index: JvmValue, val value: JvmValue, val layout: JvmDataLayout.ErasedArray,
    ) : JvmEffectInstruction

    class Call(
        val target: Int?,
        val method: JvmStaticMethod,
        arguments: List<JvmValue>,
        val exceptional: JvmEffectEdge? = null,
        /** The conversion applied only to the actual normal reply, if it is retained. */
        val resultAdapter: JvmValueAdaptation? = null,
    ) : JvmEffectInstruction {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
    }

    class InvokeVirtual(
        val target: Int?, val receiver: JvmValue, val layout: Int, val slot: String, arguments: List<JvmValue>,
    ) : JvmEffectInstruction {
        val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
    }
}

internal data class JvmEffectBinding(val slot: Int, val type: JvmEffectType)

internal enum class JvmCleanupSuccessLayout { NONE, DIRECT, TAGGED }

internal enum class JvmCleanupFailureMode { NONE, RETHROW, RESTORE_STATE_AND_RETHROW }

internal enum class JvmCleanupTag(val carriesValue: Boolean) {
    Next(true), Return(true), Back(false), Exit(false),
}

internal data class JvmCleanupCapture(
    val port: Int, val resume: JvmCleanupResume, val payload: JvmEffectBinding?, val stateIndices: IntRange,
    val tag: JvmCleanupTag? = null,
) {
    /** A capture port places its optional kept value before its retained state. */
    val payloadIndex: Int? get() = 0.takeIf { payload != null }
}

internal class JvmEffectCase(
    val constructor: String, val target: Int, val selector: JvmMatchSelector, bindings: List<JvmMatchBinding>,
) {
    val bindings: List<JvmMatchBinding> = java.util.List.copyOf(bindings)
}

internal sealed interface JvmCleanupResume {
    class Next(val join: Int?, val takesSavedValue: Boolean, stateSlots: List<Int>) : JvmCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
    }
    class Return(val target: Int?, stateSlots: List<Int> = emptyList()) : JvmCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
    }
    class Raise(val target: Int?, stateSlots: List<Int> = emptyList()) : JvmCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
    }
    /** Resume the loop using only retained parameters of the cleanup completion. */
    class Loop(val direction: CleanupLoopTransfer, val target: Int, stateSlots: List<Int>) : JvmCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
        val isBackEdge: Boolean get() = direction == CleanupLoopTransfer.BACK
    }
}

internal sealed interface JvmEffectTerminator {
    data class Return(val value: JvmValue) : JvmEffectTerminator

    data object ReturnUnit : JvmEffectTerminator

    data class Branch(val guard: JvmValue, val whenTrue: Int, val whenFalse: Int, val join: Int?) : JvmEffectTerminator

    class Match(
        val layout: JvmDataLayout, val subject: JvmValue, cases: List<JvmEffectCase>, val join: Int?,
        excluded: List<String> = emptyList(),
    ) : JvmEffectTerminator {
        val cases: List<JvmEffectCase> = java.util.List.copyOf(cases)
        val excluded: List<String> = java.util.List.copyOf(excluded)
    }

    data class Handle(val protected: Int, val handler: Int, val join: Int?, val exceptionLayout: Int) : JvmEffectTerminator

    /** Test one caught object. The matched region binds the same reference under the narrower type. */
    data class MatchException(
        val subject: JvmValue, val sourceLayout: Int, val targetLayout: Int, val matched: Int, val unmatched: Int,
    ) : JvmEffectTerminator

    /** Bind the same exception reference under its checked ancestor type. */
    data class UpcastException(
        val subject: JvmValue, val sourceLayout: Int, val targetLayout: Int, val body: Int,
    ) : JvmEffectTerminator

    class Cleanup(
        val protected: Int, val cleanup: Int, captures: List<JvmCleanupCapture>, val completed: Int?,
        val successLayout: JvmCleanupSuccessLayout, val failureMode: JvmCleanupFailureMode,
        val stateful: Boolean = false,
    ) : JvmEffectTerminator {
        val captures: List<JvmCleanupCapture> = java.util.List.copyOf(captures)
        val successfulCaptures: List<JvmCleanupCapture> =
            java.util.List.copyOf(this.captures.filterNot { it.resume is JvmCleanupResume.Raise })
        val failureCapture: JvmCleanupCapture? = this.captures.firstOrNull { it.resume is JvmCleanupResume.Raise }
    }

    /** A region endpoint whose payload is consumed by the indicated cleanup. */
    data class CleanupExit(val owner: Int) : JvmEffectTerminator

    /** The receiver is supplied separately from the retained locals on the exceptional edge. */
    data class Raise(val value: JvmValue, val exceptional: JvmEffectEdge?) : JvmEffectTerminator

    data class Loop(val enter: JvmEffectEdge, val exit: Int) : JvmEffectTerminator

    class Jump(val edge: JvmEffectEdge) : JvmEffectTerminator {
        constructor(target: Int, arguments: List<JvmValue>) : this(JvmEffectEdge(target, arguments))

        val target: Int get() = edge.target
        val arguments: List<JvmValue> get() = edge.arguments
    }
}

internal class JvmEffectEdge(val target: Int, arguments: List<JvmValue>) {
    val arguments: List<JvmValue> = java.util.List.copyOf(arguments)
}

internal class JvmEffectBlock(
    val id: Int,
    parameters: List<JvmEffectBinding>,
    instructions: List<JvmEffectInstruction>,
    val terminator: JvmEffectTerminator,
) {
    val parameters: List<JvmEffectBinding> = java.util.List.copyOf(parameters)
    val instructions: List<JvmEffectInstruction> = java.util.List.copyOf(instructions)
}

/** One JVM worker body. A returned expression occupies an ordinary entry block. */
class JvmFunction internal constructor(
    val sourceName: String,
    val method: JvmStaticMethod,
    parameters: List<JvmEffectType>,
    val result: JvmResultType?,
    blocks: List<JvmEffectBlock>,
    /** The public escaping carrier. Local exception layouts are on the body blocks and edges. */
    internal val exceptionLayout: Int? = null,
    internal val nativeBridge: JvmNativeBridge? = null,
) {
    internal val parameters: List<JvmEffectType> = java.util.List.copyOf(parameters)
    internal val blocks: List<JvmEffectBlock> = java.util.List.copyOf(blocks)

    constructor(sourceName: String, method: JvmStaticMethod, parameters: List<JvmValueType>, result: JvmValueType, returned: JvmValue) :
        this(sourceName, method, parameters.map { JvmEffectType.Data(it) }, result, expressionBlock(returned))

    internal val returnExpression: JvmValue?
        get() {
            val block = blocks.singleOrNull() ?: return null
            if (block.id != 0 || block.parameters.isNotEmpty() || block.instructions.isNotEmpty()) return null
            return (block.terminator as? JvmEffectTerminator.Return)?.value
        }

    internal fun physicalSignature(): JvmPhysicalMethodSignature =
        JvmPhysicalMethodSignature(method, parameters, result, exceptionLayout)

    internal fun valueSignature(): JvmMethodSignature? = physicalSignature().valueSignature()
}

internal fun expressionBlock(returned: JvmValue): List<JvmEffectBlock> =
    listOf(JvmEffectBlock(0, emptyList(), emptyList(), JvmEffectTerminator.Return(returned)))

/** Signature of a static method in the caller's checked physical layout slots. */
internal data class JvmPhysicalMethodSignature(
    val method: JvmStaticMethod,
    val parameters: List<JvmEffectType>,
    val result: JvmResultType?,
    val exceptionLayout: Int?,
) {
    fun valueSignature(): JvmMethodSignature? {
        val result = result as? JvmValueType ?: return null
        if (exceptionLayout != null) return null
        val types = parameters.map { (it as? JvmEffectType.Data)?.type ?: return null }
        return JvmMethodSignature(method, types, result)
    }
}

internal fun MirFunction.ordinaryJvmSignature(
    method: JvmStaticMethod, classSlots: Map<MirNominalType, Int>, layoutOf: (MirValueType) -> JvmDataLayout,
): JvmPhysicalMethodSignature = JvmPhysicalMethodSignature(
    method, ordinaryParameterTypes.map { it.jvmType(classSlots, layoutOf).parameterType() },
    ordinaryReturnType.jvmType(classSlots, layoutOf), exceptionLayout = null,
)

internal val expressionRegionMethod = JvmStaticMethod("lym.generated.LocalRegion", "evaluate")

internal fun JvmTargetConfig.effectMethodSignature(
    function: MirFunction, classSlots: Map<MirNominalType, Int>, method: JvmStaticMethod,
): JvmPhysicalMethodSignature {
    require(function.convention == MirCallConvention.EFFECTFUL) { "a JVM effect signature needs a checked effect worker" }
    return JvmPhysicalMethodSignature(
        method, function.parameterTypes.map { effectType(it, classSlots) }, effectResult(function.returnType, classSlots),
        function.publicExceptionType?.let(classSlots::getValue),
    )
}

internal fun JvmTargetConfig.nominalLayouts(
    layouts: List<MirNominalLayout>, classSlots: Map<MirNominalType, Int>,
    lowerParentArgument: (MirValue) -> JvmValue,
): List<JvmNominalLayout> = layouts.map { layout ->
    val fields = layout.fields.map { JvmNominalLayout.Field(it.spelling, effectType(it.type, classSlots), it.guardSlot) }
    val stableFields = layout.stableFields.map {
        JvmNominalLayout.StableField(it.spelling, effectType(it.type, classSlots), it.argumentSlot)
    }
    val message = when (val input = layout.exceptionMessage) {
        is MirExceptionMessage.Constant -> JvmExceptionMessage.Constant(input.value)
        is MirExceptionMessage.Argument -> JvmExceptionMessage.Argument(input.slot)
        null -> null
    }
    val parentConstructor = when (val input = layout.parentConstructor) {
        is MirParentConstructor.Local -> JvmParentConstructor.Local(input.arguments.map(lowerParentArgument))
        MirParentConstructor.Imported -> JvmParentConstructor.Imported
        null -> null
    }
    JvmNominalLayout(layout.nominal.owner, fields, message, layout.nominal.instance, layout.erasedStorage,
        layout.parent?.let(classSlots::getValue), layout.open, stableFields,
        parentConstructor,
        layout.constructorParameters.map { effectType(it, classSlots) }, layout.mutableArguments,
        layout.virtualMembers.map { member ->
            JvmVirtualSlot(member.slot, member.parameters.map { effectType(it, classSlots) },
                member.result?.let { effectType(it, classSlots).resultType() },
                overrides = member.kind != MirVirtualMemberKind.OPEN,
                open = member.kind != MirVirtualMemberKind.OVERRIDE,
                worker = member.worker)
        }, layout.importedGenericClass, layout.origin.jvmPlacement(), layout.virtualDeclaration?.let(classSlots::getValue),
        layout.referenceProtocol, layout.callableStorage.mapValues { (_, type) ->
            canonicalValueLayout(type, classSlots).type as JvmValueType.Callable
        })
}

/** The JVM descriptor of an inherited slot is fixed by the class that first declared it. */
internal fun List<JvmNominalLayout>.virtualSignature(receiver: Int, slot: String): JvmVirtualSlot {
    val root = generateSequence(receiver) { this[it].parent }.first { owner ->
        this[owner].virtualSlots.any { it.slot == slot && !it.overrides }
    }
    return this[this[root].virtualDeclaration ?: root].virtualSlots.single { it.slot == slot }
}

/** Entry block slots are represented by the authored JVM parameter positions. */
internal fun MirFunction.entryParameterOrdinals(): Map<Int, Int> =
    blocks.single { it.id == 0 }.parameters.withIndex().associate { it.value.slot to it.index }
