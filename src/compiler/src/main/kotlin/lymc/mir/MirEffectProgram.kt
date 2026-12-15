package lymc.mir

internal val effectUnitType = MirBuiltinScalars.unitType

internal fun MirDataType.isEffectData(): Boolean {
    if (this == MirBuiltinScalars.naturalType || this == MirBuiltinScalars.integerType || this == MirBuiltinScalars.booleanType ||
        this == MirBuiltinScalars.float64Type || this == effectUnitType) {
        return true
    }
    return when (val layout = shape) {
        is MirRecord -> layout.fields.let { fields ->
            fields.isNotEmpty() && fields.all { it.effectOperandType() != null }
        }
        is MirArray -> when (val element = layout.element) {
            is MirDataType -> element.isEffectData()
            is MirTypeParameter, is MirNominalType -> true
            is MirCallable, MirErasedType -> false
        }
        is MirVariant -> layout.cases.allConstructors.all { constructor ->
            constructor.fields.all { field ->
                when (field) {
                    is MirVariantField.Stored -> if (field.familyParameter == null) {
                        field.type is MirDataType && field.type.isEffectData()
                    } else field.type.effectOperandType() != null
                    MirVariantField.Self, is MirVariantField.Peer -> true
                }
            }
        }
        else -> false
    }
}

/** An exact nominal type in this graph. Shared generic instances also retain their authored runtime arguments. */
class MirNominalType(
    val owner: String, val instance: Int? = null, typeArguments: List<MirResultType> = emptyList(),
    val hasOpenErasedArguments: Boolean = false,
) : MirResultType {
    val typeArguments: List<MirResultType> = java.util.List.copyOf(typeArguments)
    val hasOpenArguments: Boolean get() = hasOpenErasedArguments || typeParameterIndices().any()

    init {
        require(owner.isNotBlank()) { "missing MIR class identity" }
        require(instance == null || instance >= 0) { "negative MIR nominal instance" }
        require(instance != null || this.typeArguments.isEmpty() && !hasOpenErasedArguments) {
            "MIR generic arguments need a nominal instance"
        }
    }

    override fun equals(other: Any?): Boolean =
        other is MirNominalType && owner == other.owner && instance == other.instance && typeArguments == other.typeArguments &&
            hasOpenErasedArguments == other.hasOpenErasedArguments

    override fun hashCode(): Int =
        31 * (31 * (31 * owner.hashCode() + instance.hashCode()) + typeArguments.hashCode()) + hasOpenErasedArguments.hashCode()

    override fun toString(): String = if (typeArguments.isEmpty()) owner else typeArguments.joinToString(", ", "$owner<", ">")

    /** Compare against an already checked receiver layout, independent of the owning class's erased field carriers. */
    internal fun matchesInstantiation(
        actual: MirNominalType, arguments: Map<Int, MirResultType>, nominals: Map<MirNominalType, MirNominalType> = emptyMap(),
    ): Boolean =
        if (!hasOpenArguments) this == actual else actual.owner == owner &&
            actual.typeArguments == typeArguments.map { it.instantiateTypeParameters(arguments, nominals) }
}

sealed interface MirEffectType {
    sealed interface Value : MirEffectType {
        val type: MirValueType
    }
    data class Data(override val type: MirDataType) : Value
    data class Callable(override val type: MirCallable) : Value
    data class TypeParameter(override val type: MirTypeParameter) : Value
    data object Erased : Value {
        override val type get() = MirErasedType
    }
    data class Nominal(val nominal: MirNominalType) : MirEffectType
    data class BoundMethod(val function: Int) : MirEffectType
}

/** Supported ordinary MIR values, including local and parameter callable carriers. */
internal fun MirValueType.toEffectValue(): MirEffectType.Value? = when (this) {
    is MirDataType -> if (isEffectData()) MirEffectType.Data(this) else null
    is MirTypeParameter -> null
    MirErasedType -> MirEffectType.Erased
    is MirCallable -> if ((parameter == null || parameter.effectOperandType() != null) &&
        (result == effectUnitType || result.effectOperandType() != null)) {
        MirEffectType.Callable(this)
    } else null
}

internal fun MirResultType.effectOperandType(): MirEffectType? = when (this) {
    is MirNominalType -> MirEffectType.Nominal(this)
    is MirTypeParameter -> MirEffectType.TypeParameter(this)
    is MirValueType -> toEffectValue()
}

internal fun MirEffectType.instantiateTypeParameters(
    arguments: Map<Int, MirResultType>, nominals: Map<MirNominalType, MirNominalType> = emptyMap(),
): MirEffectType? {
    val type = valueType() ?: return this
    val instantiated = type.instantiateTypeParameters(arguments, nominals)
    return if (instantiated === type) this else instantiated.effectOperandType()
}

internal fun MirResultType.hasEffectReply(): Boolean = this != effectUnitType && this != MirErasedType

internal fun MirResultType.effectReply(): MirEffectType? = takeIf { it.hasEffectReply() }?.effectOperandType()

internal fun MirEffectType.valueType(): MirResultType? = when (this) {
    is MirEffectType.Value -> type
    is MirEffectType.Nominal -> nominal
    is MirEffectType.BoundMethod -> null
}

private fun Map<MirNominalType, MirNominalLayout>.hasAncestor(source: MirNominalType?, ancestor: MirNominalType?): Boolean =
    ancestor != null && ancestor in this && generateSequence(source) { get(it)?.parent }.any { it == ancestor }

internal fun MirValue.ReadStableField.fieldType(
    receiverType: MirResultType?, layouts: Map<MirNominalType, MirNominalLayout>,
): MirEffectType {
    val nominal = receiverType as? MirNominalType
    require(layouts.hasAncestor(nominal, owner)) {
        "MIR stable projection needs a receiver of the declaring class"
    }
    return requireNotNull(layouts[owner]?.stableFieldType(slot)) { "MIR stable projection has no declared field slot" }
}

internal fun MirValue.NominalUpcast.resultType(
    receiverType: MirResultType?, layouts: Map<MirNominalType, MirNominalLayout>,
): MirNominalType {
    require(receiverType == source && source != target && layouts.hasAncestor(source, target)) {
        "MIR nominal upcast needs the receiver's actual type and a proper ancestor"
    }
    return target
}

data class MirEffectBinding(val slot: Int, val type: MirEffectType) {
    init { require(slot >= 0) { "negative effect MIR slot" } }
}

data class MirEffectField(
    val nominal: MirNominalType, val spelling: String, val type: MirEffectType, val guardSlot: Int? = null,
)

internal fun MirEffectField.arrayElementType(): MirEffectType? =
    (type as? MirEffectType.Data)?.type?.array?.takeUnless(MirArray::mutable)?.element?.effectOperandType()

data class MirStableField(val spelling: String, val type: MirEffectType, val argumentSlot: Int)

/** An inherited exception message established by the checked constructor. */
sealed interface MirExceptionMessage {
    data class Constant(val value: String) : MirExceptionMessage
    data class Argument(val slot: Int) : MirExceptionMessage
}

/** Ordinary inherited construction is checked in the class's defining module. */
sealed interface MirParentConstructor {
    class Local(arguments: List<MirValue>) : MirParentConstructor {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
    }

    data object Imported : MirParentConstructor
}

enum class MirVirtualMemberKind { OPEN, OVERRIDE, OPEN_OVERRIDE }

/** A declaration in a nominal slot chain. A thin interface supplies the signature alone. */
data class MirVirtualMember(
    val slot: String, val kind: MirVirtualMemberKind, val worker: Int?,
    val parameters: List<MirEffectType>, val result: MirEffectType?,
)

enum class MirNominalOrigin { STRUCTURAL, PROVIDER_STORAGE, IMPORTED_REFERENCE }

/** Fields follow the installed storage order and constructors preserve the authored argument order. */
class MirNominalLayout(
    val nominal: MirNominalType,
    fields: List<MirEffectField>,
    val exceptionMessage: MirExceptionMessage? = null,
    erasedStorage: Map<Int, Int>? = if (nominal.instance == null) emptyMap() else null,
    val parent: MirNominalType? = null,
    val open: Boolean = false,
    stableFields: List<MirStableField> = emptyList(),
    val parentConstructor: MirParentConstructor? = null,
    constructorParameters: List<MirEffectType>? = null,
    mutableArguments: List<Int>? = null,
    virtualMembers: List<MirVirtualMember> = emptyList(),
    val importedGenericClass: Boolean = false,
    val origin: MirNominalOrigin = MirNominalOrigin.STRUCTURAL,
    val isException: Boolean = exceptionMessage != null,
    val virtualDeclaration: MirNominalType? = null,
    val referenceProtocol: Boolean = false,
    callableStorage: Map<Int, MirCallable> = emptyMap(),
) {
    val callableStorage: Map<Int, MirCallable> = java.util.Map.copyOf(callableStorage)
    val fields: List<MirEffectField> = java.util.List.copyOf(fields)
    val stableFields: List<MirStableField> = java.util.List.copyOf(stableFields)
    /** A present plan covers all shared constructor slots. */
    val erasedStorage: Map<Int, Int>? = erasedStorage?.let { java.util.Map.copyOf(it) }
    val erasedArguments: Map<Int, Int> get() = erasedStorage.orEmpty()
    val hasInstanceIndependentStorage: Boolean get() = erasedStorage?.isEmpty() == true
    val virtualMembers: List<MirVirtualMember> = java.util.List.copyOf(virtualMembers.map {
        it.copy(parameters = java.util.List.copyOf(it.parameters))
    })
    val constructorParameters: List<MirEffectType>
    val mutableArguments: List<Int>

    /** Inherited reads use the original declaring class and its local slot.
     * The native message has no extra field in the generated subclass. */
    internal fun stableFieldType(slot: Int): MirEffectType? =
        if (builtinExceptionOf(nominal.owner)?.messageFieldSlot == slot) MirEffectType.Data(MirBuiltinScalars.textType)
        else stableFields.getOrNull(slot)?.type

    init {
        builtinExceptionOf(nominal.owner)?.let { builtin ->
            require(nominal.instance == null && hasInstanceIndependentStorage && this.fields.isEmpty() &&
                exceptionMessage == MirExceptionMessage.Argument(0) &&
                parent == builtin.parent?.let { MirNominalType(it.owner) } && open == builtin.isOpen) {
                "effect MIR exception '${nominal.owner}' needs the standard layout and String constructor"
            }
        }
        require(this.fields.all { it.nominal == nominal && it.spelling.isNotBlank() }) {
            "an effect MIR field needs its declaring class and name"
        }
        val names = this.fields.map { it.spelling } + this.stableFields.map { it.spelling }
        require(names.all { it.isNotBlank() } && names.toSet().size == names.size) { "invalid or duplicate effect MIR field" }
        if (this.stableFields.isNotEmpty()) {
            require((nominal.instance != null || hasInstanceIndependentStorage) && exceptionMessage == null) {
                "effect MIR stable fields need a checked nominal storage layout"
            }
            require(this.stableFields.zipWithNext().all { (first, next) -> first.argumentSlot < next.argumentSlot }) {
                "effect MIR stable fields must follow constructor argument order"
            }
        }
        val messageSlot = (exceptionMessage as? MirExceptionMessage.Argument)?.slot
        val messageType = MirEffectType.Data(MirBuiltinScalars.textType)
        val parameters = constructorParameters ?: buildList {
            addAll(this@MirNominalLayout.fields.map { it.type })
            if (messageSlot != null) {
                require(messageSlot in 0..size) { "exception message is outside the MIR constructor signature" }
                add(messageSlot, messageType)
            }
            for (field in this@MirNominalLayout.stableFields) {
                require(field.argumentSlot in 0..size) { "stable field is outside the MIR constructor signature" }
                add(field.argumentSlot, field.type)
            }
        }
        val stableSlots = this.stableFields.map { it.argumentSlot }
        val reserved = stableSlots + listOfNotNull(messageSlot)
        val mutableSlots = mutableArguments ?: parameters.indices.filter { it !in reserved }
        val imported = origin == MirNominalOrigin.IMPORTED_REFERENCE
        val storage = if (imported) emptyList() else this.fields
        require(mutableSlots.size == storage.size && mutableSlots.zipWithNext().all { (first, next) -> first < next } &&
            mutableSlots.zip(storage).all { (slot, field) -> parameters.getOrNull(slot) == field.type }) {
            "mutable fields differ from the MIR constructor arguments"
        }
        require(this.stableFields.all { field -> parameters.getOrNull(field.argumentSlot) == field.type } &&
            (messageSlot == null || parameters.getOrNull(messageSlot) == messageType) &&
            (reserved + mutableSlots).distinct().size == reserved.size + mutableSlots.size) {
            "stable fields differ from the MIR constructor arguments"
        }
        require(exceptionMessage == null || isException) { "a JVM exception message needs an exception class" }
        require(!isException || parent != null || exceptionMessage != null) { "an exception class needs its checked ancestry" }
        require((parentConstructor != null) == (parent != null && exceptionMessage == null)) {
            "derived MIR classes need a local or imported parent constructor"
        }
        require(!referenceProtocol || open && parent == null && !isException && origin == MirNominalOrigin.STRUCTURAL &&
            this.fields.isEmpty() && this.stableFields.isEmpty() && parameters.isEmpty() && this.virtualMembers.isEmpty()) {
            "a MIR reference protocol only carries the allocation identity"
        }
        require(virtualDeclaration == null || virtualDeclaration.owner == nominal.owner && nominal.instance != null && !isException)
        require(!importedGenericClass || nominal.instance != null && parent == null && !isException &&
            (this.virtualMembers.isEmpty() || virtualDeclaration != null)) {
            "imported generic MIR classes need a checked primary layout"
        }
        if (origin != MirNominalOrigin.STRUCTURAL) {
            require(!open && parent == null && !isException &&
                this.virtualMembers.isEmpty() && this.stableFields.isEmpty()) {
                "provider references need a final primary MIR class"
            }
        }
        require(origin != MirNominalOrigin.PROVIDER_STORAGE || this.erasedStorage != null) {
            "a provider MIR class needs its actual storage plan"
        }
        if (imported) {
            val slots = this.fields.map { requireNotNull(it.guardSlot) }
            require(this.erasedStorage == null && parameters.isEmpty() && slots.all { it >= 0 } &&
                slots.zipWithNext().all { (first, next) -> first < next }) {
                "an imported MIR reference permits ordered guard reads only"
            }
        } else {
            for ((slot, field) in this.fields.withIndex()) {
                require(field.guardSlot == null || origin == MirNominalOrigin.PROVIDER_STORAGE &&
                    field.guardSlot == mutableSlots[slot] && field.guardSlot !in erasedArguments) {
                    "an exported guard must name its fixed storage slot"
                }
            }
        }
        require(erasedArguments.keys.all { it in parameters.indices } && erasedArguments.values.all { it >= 0 }) {
            "effect MIR erased constructor arguments need valid argument and storage slots"
        }
        if (erasedArguments.isNotEmpty()) {
            require(nominal.instance != null && exceptionMessage == null && parent == null &&
                (this.virtualMembers.isEmpty() || virtualDeclaration != null)) {
                "effect MIR erased constructor storage needs an instantiated class with a checked primary layout"
            }
            require(erasedArguments.entries.groupBy { it.value }.values.all { entries ->
                entries.map { parameters[it.key] }.distinct().size == 1
            }) { "effect MIR constructor arguments for one storage slot have different instantiated types" }
        }
        require(this.callableStorage.keys.all { it in erasedArguments && parameters.getOrNull(it) is MirEffectType.Callable }) {
            "MIR generic function storage needs a retained callable constructor argument"
        }
        this.constructorParameters = java.util.List.copyOf(parameters)
        this.mutableArguments = java.util.List.copyOf(mutableSlots)
    }
}

/** A public constructor's common storage plan, without a concrete nominal instance. */
class MirNominalClassTemplate(
    val owner: String, constructorStorage: List<MirNominalArgumentStorage>, fields: List<MirNominalTemplateField>,
    val open: Boolean = false,
) {
    val constructorStorage: List<MirNominalArgumentStorage> = java.util.List.copyOf(constructorStorage)
    val fields: List<MirNominalTemplateField> = java.util.List.copyOf(fields)

    init {
        require(owner.isNotBlank() && this.fields.map { it.argumentSlot } == this.constructorStorage.indices.toList() &&
            this.fields.map { it.spelling }.let { names -> names.none(String::isBlank) && names.toSet().size == names.size }) {
            "invalid MIR nominal class template fields"
        }
        require(this.fields.none { it.guard && (it.stable || this.constructorStorage[it.argumentSlot] !is MirNominalArgumentStorage.Fixed) }) {
            "a guard needs a fixed mutable storage slot"
        }
    }
}

sealed interface MirNominalArgumentStorage {
    data class Fixed(val type: MirEffectType) : MirNominalArgumentStorage
    data class Erased(val slot: Int) : MirNominalArgumentStorage {
        init { require(slot >= 0) }
    }
}

data class MirNominalTemplateField(val spelling: String, val argumentSlot: Int, val stable: Boolean, val guard: Boolean = false)

/** Prelude exception classes whose representation is common to independently compiled JVM libraries. */
enum class MirBuiltinException(
    val sourceName: String, val parent: MirBuiltinException? = null, val isOpen: Boolean = false,
) {
    EXCEPTION("Exception", isOpen = true),
    RUNTIME_EXCEPTION("RuntimeException", EXCEPTION, isOpen = true),
    ILLEGAL_ARGUMENT_EXCEPTION("IllegalArgumentException", RUNTIME_EXCEPTION),
    ILLEGAL_STATE_EXCEPTION("IllegalStateException", RUNTIME_EXCEPTION),
    ARITHMETIC_EXCEPTION("ArithmeticException", RUNTIME_EXCEPTION),
    INDEX_OUT_OF_BOUNDS_EXCEPTION("IndexOutOfBoundsException", RUNTIME_EXCEPTION, isOpen = true),
    ARRAY_INDEX_OUT_OF_BOUNDS_EXCEPTION("ArrayIndexOutOfBoundsException", INDEX_OUT_OF_BOUNDS_EXCEPTION);

    val owner: String = "lym.core.$sourceName"
    val messageFieldSlot: Int? = if (parent == null) 0 else null
}

fun builtinExceptionOf(owner: String): MirBuiltinException? = MirBuiltinException.entries.firstOrNull { it.owner == owner }

private fun Map<MirNominalType, MirNominalLayout>.virtualMember(
    owner: MirNominalType?, slot: String,
): MirVirtualMember? = generateSequence(owner) { this[it]?.parent }
    .firstNotNullOfOrNull { type -> this[type]?.virtualMembers?.firstOrNull { it.slot == slot } }

sealed interface MirEffectInstruction {
    data class Bind(val target: MirEffectBinding, val value: MirValue) : MirEffectInstruction

    /** Evaluate a call or application returning Unit, with no runtime reply slot. */
    data class Evaluate(val value: MirValue) : MirEffectInstruction

    /** Create a first-class callback for the exact checked named effect worker. */
    class BindCallable(
        val target: MirEffectBinding, val function: Int, typeArguments: Map<Int, MirResultType> = emptyMap(),
        captures: List<MirValue.BlockLocal> = emptyList(),
    ) : MirEffectInstruction {
        val typeArguments: Map<Int, MirResultType> = java.util.Map.copyOf(typeArguments)
        val captures: List<MirValue.BlockLocal> = java.util.List.copyOf(captures)
    }

    data class BindMethod(val target: MirEffectBinding, val function: Int, val receiver: MirValue.BlockLocal) : MirEffectInstruction

    class InvokeBound(
        val target: MirEffectBinding?, val type: MirEffectType.BoundMethod, val handle: MirValue.BlockLocal,
        arguments: List<MirValue>, val exceptional: MirEffectEdge? = null,
        val publicException: MirNominalType? = null,
    ) : MirEffectInstruction {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
    }

    class InvokeVirtual(
        val target: MirEffectBinding?, val slot: String, val receiverType: MirNominalType,
        val receiver: MirValue.BlockLocal, arguments: List<MirValue>,
    ) : MirEffectInstruction {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
    }

    class Allocate(val target: MirEffectBinding, val nominal: MirNominalType, arguments: List<MirValue>) : MirEffectInstruction {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
    }

    /** Allocate fresh indexed storage from the actual immutable input. */
    data class AllocateIndexed(
        val target: MirEffectBinding, val initial: MirValue.BlockLocal, val sourceType: MirDataType,
    ) : MirEffectInstruction

    data class ReadIndexed(
        val target: MirEffectBinding, val receiver: MirValue.BlockLocal, val index: MirValue, val arrayType: MirDataType,
    ) : MirEffectInstruction

    data class WriteIndexed(
        val receiver: MirValue.BlockLocal, val index: MirValue, val value: MirValue, val arrayType: MirDataType,
    ) : MirEffectInstruction

    /** Copy the current indexed storage to an immutable result. */
    data class SnapshotIndexed(
        val target: MirEffectBinding, val receiver: MirValue.BlockLocal, val sourceType: MirDataType,
    ) : MirEffectInstruction

    data class Write(val field: MirEffectField, val receiver: MirValue.BlockLocal, val value: MirValue) : MirEffectInstruction
    data class Read(val target: MirEffectBinding, val field: MirEffectField, val receiver: MirValue.BlockLocal) : MirEffectInstruction

    data class ReadArrayField(
        val target: MirEffectBinding, val field: MirEffectField, val receiver: MirValue.BlockLocal, val index: MirValue,
    ) : MirEffectInstruction

    /** Replace a slot in a copy of the actual backing array, then store that copy in the same field. */
    data class UpdateArrayField(
        val field: MirEffectField, val receiver: MirValue.BlockLocal, val index: MirValue, val replacement: MirValue,
    ) : MirEffectInstruction

    /** Invoke a registered effect worker, preserving its exceptional edge. */
    class Call(
        val target: MirEffectBinding?, val function: Int, arguments: List<MirValue>, val exceptional: MirEffectEdge? = null,
        val publicException: MirNominalType? = null,
        typeArguments: Map<Int, MirResultType> = emptyMap(),
        nominalInstantiations: Map<MirNominalType, MirNominalType> = emptyMap(),
    ) : MirEffectInstruction {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
        val typeArguments: Map<Int, MirResultType> = java.util.Map.copyOf(typeArguments)
        val nominalInstantiations: Map<MirNominalType, MirNominalType> = java.util.Map.copyOf(nominalInstantiations)
    }
}

/** The checked capture telescope and callback signature supply the worker's instantiated carriers. */
fun MirEffectInstruction.BindCallable.forwardingCall(worker: MirFunction): MirValue.Call {
    var nextLocal = 0
    val arguments = worker.parameterTypes.map { parameter ->
        if (parameter.instantiateTypeParameters(typeArguments) == MirEffectType.Erased) MirValue.ErasedOperand
        else MirValue.Local(nextLocal++)
    }
    return MirValue.Call(function, arguments, typeArguments)
}

/** Nominal types of retained SSA bindings in a checked effect function. */
fun MirFunction.nominalLocalTypes(): Map<Int, MirNominalType> = buildMap {
    fun retain(binding: MirEffectBinding?) {
        val type = binding?.type as? MirEffectType.Nominal ?: return
        put(binding.slot, type.nominal)
    }
    for (block in blocks) {
        block.parameters.forEach(::retain)
        for (instruction in block.instructions) retain(when (instruction) {
            is MirEffectInstruction.Bind -> instruction.target
            is MirEffectInstruction.BindCallable -> instruction.target
            is MirEffectInstruction.BindMethod -> instruction.target
            is MirEffectInstruction.Allocate -> instruction.target
            is MirEffectInstruction.AllocateIndexed -> instruction.target
            is MirEffectInstruction.SnapshotIndexed -> instruction.target
            is MirEffectInstruction.Read -> instruction.target
            is MirEffectInstruction.ReadArrayField -> instruction.target
            is MirEffectInstruction.ReadIndexed -> instruction.target
            is MirEffectInstruction.Call -> instruction.target
            is MirEffectInstruction.InvokeBound -> instruction.target
            is MirEffectInstruction.InvokeVirtual -> instruction.target
            is MirEffectInstruction.Evaluate, is MirEffectInstruction.Write,
            is MirEffectInstruction.WriteIndexed, is MirEffectInstruction.UpdateArrayField -> null
        })
    }
}

sealed interface MirEffectTerminator {
    data class Return(val value: MirValue) : MirEffectTerminator
    data object ReturnUnit : MirEffectTerminator
    data class Branch(val guard: MirValue, val whenTrue: Int, val whenFalse: Int, val join: Int?) : MirEffectTerminator
    class Match(
        val subjectType: MirDataType, val subject: MirValue.BlockLocal, cases: List<MirEffectCase>, val join: Int?,
        excluded: List<String> = emptyList(),
    ) : MirEffectTerminator {
        val cases: List<MirEffectCase> = java.util.List.copyOf(cases)
        val excluded: List<String> = java.util.List.copyOf(excluded)
    }
    data class Handle(val protected: Int, val handler: Int, val join: Int?, val exceptionType: MirNominalType) : MirEffectTerminator

    /** Refine this caught exception on a match, or retain the original value on a miss. */
    data class MatchException(
        val subject: MirValue.BlockLocal, val sourceType: MirNominalType, val targetType: MirNominalType,
        val matched: Int, val unmatched: Int,
    ) : MirEffectTerminator

    /** Bind the same exception object under a statically known ancestor type. */
    data class UpcastException(
        val subject: MirValue.BlockLocal, val sourceType: MirNominalType, val targetType: MirNominalType, val body: Int,
    ) : MirEffectTerminator

    /** Capture the protected exit, run one cleanup, then restore the captured exit if cleanup completes. */
    class Cleanup(
        val protected: Int, val cleanup: Int, captures: List<MirCleanupCapture>, val completed: Int?,
        val stateful: Boolean = false,
    ) : MirEffectTerminator {
        val captures: List<MirCleanupCapture> = java.util.List.copyOf(captures)
    }

    /** A typed port owned by a cleanup region, with no executable instructions of its own. */
    data class CleanupExit(val owner: Int) : MirEffectTerminator

    /** A reducible loop whose active header and exit are ordinary jump destinations. */
    data class Loop(val enter: MirEffectEdge, val exit: Int) : MirEffectTerminator

    /** The exception supplies the first target parameter. The edge arguments are its local snapshot. */
    data class Raise(val value: MirValue.BlockLocal, val exceptional: MirEffectEdge?) : MirEffectTerminator

    class Jump(val edge: MirEffectEdge) : MirEffectTerminator {
        constructor(target: Int, arguments: List<MirValue>) : this(MirEffectEdge(target, arguments))

        val target: Int get() = edge.target
        val arguments: List<MirValue> get() = edge.arguments
    }
}

data class MirCleanupCapture(val port: Int, val resume: MirCleanupResume)
data class MirEffectCase(val constructor: String, val target: Int)

enum class CleanupLoopTransfer { BACK, EXIT }

sealed interface MirCleanupResume {
    /** A terminal cleanup still evaluates the saved value, with no successor to receive it. */
    data class Next(val join: Int?) : MirCleanupResume

    /** Resume the saved return with state slots indexed in the full cleanup completion parameter list. */
    class Return(val target: Int?, stateSlots: List<Int> = emptyList()) : MirCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
    }

    /** Resume the loop transfer using only the projected state from cleanup completion. */
    class Loop(val direction: CleanupLoopTransfer, val target: Int, stateSlots: List<Int>) : MirCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
    }

    /** Restore the original exception with the projected state from cleanup completion. */
    class Raise(val target: Int?, stateSlots: List<Int> = emptyList()) : MirCleanupResume {
        val stateSlots: List<Int> = java.util.List.copyOf(stateSlots)
    }
}

/** Lexical function return routing, independent of a region's normal result or handler. */
internal sealed interface MirFunctionReturnTarget {
    val port: Int? get() = null
    val state: List<MirEffectType?> get() = emptyList()

    data object Direct : MirFunctionReturnTarget
    data object Unreachable : MirFunctionReturnTarget
    data class Capture(override val port: Int, override val state: List<MirEffectType?> = emptyList()) : MirFunctionReturnTarget
}

/** On exceptional edges, the actual exception precedes these arguments in the target parameters. */
class MirEffectEdge(val target: Int, arguments: List<MirValue>) {
    val arguments: List<MirValue> = java.util.List.copyOf(arguments)
}

class MirEffectBlock(
    val id: Int, parameters: List<MirEffectBinding>, instructions: List<MirEffectInstruction>, val terminator: MirEffectTerminator,
) {
    val parameters: List<MirEffectBinding> = java.util.List.copyOf(parameters)
    val instructions: List<MirEffectInstruction> = java.util.List.copyOf(instructions)
}

/** A local method handle captures the nominal receiver of a checked function. */
internal fun boundMethodType(index: Int, receiver: MirEffectType?): MirEffectType.BoundMethod? =
    if (receiver is MirEffectType.Nominal) MirEffectType.BoundMethod(index) else null

private fun constructorOperandType(operand: MirValue, types: List<MirEffectType>): MirResultType = when (operand) {
    is MirValue.Parameter -> requireNotNull(types.getOrNull(operand.slot)?.valueType()) {
        "MIR parent constructor argument refers to an unknown parameter"
    }
    is MirValue.Natural, is MirValue.Text, is MirValue.Float64, is MirValue.Constructor,
    is MirValue.ConstructRecord, is MirValue.EmptyArray, is MirValue.PrependArray ->
        operand.typeFrom { constructorOperandType(it, types) }
    else -> throw IllegalArgumentException("MIR parent constructor argument must be a parameter or a literal")
}

/** Verify mutable layouts and effect regions against the common function table. */
internal class MirEffectFunctionTypes(
    private val functions: List<MirFunction>,
    private val layouts: List<MirNominalLayout>,
) {
    private fun operationType(operation: MirValue.Operation, typeOf: (MirValue) -> MirEffectType): MirResultType {
        if (operation is MirValue.Invoke) {
            require(operation.function is MirValue.BlockLocal) { "effect MIR application needs a local callable" }
        }
        return operation.typeFrom { operand ->
            requireNotNull(typeOf(operand).valueType()) {
                "effect MIR operation needs an ordinary value operand"
            }
        }
    }

    fun check() {
        val effects = functions.filter { it.convention == MirCallConvention.EFFECTFUL }
        require(effects.map { it.name }.distinct().size == effects.size) { "duplicate effect MIR function" }
        val byNominal = layouts.associateBy { it.nominal }
        require(byNominal.size == layouts.size) { "duplicate effect MIR class layout" }
        for (layout in layouts) {
            val parent = layout.parent
            if (parent != null) {
                val installed = requireNotNull(byNominal[parent]) { "MIR class has no parent layout" }
                require(installed.open && installed.isException == layout.isException) { "MIR class has no compatible open parent" }
                val local = layout.parentConstructor as? MirParentConstructor.Local
                if (local != null) {
                    require(local.arguments.map { constructorOperandType(it, layout.constructorParameters) } ==
                        installed.constructorParameters.map { it.valueType() }) {
                        "MIR parent constructor arguments have the wrong types"
                    }
                }
            }
            val seen = mutableSetOf<MirNominalType>()
            for (ancestor in generateSequence(layout.nominal) { byNominal[it]?.parent }) {
                require(seen.add(ancestor)) { "MIR class ancestry is cyclic" }
            }
        }
        fun checkStorageType(
            layout: MirNominalLayout, spelling: String, type: MirEffectType,
            argumentSlot: Int? = null, parameterBinders: Set<Int> = emptySet(),
        ) = when (type) {
            MirEffectType.Erased -> throw IllegalArgumentException("effect MIR '$spelling' cannot store an erased operand")
            is MirEffectType.Data -> {
                require(type.type.isEffectData() && type.type.nominalReferences().all { it in byNominal }) {
                    "effect MIR field needs supported immutable data or a nominal reference"
                }
                val binders = type.type.typeParameterIndices().toSet()
                require(parameterBinders.containsAll(binders) || argumentSlot in layout.erasedArguments &&
                    layout.nominal.typeParameterIndices().toSet().containsAll(binders)) {
                    "effect MIR open data field needs its checked instance binders and erased storage slot"
                }
            }
            is MirEffectType.Nominal -> require(type.nominal in byNominal) {
                "effect MIR reference field '${layout.nominal.owner}.$spelling' has no class layout"
            }
            is MirEffectType.Callable -> {
                require(type.type.toEffectValue() == type && type.type.nominalReferences().all { it in byNominal }) {
                    "effect MIR '$spelling' needs a supported callable"
                }
                val binders = type.type.typeParameterIndices().toSet()
                require(parameterBinders.containsAll(binders) || argumentSlot in layout.erasedArguments &&
                    layout.nominal.typeParameterIndices().toSet().containsAll(binders)) {
                    "effect MIR open callable field needs its checked instance binders and erased storage slot"
                }
            }
            is MirEffectType.TypeParameter -> require(type.type.index in parameterBinders || argumentSlot in layout.erasedArguments &&
                layout.nominal.typeParameterIndices().any { it == type.type.index }) {
                "effect MIR abstract field needs its checked instance binder and erased storage slot"
            }
            is MirEffectType.BoundMethod -> throw IllegalArgumentException("effect MIR field cannot store a local bound method")
        }
        for (layout in layouts) {
            layout.fields.forEachIndexed { index, field ->
                checkStorageType(layout, field.spelling, field.type, argumentSlot = layout.mutableArguments.getOrNull(index))
            }
            layout.stableFields.forEach { checkStorageType(layout, it.spelling, it.type, argumentSlot = it.argumentSlot) }
            layout.constructorParameters.forEachIndexed { index, type ->
                checkStorageType(layout, "constructor argument ${index + 1}", type, argumentSlot = index)
            }
            val template = layout.virtualDeclaration?.let { owner ->
                requireNotNull(byNominal[owner]?.takeIf { it.virtualDeclaration == owner &&
                    it.nominal.typeArguments.size == layout.nominal.typeArguments.size && it.nominal.typeArguments.all { a -> a is MirTypeParameter } }) {
                    "effect MIR virtual declaration needs its owning generic layout"
                }
            }
            val arguments = template?.nominal?.typeArguments.orEmpty().zip(layout.nominal.typeArguments)
                .associate { (parameter, value) -> (parameter as MirTypeParameter).index to value }
            if (template != null && template !== layout) {
                require(template.virtualMembers.map { it.slot } == layout.virtualMembers.map { it.slot }) {
                    "effect MIR applied class changes its declared virtual slots"
                }
            }
            fun sameOperand(formal: MirResultType?, actual: MirResultType?): Boolean =
                if (formal is MirNominalType && actual is MirNominalType) formal.matchesInstantiation(actual, arguments)
                else formal?.instantiateTypeParameters(arguments) == actual
            require(layout.virtualMembers.map { it.slot }.distinct().size == layout.virtualMembers.size) {
                "duplicate effect MIR virtual slot"
            }
            for (member in layout.virtualMembers) {
                require(!layout.isException && (layout.nominal.instance == null || template != null) && member.slot.isNotBlank()) {
                    "effect MIR virtual slot needs an ordinary class and its slot identity"
                }
                val inherited = byNominal.virtualMember(layout.parent, member.slot)
                if (template != null && template !== layout) {
                    val root = template.virtualMembers.singleOrNull { it.slot == member.slot }
                    require(root != null && root.kind == member.kind && root.worker == member.worker &&
                        root.parameters.size == member.parameters.size && root.parameters.zip(member.parameters).all { (formal, actual) ->
                            sameOperand(formal.valueType(), actual.valueType())
                        } && sameOperand(root.result?.valueType(), member.result?.valueType())) {
                        "effect MIR applied slot differs from its generic declaration"
                    }
                }
                if (member.kind == MirVirtualMemberKind.OPEN) {
                    require(layout.open && inherited == null) { "effect MIR open slot changes an inherited declaration" }
                } else {
                    require(inherited != null && inherited.kind != MirVirtualMemberKind.OVERRIDE &&
                        member.parameters == inherited.parameters && member.result == inherited.result &&
                        (layout.open || member.kind != MirVirtualMemberKind.OPEN_OVERRIDE)) {
                        "effect MIR override changes its inherited slot"
                    }
                }
                (member.parameters + listOfNotNull(member.result)).forEach {
                    checkStorageType(layout, member.slot, it, parameterBinders = layout.nominal.typeParameterIndices().toSet())
                }
                member.worker?.let { index ->
                    val worker = functions.getOrNull(index)
                    val declaring = template?.nominal ?: layout.nominal
                    val inputs = worker?.parameterTypes.orEmpty()
                    require(worker != null && worker.convention == MirCallConvention.EFFECTFUL &&
                        !worker.importedInterface && !worker.mayEscape &&
                        inputs.size == member.parameters.size + 1 && inputs.first() == MirEffectType.Nominal(declaring) &&
                        member.parameters.indices.all { i -> sameOperand(inputs[i + 1].valueType(), member.parameters[i].valueType()) } &&
                        sameOperand(worker.returnType.effectReply()?.valueType(), member.result?.valueType())) {
                        "effect MIR virtual worker changes its slot signature"
                    }
                }
            }
        }
        for (function in effects) checkFunction(function, byNominal)
    }

    private fun checkFunction(
        function: MirFunction, byNominal: Map<MirNominalType, MirNominalLayout>,
    ) {
        require(function.returnType.effectOperandType() != null && function.returnType.nominalReferences().all { it in byNominal }) {
            "effect MIR return needs Unit or a supported ordinary value"
        }
        val exceptionType = function.exceptionType
        fun admits(actual: MirNominalType, expected: MirNominalType?): Boolean = byNominal.hasAncestor(actual, expected)
        if (exceptionType != null) {
            require(byNominal[exceptionType]?.isException == true) { "effect MIR exception carrier has no checked layout" }
        }
        if (function.publicExceptionType != null) {
            require(byNominal[function.publicExceptionType]?.isException == true) { "effect MIR has no public exception layout" }
        }
        if (function.mayEscape) {
            require(admits(checkNotNull(exceptionType), function.publicExceptionType)) {
                "effect MIR exception carrier exceeds its public bound"
            }
        }
        for (type in function.parameterTypes) when (type) {
            MirEffectType.Erased -> throw IllegalArgumentException("effect MIR parameter cannot be an erased call operand")
            is MirEffectType.Data -> require(type.type.isEffectData() && type.type.nominalReferences().all { it in byNominal }) {
                "effect MIR parameter needs supported immutable data"
            }
            is MirEffectType.Nominal -> require(type.nominal in byNominal) { "effect MIR nominal parameter has no class layout" }
            is MirEffectType.TypeParameter -> Unit // The signature declares this abstract value slot.
            is MirEffectType.BoundMethod -> throw IllegalArgumentException("effect MIR parameter cannot be a local bound method")
            is MirEffectType.Callable -> require(type.type.toEffectValue() == type && type.type.nominalReferences().all { it in byNominal }) {
                "effect MIR parameter needs a supported callable"
            }
        }
        if (function.importedInterface) return
        val blocks = function.blocks.associateBy { it.id }
        require(blocks.size == function.blocks.size && blocks.keys.all { it >= 0 }) { "invalid or duplicate effect MIR block" }
        val start = requireNotNull(blocks[0]) { "missing effect MIR entry block" }
        require(start.parameters == function.parameterTypes.mapIndexed(::MirEffectBinding)) {
            "effect MIR entry parameters do not match the function signature"
        }
        val visited = mutableSetOf<Int>()
        val definitions = mutableSetOf<Int>()
        val normalTargets = mutableSetOf<Int>()

        fun edgeTarget(id: Int): MirEffectBlock {
            val target = requireNotNull(blocks[id]) { "missing effect MIR edge target $id" }
            require(target.parameters.all { parameter ->
                when (val type = parameter.type) {
                    is MirEffectType.Data -> type.type.isEffectData() &&
                        type.type.typeParameterIndices().all { it in function.typeBinders } &&
                        type.type.nominalReferences().all { it in byNominal }
                    is MirEffectType.Nominal -> type.nominal in byNominal
                    is MirEffectType.BoundMethod, MirEffectType.Erased -> false
                    is MirEffectType.TypeParameter -> type.type.index in function.typeBinders
                    is MirEffectType.Callable -> type.type.toEffectValue() == type &&
                        type.type.typeParameterIndices().all { it in function.typeBinders } &&
                        type.type.nominalReferences().all { it in byNominal }
                }
            }) { "effect MIR edge takes an unsupported parameter type" }
            return target
        }

        // Report whether this region can deliver an exception to its enclosing handler or caller.
        fun checkRegion(
            first: MirEffectBlock, captures: Map<Int, MirEffectType>, exit: MirEffectBlock?, handler: Int?,
            loopHead: Int? = null, loopExit: Int? = null, functionReturn: MirFunctionReturnTarget = MirFunctionReturnTarget.Direct,
        ): Boolean {
            val slots = captures.toMutableMap()
            var block = first
            var mayPropagate = false

            fun includeException(canPropagate: Boolean) {
                mayPropagate = mayPropagate || canPropagate
            }

            fun typeOf(operand: MirValue): MirEffectType {
                if (operand is MirValue.BlockLocal) {
                    return requireNotNull(slots[operand.slot]) { "effect MIR operand is outside its definition" }
                }
                if (operand is MirValue.ReadStableField) {
                    require(operand.receiver is MirValue.BlockLocal) { "effect MIR stable projection needs a local receiver" }
                    return operand.fieldType(typeOf(operand.receiver).valueType(), byNominal)
                }
                if (operand is MirValue.NominalUpcast) {
                    require(operand.receiver is MirValue.BlockLocal) { "effect MIR nominal upcast needs a local receiver" }
                    return MirEffectType.Nominal(operand.resultType(typeOf(operand.receiver).valueType(), byNominal))
                }
                val operation: MirValue.Operation = when (operand) {
                    is MirValue.Local -> throw IllegalArgumentException("effect MIR cannot use a lexical local as a block slot")
                    is MirValue.Natural -> operand.also {
                        require(it.type == MirBuiltinScalars.naturalType) { "effect MIR natural literal needs Nat" }
                    }
                    MirValue.ErasedOperand -> MirValue.ErasedOperand
                    is MirValue.Text, is MirValue.Float64, is MirValue.Constructor, is MirValue.ConstructRecord,
                    is MirValue.EmptyArray, is MirValue.PrependArray, is MirValue.ArrayLength, is MirValue.Unreachable,
                    is MirValue.SameRef, is MirValue.IsVariant, is MirValue.Invoke, is MirValue.Intrinsic -> operand
                    is MirValue.ReadField -> operand.also {
                        require(it.receiver is MirValue.BlockLocal) { "effect MIR projection needs a local receiver" }
                    }
                    else -> throw IllegalArgumentException("unsupported effect MIR operand")
                }
                return requireNotNull(operationType(operation, ::typeOf).effectOperandType()) {
                    "effect MIR operation needs a supported result binding"
                }
            }

            fun pureCallType(value: MirValue.Call): MirResultType =
                value.typeFrom(function, functions::getOrNull, byNominal) { typeOf(it).valueType() }

            fun bind(target: MirEffectBinding, type: MirEffectType = target.type) {
                require(target.type == type) { "effect MIR result has the wrong type" }
                require(type.valueType()?.typeParameterIndices().orEmpty().all { it in function.typeBinders }) {
                    "effect MIR result uses an undeclared type binder in '${function.name}' at slot ${target.slot}"
                }
                require(type.valueType()?.nominalReferences().orEmpty().all { it in byNominal }) {
                    "effect MIR result needs its nominal layouts"
                }
                require(definitions.add(target.slot)) { "effect MIR slot is defined twice" }
                slots[target.slot] = type
            }

            fun bindReply(target: MirEffectBinding?, result: MirEffectType?) {
                if (result == null) {
                    require(target == null) { "effect MIR Unit call cannot bind a reply" }
                } else {
                    bind(requireNotNull(target) { "effect MIR call must bind its reply" }, result)
                }
            }

            fun boundCallee(index: Int): MirFunction = requireNotNull(functions.getOrNull(index)?.takeIf {
                it.convention == MirCallConvention.EFFECTFUL && it.retainedTypeBinders.isEmpty()
            }) {
                "effect MIR method binding requires a checked concrete effect target"
            }

            fun checkEdge(edge: MirEffectEdge, exception: MirEffectType.Nominal? = null) {
                val target = edgeTarget(edge.target)
                if (exception != null) require(edge.arguments.all { it is MirValue.BlockLocal }) {
                    "effect MIR exceptional edge needs local state operands"
                }
                require(listOfNotNull(exception) + edge.arguments.map(::typeOf) == target.parameters.map { it.type }) {
                    "effect MIR edge arguments do not match the block parameters"
                }
            }

            fun checkExceptional(edge: MirEffectEdge?, carrier: MirNominalType?, operation: String) {
                require(edge?.target == if (carrier == null) null else handler) {
                    "effect MIR $operation has the wrong exceptional successor"
                }
                if (edge != null) {
                    val parameter = edgeTarget(edge.target).parameters.firstOrNull()?.type as? MirEffectType.Nominal
                    require(parameter != null && admits(checkNotNull(carrier), parameter.nominal)) {
                        "effect MIR $operation changes the exception carrier"
                    }
                    checkEdge(edge, parameter)
                } else if (carrier != null) {
                    require(admits(carrier, exceptionType)) { "effect MIR $operation changes the exception carrier" }
                }
                includeException(carrier != null)
            }

            fun effectResult(
                callee: MirFunction, exceptional: MirEffectEdge?, publicException: MirNominalType?,
                result: MirResultType = callee.returnType,
            ): MirEffectType? {
                require(publicException == null || publicException == callee.publicExceptionType) {
                    "effect MIR call changes the public exception carrier"
                }
                val carrier = publicException ?: callee.escapingExceptionType
                checkExceptional(exceptional, carrier, "call")
                return result.effectReply()
            }

            fun cleanupPort(id: Int?, owner: Int): MirEffectBlock? = id?.let {
                val port = edgeTarget(it)
                require(port.instructions.isEmpty() && port.terminator == MirEffectTerminator.CleanupExit(owner)) {
                    "effect MIR cleanup exit must be an empty port of its owner"
                }
                require(visited.add(port.id)) { "effect MIR cleanup exit is shared" }
                port.parameters.forEach {
                    require(definitions.add(it.slot)) { "effect MIR slot is defined twice" }
                }
                port
            }
            fun checkField(field: MirEffectField, receiver: MirValue.BlockLocal, read: Boolean = false) {
                require(read || byNominal[field.nominal]?.origin != MirNominalOrigin.IMPORTED_REFERENCE) {
                    "a provider guard slot supports only a direct read"
                }
                val actual = (typeOf(receiver) as? MirEffectType.Nominal)?.nominal
                require(byNominal.hasAncestor(actual, field.nominal)) { "effect MIR field has the wrong receiver type" }
                require(field in byNominal[field.nominal]?.fields.orEmpty()) { "effect MIR field does not belong to its layout" }
            }

            fun arrayElement(field: MirEffectField, receiver: MirValue.BlockLocal, index: MirValue): MirEffectType {
                checkField(field, receiver)
                require(typeOf(index) == MirEffectType.Data(MirBuiltinScalars.sizeType)) {
                    "effect MIR array field index must be Size"
                }
                return requireNotNull(field.arrayElementType()) { "effect MIR slot needs an array field" }
            }

            fun indexedElement(array: MirDataType, receiver: MirValue.BlockLocal, index: MirValue): MirEffectType {
                val layout = array.array
                require(layout?.mutable == true && typeOf(receiver) == MirEffectType.Data(array)) {
                    "effect MIR indexed operation needs the checked mutable receiver"
                }
                require(typeOf(index) == MirEffectType.Data(MirBuiltinScalars.sizeType)) {
                    "effect MIR indexed operation needs a Size offset"
                }
                return requireNotNull(layout.element.effectOperandType()) { "effect MIR indexed element has no runtime type" }
            }

            fun copyIndexed(target: MirEffectBinding, source: MirValue.BlockLocal, type: MirDataType, allocates: Boolean) {
                val origin = type.array
                val result = (target.type as? MirEffectType.Data)?.type?.array
                require(typeOf(source) == MirEffectType.Data(type) && origin != null && result != null &&
                    origin.mutable != allocates && result.mutable == allocates && origin.element == result.element) {
                    "effect MIR indexed copy changes its checked source, mutability, or element layout"
                }
                bind(target)
            }

            while (true) {
                require(visited.add(block.id)) { "effect MIR block is shared or forms a cycle" }
                block.parameters.forEach { bind(it) }
                for (instruction in block.instructions) when (instruction) {
                    is MirEffectInstruction.Bind -> {
                        val value = instruction.value
                        val type = if (value is MirValue.Call) requireNotNull(pureCallType(value).effectReply()) {
                            "effect MIR pure call needs a supported result binding"
                        } else typeOf(value)
                        bind(instruction.target, type)
                    }
                    is MirEffectInstruction.BindCallable -> {
                        val callee = requireNotNull(functions.getOrNull(instruction.function)) {
                            "effect MIR callback target '${instruction.function}' is unavailable"
                        }
                        require(callee.convention == MirCallConvention.EFFECTFUL && !callee.mayEscape) {
                            "effect MIR callback needs a nonthrowing effect worker"
                        }
                        callee.checkTypeArguments(function, instruction.typeArguments, byNominal)
                        val type = requireNotNull(instruction.target.type as? MirEffectType.Callable) {
                            "effect MIR callback binding has no callable result"
                        }
                        val instantiatedParameters = callee.parameterTypes.map {
                            it.instantiateTypeParameters(instruction.typeArguments)
                        }
                        require(instruction.captures.size <= instantiatedParameters.size &&
                            instruction.captures.map(::typeOf) == instantiatedParameters.take(instruction.captures.size)) {
                            "effect MIR callback changes the capture telescope"
                        }
                        val calledParameters = instantiatedParameters.drop(instruction.captures.size).filter { it != MirEffectType.Erased }
                        require(type.type.effectApplications == maxOf(1, calledParameters.size)) {
                            "effect MIR callback changes the target's invocation stages"
                        }
                        val (parameters, result) = type.type.applicationType(type.type.effectApplications)
                        val instantiatedResult = callee.returnType.instantiateTypeParameters(instruction.typeArguments)
                        require(type.type.toEffectValue() == type && parameters.map { it.effectOperandType() } == calledParameters &&
                            result == instantiatedResult) {
                            "effect MIR callback changes the target's parameter or result types"
                        }
                        bind(instruction.target, type)
                    }
                    is MirEffectInstruction.BindMethod -> {
                        val callee = boundCallee(instruction.function)
                        val type = requireNotNull(boundMethodType(instruction.function, callee.parameterTypes.firstOrNull())) {
                            "effect MIR bound method needs a nominal receiver"
                        }
                        require(typeOf(instruction.receiver) == callee.parameterTypes.first()) {
                            "effect MIR method binding has the wrong receiver type"
                        }
                        bind(instruction.target, type)
                    }
                    is MirEffectInstruction.InvokeBound -> {
                        require(typeOf(instruction.handle) == instruction.type) { "effect MIR call has the wrong bound method" }
                        val callee = boundCallee(instruction.type.function)
                        require(instruction.arguments.map(::typeOf) == callee.parameterTypes.drop(1)) {
                            "effect MIR bound method arguments do not match the target signature"
                        }
                        bindReply(instruction.target, effectResult(callee, instruction.exceptional, instruction.publicException))
                    }
                    is MirEffectInstruction.InvokeVirtual -> {
                        val member = requireNotNull(byNominal.virtualMember(instruction.receiverType, instruction.slot)) {
                            "effect MIR virtual call has no slot in its static receiver layout"
                        }
                        require(typeOf(instruction.receiver) == MirEffectType.Nominal(instruction.receiverType) &&
                            instruction.arguments.map(::typeOf) == member.parameters) {
                            "effect MIR virtual call changes its receiver or arguments"
                        }
                        bindReply(instruction.target, member.result)
                    }
                    is MirEffectInstruction.Evaluate -> {
                        val result = when (val value = instruction.value) {
                            is MirValue.Call -> pureCallType(value)
                            is MirValue.Invoke -> operationType(value, ::typeOf)
                            else -> throw IllegalArgumentException("effect MIR evaluation needs an ordinary call or application")
                        }
                        require(!result.hasEffectReply()) { "effect MIR application without a result must return Unit or an erased value" }
                    }
                    is MirEffectInstruction.Allocate -> {
                        val layout = requireNotNull(byNominal[instruction.nominal]) { "effect MIR allocation has no class layout" }
                        require(layout.origin != MirNominalOrigin.IMPORTED_REFERENCE) {
                            "effect MIR cannot allocate an imported reference"
                        }
                        require(!layout.referenceProtocol) { "effect MIR cannot allocate a reference protocol view" }
                        require(instruction.arguments.map(::typeOf) == layout.constructorParameters) {
                            "effect MIR allocation arguments do not match the layout"
                        }
                        bind(instruction.target, MirEffectType.Nominal(instruction.nominal))
                    }
                    is MirEffectInstruction.AllocateIndexed ->
                        copyIndexed(instruction.target, instruction.initial, instruction.sourceType, allocates = true)
                    is MirEffectInstruction.SnapshotIndexed ->
                        copyIndexed(instruction.target, instruction.receiver, instruction.sourceType, allocates = false)
                    is MirEffectInstruction.ReadIndexed ->
                        bind(instruction.target, indexedElement(instruction.arrayType, instruction.receiver, instruction.index))
                    is MirEffectInstruction.WriteIndexed -> {
                        val element = indexedElement(instruction.arrayType, instruction.receiver, instruction.index)
                        require(typeOf(instruction.value) == element) { "effect MIR indexed write changes the element type" }
                    }
                    is MirEffectInstruction.Read -> {
                        checkField(instruction.field, instruction.receiver, read = true)
                        bind(instruction.target, instruction.field.type)
                    }
                    is MirEffectInstruction.Write -> {
                        checkField(instruction.field, instruction.receiver)
                        require(typeOf(instruction.value) == instruction.field.type) {
                            "effect MIR write has the wrong value type"
                        }
                    }
                    is MirEffectInstruction.ReadArrayField ->
                        bind(instruction.target, arrayElement(instruction.field, instruction.receiver, instruction.index))
                    is MirEffectInstruction.UpdateArrayField -> {
                        val element = arrayElement(instruction.field, instruction.receiver, instruction.index)
                        require(typeOf(instruction.replacement) == element) { "effect MIR array field update changes the element type" }
                    }
                    is MirEffectInstruction.Call -> {
                        val callee = requireNotNull(functions.getOrNull(instruction.function)?.takeIf { it.convention == MirCallConvention.EFFECTFUL }) {
                            "effect MIR call target '${instruction.function}' is unavailable"
                        }
                        val instances = instruction.nominalInstantiations
                        callee.checkTypeArguments(function, instruction.typeArguments, byNominal, instances)
                        require(instruction.arguments.size == callee.parameterTypes.size &&
                            instruction.arguments.zip(callee.parameterTypes).all { (operand, parameter) ->
                                typeOf(operand) == parameter.instantiateTypeParameters(instruction.typeArguments, instances)
                            }) {
                            "effect MIR call arguments do not match the target signature"
                        }
                        val result = callee.returnType.instantiateTypeParameters(instruction.typeArguments, instances)
                        require(result == effectUnitType || result.effectOperandType() != null) {
                            "effect MIR call needs a supported instantiated result type"
                        }
                        bindReply(instruction.target, effectResult(callee, instruction.exceptional, instruction.publicException, result))
                    }
                }
                when (val end = block.terminator) {
                    is MirEffectTerminator.Return -> {
                        require(functionReturn == MirFunctionReturnTarget.Direct) { "effect MIR return bypasses its cleanup capture" }
                        require(typeOf(end.value) == function.returnType.effectReply()) {
                            "effect MIR return has the wrong type"
                        }
                        return mayPropagate
                    }
                    MirEffectTerminator.ReturnUnit -> {
                        require(functionReturn == MirFunctionReturnTarget.Direct) { "effect MIR return bypasses its cleanup capture" }
                        require(!function.returnType.hasEffectReply()) { "effect MIR erased return has the wrong type" }
                        return mayPropagate
                    }
                    is MirEffectTerminator.Jump -> {
                        require(end.target == exit?.id || end.target == functionReturn.port ||
                            end.target == loopHead || end.target == loopExit) {
                            "effect MIR jump targets neither its join nor its active loop or return capture"
                        }
                        checkEdge(end.edge)
                        normalTargets += end.target
                        return mayPropagate
                    }
                    is MirEffectTerminator.Raise -> {
                        val payload = typeOf(end.value) as? MirEffectType.Nominal
                        require(payload != null && byNominal[payload.nominal]?.isException == true) {
                            "effect MIR throw needs a nominal exception value"
                        }
                        checkExceptional(end.exceptional, payload.nominal, "throw")
                        return mayPropagate
                    }
                    is MirEffectTerminator.Branch -> {
                        require(typeOf(end.guard) == MirEffectType.Data(MirBuiltinScalars.booleanType)) {
                            "effect MIR branch guard needs Bool"
                        }
                        require(end.whenTrue != end.whenFalse && end.join != end.whenTrue && end.join != end.whenFalse) {
                            "effect MIR branch needs distinct arms and join"
                        }
                        val whenTrue = requireNotNull(blocks[end.whenTrue]) { "missing effect MIR true branch" }
                        val whenFalse = requireNotNull(blocks[end.whenFalse]) { "missing effect MIR false branch" }
                        require(whenTrue.parameters.isEmpty() && whenFalse.parameters.isEmpty()) { "effect MIR branch arms take no parameters" }
                        val join = end.join?.let(::edgeTarget)
                        includeException(checkRegion(whenTrue, slots, join ?: exit, handler, loopHead, loopExit, functionReturn))
                        includeException(checkRegion(whenFalse, slots, join ?: exit, handler, loopHead, loopExit, functionReturn))
                        block = join ?: return mayPropagate
                    }
                    is MirEffectTerminator.Match -> {
                        require(typeOf(end.subject) == MirEffectType.Data(end.subjectType)) {
                            "effect MIR match has the wrong subject type"
                        }
                        val constructors = requireNotNull(end.subjectType.variantConstructors()
                            ?: end.subjectType.record?.let { listOf(it.constructor) }
                            ?: MirBuiltinScalars.constructors[end.subjectType]) { "effect MIR match needs a constructor layout" }
                            .associateBy(MirConstructor::name)
                        val coverage = end.cases.map { it.constructor } + end.excluded
                        require(end.cases.isNotEmpty() && (end.excluded.isEmpty() || end.subjectType.variant != null) &&
                            coverage.size == constructors.size && coverage.toSet() == constructors.keys &&
                            end.cases.map { it.target }.toSet().size == end.cases.size && end.cases.none { it.target == end.join }) {
                            "effect MIR match changes the constructor cases or shares an arm destination"
                        }
                        val join = end.join?.let(::edgeTarget)
                        for (case in end.cases) {
                            val constructor = constructors.getValue(case.constructor)
                            val arm = edgeTarget(case.target)
                            require(arm.parameters.map { it.type } == constructor.fields.map { it.effectOperandType() }) {
                                "effect MIR match changes the arm parameters"
                            }
                            includeException(checkRegion(arm, slots, join ?: exit, handler, loopHead, loopExit, functionReturn))
                        }
                        block = join ?: return mayPropagate
                    }
                    is MirEffectTerminator.Handle -> {
                        require(byNominal[end.exceptionType]?.isException == true) { "effect MIR handler needs an exception carrier" }
                        require(end.protected != end.handler && end.join != end.protected && end.join != end.handler) {
                            "effect MIR handler needs distinct blocks and join"
                        }
                        val protected = requireNotNull(blocks[end.protected]) { "missing effect MIR protected block" }
                        val recovery = edgeTarget(end.handler)
                        require(protected.parameters.isEmpty()) { "effect MIR protected block takes no parameters" }
                        require(recovery.parameters.firstOrNull()?.type == MirEffectType.Nominal(end.exceptionType)) {
                            "effect MIR handler needs the exact exception carrier as its first parameter"
                        }
                        val join = end.join?.let(::edgeTarget)
                        val protectedThrows = checkRegion(protected, slots, join ?: exit, end.handler, loopHead, loopExit, functionReturn)
                        val handlerThrows = checkRegion(recovery, slots, join ?: exit, handler, loopHead, loopExit, functionReturn)
                        includeException(protectedThrows && handlerThrows)
                        block = join ?: return mayPropagate
                    }
                    is MirEffectTerminator.MatchException -> {
                        require(typeOf(end.subject) == MirEffectType.Nominal(end.sourceType) &&
                            byNominal[end.sourceType]?.isException == true && byNominal[end.targetType]?.isException == true &&
                            end.sourceType != end.targetType && admits(end.targetType, end.sourceType)) {
                            "effect MIR exception match needs a proper subtype of the caught exception"
                        }
                        require(end.matched != end.unmatched) { "effect MIR exception match needs distinct arms" }
                        val matched = edgeTarget(end.matched)
                        val unmatched = edgeTarget(end.unmatched)
                        require(matched.parameters.map { it.type } == listOf(MirEffectType.Nominal(end.targetType)) &&
                            unmatched.parameters.isEmpty()) {
                            "effect MIR exception match changes its arm parameters"
                        }
                        includeException(checkRegion(matched, slots, exit, handler, loopHead, loopExit, functionReturn))
                        includeException(checkRegion(unmatched, slots, exit, handler, loopHead, loopExit, functionReturn))
                        return mayPropagate
                    }
                    is MirEffectTerminator.UpcastException -> {
                        require(typeOf(end.subject) == MirEffectType.Nominal(end.sourceType) &&
                            byNominal[end.sourceType]?.isException == true && byNominal[end.targetType]?.isException == true &&
                            end.sourceType != end.targetType && admits(end.sourceType, end.targetType)) {
                            "effect MIR exception upcast needs a proper ancestor of the caught exception"
                        }
                        val body = edgeTarget(end.body)
                        require(body.parameters.map { it.type } == listOf(MirEffectType.Nominal(end.targetType))) {
                            "effect MIR exception upcast changes its body parameter"
                        }
                        includeException(checkRegion(body, slots, exit, handler, loopHead, loopExit, functionReturn))
                        return mayPropagate
                    }
                    is MirEffectTerminator.Cleanup -> {
                        val normal = end.captures.firstOrNull()?.takeIf { it.resume is MirCleanupResume.Next }
                        val earlyReturn = end.captures.singleOrNull { it.resume is MirCleanupResume.Return }
                        fun loopCapture(direction: CleanupLoopTransfer): MirCleanupCapture? = end.captures.singleOrNull {
                            (it.resume as? MirCleanupResume.Loop)?.direction == direction
                        }
                        val loopBack = loopCapture(CleanupLoopTransfer.BACK)
                        val loopLeave = loopCapture(CleanupLoopTransfer.EXIT)
                        val exceptional = end.captures.lastOrNull()?.takeIf { it.resume is MirCleanupResume.Raise }
                        require(end.captures == listOfNotNull(normal, earlyReturn, loopBack, loopLeave, exceptional)) {
                            "effect MIR cleanup captures must follow normal, function return, loop back, loop exit and exceptional order with unique roles"
                        }
                        val resume = normal?.resume as? MirCleanupResume.Next
                        val returnResume = earlyReturn?.resume as? MirCleanupResume.Return
                        val propagate = exceptional?.resume as? MirCleanupResume.Raise
                        val ids = listOfNotNull(end.protected, end.cleanup, end.completed, resume?.join) + end.captures.map { it.port }
                        require(block.id !in ids && ids.size == ids.toSet().size) {
                            "effect MIR cleanup needs distinct regions and exits"
                        }
                        val protected = edgeTarget(end.protected)
                        val cleanup = edgeTarget(end.cleanup)
                        val stateTypes = cleanup.parameters.map { it.type }
                        val carrier = handler?.let { target ->
                            requireNotNull(edgeTarget(target).parameters.firstOrNull()?.type as? MirEffectType.Nominal) {
                                "effect MIR cleanup's enclosing exceptional target needs a nominal carrier"
                            }
                        } ?: exceptionType?.let { MirEffectType.Nominal(it) }
                        require(protected.parameters.isEmpty() && (end.stateful || stateTypes.isEmpty())) {
                            "effect MIR cleanup has invalid region parameters"
                        }
                        require((propagate == null || propagate.target == handler && carrier != null) &&
                            (end.stateful || (exceptional != null) == (carrier != null))) {
                            "effect MIR cleanup has the wrong exceptional successor or carrier"
                        }
                        require(returnResume == null || (returnResume.target == functionReturn.port &&
                            (end.completed == null || functionReturn != MirFunctionReturnTarget.Unreachable))) {
                            "effect MIR cleanup has the wrong function return successor"
                        }
                        val returned = cleanupPort(normal?.port, block.id)
                        val returning = cleanupPort(earlyReturn?.port, block.id)
                        val caught = cleanupPort(exceptional?.port, block.id)
                        val cleaned = cleanupPort(end.completed, block.id)
                        val returnedTypes = returned?.parameters.orEmpty().map { it.type }
                        val cleanedTypes = cleaned?.parameters.orEmpty().map { it.type }
                        fun hasOrdinaryResult(types: List<MirEffectType>): Boolean =
                            types.takeLast(stateTypes.size) == stateTypes &&
                                types.dropLast(stateTypes.size).let { it.size <= 1 && it.all { type -> type is MirEffectType.Value } }
                        require((returned == null || hasOrdinaryResult(returnedTypes)) &&
                            (cleaned == null || hasOrdinaryResult(cleanedTypes))) {
                            "effect MIR cleanup normal exit needs Unit or one ordinary value"
                        }
                        require(caught == null || caught.parameters.map { it.type } == listOf(checkNotNull(carrier)) + stateTypes) {
                            "effect MIR cleanup catch needs the exact exception carrier"
                        }
                        val resultTypes = listOfNotNull(function.returnType.effectReply())
                        require(returning == null || returning.parameters.map { it.type } == resultTypes + stateTypes) {
                            "effect MIR cleanup function return needs the worker result type"
                        }
                        fun checkProjection(target: Int?, positions: List<Int>, payload: List<MirEffectType>, role: String) {
                            val stateStart = cleanedTypes.size - stateTypes.size
                            require(positions.distinct().size == positions.size &&
                                positions.all { it in stateStart until cleanedTypes.size } &&
                                (cleaned != null && target != null || positions.isEmpty())) {
                                "effect MIR cleanup $role selects invalid completion state slots"
                            }
                            if (cleaned != null && target != null) {
                                require(edgeTarget(target).parameters.map { it.type } == payload + positions.map(cleanedTypes::get)) {
                                    "effect MIR cleanup $role state does not match the outer capture"
                                }
                            }
                        }
                        if (returnResume != null) checkProjection(returnResume.target, returnResume.stateSlots, resultTypes, "return")
                        if (propagate != null) checkProjection(propagate.target, propagate.stateSlots,
                            listOf(checkNotNull(carrier)), "exception")
                        fun loopPort(capture: MirCleanupCapture?, target: Int?, role: String): MirEffectBlock? {
                            if (capture == null) return null
                            val transfer = capture.resume as MirCleanupResume.Loop
                            require(transfer.target == target) { "effect MIR cleanup has the wrong $role successor" }
                            val port = checkNotNull(cleanupPort(capture.port, block.id))
                            require(port.parameters.map { it.type } == stateTypes) {
                                "effect MIR cleanup $role capture must take the full local state"
                            }
                            checkProjection(transfer.target, transfer.stateSlots, emptyList(), role)
                            return port
                        }
                        val continuing = loopPort(loopBack, loopHead, "loop back")
                        val leaving = loopPort(loopLeave, loopExit, "loop exit")
                        val join = resume?.join?.let(::edgeTarget)
                        require((join != null) == (returned != null && cleaned != null) &&
                            (join == null || join.parameters.map { it.type } == returnedTypes)) {
                            "effect MIR cleanup changes the restored normal result"
                        }
                        val protectedReturn = returning?.let { MirFunctionReturnTarget.Capture(it.id) }
                            ?: MirFunctionReturnTarget.Unreachable
                        val protectedThrows = checkRegion(protected, slots, returned, caught?.id,
                            continuing?.id, leaving?.id, protectedReturn)
                        require(!protectedThrows || caught != null) { "effect MIR protected exception bypasses cleanup capture" }
                        val cleanupThrows = checkRegion(cleanup, slots, cleaned, handler, loopHead, loopExit, functionReturn)
                        includeException(cleanupThrows || (cleaned != null && protectedThrows))
                        require(listOfNotNull(returned, returning, continuing, leaving, cleaned).all { it.id in normalTargets }) {
                            "effect MIR cleanup exit has no incoming edge"
                        }
                        if (cleaned != null) {
                            returnResume?.target?.let(normalTargets::add)
                            if (continuing != null) normalTargets += checkNotNull(loopHead)
                            if (leaving != null) normalTargets += checkNotNull(loopExit)
                        }
                        block = join ?: return mayPropagate
                    }
                    is MirEffectTerminator.CleanupExit -> throw IllegalArgumentException("effect MIR cleanup exit is outside its owner")
                    is MirEffectTerminator.Loop -> {
                        val head = edgeTarget(end.enter.target)
                        val after = edgeTarget(end.exit)
                        require((head.parameters + after.parameters).none { it.type is MirEffectType.Callable }) {
                            "effect MIR loop cannot carry a callable"
                        }
                        require(head.id != after.id && head.id != block.id && after.id != block.id) {
                            "effect MIR loop needs a distinct entrance, header and exit"
                        }
                        checkEdge(end.enter)
                        includeException(checkRegion(head, slots, null, handler, head.id, after.id, functionReturn))
                        block = after
                    }
                }
            }
        }
        checkRegion(start, emptyMap(), null, null)
        require(visited.size == blocks.size) { "unreachable effect MIR block" }
    }
}
