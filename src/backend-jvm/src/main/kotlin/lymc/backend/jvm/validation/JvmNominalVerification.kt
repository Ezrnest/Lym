package lymc.backend.jvm.validation

import lymc.backend.jvm.ir.sharedGenericNominalSlots
import lymc.backend.jvm.ir.JvmExceptionMessage
import lymc.backend.jvm.ir.JvmFunctionSlot
import lymc.backend.jvm.ir.JvmNominalArgumentStorage
import lymc.backend.jvm.ir.JvmParentConstructor
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.effectType
import lymc.backend.jvm.ir.jvmPlacement
import lymc.backend.jvm.ir.resultType
import lymc.mir.MirEffectType
import lymc.mir.MirExceptionMessage
import lymc.mir.MirNominalArgumentStorage
import lymc.mir.MirNominalType
import lymc.mir.MirNominalOrigin
import lymc.mir.MirParentConstructor
import lymc.mir.MirProgram
import lymc.mir.MirVirtualMemberKind
import lymc.mir.nominalReferences

internal fun JvmProgram.importIndices(): Set<Int> = slots.filterValues { it !is JvmFunctionSlot.Local }.keys

internal fun checkJvmNominalLayouts(
    program: MirProgram, target: JvmProgram, config: JvmTargetConfig, classSlots: Map<MirNominalType, Int>,
) {
    require(target.layouts.size == program.layouts.size) { "JVM lowering changes the nominal layout count" }
    val values = JvmValueVerification({ config.canonicalValueLayout(it, classSlots) }, {
        throw IllegalArgumentException("a JVM parent constructor argument cannot call a worker")
    }, classSlots = classSlots)
    for ((source, layout) in program.layouts.zip(target.layouts)) {
        require(source.nominal.owner == layout.owner && source.nominal.instance == layout.instance &&
            source.erasedStorage == layout.erasedStorage &&
            source.callableStorage.mapValues { config.canonicalValueLayout(it.value, classSlots).type } == layout.callableStorage &&
            source.importedGenericClass == layout.importedGenericClass && source.origin.jvmPlacement() == layout.placement &&
            source.fields.size == layout.fields.size) {
            "JVM lowering changes the class layout for '${source.nominal.owner}'"
        }
        val message = layout.exceptionMessage
        val preservesMessage = when (val input = source.exceptionMessage) {
            is MirExceptionMessage.Constant -> message is JvmExceptionMessage.Constant && message.value == input.value
            is MirExceptionMessage.Argument -> message is JvmExceptionMessage.Argument && message.slot == input.slot
            null -> message == null
        }
        require(preservesMessage) {
            "JVM lowering changes the native exception carrier or message for '${source.nominal.owner}'"
        }
        require(source.parent?.let(classSlots::getValue) == layout.parent && source.open == layout.open &&
            source.virtualDeclaration?.let(classSlots::getValue) == layout.virtualDeclaration &&
            source.referenceProtocol == layout.referenceProtocol) {
            "JVM lowering changes the ancestry for '${source.nominal.owner}'"
        }
        require(source.constructorParameters.map { config.effectType(it, classSlots) } == layout.constructorParameters &&
            source.mutableArguments == layout.mutableArguments) {
            "JVM lowering changes the constructor layout for '${source.nominal.owner}'"
        }
        val emittedConstructor = layout.parentConstructor
        when (val constructor = source.parentConstructor) {
            is MirParentConstructor.Local -> {
                require(emittedConstructor is JvmParentConstructor.Local &&
                    constructor.arguments.size == emittedConstructor.arguments.size) {
                    "JVM lowering changes the parent constructor arguments for '${source.nominal.owner}'"
                }
                for ((slot, argument) in constructor.arguments.withIndex()) {
                    values.check(argument, emittedConstructor.arguments[slot],
                        "JVM lowering changes parent constructor argument ${slot + 1} for '${source.nominal.owner}'")
                }
            }
            MirParentConstructor.Imported -> require(emittedConstructor == JvmParentConstructor.Imported) {
                "JVM lowering changes the external constructor implementation for '${source.nominal.owner}'"
            }
            null -> require(emittedConstructor == null) {
                "JVM lowering adds a parent constructor implementation for '${source.nominal.owner}'"
            }
        }
        for ((field, emitted) in source.fields.zip(layout.fields)) {
            require(emitted.name == field.spelling && emitted.guardSlot == field.guardSlot &&
                emitted.type == config.effectType(field.type, classSlots)) {
                "JVM lowering changes the declared field slot '${field.nominal.owner}.${field.spelling}'"
            }
        }
        require(layout.stableFields.size == source.stableFields.size &&
            source.stableFields.zip(layout.stableFields).all { (field, emitted) ->
                emitted.name == field.spelling && emitted.argumentSlot == field.argumentSlot &&
                    emitted.type == config.effectType(field.type, classSlots)
            }) { "JVM lowering changes the stable field layout for '${source.nominal.owner}'" }
        require(layout.virtualSlots.size == source.virtualMembers.size &&
            source.virtualMembers.zip(layout.virtualSlots).all { (member, emitted) ->
                emitted.slot == member.slot && emitted.worker == member.worker &&
                    emitted.open == (member.kind != MirVirtualMemberKind.OVERRIDE) &&
                    emitted.overrides == (member.kind != MirVirtualMemberKind.OPEN) &&
                    emitted.parameters == member.parameters.map { config.effectType(it, classSlots) } &&
                    emitted.result == member.result?.let { config.effectType(it, classSlots).resultType() }
            }) { "JVM lowering changes the virtual slots for '${source.nominal.owner}'" }
    }
    require(target.nominalTemplates.size == program.nominalTemplates.size) {
        "JVM lowering changes the public class template count"
    }
    for ((source, template) in program.nominalTemplates.zip(target.nominalTemplates)) {
        require(template.owner == source.owner && template.open == source.open && template.constructorStorage.size == source.constructorStorage.size &&
            template.fields.size == source.fields.size) { "JVM lowering changes the public template for '${source.owner}'" }
        for ((slot, storage) in source.constructorStorage.withIndex()) {
            val emitted = template.constructorStorage[slot]
            val matches = when (storage) {
                is MirNominalArgumentStorage.Fixed ->
                    emitted is JvmNominalArgumentStorage.Fixed && emitted.type == config.effectType(storage.type, classSlots)
                is MirNominalArgumentStorage.Erased -> emitted is JvmNominalArgumentStorage.Erased && emitted.slot == storage.slot
            }
            require(matches) { "JVM lowering changes constructor storage slot ${slot + 1} for '${source.owner}'" }
        }
        for ((field, emitted) in source.fields.zip(template.fields)) {
            require(emitted.spelling == field.spelling && emitted.argumentSlot == field.argumentSlot &&
                emitted.stable == field.stable && emitted.guard == field.guard) { "JVM lowering changes field '${source.owner}.${field.spelling}'" }
        }
    }
}

/** The shared ABI preserves source data shapes, including the element types of arrays. */
internal fun checkSharedNominalFields(
    program: MirProgram, config: JvmTargetConfig, boundary: Set<Int>, nominalRoots: Set<MirNominalType> = emptySet(),
) {
    val layouts = program.layouts.groupBy { it.nominal.owner }
    val classSlots = program.layouts.withIndex().associate { it.value.nominal to it.index }
    val pending = ArrayDeque(nominalRoots)
    for (slot in program.sharedGenericNominalSlots()) pending.addLast(program.layouts[slot].nominal)
    fun retain(type: MirEffectType) {
        when (type) {
            is MirEffectType.Nominal -> pending.addLast(type.nominal)
            is MirEffectType.Value -> type.type.nominalReferences().forEach(pending::addLast)
            is MirEffectType.BoundMethod -> Unit
        }
    }
    program.layouts.filter { it.importedGenericClass }.mapTo(pending) { it.nominal }
    for (template in program.nominalTemplates) {
        for (storage in template.constructorStorage.filterIsInstance<MirNominalArgumentStorage.Fixed>()) {
            retain(storage.type)
        }
    }
    for (index in boundary) {
        val function = program.functions[index]
        function.parameterTypes.forEach(::retain)
        function.returnType.nominalReferences().forEach(pending::addLast)
        function.publicExceptionType?.let(pending::addLast)
    }
    val visited = mutableSetOf<String>()
    while (pending.isNotEmpty()) {
        val owner = pending.removeFirst().owner
        if (!visited.add(owner)) continue
        for (layout in layouts.getValue(owner)) {
            if (layout.origin == MirNominalOrigin.IMPORTED_REFERENCE) continue
            layout.parent?.let(pending::addLast)
            require(layout.erasedStorage != null) {
                "shared JVM nominal layout '$owner' cannot use a local specialization"
            }
            fun checkField(spelling: String, type: MirEffectType, argumentSlot: Int? = null) = when (type) {
                is MirEffectType.Nominal -> pending.addLast(type.nominal)
                is MirEffectType.TypeParameter -> require(argumentSlot in layout.erasedArguments &&
                    config.effectType(type, classSlots) == JvmEffectType.Data(JvmValueType.Erased)) {
                    "shared JVM nominal field '$owner.$spelling' needs its verified erased storage slot"
                }
                is MirEffectType.BoundMethod -> throw IllegalArgumentException(
                    "shared JVM nominal field '$owner.$spelling' cannot store a local bound method",
                )
                MirEffectType.Erased -> throw IllegalArgumentException("shared JVM nominal field '$owner.$spelling' needs a storage layout")
                is MirEffectType.Value -> {
                    config.canonicalValueLayout(type.type, classSlots)
                    retain(type)
                }
            }
            for ((slot, field) in layout.fields.withIndex()) {
                checkField(field.spelling, field.type, argumentSlot = layout.mutableArguments[slot])
            }
            for (field in layout.stableFields) checkField(field.spelling, field.type, argumentSlot = field.argumentSlot)
            for ((slot, type) in layout.constructorParameters.withIndex()) {
                if (type is MirEffectType.Callable || type is MirEffectType.TypeParameter) {
                    checkField("constructor argument ${slot + 1}", type, argumentSlot = slot)
                }
                else retain(type)
            }
            for (member in layout.virtualMembers) {
                member.parameters.forEach(::retain)
                member.result?.let(::retain)
            }
        }
    }
}
