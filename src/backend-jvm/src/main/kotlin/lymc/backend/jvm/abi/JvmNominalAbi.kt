package lymc.backend.jvm.abi

import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmExceptionMessage
import lymc.backend.jvm.ir.JvmMethodSignature
import lymc.backend.jvm.ir.JvmNominalArgumentStorage
import lymc.backend.jvm.ir.JvmNominalClassTemplate
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmNominalPlacement
import lymc.backend.jvm.ir.JvmParentConstructor
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.JvmVirtualSlot
import lymc.backend.jvm.ir.guardPropertyPrefix
import lymc.backend.jvm.ir.parameterType
import lymc.backend.jvm.ir.nominalPropertyName
import lymc.backend.jvm.ir.resultType
import lymc.backend.jvm.ir.visitNominalSlots
import lymc.backend.jvm.ir.virtualSignature
import org.jetbrains.org.objectweb.asm.ClassWriter
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.Type

internal fun isProviderNominalAuxiliaryClass(classEntry: String, entry: String): Boolean {
    val stem = classEntry.removeSuffix(".class")
    if (!entry.startsWith(stem)) return false
    val suffix = entry.removePrefix(stem)
    if (suffix == "\$Kt.class" || suffix == "\$CleanupPending.class") return true
    return (suffix.startsWith("\$Support") || suffix.startsWith("\$CleanupPending\$")) &&
        suffix.endsWith(".class") && '/' !in suffix
}

/** Shared nominal carriers are keyed by logical owner across independently compiled JVM libraries. */
internal class JvmNominalAbi(
    val layouts: List<JvmNominalLayout>, roots: Set<Int>, ordinarySignatures: List<JvmMethodSignature> = emptyList(),
    physicalSignatures: Iterable<JvmPhysicalMethodSignature> = emptyList(),
    val boundaryPayloads: Set<JvmResultType> = emptySet(),
    includeOtherInstances: Boolean = true,
    includeProviderStorage: Boolean = true,
    templates: List<JvmNominalClassTemplate> = emptyList(),
    implementationsFor: (List<Int>) -> List<JvmPhysicalMethodSignature> = { emptyList() },
) {
    private val internalNames: Map<Int, String> = run {
        if (roots.isEmpty() && templates.isEmpty() && boundaryPayloads.isEmpty()) return@run emptyMap()
        val byOwner by lazy(LazyThreadSafetyMode.NONE) { layouts.indices.groupBy { layouts[it].owner } }
        val owners = mutableMapOf<String, String>()
        fun className(owner: String): String {
            val name = providerNominalClassEntry(owner).removeSuffix(".class")
            val previous = owners.putIfAbsent(name, owner)
            require(previous == null || previous == owner) { "JVM class name collision between '$owner' and '$previous'" }
            return name
        }
        val reachable = linkedMapOf<Int, String>()
        val pending = ArrayDeque(roots)
        for (type in boundaryPayloads) type.visitNominalSlots(pending::addLast)
        for (template in templates) {
            className(template.owner)
            byOwner[template.owner]?.forEach(pending::addLast)
            for (storage in template.constructorStorage.filterIsInstance<JvmNominalArgumentStorage.Fixed>()) {
                storage.type.resultType().visitNominalSlots(pending::addLast)
            }
        }
        while (pending.isNotEmpty()) {
            val slot = pending.removeFirst()
            if (slot in reachable) continue
            val layout = requireNotNull(layouts.getOrNull(slot)) { "unknown shared JVM nominal layout $slot" }
            val name = className(layout.owner)
            val instances = if (includeOtherInstances) byOwner.getValue(layout.owner) else listOf(slot)
            if (instances.size > 1) {
                val ids = instances.map { layouts[it].instance }.toSet()
                require(null !in ids && ids.size == instances.size) { "duplicate shared JVM nominal instance of '${layout.owner}'" }
            }
            // A class shared at a method boundary is also the carrier of its other local instances.
            for (instance in instances) {
                val candidate = layouts[instance]
                if (candidate.parentConstructor != null) {
                    require(candidate.instance == null && candidate.parent != null) {
                        "shared JVM derived class '${candidate.owner}' needs a closed parent layout"
                    }
                }
                require(candidate.placement == JvmNominalPlacement.IMPORTED_REFERENCE || candidate.erasedStorage != null) {
                    "shared JVM nominal layout '${candidate.owner}' cannot use a local specialization"
                }
                reachable[instance] = candidate.nativeException?.replace('.', '/') ?: name
                for (field in candidate.fields) if (field.guardSlot != null) {
                    field.type.resultType().visitNominalSlots(pending::addLast)
                }
                if (!includeProviderStorage && candidate.placement == JvmNominalPlacement.PROVIDER_STORAGE) continue
                candidate.parent?.let(pending::addLast)
                for (type in candidate.constructorParameters) {
                    type.resultType().visitNominalSlots(pending::addLast)
                }
                for (member in candidate.virtualSlots) {
                    for (type in member.parameters) type.resultType().visitNominalSlots(pending::addLast)
                    member.result?.visitNominalSlots(pending::addLast)
                }
            }
        }
        reachable
    }

    private val implementationSignatures = implementationsFor(internalNames.keys.flatMap { slot ->
        layouts[slot].virtualSlots.mapNotNull { it.worker }
    })
    val implementationMethods: Set<JvmStaticMethod> = implementationSignatures.mapTo(linkedSetOf()) { it.method }

    val valueAbi: JvmValueAbi = JvmValueAbi.forSignatures(ordinarySignatures, physicalSignatures, buildSet {
        for (type in boundaryPayloads) if (type is JvmValueType) add(type)
        fun retain(type: JvmEffectType) {
            (type as? JvmEffectType.Data)?.let { add(it.type) }
        }
        for (slot in internalNames.keys) {
            val layout = layouts[slot]
            for (field in layout.fields) if (field.guardSlot != null) retain(field.type)
            if (!includeProviderStorage && layout.placement == JvmNominalPlacement.PROVIDER_STORAGE) continue
            // Host type arguments still need the exact carrier for values in erased storage.
            layout.constructorParameters.forEach(::retain)
            addAll(layout.callableStorage.values)
            for (member in layout.virtualSlots) {
                member.parameters.forEach(::retain)
                (member.result as? JvmValueType)?.let(::add)
            }
        }
        for (template in templates) {
            template.constructorStorage.filterIsInstance<JvmNominalArgumentStorage.Fixed>().forEach { retain(it.type) }
        }
        for (helper in implementationSignatures) {
            helper.parameters.forEach(::retain)
            (helper.result as? JvmValueType)?.let(::add)
        }
    }, nominalDescriptor = ::nominalDescriptor, nominalSignature = { type, describeData ->
        signature(type, argument = false, describeData = describeData)
    })

    val classes: Map<String, ByteArray> = buildMap {
        for ((slot, name) in internalNames.entries.sortedBy { it.value }) {
            val layout = layouts[slot]
            if (layout.placement == JvmNominalPlacement.IMPORTED_REFERENCE ||
                !includeProviderStorage && layout.placement == JvmNominalPlacement.PROVIDER_STORAGE) continue
            if (layout.nativeException != null || layout.parentConstructor != null || layout.virtualSlots.isNotEmpty()) continue
            val bytes = classBytes(name, slot)
            val prior = putIfAbsent("$name.class", bytes)
            require(prior == null || prior.contentEquals(bytes)) {
                "shared JVM nominal instances of '${layouts[slot].owner}' have different class bytes"
            }
        }
    }

    val templateClasses: Map<String, ByteArray> = templates.associate { template ->
        val entry = providerNominalClassEntry(template.owner)
        val bytes = classBytes(entry.removeSuffix(".class"), template)
        require(classes[entry]?.contentEquals(bytes) != false) {
            "shared JVM instances of '${template.owner}' disagree with the checked class template"
        }
        template.owner to bytes
    }

    val importedGenericClassEntries: Set<String> = internalNames.entries.filter { layouts[it.key].importedGenericClass }
        .mapTo(linkedSetOf()) { "${it.value}.class" }

    val providerClasses: Map<String, JvmNominalClassSignature> = buildMap {
        for ((slot, name) in internalNames.entries.sortedBy { it.value }) {
            val layout = layouts[slot]
            if (layout.placement != JvmNominalPlacement.STRUCTURAL) {
                put(layout.owner, JvmNominalClassSignature(slot, "$name.class", referenceHeader(name, slot),
                    parentConstructorDescriptor = null, imported = layout.placement == JvmNominalPlacement.IMPORTED_REFERENCE,
                    surface = JvmNominalAbiSurface.REFERENCE))
                continue
            }
            if (layout.virtualDeclaration != null && layout.virtualDeclaration != slot) continue
            if (layout.importedGenericClass && layout.virtualDeclaration == null) {
                val entry = "$name.class"
                put(layout.owner, JvmNominalClassSignature(slot, entry, classes.getValue(entry), "()V", imported = true))
                continue
            }
            val constructor = layout.parentConstructor
            if (constructor == null && layout.virtualSlots.isEmpty()) continue
            val descriptor = layout.parent?.let { parent ->
                constructorDescriptors(layouts[parent]).joinToString("", prefix = "(", postfix = ")V")
            } ?: "()V"
            val imported = constructor == JvmParentConstructor.Imported || layout.virtualSlots.any { it.worker == null }
            put(layout.owner, JvmNominalClassSignature(slot, "$name.class",
                classBytes(name, slot, signatureOnly = true), descriptor, imported))
        }
    }

    val ownedProviderClasses: Map<String, JvmNominalClassSignature> get() = providerClasses.filterValues { !it.imported }
    val importedProviderClasses: Map<String, JvmNominalClassSignature> get() = providerClasses.filterValues { it.imported }
    val importedReferenceHeaders: Map<String, ByteArray> get() = importedProviderClasses.values
        .filter { it.surface == JvmNominalAbiSurface.REFERENCE }.associate { it.classEntry to it.stub }

    private fun referenceHeader(name: String, slot: Int): ByteArray = ClassWriter(0).apply {
        visit(Opcodes.V1_8, Opcodes.ACC_PUBLIC or Opcodes.ACC_SUPER or Opcodes.ACC_FINAL, name, null, "java/lang/Object", null)
        for ((index, field) in layouts[slot].fields.withIndex()) {
            val guard = field.guardSlot ?: continue
            val property = layouts.nominalPropertyName(slot, index, stable = false)
            val actual = classField(field.name, property, guard, null, field.type)
            visitField(Opcodes.ACC_PUBLIC, property, actual.descriptor, actual.signature, null).visitEnd()
        }
        visitEnd()
    }.toByteArray()

    fun className(layout: Int): String? = internalNames[layout]?.replace('/', '.')

    fun methodDescriptor(parameters: List<JvmEffectType>, result: JvmResultType?): String =
        parameters.joinToString("", prefix = "(", postfix = ")") { methodParameter(it) } + methodResult(result)

    fun methodSignature(parameters: List<JvmEffectType>, result: JvmResultType?): String? {
        val nominal = parameters.filterIsInstance<JvmEffectType.Nominal>() + listOfNotNull(result as? JvmEffectType.Nominal)
        if (nominal.none { layouts[it.layout].hasGenericSignature }) return null
        return parameters.joinToString("", prefix = "(", postfix = ")") { methodParameter(it, generic = true) } +
            methodResult(result, generic = true)
    }

    private fun methodResult(type: JvmResultType?, generic: Boolean = false): String = when (type) {
        JvmValueType.Unit, null -> "V"
        is JvmValueType -> valueAbi.descriptor(type)
        is JvmEffectType.Nominal -> methodParameter(type, generic)
    }

    private fun methodParameter(type: JvmEffectType, generic: Boolean = false): String = when (type) {
        is JvmEffectType.Data -> valueAbi.descriptor(type.type)
        is JvmEffectType.Nominal -> if (generic) signature(type, argument = false) else descriptor(type)
    }

    private fun signature(
        type: JvmEffectType, argument: Boolean, describeData: (JvmValueType) -> String = valueAbi::descriptor,
    ): String = when (type) {
        is JvmEffectType.Data -> if (argument) when (type.type) {
            JvmValueType.Scalar.BOOLEAN -> "Ljava/lang/Boolean;"
            JvmValueType.Scalar.INT, JvmValueType.Scalar.INT32 -> "Ljava/lang/Integer;"
            JvmValueType.Scalar.UINT16 -> "Ljava/lang/Character;"
            JvmValueType.Scalar.INT64 -> "Ljava/lang/Long;"
            JvmValueType.Scalar.FLOAT64 -> "Ljava/lang/Double;"
            else -> describeData(type.type)
        } else describeData(type.type)
        is JvmEffectType.Nominal -> {
            val arguments = layouts[type.layout].typeArguments()
            val descriptor = nominalDescriptor(type)
            if (arguments.isEmpty()) descriptor else
                descriptor.removeSuffix(";") + arguments.joinToString("", "<", ">;") {
                    signature(it, argument = true, describeData = describeData)
                }
        }
    }

    private fun descriptor(type: JvmEffectType): String = when (type) {
        is JvmEffectType.Data -> valueAbi.descriptor(type.type)
        is JvmEffectType.Nominal -> nominalDescriptor(type)
    }

    private fun nominalDescriptor(type: JvmEffectType.Nominal): String {
        val name = requireNotNull(internalNames[type.layout]) { "JVM nominal layout ${type.layout} is not shared" }
        return "L$name;"
    }

    private fun constructorDescriptors(layout: JvmNominalLayout): List<String> {
        return layout.constructorParameters.mapIndexed { slot, type ->
            if (slot in layout.erasedArguments) "Ljava/lang/Object;" else descriptor(type)
        }
    }

    private data class ClassField(
        val spelling: String, val property: String, val argumentSlot: Int, val descriptor: String, val signature: String?,
    )

    private class ClassStorage(
        val owner: String, val arguments: List<String>, val erased: Map<Int, Int>,
        val fields: List<ClassField>, val stableFields: List<ClassField>,
    )

    private class Superclass(val name: String, val takesExceptionMessage: Boolean, val genericSignature: String?)

    private fun classField(
        spelling: String, property: String, argumentSlot: Int, erased: Int?, fixed: JvmEffectType?,
        genericSignature: Boolean = true,
    ): ClassField {
        if (erased != null) {
            return ClassField(spelling, property, argumentSlot, "Ljava/lang/Object;",
                if (genericSignature) "TP$erased;" else null)
        }
        val type = checkNotNull(fixed)
        val descriptor = descriptor(type)
        val signature = signature(type, argument = false).takeUnless { it == descriptor }
        return ClassField(spelling, property, argumentSlot, descriptor, signature)
    }

    private fun classBytes(name: String, layoutSlot: Int, signatureOnly: Boolean = false): ByteArray {
        val layout = layouts[layoutSlot]
        if (layout.referenceProtocol) return ClassWriter(0).apply {
            visit(Opcodes.V1_8, Opcodes.ACC_PUBLIC or Opcodes.ACC_INTERFACE or Opcodes.ACC_ABSTRACT,
                name, null, "java/lang/Object", null)
            visitEnd()
        }.toByteArray()
        val fields = layout.fields.mapIndexed { slot, field ->
            val argument = layout.argumentSlotForField(slot)
            classField(field.name, layouts.nominalPropertyName(layoutSlot, slot, stable = false),
                argument, layout.erasedArguments[argument], field.type, layout.hasGenericSignature)
        }
        val stableFields = layout.stableFields.mapIndexed { slot, field ->
            classField(field.name, layouts.nominalPropertyName(layoutSlot, slot, stable = true),
                field.argumentSlot, layout.erasedArguments[field.argumentSlot], field.type)
        }
        val message = layout.exceptionMessage
        val protocol = layout.parent?.takeIf { layouts[it].referenceProtocol }?.let(internalNames::getValue)
        val superclass = layout.parent?.takeIf { protocol == null }?.let { parent ->
            val base = layouts[parent]
            val applied = JvmEffectType.Nominal(parent)
            Superclass(internalNames.getValue(parent), base.constructorTakesExceptionMessage,
                signature(applied, argument = false).takeUnless { it == descriptor(applied) })
        }
        val storage = ClassStorage(layout.owner, constructorDescriptors(layout),
            layout.erasedArguments.takeIf { layout.hasGenericSignature }.orEmpty(), fields, stableFields)
        val slots = layout.virtualSlots.map { member ->
            val signature = layouts.virtualSignature(layoutSlot, member.slot)
            JvmVirtualSlot(member.slot, signature.parameters, signature.result, member.overrides, member.open, member.worker)
        }
        return classBytes(name, storage, superclass, layout.open, message, signatureOnly, slots, protocol)
    }

    private fun classBytes(name: String, template: JvmNominalClassTemplate): ByteArray {
        val erased = linkedMapOf<Int, Int>()
        val arguments = template.constructorStorage.mapIndexed { slot, storage ->
            when (storage) {
                is JvmNominalArgumentStorage.Fixed -> descriptor(storage.type)
                is JvmNominalArgumentStorage.Erased -> {
                    erased[slot] = storage.slot
                    "Ljava/lang/Object;"
                }
            }
        }
        fun field(info: JvmNominalClassTemplate.Field, property: String): ClassField {
            val storage = template.constructorStorage[info.argumentSlot]
            return classField(info.spelling, property, info.argumentSlot, erased[info.argumentSlot],
                (storage as? JvmNominalArgumentStorage.Fixed)?.type)
        }
        val (stable, mutable) = template.fields.partition { it.stable }
        val fields = mutable.mapIndexed { slot, info ->
            field(info, if (info.guard) "$guardPropertyPrefix${info.argumentSlot}" else "f$slot")
        }
        val stableFields = stable.mapIndexed { slot, info -> field(info, "s$slot") }
        return classBytes(name, ClassStorage(template.owner, arguments, erased, fields, stableFields), open = template.open)
    }

    private fun classBytes(
        name: String, storage: ClassStorage, superclass: Superclass? = null, open: Boolean = false,
        message: JvmExceptionMessage? = null, signatureOnly: Boolean = false, virtualSlots: List<JvmVirtualSlot> = emptyList(),
        protocol: String? = null,
    ): ByteArray {
        val arguments = storage.arguments
        val fields = storage.fields
        val stableFields = storage.stableFields
        val erased = storage.erased
        val parent = superclass?.name ?: if (message == null) "java/lang/Object" else "java/lang/Exception"
        val passesMessage = superclass?.takesExceptionMessage ?: (message != null)
        val argumentTypes = arguments.map(Type::getType)
        var localCount = 1
        val argumentLocals = argumentTypes.map { type -> localCount.also { localCount += type.size } }
        require(localCount <= 255) { "shared JVM nominal constructor for '${storage.owner}' exceeds the JVM parameter limit" }
        val parameters = erased.values.toSortedSet()
        val parentSignature = superclass?.genericSignature
        val generics = parameters.takeIf { it.isNotEmpty() }
            ?.joinToString("", "<", ">${parentSignature ?: "L$parent;"}") { "P$it:Ljava/lang/Object;" } ?: parentSignature
        // Field spellings are semantic even when an edit leaves every JVM descriptor unchanged.
        val schema = ArtifactIdentity.build("v0.43 JVM nominal ABI v1 schema") {
            text(storage.owner)
            optionalText((message as? JvmExceptionMessage.Constant)?.value)
            if (message is JvmExceptionMessage.Argument) {
                text("constructor message argument")
                count(message.slot)
            }
            if (superclass != null || open) {
                text(parent)
                flag(open)
            }
            count(fields.size)
            for (field in fields) {
                text(field.spelling)
                text(field.descriptor)
            }
            if (stableFields.isNotEmpty()) {
                text("stable fields")
                count(stableFields.size)
                for (field in stableFields) {
                    text(field.spelling)
                    text(field.descriptor)
                    count(field.argumentSlot)
                }
            }
            if (signatureOnly) {
                text("provider-owned constructor")
                count(fields.size)
                for (field in fields) count(field.argumentSlot)
            }
        }.hex
        return ClassWriter(0).apply {
            val access = Opcodes.ACC_PUBLIC or Opcodes.ACC_SUPER or (if (open) 0 else Opcodes.ACC_FINAL)
            visit(Opcodes.V1_8, access, name, generics, parent, protocol?.let { arrayOf(it) })
            visitField(Opcodes.ACC_PRIVATE or Opcodes.ACC_STATIC or Opcodes.ACC_FINAL or Opcodes.ACC_SYNTHETIC,
                "lymSchema", "Ljava/lang/String;", null, schema).visitEnd()
            for (field in fields) {
                visitField(Opcodes.ACC_PUBLIC, field.property, field.descriptor, field.signature, null).visitEnd()
            }
            for (field in stableFields) {
                visitField(Opcodes.ACC_PUBLIC or Opcodes.ACC_FINAL, field.property, field.descriptor, field.signature, null).visitEnd()
            }
            val constructor = arguments.joinToString("", prefix = "(", postfix = ")V")
            val fieldSignatures = (stableFields + fields).filter { it.signature != null }.associate { it.argumentSlot to it.signature }
            val constructorSignature = if (erased.isEmpty() && fieldSignatures.isEmpty()) null else {
                arguments.indices.joinToString("", "(", ")V") { slot ->
                    erased[slot]?.let { "TP$it;" } ?: fieldSignatures[slot] ?: arguments[slot]
                }
            }
            visitMethod(Opcodes.ACC_PUBLIC, "<init>", constructor, constructorSignature, null).apply constructor@ {
                visitCode()
                if (signatureOnly) {
                    // This classfile is available to the host compiler only.
                    visitInsn(Opcodes.ACONST_NULL)
                    visitInsn(Opcodes.ATHROW)
                    visitMaxs(1, localCount)
                    visitEnd()
                    return@constructor
                }
                visitVarInsn(Opcodes.ALOAD, 0)
                if (passesMessage) {
                    when (val source = checkNotNull(message)) {
                        is JvmExceptionMessage.Constant -> visitLdcInsn(source.value)
                        is JvmExceptionMessage.Argument -> visitVarInsn(Opcodes.ALOAD, argumentLocals[source.slot])
                    }
                }
                val parentConstructor = if (passesMessage) "(Ljava/lang/String;)V" else "()V"
                visitMethodInsn(Opcodes.INVOKESPECIAL, parent, "<init>", parentConstructor, false)
                fun store(field: ClassField) {
                    visitVarInsn(Opcodes.ALOAD, 0)
                    val loadOpcode = argumentTypes[field.argumentSlot].getOpcode(Opcodes.ILOAD)
                    visitVarInsn(loadOpcode, argumentLocals[field.argumentSlot])
                    visitFieldInsn(Opcodes.PUTFIELD, name, field.property, field.descriptor)
                }
                fields.forEach(::store)
                stableFields.forEach(::store)
                visitInsn(Opcodes.RETURN)
                visitMaxs(maxOf(2, 1 + (argumentTypes.maxOfOrNull { it.size } ?: 0)), localCount)
                visitEnd()
            }
            for (method in virtualSlots) writeVirtualSignature(method)
            visitEnd()
        }.toByteArray()
    }

    private fun ClassWriter.writeVirtualSignature(method: JvmVirtualSlot) {
        val result = method.result?.parameterType()
        val methodDescriptor = method.parameters.joinToString("", "(", ")", transform = ::descriptor) +
            (result?.let(::descriptor) ?: "V")
        val genericSignature = (method.parameters.joinToString("", "(", ")") { signature(it, argument = false) } +
            (result?.let { signature(it, argument = false) } ?: "V")).takeUnless { it == methodDescriptor }
        val localCount = 1 + Type.getArgumentTypes(methodDescriptor).sumOf { it.size }
        require(localCount <= 255) { "JVM virtual slot '${method.slot}' exceeds the JVM parameter limit" }
        val access = Opcodes.ACC_PUBLIC or (if (method.open) 0 else Opcodes.ACC_FINAL)
        visitMethod(access, virtualSlotMethodName(method.slot), methodDescriptor, genericSignature, null).apply {
            visitCode()
            // Only the defining JAR supplies a runtime implementation.
            visitInsn(Opcodes.ACONST_NULL)
            visitInsn(Opcodes.ATHROW)
            visitMaxs(1, localCount)
            visitEnd()
        }
    }

}
