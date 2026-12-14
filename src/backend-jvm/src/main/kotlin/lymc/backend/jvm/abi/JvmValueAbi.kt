package lymc.backend.jvm.abi

import lymc.artifact.ArtifactIdentity
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmMethodSignature
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.JvmVariantField
import lymc.backend.jvm.ir.jvmDescriptor
import org.jetbrains.org.objectweb.asm.ClassWriter
import org.jetbrains.org.objectweb.asm.Opcodes

/** Shared JVM data and callable carriers are determined by checked target layouts. */
internal class JvmValueAbi private constructor(
    private val carriers: Map<JvmValueType, Carrier>, private val storedTypes: Set<JvmValueType>,
    private val nominalDescriptor: (JvmEffectType.Nominal) -> String,
) {
    private sealed interface Carrier {
        val name: String
        fun classes(): Map<String, ByteArray>
    }

    private data class Callable(override val name: String, val descriptor: String, val signature: String?) : Carrier {
        override fun classes(): Map<String, ByteArray> {
            val writer = ClassWriter(0).apply {
                visit(Opcodes.V1_8, Opcodes.ACC_PUBLIC or Opcodes.ACC_INTERFACE or Opcodes.ACC_ABSTRACT,
                    name, null, "java/lang/Object", null)
                visitMethod(Opcodes.ACC_PUBLIC or Opcodes.ACC_ABSTRACT, "invoke", descriptor, signature, null).visitEnd()
                visitEnd()
            }
            return mapOf("$name.class" to writer.toByteArray())
        }
    }

    private data class Product(override val name: String, val fields: List<String>) : Carrier {
        override fun classes(): Map<String, ByteArray> = productCarrier(name, fields)
    }

    private data class Variant(
        override val name: String, val identity: ArtifactIdentity, val constructors: List<String>, val cases: List<List<String?>>,
    ) : Carrier {
        override fun classes(): Map<String, ByteArray> = variantCarrier(name, identity, constructors, cases.map { fields ->
            fields.map { it ?: "L$name;" }
        })
    }

    private val classesByName by lazy {
        val unique = linkedMapOf<String, Carrier>()
        for (carrier in carriers.values) {
            val previous = unique.putIfAbsent(carrier.name, carrier)
            require(previous == null || previous == carrier) { "JVM carrier name collision at '${carrier.name}'" }
        }
        unique.mapValues { it.value.classes() }
    }

    val classes: Map<String, ByteArray> by lazy { classesFor(carriers.keys) }
    val storageClasses: Map<String, ByteArray> by lazy { classesFor(storedTypes) }

    private fun classesFor(types: Set<JvmValueType>): Map<String, ByteArray> = buildMap {
        for (name in types.map { carriers.getValue(it).name }.distinct().sorted()) {
            for ((file, bytes) in classesByName.getValue(name)) {
                require(put(file, bytes) == null) { "JVM carrier name collision at '$file'" }
            }
        }
    }

    fun className(type: JvmValueType): String? = carriers[type.carrierKey()]?.name?.replace('/', '.')

    fun variantCaseName(type: JvmValueType.Variant, tag: Int): String? =
        (carriers[type.carrierLayout] as? Variant)?.constructors?.get(tag)?.replace('/', '.')

    fun descriptor(signature: JvmMethodSignature): String =
        methodDescriptor(signature.parameters, signature.result, ::descriptor)

    fun descriptor(type: JvmValueType): String = valueDescriptor(type, nominalDescriptor) { carriers.getValue(it.carrierKey()).name }

    companion object {
        fun forProgram(program: JvmProgram): JvmValueAbi {
            val signature = requireNotNull(program.entry.valueSignature()) { "ordinary JVM ABI needs a value entry signature" }
            return forSignatures(listOf(signature) + program.externals)
        }

        fun forSignatures(
            signatures: List<JvmMethodSignature>, physicalSignatures: Iterable<JvmPhysicalMethodSignature> = emptyList(),
            storedTypes: Iterable<JvmValueType> = emptyList(),
            nominalDescriptor: (JvmEffectType.Nominal) -> String = { error("a nominal JVM callable needs an owning class") },
            nominalSignature: (JvmEffectType.Nominal, (JvmValueType) -> String) -> String = { type, _ -> nominalDescriptor(type) },
        ): JvmValueAbi {
            val carriers = linkedMapOf<JvmValueType, Carrier>()
            val describing = hashSetOf<JvmValueType>()
            val describedInstances = hashSetOf<JvmValueType.Variant>()
            fun add(logicalType: JvmValueType, includeCompanions: Boolean = true): String {
                fun dataDescriptor(data: JvmValueType) = valueDescriptor(data, nominalDescriptor, ::add)
                if (includeCompanions && logicalType is JvmValueType.Variant && describedInstances.add(logicalType)) {
                    // Closed payloads can cross an exported boundary inside an Object field.
                    for (constructor in logicalType.cases.allConstructors) for (field in constructor.fields) {
                        if (field is JvmVariantField.Stored && field.erasedByFamily && field.type is JvmValueType) {
                            dataDescriptor(field.type)
                        }
                    }
                }
                val type = logicalType.carrierKey()
                carriers[type]?.let { return it.name }
                require(describing.add(type)) { "recursive JVM callable or data carrier descriptor" }
                fun endpointDescriptor(endpoint: JvmResultType, generic: Boolean): String = when (endpoint) {
                    is JvmValueType -> dataDescriptor(endpoint)
                    is JvmEffectType.Nominal -> if (generic) nominalSignature(endpoint, ::dataDescriptor) else nominalDescriptor(endpoint)
                }
                val carrier = when (type) {
                    is JvmValueType.Callable -> {
                        val parameters = listOfNotNull(type.parameter)
                        val descriptor = methodDescriptor(parameters, type.result) { endpointDescriptor(it, generic = false) }
                        val signature = if (type.parameter is JvmEffectType.Nominal || type.result is JvmEffectType.Nominal) {
                            methodDescriptor(parameters, type.result) { endpointDescriptor(it, generic = true) }
                                .takeUnless { it == descriptor }
                        } else null
                        val parameter = type.parameter?.let { endpointDescriptor(it, generic = true) }
                        val result = if (type.result == JvmValueType.Unit) "V" else endpointDescriptor(type.result, generic = true)
                        Callable(callableClassName(parameter, result), descriptor, signature)
                    }
                    is JvmValueType.Product -> {
                        val descriptors = type.fields.map(::dataDescriptor)
                        Product(productClassName(descriptors), descriptors)
                    }
                    is JvmValueType.Variant -> {
                        val descriptors = type.constructors.map { constructor -> constructor.fields.map { field ->
                            when (field) {
                                is JvmVariantField.Stored -> dataDescriptor(field.storageType)
                                JvmVariantField.Self -> null
                                // All members have declaration-owned class names. Resolve the edge
                                // without traversing it before the enclosing carrier is registered.
                                is JvmVariantField.Peer -> "L${variantClassName(field.classifier, null)};"
                            }
                        } }
                        val digest = ArtifactIdentity.build("JVM variant ABI v2") {
                            text(type.classifier)
                            count(descriptors.size)
                            for ((constructor, fields) in type.constructors.zip(descriptors)) {
                                text(constructor.name)
                                count(fields.size)
                                fields.forEach(::optionalText)
                            }
                        }
                        val name = variantClassName(type.classifier, descriptors.takeIf { type.specialized })
                        val constructors = type.constructors.map { variantConstructorName(name, it.name) }
                        Variant(name, digest, constructors, descriptors)
                    }
                    else -> error("a native JVM value needs no generated carrier")
                }
                describing.remove(type)
                carriers[type] = carrier
                if (includeCompanions && type is JvmValueType.Variant) {
                    for (name in type.companions) add(type.peer(name), includeCompanions = false)
                }
                return carrier.name
            }

            fun retain(type: JvmValueType) { valueDescriptor(type, nominalDescriptor, ::add) }
            for (type in storedTypes) retain(type)
            val storage = carriers.keys.toSet()
            for (method in signatures) {
                method.parameters.forEach(::retain)
                retain(method.result)
            }
            for (method in physicalSignatures) {
                for (parameter in method.parameters) {
                    val type = (parameter as? JvmEffectType.Data)?.type ?: continue
                    retain(type)
                }
                (method.result as? JvmValueType)?.let(::retain)
            }
            return JvmValueAbi(carriers, storage, nominalDescriptor)
        }
    }
}

private fun JvmValueType.carrierKey(): JvmValueType = (this as? JvmValueType.Variant)?.carrierLayout ?: this

private fun <T : JvmResultType> methodDescriptor(
    parameters: List<T>, result: T, descriptor: (T) -> String,
): String {
    val arguments = parameters.joinToString("", prefix = "(", postfix = ")", transform = descriptor)
    return arguments + if (result == JvmValueType.Unit) "V" else descriptor(result)
}

private fun valueDescriptor(
    type: JvmValueType, nominalDescriptor: (JvmEffectType.Nominal) -> String, carrierName: (JvmValueType) -> String,
): String = when (type) {
    is JvmValueType.Scalar -> type.jvmDescriptor
    JvmValueType.Erased -> "Ljava/lang/Object;"
    JvmValueType.Unit -> "Lkotlin/Unit;"
    is JvmValueType.Array -> {
        var element: JvmResultType = type
        var rank = 0
        while (element is JvmValueType.Array) {
            rank++
            element = element.element
        }
        require(rank <= 255) { "shared JVM array exceeds the descriptor dimension limit" }
        "[".repeat(rank) + when (element) {
            is JvmEffectType.Nominal -> nominalDescriptor(element)
            is JvmValueType -> valueDescriptor(element, nominalDescriptor, carrierName)
        }
    }
    is JvmValueType.Callable, is JvmValueType.Product, is JvmValueType.Variant -> "L${carrierName(type)};"
}
