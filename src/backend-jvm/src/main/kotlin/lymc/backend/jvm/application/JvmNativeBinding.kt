package lymc.backend.jvm.application

import lymc.backend.jvm.ir.JvmNativeBridge
import lymc.backend.jvm.ir.JvmNativeScalar
import lymc.mir.MirCallConvention
import lymc.mir.MirDataType
import lymc.mir.MirResultType
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedMir
import lymc.translation.validation.CheckedNativeReference

/** A selected reference and the public static signatures found in its pinned host JAR. */
class JvmNativeBinding(
    val reference: CheckedNativeReference, val sha256: String, val owner: String, val method: String, descriptors: List<String>,
) {
    val descriptors: List<String> = java.util.List.copyOf(descriptors)
}

internal fun checkedNativeBridges(input: CheckedExecutableMir, bindings: List<JvmNativeBinding>): Map<Int, JvmNativeBridge> {
    if (bindings.isEmpty()) return emptyMap()
    val selected = bindings.associateBy { it.reference.name }
    require(selected.size == bindings.size) { "a target needs at most one native binding per reference" }
    val bridges = selected.mapValues { (name, binding) ->
        fun scalar(type: MirResultType): JvmNativeScalar {
            val data = type as? MirDataType
            return JvmNativeScalar.entries.singleOrNull { it.source.classifier == data?.classifier }
                ?: throw IllegalArgumentException("native JVM binding for '$name' needs Nat, Int, Bool or String values")
        }
        val bridge = JvmNativeBridge(binding.owner, binding.method, binding.sha256,
            binding.reference.parameters.map(::scalar), scalar(binding.reference.result))
        require(binding.descriptors.count { it == bridge.descriptor } == 1) {
            "native JVM entry '${binding.owner}#${binding.method}' has no unique descriptor ${bridge.descriptor} for '$name'"
        }
        bridge
    }
    val bodies = when (input) {
        is CheckedMir -> input.bodies
        is CheckedEffectMir -> input.pureBodies
    }
    return buildMap {
        for ((index, worker) in input.program.functions.withIndex()) {
            val binding = selected[worker.name] ?: continue
            require(worker.convention == MirCallConvention.ORDINARY &&
                bodies?.matchesNativeReference(index, binding.reference) == true) {
                "native JVM binding does not select the installed declaration of '${worker.name}'"
            }
            put(index, bridges.getValue(worker.name))
        }
    }
}
