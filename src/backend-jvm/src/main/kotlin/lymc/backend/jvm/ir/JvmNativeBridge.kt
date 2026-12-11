package lymc.backend.jvm.ir

import lymc.mir.MirBuiltinScalars
import lymc.mir.MirDataType

internal enum class JvmNativeScalar(val source: MirDataType, val hostMethod: String) {
    NAT(MirBuiltinScalars.naturalType, "nat"),
    INT(MirBuiltinScalars.integerType, "integer"),
    TEXT(MirBuiltinScalars.textType, "text"),
    BOOL(MirBuiltinScalars.booleanType, "bool");

    val carrier: JvmValueType.Scalar get() = canonicalJvmScalarLayouts.getValue(source).type as JvmValueType.Scalar
}

/** A local worker whose execution is explicitly assigned to a pinned host method by this target. */
internal class JvmNativeBridge(
    val owner: String, val method: String, val sha256: String, parameters: List<JvmNativeScalar>, val result: JvmNativeScalar,
) {
    val parameters: List<JvmNativeScalar> = java.util.List.copyOf(parameters)
    val descriptor: String = this.parameters.joinToString("", prefix = "(", postfix = ")") {
        it.carrier.jvmDescriptor
    } + result.carrier.jvmDescriptor

    fun requireSignature(signature: JvmPhysicalMethodSignature, source: String) {
        require(signature.parameters == parameters.map { JvmEffectType.Data(it.carrier) } &&
            signature.result == result.carrier && signature.exceptionLayout == null) {
            "native JVM binding changes the physical signature of '$source'"
        }
    }
}
