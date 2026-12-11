package lymc.erasure

import lymc.installation.RuntimeDataType
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirValue
import lymc.translation.toMirType

/** Lower a checked constructor's already retained, ordered runtime fields. */
internal fun lowerConstruction(
    type: RuntimeDataType, constructor: MirConstructor, fields: List<MirValue>, layout: MirDataType = type.toMirType(),
): MirValue.Operation {
    val array = type.array
    return when {
        type.record != null -> MirValue.ConstructRecord(layout, fields)
        array == null -> MirValue.Constructor(layout, constructor, fields)
        constructor.name == array.empty.value -> MirValue.EmptyArray(layout)
        constructor.name == array.cons.value -> MirValue.PrependArray(layout, fields[0], fields[1])
        else -> error("erasure received an unknown array constructor")
    }
}
