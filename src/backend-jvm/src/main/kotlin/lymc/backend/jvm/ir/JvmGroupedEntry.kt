package lymc.backend.jvm.ir

/** Internal Kotlin spelling for the direct entry. The ordinary entry remains callable at any prefix. */
internal fun JvmStaticMethod.groupedMethod() = copy(methodName = methodName + "\$d")

/** The declared group boundaries determine exactly how many returned arrows a caller can consume.
 * An arbitrary function-valued result carries no promise about effects between applications. */
internal class JvmGroupedEntry private constructor(
    val factory: JvmPhysicalMethodSignature,
    val groups: List<Int>,
    val direct: JvmPhysicalMethodSignature,
) {
    val steps = groups.sum()

    companion object {
        fun from(factory: JvmPhysicalMethodSignature, widths: List<Int>?): JvmGroupedEntry? {
            if (widths == null || widths.size < 2 || factory.exceptionLayout != null) return null
            val groups = widths.drop(1).map { it.coerceAtLeast(1) }
            val parameters = factory.parameters.toMutableList()
            var result = factory.result
            for (group in groups) repeat(group) {
                val stage = result as? JvmValueType.Callable ?: return null
                stage.parameter?.let { parameters.add(it.parameterType()) }
                result = stage.result
            }
            if (!fitsJvmParameters(parameters.map { it.resultType() })) return null
            val direct = JvmPhysicalMethodSignature(factory.method.groupedMethod(), parameters, result, null)
            return JvmGroupedEntry(factory, groups, direct)
        }
    }
}

/** Long and double parameters occupy two JVM slots. */
internal fun fitsJvmParameters(parameters: List<JvmResultType>): Boolean = parameters.sumOf {
    if (it == JvmValueType.Scalar.INT64 || it == JvmValueType.Scalar.FLOAT64) 2L else 1L
} <= 255
