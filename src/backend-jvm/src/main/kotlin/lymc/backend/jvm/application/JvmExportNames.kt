package lymc.backend.jvm.application

import lymc.backend.jvm.abi.jvmClassName
import lymc.backend.jvm.abi.jvmMethodStem
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValueType

internal fun libraryFunctionOwner(symbol: String, member: Boolean = false): String {
    val qualifier = symbol.substringBeforeLast('.', "")
    val pkg = if (member) qualifier.substringBeforeLast('.', "") else qualifier
    return if (pkg.isEmpty()) "\$Fns" else jvmClassName(pkg) + ".\$Fns"
}

/** Unambiguous references in the Kotlin emitter. No host overload resolution is involved in
 * choosing a Lym declaration. The physical names (including real JVM overloads) use @JvmName. */
internal fun kotlinLibraryMethods(
    symbols: Collection<String>, members: Set<String> = emptySet(),
): Map<String, JvmStaticMethod> = buildMap {
    val families = symbols.groupBy { libraryFunctionOwner(it, it in members) to jvmMethodStem(it) }
    for ((key, group) in families) {
        val (owner, stem) = key
        for ((index, symbol) in group.sorted().withIndex()) {
            val name = if (group.size == 1) stem else "$stem\$o$index"
            put(symbol, JvmStaticMethod(owner, name))
        }
    }
}

/** Short type names for distinctions lost in JVM parameter descriptors. */
internal fun parameterHint(parameters: List<JvmEffectType>): String = parameters.mapNotNull {
    when ((it as? JvmEffectType.Data)?.type) {
        JvmValueType.Scalar.BIG_INTEGER -> "Nat"
        JvmValueType.Scalar.SIGNED_BIG_INTEGER -> "Int"
        JvmValueType.Scalar.INT -> "Size"
        JvmValueType.Scalar.INT32 -> "Int32"
        else -> null
    }
}.joinToString("\$").takeIf { it.length <= 12 }.orEmpty()

internal data class ExportMethod(val symbol: String, val direct: Boolean)

/** Resolve conflicts in one owner and one erased parameter list. A factory yields its base name to
 * a full application. Ties are numbered in canonical declaration order, never in source order. */
internal fun exportNames(exports: Collection<Map<String, String>>): Map<ExportMethod, String> {
    data class Candidate(val key: ExportMethod, val owner: String, val parameters: String, val prefix: Boolean, val hint: String) {
        val stem = jvmMethodStem(key.symbol)
    }
    val candidates = exports.flatMap { fields ->
        val symbol = fields.getValue("symbol")
        val owner = fields.getValue("owner")
        val grouped = "directDescriptor" in fields
        buildList {
            add(Candidate(ExportMethod(symbol, false), owner, fields.getValue("descriptor").substringBefore(')'),
                grouped, fields.getValue("hint")))
            if (grouped) add(Candidate(ExportMethod(symbol, true), owner, fields.getValue("directDescriptor").substringBefore(')'),
                false, fields.getValue("directHint")))
        }
    }
    return buildMap {
        for ((_, group) in candidates.groupBy { Triple(it.owner, it.stem, it.parameters) }) {
            val primary = group.singleOrNull() ?: group.singleOrNull { !it.prefix }
            val hints = group.groupingBy { if (it.prefix) "p" else it.hint }.eachCount()
            var ordinal = 0
            for (method in group.sortedWith(compareBy({ it.key.symbol }, { it.key.direct }))) {
                val suffix = if (method.prefix) "p" else method.hint
                val name = when {
                    method == primary -> method.stem
                    suffix.isNotEmpty() && hints[suffix] == 1 -> "${method.stem}\$$suffix"
                    else -> "${method.stem}\$${++ordinal}"
                }
                put(method.key, name)
            }
        }
    }
}
