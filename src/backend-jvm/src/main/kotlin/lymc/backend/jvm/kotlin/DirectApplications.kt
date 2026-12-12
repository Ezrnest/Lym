package lymc.backend.jvm.kotlin

import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType

/**
 * A checked local expression worker returning consecutive lambdas does no work between
 * their applications. Keep its callable ABI for first-class uses, but give direct callers
 * a static entry whose parameters are the original p slots followed by retained v slots.
 */
internal class DirectApplications {
    private val factories = mutableMapOf<JvmStaticMethod, JvmFunction>()
    private val reserved = mutableSetOf<JvmStaticMethod>()
    private val entries = linkedMapOf<Pair<JvmStaticMethod, Int>, JvmStaticMethod>()
    private val pending = ArrayDeque<Entry>()

    private class Entry(
        val method: JvmStaticMethod, val parameters: List<JvmResultType>, val locals: List<JvmResultType>,
        val result: JvmResultType, val body: JvmValue,
    )

    fun register(function: JvmFunction, expression: Boolean) {
        reserved.add(function.method)
        if (expression && function.nativeBridge == null && function.returnExpression is JvmValue.Lambda) {
            factories[function.method] = function
        }
    }

    fun render(call: JvmValue.Invoke, values: KotlinValues, depth: Int): String? {
        if (factories.isEmpty()) return null
        val applications = mutableListOf<JvmValue.Invoke>()
        var base: JvmValue = call
        while (base is JvmValue.Invoke) {
            applications.add(base)
            base = base.function
        }
        if (base !is JvmValue.Call) return null
        val method = resolve(base.method, applications.asReversed()) ?: return null
        val arguments = base.arguments + applications.asReversed().flatMap { it.arguments }
        return values.staticCall(method, arguments.map { values.render(it, depth) })
    }

    fun resolve(base: JvmStaticMethod, applications: List<JvmValue.Invoke>): JvmStaticMethod? {
        val factory = factories[base] ?: return null
        val key = base to applications.sumOf { it.steps }
        return entries[key] ?: run {
            val signature = factory.valueSignature() ?: return null
            var body = checkNotNull(factory.returnExpression)
            var result: JvmResultType = signature.result
            val locals = mutableListOf<JvmResultType>()
            for (application in applications) {
                if (application.type != result) return null
                val before = locals.size
                repeat(application.steps) {
                    val lambda = body as? JvmValue.Lambda ?: return null
                    if (lambda.type != result) return null
                    lambda.type.parameter?.let(locals::add)
                    result = lambda.type.result
                    body = lambda.body
                }
                check(locals.size - before == application.arguments.size)
            }
            // Longs and doubles occupy two JVM parameter slots.
            val width = (signature.parameters + locals).sumOf {
                if (it == JvmValueType.Scalar.INT64 || it == JvmValueType.Scalar.FLOAT64) 2L else 1L
            }
            if (width > 255) return null
            var name = base.copy(methodName = "lymDirect${entries.size}")
            while (!reserved.add(name)) name = name.copy(methodName = name.methodName + "_")
            pending.add(Entry(name, signature.parameters, locals, result, body))
            entries[key] = name
            name
        }
    }

    fun writeMethods(output: StringBuilder, values: KotlinValues) {
        while (pending.isNotEmpty()) {
            val entry = pending.removeFirst()
            val parameters = entry.parameters.mapIndexed { i, t -> "p$i: ${values.typeName(t)}" } +
                entry.locals.mapIndexed { i, t -> "v$i: ${values.typeName(t)}" }
            output.appendLine("    @kotlin.jvm.JvmStatic")
            output.appendLine("    private fun `${entry.method.methodName}`(${parameters.joinToString()}): ${values.typeName(entry.result)} =")
            output.appendLine("        ${values.render(entry.body, entry.locals.size)}")
        }
    }
}
