package lymc.backend.jvm.kotlin

import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmGroupedEntry
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.fitsJvmParameters
import lymc.backend.jvm.ir.resultType

internal class DirectCall(val method: JvmStaticMethod, val resultAdapter: JvmValueAdaptation? = null) {
    fun render(arguments: List<String>, values: KotlinValues, depth: Int = 0): String {
        val result = values.staticCall(method, arguments)
        return resultAdapter?.let { values.adapt(result, it, depth) } ?: result
    }
}

/**
 * A checked local expression worker returning consecutive lambdas does no work between
 * their applications. Keep its callable ABI for first-class uses, but give direct callers
 * a static entry whose parameters are the original p slots followed by retained v slots.
 */
internal class DirectApplications(groupedEntries: List<JvmGroupedEntry>) {
    private val grouped = groupedEntries.associateBy { it.factory.method }
    private val factories = mutableMapOf<JvmStaticMethod, JvmFunction>()
    private val reserved = mutableSetOf<JvmStaticMethod>()
    private val entries = linkedMapOf<Pair<JvmStaticMethod, Int>, DirectCall>()
    private val pending = ArrayDeque<Entry>()

    private class Entry(
        val method: JvmStaticMethod, val parameters: List<JvmResultType>, val locals: List<JvmResultType>,
        val result: JvmResultType, val body: JvmValue, val published: Boolean = false,
    )

    fun register(function: JvmFunction, expression: Boolean) {
        reserved.add(function.method)
        if (expression && function.nativeBridge == null && function.returnExpression is JvmValue.Lambda) {
            factories[function.method] = function
        }
    }

    /** A published grouped entry must skip only checked lambda constructors. In particular a
     * factory that changes state before returning a callback cannot satisfy this ABI. */
    fun publish(workers: Map<JvmStaticMethod, JvmFunction>) {
        for ((method, group) in grouped) {
            val factory = workers[method] ?: continue // Imported, its implementation is linked separately.
            check(reserved.add(group.direct.method))
            val parameters = factory.parameters.map { it.resultType() }
            val locals = group.direct.parameters.drop(parameters.size).map { it.resultType() }
            val result = checkNotNull(group.direct.result)
            val body = if (method in factories) {
                expressionBody(factory, group.steps)
            } else {
                forwardingBody(group, workers)
            }
            requireNotNull(body) { "cannot verify grouped JVM entry for '${factory.sourceName}'" }
            pending.add(Entry(group.direct.method, parameters, locals, result, body, published = true))
        }
    }

    private fun expressionBody(factory: JvmFunction, steps: Int): JvmValue? {
        var body = factory.returnExpression ?: return null
        var type = factory.result
        repeat(steps) {
            val lambda = body as? JvmValue.Lambda ?: return null
            if (lambda.type != type) return null
            type = lambda.type.result
            body = lambda.body
        }
        return body
    }

    private fun forwardingBody(group: JvmGroupedEntry, workers: Map<JvmStaticMethod, JvmFunction>): JvmValue? {
        var worker = workers.getValue(group.factory.method)
        var operands: List<JvmValue> = worker.parameters.indices.map { JvmValue.Parameter(it) }
        var result = group.factory.result
        var slot = 0
        for (steps in group.groups) {
            val type = result ?: return null
            val arguments = mutableListOf<JvmValue>()
            repeat(steps) {
                val stage = result as? JvmValueType.Callable ?: return null
                if (stage.parameter != null) arguments.add(JvmValue.Local(slot++))
                result = stage.result
            }
            val forwarder = worker.forwarder(type, steps, arguments.size) ?: return null
            val slots = forwarder.captures.map(operands::get) + arguments
            operands = forwarder.arguments.map { it?.let(slots::get) ?: JvmValue.UnitValue }
            worker = workers[forwarder.worker] ?: return null
        }
        return JvmValue.Call(worker.method, operands)
    }

    fun render(call: JvmValue.Invoke, values: KotlinValues, depth: Int): String? {
        if (factories.isEmpty() && grouped.isEmpty()) return null
        val applications = mutableListOf<JvmValue.Invoke>()
        var base: JvmValue = call
        while (base is JvmValue.Invoke) {
            applications.add(base)
            base = base.function
        }
        val adapted = base as? JvmValue.Adapt
        val factory = (adapted?.value ?: base) as? JvmValue.Call ?: return null
        val direct = resolve(factory.method, applications.asReversed(), adapted?.adaptation) ?: return null
        val arguments = factory.arguments + applications.asReversed().flatMap { it.arguments }
        return direct.render(arguments.map { values.render(it, depth) }, values, depth)
    }

    /** Passing an argument to an erased Object slot already performs the required widening.
     * Keep all other conversions on the original closure path, except the final result cast. */
    private fun JvmGroupedEntry.directCall(adapter: JvmValueAdaptation?): DirectCall? {
        var conversion = adapter
        var left = steps
        while (conversion != null && left > 0) {
            val stage = conversion as? JvmValueAdaptation.Callable ?: return null
            if (stage.sourceSteps != stage.destinationSteps || stage.sourceSteps > left) return null
            for (argument in stage.arguments) {
                if (argument.source == null || argument.source != argument.destination) return null
                val cast = argument.adapter ?: continue
                if (cast !is JvmValueAdaptation.ThroughObject || cast.to != JvmValueType.Erased) return null
            }
            left -= stage.sourceSteps
            conversion = stage.result
        }
        return DirectCall(direct.method, conversion)
    }

    fun resolve(
        base: JvmStaticMethod, applications: List<JvmValue.Invoke>, adapter: JvmValueAdaptation? = null,
    ): DirectCall? {
        val steps = applications.sumOf { it.steps }
        val published = grouped[base]
        if (published != null && steps == published.steps &&
            (adapter == null || adapter.from == published.factory.result) &&
            applications.first().type == (adapter?.to ?: published.factory.result) &&
            applications.sumOf { it.arguments.size } == published.direct.parameters.size - published.factory.parameters.size) {
            return published.directCall(adapter)
        }
        if (adapter != null) return null
        val factory = factories[base] ?: return null
        val key = base to steps
        return entries[key] ?: run {
            val signature = factory.valueSignature() ?: return null
            val body = expressionBody(factory, steps) ?: return null
            var result: JvmResultType = signature.result
            val locals = mutableListOf<JvmResultType>()
            for (application in applications) {
                if (application.type != result) return null
                val before = locals.size
                repeat(application.steps) {
                    val stage = result as? JvmValueType.Callable ?: return null
                    stage.parameter?.let(locals::add)
                    result = stage.result
                }
                check(locals.size - before == application.arguments.size)
            }
            if (!fitsJvmParameters(signature.parameters + locals)) return null
            var name = base.copy(methodName = "lymDirect${entries.size}")
            while (!reserved.add(name)) name = name.copy(methodName = name.methodName + "_")
            pending.add(Entry(name, signature.parameters, locals, result, body))
            DirectCall(name).also { entries[key] = it }
        }
    }

    fun writeMethods(output: StringBuilder, values: KotlinValues) {
        while (pending.isNotEmpty()) {
            val entry = pending.removeFirst()
            val parameters = entry.parameters.mapIndexed { i, t -> "p$i: ${values.typeName(t)}" } +
                entry.locals.mapIndexed { i, t -> "v$i: ${values.typeName(t)}" }
            output.appendLine("    @kotlin.jvm.JvmStatic")
            val visibility = if (entry.published) "public" else "private"
            output.appendLine("    $visibility fun `${entry.method.methodName}`(${parameters.joinToString()}): ${values.typeName(entry.result)} =")
            output.appendLine("        ${values.render(entry.body, entry.locals.size)}")
        }
    }
}
