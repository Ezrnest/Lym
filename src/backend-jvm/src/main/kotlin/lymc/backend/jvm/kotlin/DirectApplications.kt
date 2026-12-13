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
internal class DirectApplications(groupedEntries: List<JvmGroupedEntry>, private val owner: String) {
    private val grouped = groupedEntries.associateBy { it.factory.method }
    private val factories = mutableMapOf<JvmStaticMethod, JvmFunction>()
    private val reserved = mutableSetOf<JvmStaticMethod>()
    private val entries = linkedMapOf<Pair<JvmStaticMethod, Int>, DirectCall>()
    private val pending = ArrayDeque<Entry>()

    private class Entry(
        val method: JvmStaticMethod, val parameters: List<JvmResultType>, val locals: List<JvmResultType>,
        val result: JvmResultType, val body: JvmValue, val sourceName: String, val published: Boolean = false,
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
            if (method.className != owner) continue
            val factory = workers.getValue(method)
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
            pending.add(Entry(group.direct.method, parameters, locals, result, body, factory.sourceName, published = true))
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

    /** Bound specialization by the published groups or by the contiguous local
     * lambda constructors. Never infer extra stages from the result type alone. */
    fun factorySteps(method: JvmStaticMethod): Int? {
        grouped[method]?.let { return it.steps }
        var body = factories[method]?.returnExpression ?: return null
        var steps = 0
        while (body is JvmValue.Lambda) {
            steps++
            body = body.body
        }
        return steps
    }

    /** A lexical binding can be read as a value as well as being applied. Render the
     * body first to find out if it needs the original closure. The generated argument
     * bindings always precede the body, even if it takes a branch with no applications. */
    private class Prefix(
        val slot: Int, val factory: DirectCall, val stages: List<JvmValue.Invoke>, val captured: List<String>,
    ) {
        var needsValue = false
            private set

        fun reference(): String {
            needsValue = true
            return "v$slot"
        }
    }

    private var prefixes = mutableMapOf<Int, Prefix>()

    fun local(slot: Int): String = prefixes[slot]?.reference() ?: "v$slot"

    // A nested region has its own slot numbering and receives explicit arguments.
    fun <T> inRegion(block: () -> T): T {
        if (prefixes.isEmpty()) return block()
        val outer = prefixes
        prefixes = mutableMapOf()
        return try { block() } finally { prefixes = outer }
    }

    private class Application(
        val factory: DirectCall, val arguments: List<JvmValue>,
        val stages: List<JvmValue.Invoke>, val prior: Prefix?,
    ) {
        val chain = if (prior == null) stages else prior.stages + stages
    }

    private fun application(value: JvmValue): Application? {
        if (factories.isEmpty() && grouped.isEmpty()) return null
        val stages = mutableListOf<JvmValue.Invoke>()
        var base = value
        while (base is JvmValue.Invoke) {
            stages.add(base)
            base = base.function
        }
        stages.reverse()
        if (base is JvmValue.Local) {
            val prefix = prefixes[base.slot] ?: return null
            return Application(prefix.factory, emptyList(), stages, prefix)
        }
        val adapted = base as? JvmValue.Adapt
        val call = (adapted?.value ?: base) as? JvmValue.Call ?: return null
        return Application(DirectCall(call.method, adapted?.adaptation), call.arguments, stages, null)
    }

    fun render(call: JvmValue.Invoke, values: KotlinValues, depth: Int): String? {
        val applied = application(call) ?: return null
        val direct = resolve(applied.factory.method, applied.chain, applied.factory.resultAdapter) ?: return null
        val arguments = applied.arguments + applied.stages.flatMap { it.arguments }
        val operands = arguments.map { values.render(it, depth) }
        return direct.render(applied.prior?.let { it.captured + operands } ?: operands, values, depth)
    }

    fun renderBinding(binding: JvmValue.Let, values: KotlinValues, depth: Int, returning: Boolean): String? {
        val type = binding.type as? JvmValueType.Callable ?: return null
        val applied = application(binding.initializer) ?: return null
        val factory = applied.factory
        val limit = factorySteps(factory.method) ?: return null
        if (applied.chain.sumOf { it.steps } >= limit) return null
        if (factory.resultAdapter != null && grouped[factory.method]?.directCall(factory.resultAdapter) == null) return null

        val declarations = mutableListOf<String>()
        fun retain(operand: JvmValue): String {
            val name = "prefix${depth}_${declarations.size}"
            declarations.add("val $name = ${values.render(operand, depth)}")
            return name
        }
        val initial = applied.arguments.map(::retain)
        val later = applied.stages.map { it.arguments.map(::retain) }
        val prefix = Prefix(depth, factory, applied.chain, (applied.prior?.captured ?: initial) + later.flatten())
        check(prefixes.put(depth, prefix) == null)
        val body = try { values.render(binding.body, depth + 1, returning) } finally { prefixes.remove(depth) }
        if (prefix.needsValue) {
            // An escaping alias needs its original handle, including all earlier bindings.
            var value = applied.prior?.reference() ?: factory.render(initial, values, depth)
            for ((index, stage) in applied.stages.withIndex()) value = values.invoke(stage, value, later[index])
            declarations.add("val v$depth: ${values.typeName(type)} = $value")
        }
        declarations.add(body)
        return declarations.joinToString("; ")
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
            var name = JvmStaticMethod(owner, "lymDirect${entries.size}")
            while (!reserved.add(name)) name = name.copy(methodName = name.methodName + "_")
            pending.add(Entry(name, signature.parameters, locals, result, body, factory.sourceName))
            DirectCall(name).also { entries[key] = it }
        }
    }

    fun writeMethods(output: StringBuilder, values: KotlinValues, names: LibraryMethodNames?) {
        while (pending.isNotEmpty()) {
            val entry = pending.removeFirst()
            val parameters = entry.parameters.mapIndexed { i, t -> "p$i: ${values.typeName(t)}" } +
                entry.locals.mapIndexed { i, t -> "v$i: ${values.typeName(t)}" }
            names?.write(output, entry.method, entry.sourceName, entry.parameters + entry.locals)
            output.appendLine("    @kotlin.jvm.JvmStatic")
            val visibility = if (entry.published) "public" else "private"
            output.appendLine("    $visibility fun `${entry.method.methodName}`(${parameters.joinToString()}): ${values.typeName(entry.result)} =")
            output.appendLine("        ${values.render(entry.body, entry.locals.size)}")
        }
    }
}
