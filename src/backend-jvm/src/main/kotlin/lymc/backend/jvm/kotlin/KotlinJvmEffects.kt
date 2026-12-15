package lymc.backend.jvm.kotlin

import java.util.IdentityHashMap
import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.abi.JvmNominalAbi
import lymc.backend.jvm.abi.JvmNominalAbiSurface
import lymc.backend.jvm.abi.virtualSlotMethodName
import lymc.backend.jvm.ir.JvmCleanupCapture
import lymc.backend.jvm.ir.JvmCleanupFailureMode
import lymc.backend.jvm.ir.JvmCleanupResume
import lymc.backend.jvm.ir.JvmCleanupSuccessLayout
import lymc.backend.jvm.ir.JvmCleanupTag
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmEffectBinding
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectCase
import lymc.backend.jvm.ir.JvmEffectEdge
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmExceptionMessage
import lymc.backend.jvm.ir.JvmFieldSlot
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmMatchProjection
import lymc.backend.jvm.ir.JvmMatchSelector
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmNominalPlacement
import lymc.backend.jvm.ir.JvmParentConstructor
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.nominalBoundary
import lymc.backend.jvm.ir.nominalPropertyName
import lymc.backend.jvm.ir.resultType
import lymc.backend.jvm.ir.virtualSignature
import lymc.compiler.backend.writeBigIntegerSizeConversion

internal fun KotlinValues.nominalTypeName(
    type: JvmEffectType, layouts: List<JvmNominalLayout>, nominalAbi: JvmNominalAbi?,
): String = when (type) {
    is JvmEffectType.Data -> typeName(type.type)
    is JvmEffectType.Nominal -> {
        val layout = layouts[type.layout]
        val sharedName = layout.nativeException ?: nominalAbi?.className(type.layout)
        if (sharedName == null) {
            localType("Nominal${type.layout}")
        } else {
            val arguments = layout.typeArguments()
            val name = classReference(sharedName)
            if (arguments.isEmpty()) name else name + arguments.joinToString(prefix = "<", postfix = ">") {
                nominalTypeName(it, layouts, nominalAbi)
            }
        }
    }
}

private fun KotlinValues.nominalConstructor(
    slot: Int, layouts: List<JvmNominalLayout>, nominalAbi: JvmNominalAbi?, publicFields: Boolean,
): String {
    val layout = layouts[slot]
    require(layout.parentConstructor != JvmParentConstructor.Imported) {
        "imported JVM class '${layout.owner}' must use its provider's constructor"
    }
    fun typeName(type: JvmEffectType): String = nominalTypeName(type, layouts, nominalAbi)
    val message = layout.exceptionMessage
    val mutableByArgument = layout.mutableArguments.withIndex().associate { it.value to it.index }
    val stableByArgument = layout.stableFields.withIndex().associate { it.value.argumentSlot to it.index }
    val constructorNames = layout.constructorParameters.indices.map { argument ->
        val mutable = mutableByArgument[argument]
        val stable = stableByArgument[argument]
        when {
            mutable != null -> "var " to layouts.nominalPropertyName(slot, mutable, stable = false)
            stable != null -> "val " to layouts.nominalPropertyName(slot, stable, stable = true)
            message is JvmExceptionMessage.Argument && message.slot == argument -> "" to "exceptionMessage"
            else -> "" to "p$argument"
        }
    }
    val parameters = layout.constructorParameters.indices.map { index ->
        val binding = constructorNames[index]
        val storage = if (publicFields && binding.first.isNotEmpty()) "@kotlin.jvm.JvmField " else ""
        val fieldType = layout.erasedArguments[index]?.takeIf { layout.hasGenericSignature && publicFields }?.let { "P$it" }
            ?: typeName(layout.storageType(index))
        "$storage${binding.first}${binding.second}: $fieldType"
    }.joinToString()
    val parentMessage = when (message) {
        is JvmExceptionMessage.Constant -> message.value.kotlinLiteral()
        is JvmExceptionMessage.Argument -> "exceptionMessage"
        null -> null
    }
    val parent = layout.parent?.let { parentSlot ->
        val parentName = typeName(JvmEffectType.Nominal(parentSlot))
        if (layouts[parentSlot].referenceProtocol) return@let " : $parentName"
        val arguments = (layout.parentConstructor as? JvmParentConstructor.Local)?.arguments?.joinToString { argument ->
            if (argument is JvmValue.Parameter) constructorNames[argument.slot].second else render(argument)
        } ?: if (layouts[parentSlot].constructorTakesExceptionMessage) checkNotNull(parentMessage) else ""
        " : $parentName($arguments)"
    } ?: parentMessage?.let { " : java.lang.Exception($it)" }.orEmpty()
    return "($parameters)$parent"
}

/** Emit provider-owned classes in their defining compilation. */
internal fun renderNominalClassSources(
    nominalAbi: JvmNominalAbi, valueAbi: JvmValueAbi, target: JvmProgram, sharesCapacityError: Boolean = false,
    integers: KotlinIntegerConstants = KotlinIntegerConstants(),
): Map<String, String> = buildMap {
    for (signature in nominalAbi.ownedProviderClasses.values) {
        if (signature.surface == JvmNominalAbiSurface.REFERENCE) continue
        val slot = signature.layout
        val layout = nominalAbi.layouts[slot]
        val className = checkNotNull(nominalAbi.className(slot))
        val simpleName = className.substringAfterLast('.')
        val values = KotlinValues(className, valueAbi, nominalAbi.layouts, "${simpleName}\$Support", nominalAbi, integers = integers)
        val parentArguments = (layout.parentConstructor as? JvmParentConstructor.Local)?.arguments.orEmpty()
        val workers = layout.virtualSlots.map { target.localAt(checkNotNull(it.worker)) }
        put("LymNominal$slot.kt", buildString {
            val facade = "${simpleName}\$Kt"
            appendLine("@file:kotlin.jvm.JvmName(${facade.kotlinLiteral()})")
            val pkg = className.substringBeforeLast('.', "")
            if (pkg.isNotEmpty()) appendLine("package " + qualifiedName(pkg))
            val importOffset = length
            val capacityError = if (sharesCapacityError) "ExecutionCapacityError" else "`${simpleName}\$SupportCapacityError`"
            if (parentArguments.any(JvmValue::requiresSizeConversion) || workers.any(JvmFunction::requiresSizeConversion)) {
                if (sharesCapacityError) appendLine("import lymc.runtime.LymExecutionError as $capacityError")
                else appendLine("private class $capacityError(message: String) : Error(message)")
                writeBigIntegerSizeConversion(capacityError) { appendLine(it) }
            }
            writeNominalClass(target, slot, values, nominalAbi, "`$simpleName`", indent = "", publicFields = true)
            values.writeTypeDeclarations(this, capacityError)
            integers.writeDeclarations(className, this)
            insert(importOffset, values.rootImports())
        })
    }
}

private fun JvmProgram.checkSharedLayouts(nominalAbi: JvmNominalAbi?, exportsLibrary: Boolean) {
    val sharedLayouts = buildSet<Int> {
        for (external in externalSignatures) {
            addAll(nominalBoundary(external.parameters, external.result, external.exceptionLayout))
        }
        if (exportsLibrary) {
            for (index in roots) {
                val exported = localAt(index)
                addAll(nominalBoundary(exported.parameters, exported.result, exported.exceptionLayout))
            }
        }
    }
    for (slot in sharedLayouts) {
        require(nominalAbi?.className(slot) != null) {
            "JVM boundary needs a shared class for '${layouts[slot].owner}'"
        }
    }
}

internal fun StringBuilder.writeJvmMethods(
    target: JvmProgram, values: KotlinValues,
    nominalAbi: JvmNominalAbi?, publicEntries: Set<JvmStaticMethod>, exportsLibrary: Boolean,
    sharedHelpers: Set<JvmStaticMethod> = emptySet(),
    names: LibraryMethodNames? = null,
    hasExpressionWorker: (Int) -> Boolean,
) {
    fun typeName(type: JvmEffectType): String = values.nominalTypeName(type, target.layouts, nominalAbi)

    if (values.declaresCarriers) {
        target.checkSharedLayouts(nominalAbi, exportsLibrary)
        for ((slot, layout) in target.layouts.withIndex()) {
            if (layout.nativeException != null || nominalAbi?.className(slot) != null) continue
            writeNominalClass(target, slot, values, nominalAbi, "Nominal$slot", indent = "    ", publicFields = false)
        }
    }

    // Keep method and carrier declaration order stable for already published JVM receipts.
    val workers = mutableMapOf<JvmStaticMethod, JvmFunction>()
    val expressions = mutableListOf<JvmFunction>()
    val regions = mutableListOf<JvmFunction>()
    for ((index, function) in target.staticWorkers()) {
        val expression = hasExpressionWorker(index)
        workers[function.method] = function
        values.directApplications.register(function, expression)
        if (function.method.className != values.owner) continue
        if (expression) expressions.add(function) else regions.add(function)
    }
    values.directApplications.publish(workers)
    val cleanupTags = regions.cleanupTags()
    writeCleanupSupport(cleanupTags, "    ")
    fun writeMethod(function: JvmFunction, expression: Boolean) {
        val parameters = function.parameters.mapIndexed { slot, type -> "p$slot: ${typeName(type)}" }
        val visibility = when (function.method) {
            in publicEntries -> "public"
            in sharedHelpers -> "internal"
            else -> values.internalVisibility
        }
        val result = values.resultTypeName(function.result, target.layouts, nominalAbi)
        val signature = "fun `${function.method.methodName}`(${parameters.joinToString()}): $result"
        val bridge = function.nativeBridge
        val returned = if (expression && bridge == null) checkNotNull(function.returnExpression) else null
        val tailrec = returned?.canUseTailrec(function.method) == true
        if (visibility == "internal") appendLine("    @kotlin.jvm.JvmSynthetic")
        if (names != null) {
            names.write(this, function.method, function.sourceName, function.parameters.map { it.resultType() })
        } else if (visibility == "internal") {
            appendLine("    @kotlin.jvm.JvmName(${function.method.methodName.kotlinLiteral()})")
        }
        appendLine("    @kotlin.jvm.JvmStatic")
        if (bridge != null) {
            val caller = qualifiedName(function.method.className)
            val host = "lymc.launcher.JvmNativeHost.${bridge.result.hostMethod}"
            val binding = listOf(bridge.sha256, bridge.owner, bridge.method, bridge.descriptor).joinToString(", ", transform = String::kotlinLiteral)
            val operands = function.parameters.indices.joinToString(", ") { "p$it" }
            appendLine("    $visibility $signature =")
            appendLine("        $host($caller::class.java, $binding, arrayOf<kotlin.Any?>($operands))")
        } else if (returned != null && !tailrec) {
            appendLine("    $visibility $signature =")
            appendLine("        ${values.render(returned)}")
        } else {
            val modifier = if (tailrec) " tailrec" else ""
            appendLine("    $visibility$modifier $signature {")
            if (returned != null) appendLine("        ${values.render(returned, returning = true)}")
            else writeRegionBody(function, values, target.layouts, nominalAbi, cleanupTags, "        ", workers = workers)
            appendLine("    }")
        }
    }
    for (function in regions) writeMethod(function, expression = false)
    for (function in expressions) writeMethod(function, expression = true)
    values.directApplications.writeMethods(this, values, names)
}

private fun KotlinValues.resultTypeName(
    type: JvmResultType?, layouts: List<JvmNominalLayout>, nominalAbi: JvmNominalAbi?,
): String = when (type) {
    is JvmValueType -> typeName(type)
    is JvmEffectType.Nominal -> nominalTypeName(type, layouts, nominalAbi)
    null -> "kotlin.Unit"
}

private fun StringBuilder.writeNominalClass(
    target: JvmProgram, owner: Int, values: KotlinValues, nominalAbi: JvmNominalAbi?,
    name: String, indent: String, publicFields: Boolean,
) {
    val layout = target.layouts[owner]
    val visibility = if (publicFields) "public" else values.internalVisibility
    if (layout.referenceProtocol) {
        appendLine("$indent$visibility interface $name")
        return
    }
    val openness = if (layout.open) "open " else ""
    val constructor = values.nominalConstructor(owner, target.layouts, nominalAbi, publicFields)
    val generics = if (publicFields && layout.hasGenericSignature)
        layout.erasedArguments.values.toSortedSet().joinToString(", ", "<", ">") { "P$it : kotlin.Any" } else ""
    val declaration = "$indent$visibility ${openness}class $name$generics$constructor"
    if (layout.virtualSlots.isEmpty()) {
        appendLine(declaration)
        return
    }

    appendLine("$declaration {")
    val methods = layout.virtualSlots.map { slot -> slot to target.localAt(checkNotNull(slot.worker)) }
    val cleanupTags = methods.map { it.second }.cleanupTags()
    val memberIndent = "$indent    "
    val bodyIndent = "$memberIndent    "
    writeCleanupSupport(cleanupTags, memberIndent)
    for ((slot, function) in methods) {
        val modifiers = when {
            !slot.overrides -> "open "
            slot.open -> "override "
            else -> "final override "
        }
        val signature = target.layouts.virtualSignature(owner, slot.slot)
        val parameters = signature.parameters.mapIndexed { index, type ->
            val name = if (type == function.parameters[index + 1]) "p${index + 1}" else "arg${index + 1}"
            "$name: ${values.nominalTypeName(type, target.layouts, nominalAbi)}"
        }
        val result = values.resultTypeName(signature.result, target.layouts, nominalAbi)
        val method = virtualSlotMethodName(slot.slot)
        appendLine("${memberIndent}public ${modifiers}fun `$method`(${parameters.joinToString()}): $result {")
        val receiver = if (generics.isEmpty()) "this" else
            "(this as ${values.nominalTypeName(function.parameters.first(), target.layouts, nominalAbi)})"
        appendLine("${bodyIndent}val p0 = $receiver")
        for ((index, type) in signature.parameters.withIndex()) {
            if (type == function.parameters[index + 1]) continue
            val name = "arg${index + 1}"
            val actual = values.adaptVirtualOperand(name, type.resultType(), function.parameters[index + 1].resultType(), target.layouts)
            appendLine("${bodyIndent}val p${index + 1} = $actual")
        }
        if (slot.worker in target.directVirtualWorkers) {
            val call = values.staticCall(function.method, function.parameters.indices.map { "p$it" })
            appendLine("${bodyIndent}return $call")
        } else {
            writeRegionBody(function, values, target.layouts, nominalAbi, cleanupTags, bodyIndent)
        }
        appendLine("$memberIndent}")
    }
    appendLine("$indent}")
}

private fun KotlinValues.adaptVirtualOperand(value: String, from: JvmResultType, to: JvmResultType, layouts: List<JvmNominalLayout>): String {
    val conversion = JvmValueAdaptation.between(from, to, sameNominalCarrier = { left, right -> layouts[left.layout].owner == layouts[right.layout].owner })
    return conversion?.let { adapt(value, it) } ?: value
}

private fun List<JvmFunction>.cleanupTags(): Set<JvmCleanupTag> = asSequence().flatMap { it.blocks.asSequence() }
    .mapNotNull { it.terminator as? JvmEffectTerminator.Cleanup }
    .flatMap { cleanup -> cleanup.successfulCaptures.asSequence().mapNotNull(JvmCleanupCapture::tag) }
    .toSet()

private fun StringBuilder.writeCleanupSupport(cleanupTags: Set<JvmCleanupTag>, indent: String) {
    if (cleanupTags.isEmpty()) return
    appendLine("${indent}private sealed interface CleanupPending<out N, out R> {")
    if (JvmCleanupTag.Next in cleanupTags) appendLine("$indent    class Next<N>(val value: N) : CleanupPending<N, Nothing>")
    if (JvmCleanupTag.Return in cleanupTags) appendLine("$indent    class Return<R>(val value: R) : CleanupPending<Nothing, R>")
    if (JvmCleanupTag.Back in cleanupTags) appendLine("$indent    object Back : CleanupPending<Nothing, Nothing>")
    if (JvmCleanupTag.Exit in cleanupTags) appendLine("$indent    object Exit : CleanupPending<Nothing, Nothing>")
    appendLine("$indent}")
}

/** A checked method whose entire body is the construction of one forwarding closure. */
internal class ForwardingFactory(
    val captures: List<Int>, val worker: JvmStaticMethod, val arguments: List<Int?>,
)

private fun JvmFunction.singleReturnedBinding(): JvmValue? {
    if (nativeBridge != null || exceptionLayout != null) return null
    val block = blocks.singleOrNull() ?: return null
    val binding = block.instructions.singleOrNull() as? JvmEffectInstruction.Bind ?: return null
    val returned = (block.terminator as? JvmEffectTerminator.Return)?.value ?: return null
    if (returned != JvmValue.Local(binding.target)) return null
    return binding.value
}

internal fun JvmFunction.forwarder(type: JvmResultType, steps: Int, argumentsCount: Int): ForwardingFactory? {
    if (result != type) return null
    val binding = singleReturnedBinding() ?: return null
    val closure = binding as? JvmValue.CapturedClosure
    val captures = closure?.captures.orEmpty().map {
        (it as? JvmValue.Parameter)?.slot?.takeIf { slot -> slot in parameters.indices } ?: return null
    }
    var body = closure?.body ?: binding
    var signature: JvmResultType = type
    var arity = 0
    repeat(steps) {
        val lambda = body as? JvmValue.Lambda ?: return null
        if (lambda.type != signature) return null
        if (lambda.type.parameter != null) arity++
        signature = lambda.type.result
        body = lambda.body
    }
    if (arity != argumentsCount) return null
    val call = body as? JvmValue.Call ?: return null
    // Slots in the forwarding lambda are lexical. Do not confuse these with caller SSA slots.
    // The verified ABI can also contain erased arguments at fixed physical positions.
    val arguments = call.arguments.map { operand ->
        when (operand) {
            is JvmValue.Local -> operand.slot
            JvmValue.UnitValue -> null
            else -> return null
        }
    }
    if (arguments.filterNotNull() != (0 until captures.size + arity).toList()) return null
    return ForwardingFactory(captures, call.method, arguments)
}

private fun JvmEffectInstruction.application(): JvmValue.Invoke? = when (this) {
    is JvmEffectInstruction.Bind -> value as? JvmValue.Invoke
    is JvmEffectInstruction.Evaluate -> value as? JvmValue.Invoke
    else -> null
}

/** The next block emitted in this lexical scope. Arms, handlers and loop bodies each
 * start a separate scope. A jump (including a loop back edge) always ends the current one. */
private fun JvmEffectTerminator.continuation(): Int? = when (this) {
    is JvmEffectTerminator.Branch -> join
    is JvmEffectTerminator.Match -> join
    is JvmEffectTerminator.Handle -> join
    is JvmEffectTerminator.Cleanup -> successfulCaptures.firstNotNullOfOrNull { (it.resume as? JvmCleanupResume.Next)?.join }
    is JvmEffectTerminator.UpcastException -> body
    is JvmEffectTerminator.Loop -> exit
    is JvmEffectTerminator.Jump, is JvmEffectTerminator.MatchException, is JvmEffectTerminator.Raise,
    is JvmEffectTerminator.Return, JvmEffectTerminator.ReturnUnit, is JvmEffectTerminator.CleanupExit -> null
}

private class PendingApplication(
    val call: DirectCall, val captured: List<String>, val remaining: Int,
    val arguments: List<Int?>? = null,
)

/** Effect slots are defined once in the entire worker. A definition dominates every use,
 * including those in nested branches, loops and handlers. Only follow calls and aliases:
 * an extra use in any operand (including a control-flow edge) requires a real handle. */
private class RegionApplications(blocks: List<JvmEffectBlock>, private val uses: Map<Int, Int>) {
    val pending = mutableMapOf<Int, PendingApplication>()
    private val consumers = mutableMapOf<Int, MutableList<JvmEffectInstruction>>()

    init {
        for (block in blocks) for (instruction in block.instructions) {
            val value = instruction.application()?.function ?: (instruction as? JvmEffectInstruction.Bind)?.value
            val local = value as? JvmValue.Local ?: continue
            consumers.getOrPut(local.slot) { mutableListOf() }.add(instruction)
        }
    }

    /** At each depth all consumers must apply the same callable shape. Stop before a
     * value escapes or a declared group ends, even if the result is itself callable. */
    fun chain(target: Int, method: JvmStaticMethod, direct: DirectApplications): List<JvmValue.Invoke> {
        if (target !in consumers) return emptyList()
        val chain = mutableListOf<JvmValue.Invoke>()
        // Local effect forwarders are checked one worker at a time.
        var remaining = direct.factorySteps(method) ?: 1
        var slots = ArrayDeque<Int>().apply { add(target) }
        while (remaining > 0 && slots.isNotEmpty()) {
            val next = ArrayDeque<Int>()
            var sample: JvmValue.Invoke? = null
            var discarded = false
            while (slots.isNotEmpty()) {
                val slot = slots.removeFirst()
                val reads = consumers[slot].orEmpty()
                if (reads.size != (uses[slot] ?: 0)) return chain
                for (read in reads) {
                    val call = read.application()
                    if (call == null) {
                        slots.addLast((read as JvmEffectInstruction.Bind).target)
                        continue
                    }
                    if (sample == null) sample = call
                    else if (call.steps != sample.steps || call.arguments.size != sample.arguments.size || call.type != sample.type) {
                        return chain
                    }
                    if (read is JvmEffectInstruction.Bind) next.addLast(read.target) else discarded = true
                }
            }
            val call = sample ?: break
            chain.add(call)
            remaining -= call.steps
            if (discarded) break
            slots = next
        }
        return chain
    }
}

private fun StringBuilder.writeApplications(
    instructions: List<JvmEffectInstruction>, workers: Map<JvmStaticMethod, JvmFunction>,
    applications: RegionApplications, values: KotlinValues, indent: String, ordinary: (JvmEffectInstruction) -> Unit,
) {
    val pending = applications.pending
    fun retain(target: Int, arguments: List<String>): List<String> = arguments.mapIndexed { index, argument ->
        val local = "group${target}_$index"
        appendLine("${indent}val $local = $argument")
        local
    }

    fun save(target: Int?, method: JvmStaticMethod, adapter: JvmValueAdaptation? = null, arguments: () -> List<String>): Boolean {
        if (target == null) return false
        val chain = applications.chain(target, method, values.directApplications)
        val application = chain.firstOrNull() ?: return false
        val factory = if (adapter == null) workers[method]?.forwarder(
            application.type, application.steps, application.arguments.size,
        ) else null
        if (factory != null) {
            if (factory.worker !in workers) return false
            val saved = retain(target, arguments())
            pending[target] = PendingApplication(DirectCall(factory.worker), factory.captures.map(saved::get), 1, factory.arguments)
        } else {
            // A total function or an imported group can use a single entry for the entire chain.
            val direct = values.directApplications.resolve(method, chain, adapter) ?: return false
            pending[target] = PendingApplication(direct, retain(target, arguments()), chain.size)
        }
        return true
    }

    for (instruction in instructions) {
        if (instruction is JvmEffectInstruction.Call && instruction.exceptional == null &&
            save(instruction.target, instruction.method, instruction.resultAdapter) {
                instruction.arguments.map { values.render(it) }
            }) continue
        if (instruction is JvmEffectInstruction.Bind) {
            val alias = instruction.value as? JvmValue.Local
            val saved = alias?.let { pending[it.slot] }
            if (saved != null) {
                pending[instruction.target] = saved
                continue
            }
            val adapted = instruction.value as? JvmValue.Adapt
            val call = (adapted?.value ?: instruction.value) as? JvmValue.Call
            if (call != null && save(instruction.target, call.method, adapted?.adaptation) {
                    call.arguments.map { values.render(it) }
                }) continue
        }
        val invocation = instruction.application()
        val handle = invocation?.function as? JvmValue.Local
        val prior = handle?.let { pending[it.slot] }
        if (prior == null) {
            ordinary(instruction)
            continue
        }
        val arguments = checkNotNull(invocation).arguments.map { values.render(it) }
        val target = (instruction as? JvmEffectInstruction.Bind)?.target
        if (prior.remaining > 1) {
            checkNotNull(target)
            pending[target] = PendingApplication(prior.call, prior.captured + retain(target, arguments), prior.remaining - 1)
            continue
        }
        val slots = prior.captured + arguments
        val operands = prior.arguments?.map { it?.let(slots::get) ?: "kotlin.Unit" } ?: slots
        if (save(target, prior.call.method, prior.call.resultAdapter) { operands }) continue
        val binding = target?.let { "val v$it = " }.orEmpty()
        appendLine("$indent$binding${prior.call.render(operands, values)}")
    }
}

/** A boxed tabulation allocates its Object[] before calling the initializer and
 * never passes it to the initializer. Follow only direct returns in the same
 * generated class. A caller-owned array, an adapted result, an imported worker
 * or a call cycle does not establish a fresh Object[] of the required shape. */
private fun JvmValue.createsPrivateSlots(owner: String, workers: Map<JvmStaticMethod, JvmFunction>): Boolean {
    var expression = this
    val visited = mutableSetOf<JvmStaticMethod>()
    while (expression is JvmValue.Call) {
        val method = expression.method
        if (method.className != owner || !visited.add(method)) return false
        val producer = workers[method] ?: return false
        if (producer.nativeBridge != null) return false
        expression = producer.returnExpression ?: return false
    }
    return expression is JvmValue.Tabulate && expression.layout is JvmDataLayout.ErasedArray
}

private fun JvmValue.mutableSlotsInput(): JvmValue? {
    val copy = this as? JvmValue.CopyArray ?: return null
    if (copy.result !is JvmDataLayout.ErasedArray || !copy.result.mutable ||
        copy.source !is JvmDataLayout.ErasedArray || copy.source.mutable) return null
    return copy.receiver
}

/** A checked allocation can be a local instruction or the entire body of a
 * same-class constructor. Never discard an adapter, another argument or any
 * other operation in that body. */
private fun JvmEffectInstruction.allocationInput(
    owner: String, workers: Map<JvmStaticMethod, JvmFunction>,
): JvmValue.Local? = when (this) {
    is JvmEffectInstruction.Bind -> value.mutableSlotsInput() as? JvmValue.Local
    is JvmEffectInstruction.Call -> {
        val worker = workers[method]
        if (target != null && method.className == owner && exceptional == null && resultAdapter == null &&
            worker != null && worker.parameters.size == 1 &&
            worker.singleReturnedBinding()?.mutableSlotsInput() == JvmValue.Parameter(0))
            arguments.singleOrNull() as? JvmValue.Local
        else null
    }
    else -> null
}

/** Move a freshly computed, otherwise unobservable object array into a mutable
 * allocation. Require adjacency in one block so no loop can reuse the same
 * immutable input on another execution of the allocation. */
private fun JvmFunction.slotTransfers(
    uses: Map<Int, Int>, workers: Map<JvmStaticMethod, JvmFunction>,
): Map<JvmEffectInstruction, JvmValue.Local> {
    val moves = IdentityHashMap<JvmEffectInstruction, JvmValue.Local>()
    for (block in blocks) {
        for (index in 1 until block.instructions.size) {
            val allocation = block.instructions[index]
            val input = allocation.allocationInput(method.className, workers) ?: continue
            if (uses[input.slot] != 1) continue
            val producer = block.instructions[index - 1] as? JvmEffectInstruction.Bind ?: continue
            if (producer.target == input.slot && producer.value.createsPrivateSlots(method.className, workers)) {
                moves[allocation] = input
            }
        }
    }
    return moves
}

internal fun StringBuilder.writeRegionBody(
    function: JvmFunction, values: KotlinValues, layouts: List<JvmNominalLayout>, nominalAbi: JvmNominalAbi?,
    cleanupTags: Set<JvmCleanupTag>, bodyIndent: String, returnLabel: String? = null,
    workers: Map<JvmStaticMethod, JvmFunction> = emptyMap(),
) {
    fun typeName(type: JvmEffectType): String = values.nominalTypeName(type, layouts, nominalAbi)

    val blocks = function.blocks.associateBy { it.id }
    val localUses = buildMap<Int, Int> {
        for (operand in function.operands()) operand.anyValue {
            if (it is JvmValue.Local) put(it.slot, (get(it.slot) ?: 0) + 1)
            false
        }
    }
    val transfers = function.slotTransfers(localUses, workers)

    fun writeInstruction(instruction: JvmEffectInstruction, indent: String, prepareException: (JvmEffectEdge) -> Unit) {
        fun field(slot: JvmFieldSlot, receiver: JvmValue): String =
            "${values.render(receiver)}.${layouts.nominalPropertyName(slot.layout, slot.field, stable = false)}"
        fun readField(slot: JvmFieldSlot, access: String): String {
            val layout = layouts[slot.layout]
            if (layout.placement != JvmNominalPlacement.PROVIDER_STORAGE || nominalAbi?.className(slot.layout) == null ||
                layout.argumentSlotForField(slot.field) !in layout.erasedArguments) return access
            val type = layout.storageType(layout.argumentSlotForField(slot.field)).resultType()
            return if (type == JvmValueType.Erased) access else values.fromErased(access, type)
        }
        when (instruction) {
            is JvmEffectInstruction.Bind -> {
                val value = transfers[instruction] ?: instruction.value
                appendLine("${indent}val v${instruction.target} = ${values.render(value)}")
            }
            is JvmEffectInstruction.Evaluate -> appendLine("$indent${values.render(instruction.value)}")
            is JvmEffectInstruction.Allocate -> {
                val layout = layouts[instruction.layout]
                val arguments = instruction.arguments.mapIndexed { slot, value ->
                    values.storeField(layout, slot, values.render(value))
                }.joinToString()
                val type = typeName(JvmEffectType.Nominal(instruction.layout))
                appendLine("${indent}val v${instruction.target} = $type($arguments)")
            }
            is JvmEffectInstruction.Read -> {
                val layout = layouts[instruction.field.layout]
                val read = readField(instruction.field, field(instruction.field, instruction.receiver))
                val value = if (layout.placement == JvmNominalPlacement.IMPORTED_REFERENCE) read
                    else values.loadField(layout, layout.argumentSlotForField(instruction.field.field), read)
                appendLine("${indent}val v${instruction.target} = $value")
            }
            is JvmEffectInstruction.Write -> {
                val layout = layouts[instruction.field.layout]
                val value = values.storeField(layout, layout.argumentSlotForField(instruction.field.field), values.render(instruction.value))
                appendLine("$indent${field(instruction.field, instruction.receiver)} = $value")
            }
            is JvmEffectInstruction.ReadArrayField -> {
                val field = readField(instruction.field, field(instruction.field, instruction.receiver))
                val read = values.arrayRead(field, values.render(instruction.index), instruction.erasedLayout)
                appendLine("${indent}val v${instruction.target} = $read")
            }
            is JvmEffectInstruction.UpdateArrayField -> {
                val field = field(instruction.field, instruction.receiver)
                val update = renderArrayCopyUpdate(readField(instruction.field, field), values.render(instruction.index),
                    values.render(instruction.replacement), naturalIndex = false, erased = instruction.erasedLayout != null)
                appendLine("$indent$field = $update")
            }
            is JvmEffectInstruction.WriteIndexed -> {
                val write = values.indexedWrite(values.render(instruction.receiver), values.render(instruction.index),
                    values.render(instruction.value), instruction.layout)
                appendLine("$indent$write")
            }
            is JvmEffectInstruction.InvokeVirtual -> {
                val binding = instruction.target?.let { "val v$it = " }.orEmpty()
                val receiver = values.render(instruction.receiver)
                val method = virtualSlotMethodName(instruction.slot)
                val declared = layouts.virtualSignature(instruction.layout, instruction.slot)
                val selected = generateSequence(instruction.layout) { layouts[it].parent }.firstNotNullOf { owner ->
                    layouts[owner].virtualSlots.firstOrNull { it.slot == instruction.slot }
                }
                val arguments = instruction.arguments.mapIndexed { index, argument ->
                    values.adaptVirtualOperand(values.render(argument), selected.parameters[index].resultType(), declared.parameters[index].resultType(), layouts)
                }
                val invoked = "($receiver).`$method`(${arguments.joinToString()})"
                val result = if (instruction.target == null) invoked else
                    values.adaptVirtualOperand(invoked, checkNotNull(declared.result), checkNotNull(selected.result), layouts)
                appendLine("$indent$binding$result")
            }
            is JvmEffectInstruction.Call -> {
                instruction.exceptional?.let(prepareException)
                val binding = instruction.target?.let { "val v$it = " }.orEmpty()
                val invocation = transfers[instruction]?.let { values.render(it) }
                    ?: values.staticCall(instruction.method, instruction.arguments.map { values.render(it) })
                val result = instruction.resultAdapter?.let { values.adapt(invocation, it) } ?: invocation
                appendLine("$indent$binding$result")
            }
        }
    }

    fun joinBinding(id: Int): String =
        blocks.getValue(id).parameters.singleOrNull()?.let { "val v${it.slot}: ${typeName(it.type)} = " }.orEmpty()

    fun declareParameters(id: Int, indent: String) {
        for (parameter in blocks.getValue(id).parameters) {
            appendLine("${indent}var v${parameter.slot}: ${typeName(parameter.type)}")
        }
    }

    var assignment = 0
    fun writeAssignments(parameters: List<JvmEffectBinding>, arguments: List<String>, indent: String) {
        check(parameters.size == arguments.size) { "checked effect transfer changes the parameter count" }
        if (parameters.isEmpty()) return
        val transfer = assignment++
        // Read every operand before changing any carried slot, including permutations.
        for ((parameter, argument) in parameters.zip(arguments)) {
            appendLine("${indent}val edge${transfer}_${parameter.slot} = $argument")
        }
        for (parameter in parameters) {
            appendLine("${indent}v${parameter.slot} = edge${transfer}_${parameter.slot}")
        }
    }

    fun writeEdge(edge: JvmEffectEdge, indent: String) =
        writeAssignments(blocks.getValue(edge.target).parameters, edge.arguments.map(values::render), indent)

    fun declareStagedLocal(parameter: JvmEffectBinding, indent: String) {
        val type = typeName(parameter.type)
        val slot = "v${parameter.slot}"
        when (parameter.type) {
            JvmEffectType.Data(JvmValueType.Scalar.BOOLEAN) -> appendLine("${indent}var $slot: $type = false")
            JvmEffectType.Data(JvmValueType.Scalar.INT), JvmEffectType.Data(JvmValueType.Scalar.INT32) ->
                appendLine("${indent}var $slot: $type = 0")
            JvmEffectType.Data(JvmValueType.Scalar.INT64) -> appendLine("${indent}var $slot: $type = 0L")
            JvmEffectType.Data(JvmValueType.Scalar.FLOAT64) -> appendLine("${indent}var $slot: $type = 0.0")
            JvmEffectType.Data(JvmValueType.Scalar.UINT16) -> appendLine("${indent}var $slot: $type = '\\u0000'")
            else -> appendLine("${indent}lateinit var $slot: $type")
        }
    }

    class ExceptionRegion(val target: Int, val state: List<JvmEffectBinding>)

    fun writeExceptionState(handler: ExceptionRegion?, arguments: List<String>, indent: String) {
        if (handler == null) {
            check(arguments.isEmpty()) { "an escaping exception has no local state parameters" }
        } else writeAssignments(handler.state, arguments, indent)
    }

    fun writeExceptionEdge(edge: JvmEffectEdge, handler: ExceptionRegion?, indent: String) {
        check(edge.target == handler?.target) { "checked effect transfer targets another exception handler" }
        writeExceptionState(handler, edge.arguments.map(values::render), indent)
    }

    class LoopRegion(val header: Int, val exit: Int) {
        var reachesExit = false
    }

    class CaptureRegion(
        val label: String, val exits: List<JvmCleanupCapture>, val state: List<JvmEffectBinding>,
    ) {
        fun captureAt(port: Int): JvmCleanupCapture? = exits.firstOrNull { it.port == port }
    }

    fun writeCapture(region: CaptureRegion, port: Int, arguments: List<String>, indent: String) {
        val capture = checkNotNull(region.captureAt(port)) { "checked effect jump targets another cleanup capture" }
        val value = capture.payloadIndex?.let(arguments::get)?.let { operand ->
            if (region.state.isEmpty()) return@let operand
            val saved = "payload$port"
            appendLine("${indent}val $saved = $operand")
            saved
        } ?: "kotlin.Unit"
        writeAssignments(region.state, capture.stateIndices.map(arguments::get), indent)
        val pending = capture.tag?.let { tag ->
            val kind = "CleanupPending.${tag.name}"
            if (tag.carriesValue) "$kind($value)" else kind
        } ?: value
        appendLine("${indent}return@${region.label} $pending")
    }

    fun writeReturn(
        target: Int?, value: String, indent: String, capture: CaptureRegion?, state: List<String> = emptyList(),
    ) {
        if (target == null) {
            check(capture == null) { "checked effect return crosses an active cleanup" }
            val destination = returnLabel?.let { "@$it" }.orEmpty()
            appendLine("${indent}return$destination $value")
        } else {
            val saved = checkNotNull(capture?.captureAt(target))
            check(saved.resume is JvmCleanupResume.Return) { "checked cleanup resumes another function return" }
            // A Unit capture can still be the successful result of the pending typed catch.
            if (saved.payloadIndex == null) appendLine("$indent$value")
            val payload = listOfNotNull(value.takeIf { saved.payloadIndex != null })
            writeCapture(checkNotNull(capture), target, payload + state, indent)
        }
    }

    fun writeLoopTransfer(
        isBackEdge: Boolean, target: Int, arguments: List<String>, indent: String,
        loop: LoopRegion?, capture: CaptureRegion?,
    ) {
        val resume = capture?.captureAt(target)?.resume
        if (resume != null) {
            check(resume is JvmCleanupResume.Loop && resume.isBackEdge == isBackEdge) {
                "checked cleanup targets a different captured loop transfer"
            }
            writeCapture(checkNotNull(capture), target, arguments, indent)
            return
        }
        val active = checkNotNull(loop) { "checked effect jump targets another region" }
        check(target == if (isBackEdge) active.header else active.exit) { "checked cleanup resumes another loop" }
        writeAssignments(blocks.getValue(target).parameters, arguments, indent)
        if (!isBackEdge) active.reachesExit = true
        val transfer = if (isBackEdge) "continue" else "break"
        appendLine("$indent$transfer@loop${active.header}")
    }

    val applications = RegionApplications(function.blocks, localUses)

    fun writeRegion(
        first: Int, join: Int?, handler: ExceptionRegion?, indent: String, loop: LoopRegion? = null, capture: CaptureRegion? = null,
        assignedJoin: Int? = null,
    ) {
        val scope = generateSequence(blocks.getValue(first)) { it.terminator.continuation()?.let(blocks::getValue) }
        for (block in scope) {
            val next = block.terminator.continuation()
            writeApplications(block.instructions, workers, applications, values, indent) { instruction ->
                writeInstruction(instruction, indent) { writeExceptionEdge(it, handler, indent) }
            }
            when (val end = block.terminator) {
                is JvmEffectTerminator.Return -> {
                    writeReturn(null, values.render(end.value), indent, capture)
                    return
                }
                JvmEffectTerminator.ReturnUnit -> {
                    writeReturn(null, "kotlin.Unit", indent, capture)
                    return
                }
                is JvmEffectTerminator.Jump -> {
                    if (capture?.captureAt(end.target) != null) {
                        writeCapture(capture, end.target, end.arguments.map(values::render), indent)
                    } else if (end.target == join) {
                        if (end.target == assignedJoin || end.arguments.size > 1) writeEdge(end.edge, indent)
                        else end.arguments.singleOrNull()?.let { appendLine("$indent${values.render(it)}") }
                    } else {
                        writeLoopTransfer(end.target == loop?.header, end.target, end.arguments.map(values::render), indent, loop, capture)
                    }
                    return
                }
                is JvmEffectTerminator.Raise -> {
                    check(end.exceptional?.target == handler?.target) { "checked effect raise targets another handler" }
                    end.exceptional?.let { writeExceptionEdge(it, handler, indent) }
                    appendLine("${indent}throw ${values.render(end.value)}")
                    return
                }
                is JvmEffectTerminator.Branch -> {
                    if (next != null && blocks.getValue(next).parameters.size > 1) declareParameters(next, indent)
                    val binding = next?.let(::joinBinding).orEmpty()
                    appendLine("$indent${binding}if (${values.render(end.guard)}) {")
                    writeRegion(end.whenTrue, next ?: join, handler, "$indent    ", loop, capture, assignedJoin)
                    appendLine("$indent} else {")
                    writeRegion(end.whenFalse, next ?: join, handler, "$indent    ", loop, capture, assignedJoin)
                    appendLine("$indent}")
                }
                is JvmEffectTerminator.Match -> {
                    if (next != null && blocks.getValue(next).parameters.size > 1) declareParameters(next, indent)
                    val binding = next?.let(::joinBinding).orEmpty()
                    val subject = "matchSubject${block.id}"
                    appendLine("${indent}val $subject = ${values.render(end.subject)}")

                    fun writeArm(arm: JvmEffectCase, armIndent: String) {
                        for ((slot, projection) in arm.bindings) {
                            if (slot !in localUses) continue
                            val field = when (projection) {
                                JvmMatchProjection.Scalar.SUBJECT -> subject
                                JvmMatchProjection.Scalar.PREDECESSOR -> values.naturalPredecessor(subject)
                                JvmMatchProjection.Scalar.NEGATIVE_PREDECESSOR -> values.negateSuccessor(subject)
                                is JvmMatchProjection.RecordField -> values.recordField(end.layout as JvmDataLayout.Record, subject, projection.index)
                                is JvmMatchProjection.VariantField -> values.variantField(subject, projection)
                            }
                            appendLine("${armIndent}val v$slot = $field")
                        }
                        writeRegion(arm.target, next ?: join, handler, armIndent, loop, capture, assignedJoin)
                    }

                    when (val selector = end.cases.first().selector) {
                        is JvmMatchSelector.Scalar -> {
                            val guard = when (selector) {
                                JvmMatchSelector.Scalar.TRUE -> subject
                                JvmMatchSelector.Scalar.FALSE -> "!$subject"
                                JvmMatchSelector.Scalar.ZERO -> "$subject.signum() == 0"
                                JvmMatchSelector.Scalar.SUCCESSOR -> "$subject.signum() != 0"
                                JvmMatchSelector.Scalar.NON_NEGATIVE -> "$subject.signum() >= 0"
                                JvmMatchSelector.Scalar.NEGATIVE -> "$subject.signum() < 0"
                            }
                            appendLine("$indent${binding}if ($guard) {")
                            writeArm(end.cases[0], "$indent    ")
                            appendLine("$indent} else {")
                            writeArm(end.cases[1], "$indent    ")
                            appendLine("$indent}")
                        }
                        JvmMatchSelector.Record, is JvmMatchSelector.Tag -> {
                            appendLine("$indent${binding}when ($subject) {")
                            for (arm in end.cases) {
                                val pattern = when (val choice = arm.selector) {
                                    JvmMatchSelector.Record -> "else"
                                    is JvmMatchSelector.Tag -> values.variantCasePattern((end.layout as JvmDataLayout.Variant).type, choice.index)
                                    is JvmMatchSelector.Scalar -> error("expected a checked object case")
                                }
                                appendLine("$indent    $pattern -> {")
                                writeArm(arm, "$indent        ")
                                appendLine("$indent    }")
                            }
                            if (end.excluded.isNotEmpty()) {
                                appendLine("$indent    else -> kotlin.error(\"unreachable indexed constructor\")")
                            }
                            appendLine("$indent}")
                        }
                    }
                }
                is JvmEffectTerminator.Handle -> {
                    val caught = blocks.getValue(end.handler).parameters.first()
                    val recovery = ExceptionRegion(end.handler, blocks.getValue(end.handler).parameters.drop(1))
                    if (next != null && blocks.getValue(next).parameters.size > 1) declareParameters(next, indent)
                    // Native catch cannot read locals scoped to a throwing instruction.
                    for (parameter in recovery.state) declareStagedLocal(parameter, indent)
                    val binding = next?.let(::joinBinding).orEmpty()
                    appendLine("$indent${binding}try {")
                    writeRegion(end.protected, next ?: join, recovery, "$indent    ", loop, capture, assignedJoin)
                    appendLine("$indent} catch (v${caught.slot}: ${typeName(JvmEffectType.Nominal(end.exceptionLayout))}) {")
                    writeRegion(end.handler, next ?: join, handler, "$indent    ", loop, capture, assignedJoin)
                    appendLine("$indent}")
                }
                is JvmEffectTerminator.MatchException -> {
                    val narrowed = blocks.getValue(end.matched).parameters.single()
                    val subject = "matchedException${block.id}"
                    val targetType = typeName(JvmEffectType.Nominal(end.targetLayout))
                    val armIndent = "$indent    "
                    // Keep the tested reference stable even if the source slot is a staged local.
                    appendLine("${indent}val $subject = ${values.render(end.subject)}")
                    appendLine("${indent}if ($subject is $targetType) {")
                    appendLine("${armIndent}val v${narrowed.slot} = $subject")
                    writeRegion(end.matched, join, handler, armIndent, loop, capture, assignedJoin)
                    appendLine("$indent} else {")
                    writeRegion(end.unmatched, join, handler, armIndent, loop, capture, assignedJoin)
                    appendLine("$indent}")
                    return
                }
                is JvmEffectTerminator.UpcastException -> {
                    val binder = blocks.getValue(end.body).parameters.single()
                    val ancestor = typeName(JvmEffectType.Nominal(end.targetLayout))
                    appendLine("${indent}val v${binder.slot}: $ancestor = ${values.render(end.subject)}")
                }
                is JvmEffectTerminator.Cleanup -> {
                    val successful = end.successfulCaptures
                    val failure = end.failureCapture
                    val raiseResume = failure?.resume as? JvmCleanupResume.Raise
                    check(raiseResume == null || raiseResume.target == handler?.target) { "checked cleanup resumes at another handler" }
                    val state = blocks.getValue(end.cleanup).parameters
                    val entered = CaptureRegion("protected${block.id}", successful, state)
                    val savesValue = end.successLayout != JvmCleanupSuccessLayout.NONE
                    val usesTags = end.successLayout == JvmCleanupSuccessLayout.TAGGED
                    val catchPort = failure?.port
                    val caught = failure?.let { checkNotNull(it.payload) }
                    val failed = catchPort?.let { ExceptionRegion(it, state) }
                    val pending = "pending${block.id}"
                    if (!savesValue && caught == null) {
                        writeRegion(end.protected, null, null, indent, capture = entered)
                        return
                    }

                    fun captureType(exit: JvmCleanupCapture?): String = exit?.payload?.type?.let(::typeName) ?: "kotlin.Unit"
                    val savedType = when (end.successLayout) {
                        JvmCleanupSuccessLayout.NONE -> "kotlin.Unit"
                        JvmCleanupSuccessLayout.DIRECT -> captureType(successful.single())
                        JvmCleanupSuccessLayout.TAGGED -> {
                            val normal = successful.firstOrNull { it.tag == JvmCleanupTag.Next }
                            val returning = successful.firstOrNull { it.tag == JvmCleanupTag.Return }
                            "CleanupPending<${captureType(normal)}, ${captureType(returning)}>"
                        }
                    }

                    fun writeSavedValue(indent: String, prefix: String, suffix: String) {
                        appendLine("$indent${prefix}kotlin.run<$savedType> ${entered.label}@ {")
                        writeRegion(end.protected, null, failed, "$indent    ", capture = entered)
                        appendLine("$indent}$suffix")
                    }

                    if (caught == null) {
                        declareParameters(end.cleanup, indent)
                        writeSavedValue(indent, "val $pending = ", "")
                    } else {
                        for (parameter in state) declareStagedLocal(parameter, indent)
                        val caughtType = typeName(caught.type)
                        val pendingType = if (savesValue) "kotlin.Result<$savedType>" else caughtType
                        // Catch the Lym carrier while evaluating the protected region. The cleanup itself uses the outer edge.
                        appendLine("${indent}val $pending: $pendingType = try {")
                        if (savesValue) writeSavedValue("$indent    ", "kotlin.Result.success(", ")")
                        else writeRegion(end.protected, null, failed, "$indent    ", capture = entered)
                        appendLine("$indent} catch (v${caught.slot}: $caughtType) {")
                        val recovered = if (savesValue) "kotlin.Result.failure(v${caught.slot})" else "v${caught.slot}"
                        appendLine("$indent    $recovered")
                        appendLine("$indent}")
                    }

                    if (end.completed == null) {
                        writeRegion(end.cleanup, null, handler, indent, loop, capture)
                        return
                    }
                    val completed = blocks.getValue(end.completed)
                    if (state.isNotEmpty()) declareParameters(completed.id, indent)
                    appendLine("${indent}kotlin.run {")
                    writeRegion(end.cleanup, completed.id, handler, "$indent    ", loop, capture,
                        assignedJoin = completed.id.takeIf { state.isNotEmpty() })
                    appendLine("$indent}")
                    fun completedState(positions: List<Int>): List<String> = positions.map { "v${completed.parameters[it].slot}" }
                    val raiseState = completedState(raiseResume?.stateSlots.orEmpty())
                    if (!savesValue) {
                        if (end.failureMode == JvmCleanupFailureMode.RESTORE_STATE_AND_RETHROW) {
                            writeExceptionState(handler, raiseState, indent)
                        }
                        appendLine("${indent}throw $pending")
                        return
                    }
                    fun resumeNext(resume: JvmCleanupResume.Next, payload: String, indent: String) {
                        val target = checkNotNull(resume.join)
                        if (resume.stateSlots.isEmpty()) {
                            appendLine("$indent${joinBinding(target)}$payload")
                        } else {
                            val parameters = blocks.getValue(target).parameters
                            val retained = payload.takeIf { resume.takesSavedValue }
                            writeAssignments(parameters, listOfNotNull(retained) + completedState(resume.stateSlots), indent)
                        }
                    }

                    val result = when (end.failureMode) {
                        JvmCleanupFailureMode.NONE -> pending
                        JvmCleanupFailureMode.RETHROW -> {
                            // Resume the failure even if the successful destination drops its saved Unit result.
                            val restored = "restored${block.id}"
                            appendLine("${indent}val $restored = $pending.getOrThrow()")
                            restored
                        }
                        JvmCleanupFailureMode.RESTORE_STATE_AND_RETHROW -> {
                            // An outer catch receives the locals left by cleanup with the original exception.
                            val restored = "restored${block.id}"
                            appendLine("${indent}val $restored = $pending.getOrElse { error ->")
                            writeExceptionState(handler, raiseState, "$indent    ")
                            appendLine("$indent    throw error")
                            appendLine("$indent}")
                            restored
                        }
                    }
                    fun resumeSuccess(resume: JvmCleanupResume, payload: String?, indent: String) {
                        when (resume) {
                            is JvmCleanupResume.Next -> {
                                val value = checkNotNull(payload)
                                if (usesTags && state.isEmpty()) appendLine("$indent$value")
                                else resumeNext(resume, value, indent)
                            }
                            is JvmCleanupResume.Return -> writeReturn(resume.target, checkNotNull(payload), indent,
                                capture, completedState(resume.stateSlots))
                            is JvmCleanupResume.Loop -> {
                                // A single saved loop exit still has to rethrow a pending protected failure.
                                if (payload != null && caught != null) appendLine("$indent$payload")
                                writeLoopTransfer(resume.isBackEdge, resume.target, completedState(resume.stateSlots), indent, loop, capture)
                            }
                            is JvmCleanupResume.Raise -> error("a raised cleanup capture has no successful resume")
                        }
                    }

                    if (next != null && state.isNotEmpty()) declareParameters(next, indent)
                    if (usesTags) {
                        val saved = "saved${block.id}"
                        val subject = if (successful.any { it.tag?.carriesValue == true }) "val $saved = $result" else result
                        val binding = if (state.isEmpty()) next?.let(::joinBinding).orEmpty() else ""
                        appendLine("$indent${binding}when ($subject) {")
                        for (exit in successful) {
                            val tag = checkNotNull(exit.tag)
                            val kind = "CleanupPending.${tag.name}"
                            val match = if (tag.carriesValue) "is $kind" else kind
                            appendLine("$indent    $match -> {")
                            resumeSuccess(exit.resume, "$saved.value".takeIf { tag.carriesValue }, "$indent        ")
                            appendLine("$indent    }")
                        }
                        if (successful.size != cleanupTags.size) {
                            appendLine("$indent    else -> kotlin.error(\"invalid cleanup continuation\")")
                        }
                        appendLine("$indent}")
                    } else resumeSuccess(successful.single().resume, result, indent)
                }
                is JvmEffectTerminator.CleanupExit -> error("cleanup exit must belong to its checked region")
                is JvmEffectTerminator.Loop -> {
                    val header = end.enter.target
                    for ((parameter, argument) in blocks.getValue(header).parameters.zip(end.enter.arguments)) {
                        appendLine("${indent}var v${parameter.slot}: ${typeName(parameter.type)} = ${values.render(argument)}")
                    }
                    declareParameters(end.exit, indent)
                    val region = LoopRegion(header, end.exit)
                    appendLine("${indent}loop$header@ while (true) {")
                    writeRegion(header, null, handler, "$indent    ", region, capture)
                    appendLine("$indent}")
                    if (!region.reachesExit) return
                }
            }
        }
    }
    writeRegion(first = 0, join = null, handler = null, indent = bodyIndent)
}

internal fun JvmFunction.requiresSizeConversion(): Boolean = operands().any(JvmValue::requiresSizeConversion)

private fun JvmFunction.operands(): Sequence<JvmValue> = sequence {
    for (block in blocks) {
        for (instruction in block.instructions) {
            yieldAll(when (instruction) {
                is JvmEffectInstruction.Bind -> listOf(instruction.value)
                is JvmEffectInstruction.Evaluate -> listOf(instruction.value)
                is JvmEffectInstruction.Allocate -> instruction.arguments
                is JvmEffectInstruction.Read -> listOf(instruction.receiver)
                is JvmEffectInstruction.Write -> listOf(instruction.receiver, instruction.value)
                is JvmEffectInstruction.ReadArrayField -> listOf(instruction.receiver, instruction.index)
                is JvmEffectInstruction.UpdateArrayField -> listOf(instruction.receiver, instruction.index, instruction.replacement)
                is JvmEffectInstruction.WriteIndexed -> listOf(instruction.receiver, instruction.index, instruction.value)
                is JvmEffectInstruction.Call -> instruction.arguments + instruction.exceptional?.arguments.orEmpty()
                is JvmEffectInstruction.InvokeVirtual -> listOf(instruction.receiver) + instruction.arguments
            })
        }
        yieldAll(when (val end = block.terminator) {
            is JvmEffectTerminator.Return -> listOf(end.value)
            is JvmEffectTerminator.Branch -> listOf(end.guard)
            is JvmEffectTerminator.Match -> listOf(end.subject)
            is JvmEffectTerminator.MatchException -> listOf(end.subject)
            is JvmEffectTerminator.UpcastException -> listOf(end.subject)
            is JvmEffectTerminator.Jump -> end.arguments
            is JvmEffectTerminator.Loop -> end.enter.arguments
            is JvmEffectTerminator.Raise -> listOf(end.value) + end.exceptional?.arguments.orEmpty()
            is JvmEffectTerminator.Handle, is JvmEffectTerminator.Cleanup,
            is JvmEffectTerminator.CleanupExit, JvmEffectTerminator.ReturnUnit -> emptyList()
        })
    }
}
