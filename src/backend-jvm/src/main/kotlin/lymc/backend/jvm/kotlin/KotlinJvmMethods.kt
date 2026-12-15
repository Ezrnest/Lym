package lymc.backend.jvm.kotlin

import java.math.BigInteger
import java.util.Base64
import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmCommandScalar
import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.abi.jvmMethodStem
import lymc.backend.jvm.abi.JvmNominalAbi
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmParentConstructor
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmGroupedEntry
import lymc.backend.jvm.ir.JvmMatchProjection
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.resultType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueAdaptation
import lymc.backend.jvm.ir.applicationStages
import lymc.backend.jvm.ir.fieldStorageAdapter
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.nominalPropertyName
import lymc.backend.jvm.ir.JvmVariantField
import lymc.backend.jvm.ir.fieldProjection
import lymc.backend.jvm.ir.float64TruncatedIntLayout
import lymc.backend.jvm.validation.CheckedJvmExecutable
import lymc.backend.jvm.validation.CheckedJvmCommandLine
import lymc.backend.jvm.validation.isOrdinaryWorker
import lymc.intrinsic.BuiltinIntrinsic
import lymc.intrinsic.FixedWidthInteger
import lymc.intrinsic.FixedWidthIntrinsic
import lymc.intrinsic.ScalarOpcode
import lymc.compiler.backend.sizeAddition
import lymc.compiler.backend.writeBigIntegerSizeConversion
import lymc.compiler.backend.writeSizeAddition

/** Each package owns its actual exported methods. A private layout used by several
 * packages is declared once, in the first owner, after collecting uses in the other files. */
internal fun renderKotlinLibrary(
    checked: CheckedJvmExecutable, valueAbi: JvmValueAbi, nominalAbi: JvmNominalAbi,
    groupedEntries: List<JvmGroupedEntry>, exportedNames: Map<JvmStaticMethod, String>,
    integers: KotlinIntegerConstants,
): Map<String, String> {
    val owners = checked.target.staticWorkers().map { it.second.method.className }.distinct().toList()
    if (owners.isEmpty()) return emptyMap()
    val shared = if (owners.size > 1) LocalCarriers(owners.first()) else null
    val convertsSize = checked.target.requiresSizeConversion(nominalAbi)
    val namesByOwner = mutableMapOf<String, MutableMap<JvmStaticMethod, String>>()
    for ((method, name) in exportedNames) namesByOwner.getOrPut(method.className) { mutableMapOf() }[method] = name
    return buildMap {
        for ((index, owner) in owners.withIndex().reversed()) {
            put("LymLibrary$index.kt", renderKotlin(checked, valueAbi, sharesCapacityError = true,
                nominalAbi = nominalAbi, groupedEntries = groupedEntries, exportedNames = namesByOwner[owner].orEmpty(),
                packageOwner = owner, shared = shared, convertsSize = convertsSize, integers = integers))
        }
    }
}

private fun JvmProgram.requiresSizeConversion(nominalAbi: JvmNominalAbi?): Boolean =
    functions.any(JvmFunction::requiresSizeConversion) || layouts.withIndex().any { (slot, layout) ->
        nominalAbi?.className(slot) == null &&
            (layout.parentConstructor as? JvmParentConstructor.Local)?.arguments.orEmpty().any(JvmValue::requiresSizeConversion)
    }

internal fun renderKotlin(
    checked: CheckedJvmExecutable,
    valueAbi: JvmValueAbi,
    sharesCapacityError: Boolean = false,
    commandLine: CheckedJvmCommandLine? = null,
    nominalAbi: JvmNominalAbi? = null,
    exportRoots: Boolean = commandLine == null,
    displayedResult: JvmCommandResult? = null,
    groupedEntries: List<JvmGroupedEntry> = emptyList(),
    exportedNames: Map<JvmStaticMethod, String> = emptyMap(),
    packageOwner: String? = null, shared: LocalCarriers? = null,
    convertsSize: Boolean = checked.target.requiresSizeConversion(nominalAbi),
    integers: KotlinIntegerConstants = KotlinIntegerConstants(),
): String = buildString {
    require(commandLine == null || commandLine.entry === checked) { "JVM result encoding belongs to another entry" }
    val target = checked.target
    val owner = packageOwner ?: target.roots.firstOrNull()?.let { target.localAt(it).method.className }
        ?: target.staticWorkers().first().second.method.className
    val className = owner.substringAfterLast('.')
    val pkg = owner.substringBeforeLast('.', "")
    if (pkg.isNotEmpty()) appendLine("package " + qualifiedName(pkg))
    if (sharesCapacityError && (convertsSize || commandLine != null || target.roots.any(checked::isOrdinaryWorker))) {
        appendLine("import lymc.runtime.LymExecutionError as ExecutionCapacityError")
    }
    val importOffset = length
    appendLine("public object `$className` {")
    if (convertsSize) writeSizeConversion(sharesCapacityError)
    val values = KotlinValues(owner, valueAbi, target.layouts, nominalAbi = nominalAbi, groupedEntries = groupedEntries,
        shared = shared, integers = integers)
    val publicEntries = if (exportRoots) (target.roots + target.superExports).mapTo(mutableSetOf()) {
        target.localAt(it).method
    } else emptySet()
    val names = if (exportedNames.isEmpty()) null else LibraryMethodNames(values, target, groupedEntries, exportedNames)
    writeJvmMethods(target, values, nominalAbi, publicEntries, exportsLibrary = exportRoots, names = names,
        sharedHelpers = nominalAbi?.implementationMethods.orEmpty(), hasExpressionWorker = { index ->
            checked.isOrdinaryWorker(index) && target.localAt(index).let { it.returnExpression != null || it.nativeBridge != null }
        })
    val display = commandLine?.result ?: displayedResult
    if (display != null) {
        val resultType = target.entry.result?.let(values::typeName) ?: "kotlin.Unit"
        writeJvmResultFormatter(display, resultType, values)
    }
    if (commandLine != null) writeCommandLineEntry(
        commandLine.arguments, target.entry.method, convertsSize || sharesCapacityError, values::typeName, values::constructVariant,
    )
    values.writeTypeDeclarations(this)
    appendLine("}")
    integers.writeDeclarations(owner, this)
    insert(importOffset, values.rootImports())
}

/** Kotlin calls retain unambiguous source names. The JVM can share a name across all
 * specialization workers whose erased parameter lists differ, including direct entries. */
internal class LibraryMethodNames(
    private val values: KotlinValues, target: JvmProgram, groups: List<JvmGroupedEntry>,
    private val exports: Map<JvmStaticMethod, String>,
) {
    private val occupied = mutableMapOf<List<String>, MutableSet<String>>()

    init {
        fun reserve(method: JvmStaticMethod, parameters: List<JvmEffectType>) {
            val name = exports.getValue(method)
            require(names(parameters.map { it.resultType() }).add(name)) { "duplicate JVM library entry '$name'" }
        }
        for (root in target.roots) {
            val worker = target.localAt(root)
            if (worker.method in exports) reserve(worker.method, worker.parameters)
        }
        for (group in groups) if (group.factory.method in exports) reserve(group.direct.method, group.direct.parameters)
    }

    private fun erased(type: JvmResultType): String = when (type) {
        is JvmValueType.Array -> "[" + erased(type.element)
        is JvmEffectType.Nominal -> values.typeName(type).substringBefore('<')
        else -> values.typeName(type)
    }

    private fun names(parameters: List<JvmResultType>): MutableSet<String> =
        occupied.getOrPut(parameters.map(::erased)) { mutableSetOf() }

    fun write(output: StringBuilder, method: JvmStaticMethod, source: String, parameters: List<JvmResultType>) {
        val name = exports[method] ?: run {
            val stem = jvmMethodStem(source)
            val reserved = names(parameters)
            var candidate = stem
            var ordinal = 0
            while (!reserved.add(candidate)) candidate = "${stem}\$${ordinal++}"
            candidate
        }
        output.appendLine("    @kotlin.jvm.JvmName(${name.kotlinLiteral()})")
    }
}

internal fun JvmValue.requiresSizeConversion(): Boolean =
    anyValue { it is JvmValue.SizeFromNatural || it is JvmValue.UpdateArray ||
        (it is JvmValue.Region && it.body.requiresSizeConversion()) }

internal fun canonicalFloat64(expression: String): String = "kotlin.Double.fromBits(($expression).toBits())"

private const val decimalCoefficientLimit = "float64DecimalCoefficientLimit"
private const val finiteFloat64Truncation = "truncateFiniteFloat64"

internal fun renderArrayCopyUpdate(
    receiver: String, index: String, replacement: String, naturalIndex: Boolean, erased: Boolean = false,
): String {
    val slot = if (naturalIndex) "size(index)" else "index"
    val copy = renderArrayCopy("source", erased)
    val update = renderArrayWrite("copy", "slot", "replacement", erased)
    return "kotlin.run { val source = $receiver; val index = $index; val replacement = $replacement; " +
        "val slot = $slot; val copy = $copy; $update; copy }"
}

private fun renderArrayCopy(receiver: String, erased: Boolean): String =
    if (!erased) "($receiver).copyOf()"
    else "kotlin.run { val input = $receiver; val length = java.lang.reflect.Array.getLength(input); " +
        "val duplicate = java.lang.reflect.Array.newInstance(input.javaClass.componentType, length); " +
        "java.lang.System.arraycopy(input, 0, duplicate, 0, length); duplicate }"

private fun renderReferenceSlotsCopy(receiver: String): String =
    "kotlin.run { val input = $receiver; val slots = kotlin.arrayOfNulls<kotlin.Any>(input.size); " +
        "java.lang.System.arraycopy(input, 0, slots, 0, input.size); slots }"

private fun renderIndexedAllocation(receiver: String, source: JvmDataLayout.ArrayLayout): String = when (source) {
    is JvmDataLayout.ArrayData -> if (source.element.primitiveArrayName == null) renderReferenceSlotsCopy(receiver)
        else "kotlin.run { val initial = $receiver; kotlin.Array<kotlin.Any>(initial.size) { initial[it] } }"
    is JvmDataLayout.ErasedArray ->
        "kotlin.run { val initialCarrier = $receiver; " +
            "if (initialCarrier is kotlin.Array<*>) ${renderReferenceSlotsCopy("initialCarrier")} " +
            "else kotlin.Array<kotlin.Any>(java.lang.reflect.Array.getLength(initialCarrier)) " +
            "{ java.lang.reflect.Array.get(initialCarrier, it) } }"
}

private fun renderArrayWrite(receiver: String, index: String, value: String, erased: Boolean): String =
    if (erased) "java.lang.reflect.Array.set($receiver, $index, $value)"
    else "($receiver)[$index] = $value"

private val JvmResultType.primitiveArrayName: String?
    get() = when (this) {
        JvmValueType.Scalar.BOOLEAN -> "kotlin.BooleanArray"
        JvmValueType.Scalar.INT, JvmValueType.Scalar.INT32 -> "kotlin.IntArray"
        JvmValueType.Scalar.INT64 -> "kotlin.LongArray"
        JvmValueType.Scalar.FLOAT64 -> "kotlin.DoubleArray"
        JvmValueType.Scalar.UINT16 -> "kotlin.CharArray"
        else -> null
    }

internal fun StringBuilder.writeSizeConversion(sharesCapacityError: Boolean) {
    if (!sharesCapacityError) appendLine("    private class ExecutionCapacityError(message: String) : Error(message)")
    writeBigIntegerSizeConversion("ExecutionCapacityError") { appendLine("    $it") }
}

internal fun qualifiedName(name: String): String = name.split('.').joinToString(".") { "`$it`" }

private fun JvmValue.usesLocal(slot: Int): Boolean = anyValue { it is JvmValue.Local && it.slot == slot }

internal fun JvmValue.canUseTailrec(method: JvmStaticMethod): Boolean {
    fun JvmValue.hasSelfCall(): Boolean = anyValue { it is JvmValue.Call && it.method == method }

    var found = false
    fun onlyTailCalls(value: JvmValue): Boolean = when (value) {
        is JvmValue.Let -> !value.initializer.hasSelfCall() && onlyTailCalls(value.body)
        is JvmValue.BooleanMatch ->
            !value.subject.hasSelfCall() && onlyTailCalls(value.whenTrue) && onlyTailCalls(value.whenFalse)
        is JvmValue.NaturalMatch ->
            !value.subject.hasSelfCall() && onlyTailCalls(value.zero) && onlyTailCalls(value.successor)
        is JvmValue.IntegerMatch ->
            !value.subject.hasSelfCall() && onlyTailCalls(value.nonNegative) && onlyTailCalls(value.negativeSuccessor)
        is JvmValue.RecordMatch -> !value.subject.hasSelfCall() && onlyTailCalls(value.body)
        is JvmValue.VariantMatch -> !value.subject.hasSelfCall() && value.cases.all(::onlyTailCalls)
        is JvmValue.VariantReference -> onlyTailCalls(value.value)
        is JvmValue.Call -> {
            if (value.method == method) found = true
            value.arguments.none { it.hasSelfCall() }
        }
        else -> !value.hasSelfCall()
    }
    return onlyTailCalls(this) && found
}

internal fun JvmValue.anyValue(predicate: (JvmValue) -> Boolean): Boolean {
    if (predicate(this)) return true
    return when (this) {
        is JvmValue.Let -> initializer.anyValue(predicate) || body.anyValue(predicate)
        is JvmValue.Region -> arguments.any { it.anyValue(predicate) }
        is JvmValue.Lambda -> body.anyValue(predicate)
        is JvmValue.CapturedClosure -> captures.any { it.anyValue(predicate) } || body.anyValue(predicate)
        is JvmValue.Invoke -> function.anyValue(predicate) || arguments.any { it.anyValue(predicate) }
        is JvmValue.BooleanMatch -> subject.anyValue(predicate) || whenTrue.anyValue(predicate) || whenFalse.anyValue(predicate)
        is JvmValue.NaturalMatch -> subject.anyValue(predicate) || zero.anyValue(predicate) || successor.anyValue(predicate)
        is JvmValue.IntegerMatch -> subject.anyValue(predicate) ||
            nonNegative.anyValue(predicate) || negativeSuccessor.anyValue(predicate)
        is JvmValue.RecordMatch -> subject.anyValue(predicate) || body.anyValue(predicate)
        is JvmValue.ConstructRecord -> fields.any { it.anyValue(predicate) }
        is JvmValue.ReadRecordField -> receiver.anyValue(predicate)
        is JvmValue.ReadStableField -> receiver.anyValue(predicate)
        is JvmValue.NominalUpcast -> receiver.anyValue(predicate)
        is JvmValue.ReferenceEquals -> left.anyValue(predicate) || right.anyValue(predicate)
        is JvmValue.ToErased -> value.anyValue(predicate)
        is JvmValue.FromErased -> value.anyValue(predicate)
        is JvmValue.VariantReference -> value.anyValue(predicate)
        is JvmValue.Adapt -> value.anyValue(predicate)
        is JvmValue.PackText -> units.anyValue(predicate)
        is JvmValue.TextUnits -> text.anyValue(predicate)
        is JvmValue.VariantMatch -> subject.anyValue(predicate) || cases.any { it.anyValue(predicate) }
        is JvmValue.ConstructVariant -> fields.any { it.anyValue(predicate) }
        is JvmValue.NaturalSuccessor -> operand.anyValue(predicate)
        is JvmValue.IntegerConstructor -> operand.anyValue(predicate)
        is JvmValue.FixedWidthFromExact -> operand.anyValue(predicate)
        is JvmValue.FixedWidthToExact -> operand.anyValue(predicate)
        is JvmValue.Intrinsic -> operands.any { it.anyValue(predicate) }
        is JvmValue.SizeFromNatural -> operand.anyValue(predicate)
        is JvmValue.SizeToNatural -> operand.anyValue(predicate)
        is JvmValue.BuildArray -> elements.any { it.anyValue(predicate) } || tail?.anyValue(predicate) == true
        is JvmValue.CopyArray -> receiver.anyValue(predicate)
        is JvmValue.ReadArray -> receiver.anyValue(predicate) || index.anyValue(predicate)
        is JvmValue.UpdateArray -> receiver.anyValue(predicate) || index.anyValue(predicate) || replacement.anyValue(predicate)
        is JvmValue.ArrayLength -> receiver.anyValue(predicate)
        is JvmValue.Tabulate -> length.anyValue(predicate) || callback.anyValue(predicate)
        is JvmValue.Call -> arguments.any { it.anyValue(predicate) }
        is JvmValue.Parameter, is JvmValue.Local, is JvmValue.BooleanValue, is JvmValue.Natural, is JvmValue.Text, is JvmValue.Float64,
        JvmValue.UnitValue, is JvmValue.Unreachable -> false
    }
}

internal class LocalCarriers(val owner: String) {
    val interfaces = linkedMapOf<JvmValueType.Callable, String>()
    val records = linkedMapOf<JvmValueType.Product, String>()
    val variants = linkedMapOf<JvmValueType.Variant, String>()
}

/** A compilation owns one table, including packages and separately emitted nominal classes.
 * The first source referencing a value supplies its holder. JVM class initialization decodes
 * the two's-complement payload once on first use, including the sign of a negative Int. */
internal class KotlinIntegerConstants {
    private val holders = mutableMapOf<BigInteger, String>()
    private val byOwner = mutableMapOf<String, MutableList<BigInteger>>()

    fun holder(owner: String, value: BigInteger): String = holders.getOrPut(value) {
        byOwner.getOrPut(owner, ::mutableListOf).add(value)
        "$owner\$SupportInteger${holders.size}"
    }

    fun writeDeclarations(owner: String, output: StringBuilder) {
        for (value in byOwner.remove(owner).orEmpty()) {
            val name = holders.getValue(value).substringAfterLast('.')
            val encoded = Base64.getEncoder().encodeToString(value.toByteArray()).kotlinTextExpression()
            output.appendLine("internal object `$name` {")
            output.appendLine("    @kotlin.jvm.JvmField internal val value = java.math.BigInteger(java.util.Base64.getDecoder().decode($encoded))")
            output.appendLine("}")
        }
    }
}

internal class KotlinValues(
    val owner: String,
    private val valueAbi: JvmValueAbi? = null,
    private val nominalLayouts: List<JvmNominalLayout> = emptyList(),
    private val privateTypePrefix: String = "",
    private val nominalAbi: JvmNominalAbi? = null,
    groupedEntries: List<JvmGroupedEntry> = emptyList(),
    private val shared: LocalCarriers? = null,
    private val integers: KotlinIntegerConstants = KotlinIntegerConstants(),
) {
    val directApplications = DirectApplications(groupedEntries, owner)
    private val carriers = shared ?: LocalCarriers(owner)
    private val interfaces = carriers.interfaces
    private val records = carriers.records
    private val variants = carriers.variants
    private val proofCallables = linkedMapOf<JvmValueType.Callable, String>()
    private val rootClasses = linkedMapOf<String, String>()
    val declaresCarriers get() = owner == carriers.owner
    val internalVisibility get() = if (shared == null) "private" else "internal"

    fun classReference(name: String): String {
        if ('.' in name || '.' !in owner) return qualifiedName(name)
        return rootClasses.getOrPut(name) { "`\$Root${rootClasses.size}`" }
    }

    fun rootImports(): String = buildString {
        for ((name, alias) in rootClasses) appendLine("import `$name` as $alias")
    }

    fun localType(name: String): String {
        val simple = if ('$' in name) qualifiedName(name) else name
        return if (declaresCarriers) simple else "${classReference(carriers.owner)}.$simple"
    }

    private val packedText = linkedMapOf<JvmDataLayout.NativeText, String>()
    private val unpackedText = linkedMapOf<JvmDataLayout.NativeText, String>()
    private var usesSizeAddition = false
    private var usesDecimalCoefficientLimit = false
    private var usesFiniteFloat64Truncation = false
    private var nextRegion = 0

    fun render(value: JvmValue, depth: Int = 0, returning: Boolean = false): String = with(value) {
        val expression = when (this) {
            is JvmValue.Parameter -> "p$slot"
            is JvmValue.Local -> directApplications.local(slot)
            JvmValue.UnitValue -> "kotlin.Unit"
            is JvmValue.Unreachable -> {
                val failure = "throw java.lang.AssertionError(\"reached an impossible Lym value\")"
                if (returning) return@with failure
                "kotlin.run<${typeName(type)}> { $failure }"
            }
            is JvmValue.Let -> {
                directApplications.renderBinding(this, this@KotlinValues, depth, returning)?.let { return@with scope(returning, it) }
                val annotation = (type as? JvmValueType)?.let { ": ${typeName(it)}" }.orEmpty()
                return@with scope(returning,
                    "val v$depth$annotation = ${render(initializer, depth)}; ${render(body, depth + 1, returning)}")
            }
            is JvmValue.Region -> renderRegion(this, depth)
            is JvmValue.Lambda -> {
                val bodyDepth = if (type.parameter == null) depth else depth + 1
                closure(type, "v$depth") { render(body, bodyDepth) }
            }
            is JvmValue.CapturedClosure -> {
                val prefix = "capture${nextRegion++}"
                val initializers = captures.mapIndexed { index, value -> "val ${prefix}_$index = ${render(value, depth)}" }
                val enclosed = captures.indices.map { index -> "val v${depth + index} = ${prefix}_$index" }
                val result = render(body, depth + captures.size, returning)
                return@with scope(returning, (initializers + enclosed + result).joinToString("; "))
            }
            is JvmValue.Invoke -> invocation(this, depth)
            is JvmValue.ReferenceEquals -> "(((${render(left, depth)}) as kotlin.Any?) === ((${render(right, depth)}) as kotlin.Any?))"
            is JvmValue.BooleanMatch -> {
                if (whenTrue == JvmValue.BooleanValue(false) && whenFalse == JvmValue.BooleanValue(true)) {
                    "!(${render(subject, depth)})"
                } else return@with scope(returning, "val v$depth = ${render(subject, depth)}; " +
                    "if (v$depth) { ${render(whenTrue, depth + 1, returning)} } else { ${render(whenFalse, depth + 1, returning)} }")
            }
            is JvmValue.NaturalMatch -> {
                val fieldSlot = depth + 1
                val predecessor = if (successor.usesLocal(fieldSlot)) {
                    "val v$fieldSlot = ${naturalPredecessor("v$depth")}; "
                } else ""
                return@with scope(returning, "val v$depth = ${render(subject, depth)}; if (v$depth.signum() == 0) { " +
                    "${render(zero, fieldSlot, returning)} } else { $predecessor${render(successor, fieldSlot + 1, returning)} }")
            }
            is JvmValue.IntegerMatch -> {
                val fieldSlot = depth + 1
                val nonNegativePayload = if (nonNegative.usesLocal(fieldSlot)) "val v$fieldSlot = v$depth; " else ""
                val negativePayload = if (negativeSuccessor.usesLocal(fieldSlot)) {
                    "val v$fieldSlot = ${negateSuccessor("v$depth")}; "
                } else ""
                return@with scope(returning, "val v$depth = ${render(subject, depth)}; if (v$depth.signum() >= 0) { " +
                    "$nonNegativePayload${render(nonNegative, fieldSlot + 1, returning)} } else { " +
                    "$negativePayload${render(negativeSuccessor, fieldSlot + 1, returning)} }")
            }
            is JvmValue.RecordMatch -> {
                return@with scope(returning, buildString {
                    append("val v$depth = ${render(subject, depth)}; ")
                    for (field in layout.fields.indices) {
                        val slot = depth + 1 + field
                        if (!body.usesLocal(slot)) continue
                        val payload = recordField(layout, "v$depth", field)
                        append("val v$slot = $payload; ")
                    }
                    append(render(body, depth + 1 + layout.fields.size, returning))
                })
            }
            is JvmValue.ConstructRecord -> "${typeName(type)}(${fields.joinToString { render(it, depth) }})"
            is JvmValue.ReadRecordField -> "(${render(receiver, depth)}).f$slot"
            is JvmValue.ReadStableField -> {
                val owner = nominalLayouts[layout]
                val target = "(${render(receiver, depth)})"
                if (owner.readsNativeMessage(slot)) "kotlin.checkNotNull($target.message)"
                else {
                    val field = "$target.${nominalLayouts.nominalPropertyName(layout, slot, stable = true)}"
                    loadField(owner, owner.stableFields[slot].argumentSlot, field, depth)
                }
            }
            // The checked JVM hierarchy admits the receiver at every use of its parent view.
            is JvmValue.NominalUpcast -> return@with render(receiver, depth, returning)
            is JvmValue.ToErased -> "(${render(this.value, depth)} as kotlin.Any)"
            is JvmValue.FromErased -> fromErased(render(this.value, depth), to)
            is JvmValue.VariantReference -> return@with render(this.value, depth, returning)
            is JvmValue.Adapt -> if (adaptation is JvmValueAdaptation.Proof && this.value == JvmValue.UnitValue) {
                proofCarrier(adaptation.to)
            } else adapt(render(this.value, depth), adaptation)
            is JvmValue.PackText -> packText(layout, render(units, depth))
            is JvmValue.TextUnits -> unpackText(layout, render(text, depth))
            is JvmValue.ConstructVariant -> constructVariant(type, tag, fields.map { render(it, depth) })
            is JvmValue.VariantMatch -> return@with scope(returning, buildString {
                append("val v$depth = ${render(subject, depth)}; when (v$depth) { ")
                for ((tag, body) in cases.withIndex()) {
                    val fields = type.constructors[tag].fields
                    append("${variantCasePattern(type, tag)} -> { ")
                    for (field in fields.indices) {
                        val slot = depth + 1 + field
                        if (body.usesLocal(slot)) {
                            val payload = variantField("v$depth", type.fieldProjection(tag, field))
                            append("val v$slot = $payload; ")
                        }
                    }
                    append(render(body, depth + 1 + fields.size, returning)).append(" }; ")
                }
                append('}')
            })
            is JvmValue.BooleanValue -> this.value.toString()
            is JvmValue.Text -> this.value.kotlinTextExpression()
            is JvmValue.Float64 -> {
                val raw = if (bits == Long.MIN_VALUE) "kotlin.Long.MIN_VALUE" else "${bits}L"
                "kotlin.Double.fromBits($raw)"
            }
            is JvmValue.Natural -> exactInteger(this.value)
            is JvmValue.NaturalSuccessor -> "(${render(operand, depth)}).add(java.math.BigInteger.ONE)"
            is JvmValue.IntegerConstructor -> literalInteger()?.let(::exactInteger) ?: render(operand, depth).let { payload ->
                if (negativeSuccessor) negateSuccessor(payload) else payload
            }
            is JvmValue.FixedWidthFromExact -> narrowFixedWidth(kind, operand, depth)
            is JvmValue.FixedWidthToExact -> fixedWidthMagnitude(kind, render(operand, depth))
            is JvmValue.Intrinsic -> {
                fun argument(slot: Int) = render(operands[slot], depth)
                when (val intrinsic = operation) {
                    is FixedWidthIntrinsic -> if (intrinsic.opcode == ScalarOpcode.WRAP) {
                        narrowFixedWidth(intrinsic.kind, operands.single(), depth)
                    } else renderFixedWidth(intrinsic, type, "(${argument(0)})", ::argument)
                    is BuiltinIntrinsic -> sizeComparison(this, depth)
                        ?: renderBuiltin(intrinsic, type, "(${argument(0)})", ::argument)
                }
            }
            is JvmValue.SizeFromNatural -> nativeSize(operand, depth) ?: "size(${render(operand, depth)})"
            is JvmValue.SizeToNatural -> "java.math.BigInteger.valueOf((${render(operand, depth)}).toLong())"
            is JvmValue.BuildArray -> {
                val factory = when (type.element) {
                    JvmValueType.Scalar.BOOLEAN -> "kotlin.booleanArrayOf"
                    JvmValueType.Scalar.INT, JvmValueType.Scalar.INT32 -> "kotlin.intArrayOf"
                    JvmValueType.Scalar.INT64 -> "kotlin.longArrayOf"
                    JvmValueType.Scalar.FLOAT64 -> "kotlin.doubleArrayOf"
                    JvmValueType.Scalar.UINT16 -> "kotlin.charArrayOf"
                    else -> "kotlin.arrayOf<${typeName(type.element)}>"
                }
                val prefix = "$factory(${elements.joinToString { render(it, depth) }})"
                tail?.let { "($prefix + ${render(it, depth)})" } ?: prefix
            }
            is JvmValue.CopyArray -> {
                val actual = render(receiver, depth)
                when (val destination = result) {
                    is JvmDataLayout.ErasedArray -> if (destination.mutable) renderIndexedAllocation(actual, source)
                        else renderArrayCopy(actual, source is JvmDataLayout.ErasedArray)
                    is JvmDataLayout.ArrayData -> if (source is JvmDataLayout.ErasedArray) {
                        restoreArray(actual, destination.type, copy = true)
                    } else renderArrayCopy(actual, erased = false)
                }
            }
            is JvmValue.ReadArray -> arrayRead(render(receiver, depth), render(index, depth), erasedLayout)
            is JvmValue.UpdateArray ->
                renderArrayCopyUpdate(render(receiver, depth), render(index, depth), render(replacement, depth),
                    naturalIndex = true, erased = erasedLayout != null)
            is JvmValue.ArrayLength -> if (erasedLayout == null) "(${render(receiver, depth)}).size"
                else "java.lang.reflect.Array.getLength(${render(receiver, depth)})"
            is JvmValue.Tabulate -> {
                val array = when (val target = layout) {
                    is JvmDataLayout.ArrayData -> typeName(target.type)
                    is JvmDataLayout.ErasedArray -> "kotlin.Array<kotlin.Any>"
                }
                "kotlin.run { val length = ${render(length, depth)}; val fill = ${render(callback, depth)}; " +
                    "$array(length) { index -> fill.invoke(index) } }"
            }
            is JvmValue.Call -> staticCall(method, arguments.map { render(it, depth) })
        }
        if (returning) "return $expression" else expression
    }

    private fun renderRegion(region: JvmValue.Region, depth: Int): String = buildString {
        val label = "valueRegion${nextRegion++}"
        appendLine("kotlin.run<${typeName(checkNotNull(region.body.result))}> $label@ {")
        for ((slot, argument) in region.arguments.withIndex()) {
            appendLine("    val ${label}Input$slot = ${render(argument, depth)}")
        }
        for (slot in region.arguments.indices) appendLine("    val p$slot = ${label}Input$slot")
        directApplications.inRegion {
            writeRegionBody(region.body, this@KotlinValues, nominalLayouts, nominalAbi, emptySet(), "    ", label)
        }
        append("}")
    }

    fun closure(type: JvmValueType.Callable, parameterName: String, body: () -> String): String {
        val parameter = type.parameter?.let { "$parameterName: ${typeName(it)}" }.orEmpty()
        return "object : ${typeName(type)} { override fun invoke($parameter): ${typeName(type.result)} = ${body()} }"
    }

    fun fromErased(value: String, to: JvmResultType): String =
        if (to is JvmValueType.Array) restoreArray(value, to) else "($value as ${typeName(to)})"

    /** A checked immutable array can be restored to its closed layout without changing any element identity. */
    private fun restoreArray(value: String, type: JvmValueType.Array, copy: Boolean = false, depth: Int = 0): String {
        val source = "lymArray$depth"
        val index = "lymIndex$depth"
        val native = type.element.primitiveArrayName
        val checkedType = typeName(type)
        val matches = if (native != null) "$source is $native" else "$source.javaClass == ${carrierClass(type)}"
        val knownArray = if (native != null) source else "($source as $checkedType)"
        val unchanged = if (copy) "$knownArray.copyOf()" else knownArray
        val fallback = "lymReferenceSlots$depth"
        val element = "$fallback[$index]"
        val restored = (type.element as? JvmValueType.Array)?.let { restoreArray(element, it, depth = depth + 1) }
            ?: "($element as ${typeName(type.element)})"
        return "kotlin.run { val $source = $value; if ($matches) $unchanged " +
            "else { val $fallback = $source as kotlin.Array<*>; " +
            "$checkedType($fallback.size) { $index -> $restored } } }"
    }

    private fun carrierClass(type: JvmResultType): String = when (type) {
        is JvmValueType.Array -> type.element.primitiveArrayName?.let { "$it::class.java" }
            ?: "${carrierClass(type.element)}.arrayType()"
        else -> "${typeName(type).substringBefore('<')}::class.java"
    }

    fun arrayRead(receiver: String, index: String, erasedLayout: JvmDataLayout.ErasedArray?): String {
        if (erasedLayout == null) return "($receiver)[$index]"
        val element = erasedLayout.element
        val native = element.primitiveArrayName
        if (native != null) {
            val fallback = fromErased("(indexed as kotlin.Array<*>)[offset]", element)
            return "kotlin.run { val indexed = $receiver; val offset = $index; " +
                "if (indexed is $native) indexed[offset] else $fallback }"
        }
        return if (element == JvmValueType.Erased) "java.lang.reflect.Array.get($receiver, $index)"
            else fromErased("(($receiver) as kotlin.Array<*>)[$index]", element)
    }

    fun indexedWrite(receiver: String, index: String, value: String, layout: JvmDataLayout.ErasedArray): String {
        val element = layout.element
        val native = element.primitiveArrayName
        if (native != null) {
            return "kotlin.run { val indexed = $receiver; val offset = $index; val updated = $value; " +
                "if (indexed is $native) { indexed[offset] = updated } " +
                "else { (indexed as kotlin.Array<kotlin.Any?>)[offset] = updated } }"
        }
        return if (element == JvmValueType.Erased) renderArrayWrite(receiver, index, value, erased = true)
            else "(($receiver) as kotlin.Array<kotlin.Any?>)[$index] = $value"
    }

    fun variantField(receiver: String, projection: JvmMatchProjection.VariantField): String {
        val field = "$receiver.f${projection.index}"
        return projection.fromErased?.let { fromErased(field, it) } ?: field
    }

    fun storeField(layout: JvmNominalLayout, slot: Int, value: String): String =
        layout.storageAdapter(slot)?.let { adapt(value, it) } ?: value

    fun loadField(layout: JvmNominalLayout, slot: Int, value: String, depth: Int = 0): String =
        layout.storageAdapter(slot)?.let { adapt(value, it.reverse(), depth) } ?: value

    fun adapt(value: String, adaptation: JvmValueAdaptation, depth: Int = 0): String = when (adaptation) {
        is JvmValueAdaptation.ThroughObject ->
            if (adaptation.to == JvmValueType.Erased) "($value as kotlin.Any)" else fromErased(value, adaptation.to)
        is JvmValueAdaptation.NominalReference -> fromErased(value, adaptation.to)
        is JvmValueAdaptation.VariantReference -> value
        is JvmValueAdaptation.Proof -> "kotlin.run { $value; ${proofCarrier(adaptation.to)} }"
        is JvmValueAdaptation.Callable -> {
            val original = "lymOriginal$depth"
            fun parameter(position: Int) = "lymArgument${depth}_$position"
            val operands = adaptation.arguments.mapNotNull { argument -> argument.source?.let { it to argument } }.toMap()
            val invocation = adaptation.from.applicationStages(adaptation.sourceSteps).withIndex()
                .fold(original) { receiver, (position, stage) ->
                    val argument = stage.parameter?.let { type ->
                        val matched = operands.getValue(position)
                        val destination = matched.destination
                        if (destination == null) proofCarrier(type)
                        else {
                            val actual = parameter(destination)
                            matched.adapter?.let { adapt(actual, it, depth + 1) } ?: actual
                        }
                    }.orEmpty()
                    "$receiver.invoke($argument)"
                }
            val result = adaptation.result?.let { adapt(invocation, it, depth + 1) } ?: invocation
            val bridged = adaptation.to.applicationStages(adaptation.destinationSteps).withIndex().reversed().fold(result) {
                    body, (position, stage) -> closure(stage, parameter(position)) { body }
            }
            "kotlin.run { val $original = $value; $bridged }"
        }
    }

    private fun proofCarrier(type: JvmResultType): String = when (type) {
        JvmValueType.Erased, JvmValueType.Unit -> "kotlin.Unit"
        is JvmValueType.Callable -> proofCallables.getOrPut(type) {
            typeName(type)
            proofCarrier(type.result)
            val name = "${privateTypePrefix}ErasedCallable${proofCallables.size}"
            if ('$' in name) qualifiedName(name) else name
        }
        else -> error("an erased instantiation cannot supply '$type'")
    }

    fun staticCall(method: JvmStaticMethod, arguments: List<String>): String {
        val qualifier = if (method.className == owner) "" else classReference(method.className) + "."
        return "$qualifier`${method.methodName}`(${arguments.joinToString()})"
    }

    private fun scope(returning: Boolean, statements: String): String = if (returning) statements else "kotlin.run { $statements }"

    // Only projections of a materialized Size and fitting constants have this bound.
    // Match both inputs before rendering either. Rendering allocates local names and support code.
    private fun JvmValue.fitsSize(): Boolean =
        this is JvmValue.SizeToNatural || this is JvmValue.Natural && value.bitLength() < Int.SIZE_BITS

    private fun magnitude(value: JvmValue, depth: Int): String = when (value) {
        is JvmValue.SizeToNatural -> "(${render(value.operand, depth)})"
        is JvmValue.Natural -> value.value.toString()
        else -> error("expected a bounded natural")
    }

    private fun nativeSize(value: JvmValue, depth: Int): String? {
        fun add(left: String, right: String): String {
            usesSizeAddition = true
            return "$sizeAddition($left, $right)"
        }
        if (value.fitsSize()) return magnitude(value, depth)
        if (value is JvmValue.NaturalSuccessor && value.operand.fitsSize()) {
            return add(magnitude(value.operand, depth), "1")
        }
        if (value !is JvmValue.Intrinsic || value.operands.size != 2 || !value.operands.all { it.fitsSize() }) return null
        fun argument(slot: Int) = magnitude(value.operands[slot], depth)
        return when (value.operation) {
            BuiltinIntrinsic.NAT_ADD -> add(argument(0), argument(1))
            BuiltinIntrinsic.NAT_SUBTRACT -> "kotlin.math.max(0, ${argument(0)} - ${argument(1)})"
            else -> null
        }
    }

    private fun sizeComparison(value: JvmValue.Intrinsic, depth: Int): String? {
        if (value.operation != BuiltinIntrinsic.NAT_LE && value.operation != BuiltinIntrinsic.NAT_EQUAL) return null
        val (left, right) = value.operands
        // Succ(MAX_VALUE) exists as a Nat. Comparing it must not materialize it as a Size.
        val successor = if (value.operation == BuiltinIntrinsic.NAT_LE) left as? JvmValue.NaturalSuccessor else null
        val first = successor?.operand ?: left
        if (!first.fitsSize() || !right.fitsSize()) return null
        val operator = when {
            successor != null -> "<"
            value.operation == BuiltinIntrinsic.NAT_LE -> "<="
            else -> "=="
        }
        return "(${magnitude(first, depth)} $operator ${magnitude(right, depth)})"
    }

    private fun exactInteger(value: BigInteger): String {
        if (value.bitLength() >= Long.SIZE_BITS) return classReference(integers.holder(owner, value)) + ".value"
        val word = value.toLong()
        val literal = if (word == Long.MIN_VALUE) "kotlin.Long.MIN_VALUE" else "${word}L"
        return "java.math.BigInteger.valueOf($literal)"
    }

    private fun JvmValue.literalInteger(): BigInteger? = when (this) {
        is JvmValue.Natural -> value
        is JvmValue.IntegerConstructor -> (operand as? JvmValue.Natural)?.value?.let { magnitude ->
            if (negativeSuccessor) magnitude.negate() - BigInteger.ONE else magnitude
        }
        else -> null
    }

    private fun narrowFixedWidth(kind: FixedWidthInteger, operand: JvmValue, depth: Int): String {
        val exact = operand.literalInteger()
        if (exact != null) {
            return when (kind) {
                FixedWidthInteger.UINT16 -> "(${exact.toInt() and 0xffff}).toChar()"
                FixedWidthInteger.INT32 -> exact.toInt().toString()
                FixedWidthInteger.INT64 -> {
                    val value = exact.toLong()
                    if (value == Long.MIN_VALUE) "kotlin.Long.MIN_VALUE" else "${value}L"
                }
            }
        }
        val value = "(${render(operand, depth)})"
        return when (kind) {
            FixedWidthInteger.UINT16 -> "$value.toInt().toChar()"
            FixedWidthInteger.INT32 -> "$value.toInt()"
            FixedWidthInteger.INT64 -> "$value.toLong()"
        }
    }

    private fun fixedWidthMagnitude(kind: FixedWidthInteger, value: String): String {
        val magnitude = when (kind) {
            FixedWidthInteger.UINT16 -> "($value).code.toLong()"
            FixedWidthInteger.INT32 -> "($value).toLong()"
            FixedWidthInteger.INT64 -> value
        }
        return "java.math.BigInteger.valueOf($magnitude)"
    }

    private fun renderBuiltin(
        operation: BuiltinIntrinsic, type: JvmValueType, receiver: String, argument: (Int) -> String,
    ): String = when (operation) {
        BuiltinIntrinsic.NAT_ADD -> "$receiver.add(${argument(1)})"
        BuiltinIntrinsic.NAT_MULTIPLY -> "$receiver.multiply(${argument(1)})"
        BuiltinIntrinsic.NAT_SUBTRACT -> "$receiver.subtract(${argument(1)}).max(java.math.BigInteger.ZERO)"
        BuiltinIntrinsic.NAT_PREDECESSOR -> "$receiver.subtract(java.math.BigInteger.ONE).max(java.math.BigInteger.ZERO)"
        BuiltinIntrinsic.NAT_MINIMUM -> "$receiver.min(${argument(1)})"
        BuiltinIntrinsic.INT_DIFFERENCE -> "$receiver.subtract(${argument(1)})"
        BuiltinIntrinsic.NAT_EQUAL, BuiltinIntrinsic.TEXT_EQUAL -> "$receiver.equals(${argument(1)})"
        BuiltinIntrinsic.NAT_LE -> "($receiver.compareTo(${argument(1)}) <= 0)"
        BuiltinIntrinsic.NAT_DIVIDE -> "$receiver.divide(${argument(1)})"
        BuiltinIntrinsic.NAT_REMAINDER -> "$receiver.remainder(${argument(1)})"
        BuiltinIntrinsic.INT_DIVIDE -> renderEuclideanQuotient(receiver, argument(1))
        BuiltinIntrinsic.INT_REMAINDER -> "$receiver.mod((${argument(1)}).abs())"
        BuiltinIntrinsic.FLOAT64_ADD -> canonicalFloat64("$receiver + (${argument(1)})")
        BuiltinIntrinsic.FLOAT64_SUBTRACT -> canonicalFloat64("$receiver - (${argument(1)})")
        BuiltinIntrinsic.FLOAT64_MULTIPLY -> canonicalFloat64("$receiver * (${argument(1)})")
        BuiltinIntrinsic.FLOAT64_DIVIDE -> canonicalFloat64("$receiver / (${argument(1)})")
        BuiltinIntrinsic.FLOAT64_NEGATE -> canonicalFloat64("-$receiver")
        BuiltinIntrinsic.FLOAT64_VALUE_EQUAL -> "(($receiver).toBits() == (${argument(1)}).toBits())"
        BuiltinIntrinsic.FLOAT64_EQUAL -> "($receiver == (${argument(1)}))"
        BuiltinIntrinsic.FLOAT64_LESS -> "($receiver < (${argument(1)}))"
        BuiltinIntrinsic.FLOAT64_LE -> "($receiver <= (${argument(1)}))"
        BuiltinIntrinsic.FLOAT64_ZERO -> "(if ($receiver) -0.0 else 0.0)"
        BuiltinIntrinsic.FLOAT64_INFINITY -> "(if ($receiver) kotlin.Double.NEGATIVE_INFINITY else kotlin.Double.POSITIVE_INFINITY)"
        BuiltinIntrinsic.FLOAT64_COMPARE -> renderFloat64Compare(type as JvmValueType.Variant, receiver, argument(1))
        BuiltinIntrinsic.FLOAT64_FROM_NAT, BuiltinIntrinsic.FLOAT64_FROM_INT -> "$receiver.toDouble()"
        BuiltinIntrinsic.FLOAT64_FROM_DECIMAL ->
            renderFloat64FromDecimal(type as JvmValueType.Variant, receiver, argument(1), argument(2))
        BuiltinIntrinsic.FLOAT64_TRUNCATE_TO_INT, BuiltinIntrinsic.FLOAT64_TO_INT_EXACT, BuiltinIntrinsic.FLOAT64_TO_NAT_EXACT ->
            renderFloat64ToInteger(operation, type as JvmValueType.Variant, receiver)
        BuiltinIntrinsic.TEXT_LENGTH -> "java.math.BigInteger.valueOf($receiver.length.toLong())"
        BuiltinIntrinsic.TEXT_CONCAT -> "$receiver.plus(${argument(1)})"
        BuiltinIntrinsic.TEXT_TAKE, BuiltinIntrinsic.TEXT_DROP, BuiltinIntrinsic.TEXT_GET_OPTION ->
            renderClippedText(operation, type, receiver, argument(1))
        BuiltinIntrinsic.TEXT_GET -> "$receiver[(${argument(1)}).toInt()]"
        BuiltinIntrinsic.TEXT_SUBSTRING -> "$receiver.substring((${argument(1)}).toInt(), (${argument(2)}).toInt())"
        BuiltinIntrinsic.NAT_DIVREM, BuiltinIntrinsic.NAT_DIVREM_SUCC,
        BuiltinIntrinsic.INT_DIVREM, BuiltinIntrinsic.INT_TRUNCATING_DIVREM ->
            renderDivRem(operation, type, receiver, argument(1))
    }

    private fun renderFloat64Compare(type: JvmValueType.Variant, left: String, right: String): String =
        "kotlin.run { val left = $left; val right = $right; " +
            "when { left.isNaN() || right.isNaN() -> ${variantCaseValue(type, 3)}; " +
            "left < right -> ${variantCaseValue(type, 0)}; left > right -> ${variantCaseValue(type, 2)}; " +
            "else -> ${variantCaseValue(type, 1)} } }"

    private fun renderFloat64FromDecimal(type: JvmValueType.Variant, sign: String, coefficient: String, exponent: String): String {
        usesDecimalCoefficientLimit = true
        val failureType = type.fieldTypes(1).single() as JvmValueType.Variant
        val success = variantCaseName(type, 0)
        val failure = variantCaseName(type, 1)
        val coefficientTooWide = variantCaseValue(failureType, 0)
        val overflow = variantCaseName(failureType, 1)
        val underflow = variantCaseName(failureType, 2)
        // Check the coefficient before interpreting zero or narrowing the exponent. The
        // bounded decimal conversion rounds the positive magnitude once, then applies its sign.
        return "kotlin.run { val negative = $sign; val coefficient = $coefficient; val exponent = $exponent; " +
            "when { coefficient >= $decimalCoefficientLimit -> $failure($coefficientTooWide); " +
            "coefficient.signum() == 0 -> $success(if (negative) -0.0 else 0.0); " +
            "exponent > java.math.BigInteger.valueOf(308L) -> $failure($overflow(negative)); " +
            "exponent < java.math.BigInteger.valueOf(-1092L) -> $failure($underflow(negative)); " +
            "else -> { val rounded = java.math.BigDecimal(coefficient, -exponent.toInt()).toDouble(); " +
            "when { rounded.isInfinite() -> $failure($overflow(negative)); " +
            "rounded == 0.0 -> $failure($underflow(negative)); " +
            "else -> $success(if (negative) -rounded else rounded) } } } }"
    }

    private fun renderFloat64ToInteger(operation: BuiltinIntrinsic, type: JvmValueType.Variant, value: String): String {
        usesFiniteFloat64Truncation = true
        val failureType = type.fieldTypes(1).single() as JvmValueType.Variant
        val success = variantCaseName(type, 0)
        val failure = variantCaseName(type, 1)
        val nan = variantCaseValue(failureType, 0)
        val infinite = variantCaseName(failureType, 1)
        val fractional = variantCaseName(failureType, 2)
        val negative = variantCaseName(failureType, 3)
        val finite = when (operation) {
            BuiltinIntrinsic.FLOAT64_TRUNCATE_TO_INT -> "$success(truncated)"
            BuiltinIntrinsic.FLOAT64_TO_INT_EXACT ->
                "if (truncated.f1) $success(truncated.f0) else $failure($fractional(truncated.f0))"
            BuiltinIntrinsic.FLOAT64_TO_NAT_EXACT ->
                "when { !truncated.f1 -> $failure($fractional(truncated.f0)); " +
                    "truncated.f0.signum() < 0 -> $failure($negative(truncated.f0)); else -> $success(truncated.f0) }"
            else -> error("unexpected Float64 integer conversion '${operation.id}'")
        }
        return "kotlin.run { val operand = $value; " +
            "when { operand.isNaN() -> $failure($nan); operand.isInfinite() -> $failure($infinite(operand < 0.0)); " +
            "else -> { val truncated = $finiteFloat64Truncation(operand); $finite } } }"
    }

    private fun renderFixedWidth(
        operation: FixedWidthIntrinsic, type: JvmValueType, receiver: String, argument: (Int) -> String,
    ): String {
        if (operation.opcode == ScalarOpcode.TO_EXACT) return fixedWidthMagnitude(operation.kind, receiver)

        val unsigned = operation.kind == FixedWidthInteger.UINT16
        fun numeric(value: String) = if (unsigned) "($value).code" else "($value)"
        fun pack(value: String) = if (unsigned) "($value).toChar()" else "($value)"
        val left = numeric(receiver)
        fun right() = numeric(argument(1))
        return when (operation.opcode) {
            ScalarOpcode.ADD -> pack("$left + ${right()}")
            ScalarOpcode.SUBTRACT -> pack("$left - ${right()}")
            ScalarOpcode.MULTIPLY -> pack("$left * ${right()}")
            ScalarOpcode.NEGATE -> pack("-$left")
            ScalarOpcode.LESS -> "($left < ${right()})"
            ScalarOpcode.LESS_EQUAL -> "($left <= ${right()})"
            ScalarOpcode.EQUAL -> "($left == ${right()})"
            ScalarOpcode.DIVREM -> "kotlin.run { val dividend = $left; val divisor = ${right()}; " +
                "${typeName(type)}(${pack("dividend / divisor")}, ${pack("dividend % divisor")}) }"
            else -> error("unexpected fixed-width operation '${operation.id}'")
        }
    }

    private fun packText(layout: JvmDataLayout.NativeText, units: String): String =
        "${packedText.getOrPut(layout) { "packText${packedText.size}" }}($units)"

    private fun unpackText(layout: JvmDataLayout.NativeText, text: String): String =
        "${unpackedText.getOrPut(layout) { "unpackText${unpackedText.size}" }}($text)"

    private fun renderClippedText(operation: BuiltinIntrinsic, type: JvmValueType, text: String, index: String): String {
        val result = when (operation) {
            BuiltinIntrinsic.TEXT_TAKE -> "text.substring(0, offset)"
            BuiltinIntrinsic.TEXT_DROP -> "text.substring(offset)"
            BuiltinIntrinsic.TEXT_GET_OPTION -> {
                val option = type as JvmValueType.Variant
                val none = variantCaseValue(option, 0)
                val some = variantCaseName(option, 1)
                "if (offset == text.length) $none else $some(text[offset])"
            }
            else -> error("unexpected clipped text operation '${operation.id}'")
        }
        return "kotlin.run { val text = $text; val index = $index; " +
            "val offset = if (index.bitLength() >= Int.SIZE_BITS) text.length else minOf(index.toInt(), text.length); $result }"
    }

    fun naturalPredecessor(value: String): String = "$value.subtract(java.math.BigInteger.ONE)"

    /** NegSucc stores n as −n−1. The same transform recovers n from a negative signed value. */
    fun negateSuccessor(value: String): String = "($value).negate().subtract(java.math.BigInteger.ONE)"

    fun recordField(layout: JvmDataLayout.Record, value: String, field: Int): String {
        val stored = when (layout) {
            JvmDataLayout.EmptyRecord -> error("an empty record has no retained field")
            JvmDataLayout.NativeSize -> "java.math.BigInteger.valueOf($value.toLong())"
            is JvmDataLayout.FixedWidthData -> fixedWidthMagnitude(layout.kind, value)
            is JvmDataLayout.NativeText -> unpackText(layout, value)
            is JvmDataLayout.SingleField -> value
            is JvmDataLayout.Product -> "$value.f$field"
        }
        return layout.fieldStorageAdapter(field)?.let { adapt(stored, it.reverse()) } ?: stored
    }

    private fun correctEuclideanQuotient(quotient: String, divisor: String): String =
        "if ($divisor.signum() > 0) $quotient.subtract(java.math.BigInteger.ONE) " +
            "else $quotient.add(java.math.BigInteger.ONE)"

    private fun renderEuclideanQuotient(dividend: String, divisor: String): String =
        "kotlin.run { val dividend = $dividend; val divisor = $divisor; " +
            "if (dividend.signum() >= 0) dividend.divide(divisor) else { " +
            // The negative dividend's predecessor magnitude is divided first, as in Int.NegSucc.
            "val quotient = dividend.add(java.math.BigInteger.ONE).divide(divisor); " +
            "${correctEuclideanQuotient("quotient", "divisor")} } }"

    private fun renderDivRem(operation: BuiltinIntrinsic, type: JvmValueType, dividend: String, divisor: String): String =
        buildString {
            append("kotlin.run { ")
            val euclidean = operation == BuiltinIntrinsic.INT_DIVREM
            if (euclidean) {
                append("val dividend = $dividend; val divisor = $divisor; ")
            }
            val receiver = if (euclidean) "dividend" else dividend
            val argument = when (operation) {
                BuiltinIntrinsic.INT_DIVREM -> "divisor"
                BuiltinIntrinsic.NAT_DIVREM_SUCC -> "($divisor).add(java.math.BigInteger.ONE)"
                else -> divisor
            }
            append("val parts = $receiver.divideAndRemainder($argument); ")
            if (euclidean) {
                append("if (parts[1].signum() < 0) { ")
                append("parts[0] = ${correctEuclideanQuotient("parts[0]", "divisor")}; ")
                append("parts[1] = parts[1].add(divisor.abs()); }; ")
            }
            append("${typeName(type)}(parts[0], parts[1]) }")
        }

    private fun invocation(call: JvmValue.Invoke, depth: Int): String {
        directApplications.render(call, this, depth)?.let { return it }
        return invoke(call, render(call.function, depth), call.arguments.map { render(it, depth) })
    }

    fun invoke(call: JvmValue.Invoke, function: String, arguments: List<String>): String {
        if (call.steps == 1) return "($function).invoke(${arguments.singleOrNull().orEmpty()})"
        // A single source application evaluates all its arguments before entering any callable body.
        return buildString {
            append("kotlin.run { val callee = $function; ")
            for ((slot, argument) in arguments.withIndex()) append("val a$slot = $argument; ")
            append("callee")
            var operand = 0
            var result: JvmResultType = call.type
            repeat(call.steps) {
                val step = result as JvmValueType.Callable
                val argument = if (step.parameter == null) "" else "a${operand++}"
                append(".invoke($argument)")
                result = step.result
            }
            append(" }")
        }
    }

    fun typeName(type: JvmResultType): String = when (type) {
        is JvmValueType -> typeName(type)
        is JvmEffectType.Nominal -> nominalTypeName(type, nominalLayouts, nominalAbi)
    }

    fun typeName(type: JvmValueType): String = when (type) {
        JvmValueType.Scalar.BOOLEAN -> "kotlin.Boolean"
        JvmValueType.Scalar.BIG_INTEGER, JvmValueType.Scalar.SIGNED_BIG_INTEGER -> "java.math.BigInteger"
        JvmValueType.Scalar.INT, JvmValueType.Scalar.INT32 -> "kotlin.Int"
        JvmValueType.Scalar.INT64 -> "kotlin.Long"
        JvmValueType.Scalar.FLOAT64 -> "kotlin.Double"
        JvmValueType.Scalar.UINT16 -> "kotlin.Char"
        JvmValueType.Scalar.TEXT -> "kotlin.String"
        JvmValueType.Unit -> "kotlin.Unit"
        JvmValueType.Erased -> "kotlin.Any"
        is JvmValueType.Array -> type.element.primitiveArrayName ?: "kotlin.Array<${typeName(type.element)}>"
        is JvmValueType.Callable -> valueAbi?.className(type)?.let(::classReference) ?: interfaces.getOrPut(type) {
            type.parameter?.let(::typeName)
            typeName(type.result)
            "${privateTypePrefix}Closure${interfaces.size}"
        }.let(::localType)
        is JvmValueType.Product -> valueAbi?.className(type)?.let(::classReference) ?: records.getOrPut(type) {
            type.fields.forEach(::typeName)
            "${privateTypePrefix}Record${records.size}"
        }.let(::localType)
        is JvmValueType.Variant -> valueAbi?.className(type)?.let(::classReference) ?: privateVariantName(type.carrierLayout)
    }

    private fun privateVariantName(type: JvmValueType.Variant): String {
        variants[type]?.let { return localType(it) }
        for (constructor in type.cases.allConstructors) for (field in constructor.fields) {
            if (field is JvmVariantField.Stored) typeName(field.type)
        }
        // Reserve every class before emitting any fields that refer to its peers.
        fun register(member: JvmValueType.Variant) = variants.getOrPut(member) { "${privateTypePrefix}Variant${variants.size}" }
        val name = register(type)
        for (target in type.companions) register(type.peer(target))
        return localType(name)
    }

    private fun variantCaseName(type: JvmValueType.Variant, tag: Int): String {
        valueAbi?.variantCaseName(type, tag)?.let { return classReference(it) }
        typeName(type)
        return localType("${variants.getValue(type.carrierLayout)}Case$tag")
    }

    fun constructVariant(type: JvmValueType.Variant, tag: Int, operands: List<String>): String =
        if (operands.isEmpty()) variantCaseValue(type, tag) else "${variantCaseName(type, tag)}(${operands.joinToString()})"

    private fun variantCaseValue(type: JvmValueType.Variant, tag: Int): String {
        val name = variantCaseName(type, tag)
        return if (valueAbi?.className(type) == null) name else "$name.INSTANCE"
    }

    fun variantCasePattern(type: JvmValueType.Variant, tag: Int): String {
        val name = variantCaseName(type, tag)
        return if (type.constructors[tag].fields.isEmpty() && valueAbi?.className(type) == null) name else "is $name"
    }

    fun writeTypeDeclarations(output: StringBuilder, capacityError: String = "ExecutionCapacityError") {
        if (usesSizeAddition) writeSizeAddition(capacityError) { output.appendLine("    $it") }
        if (usesDecimalCoefficientLimit) {
            output.appendLine("    private val $decimalCoefficientLimit = java.math.BigInteger.TEN.pow(768)")
        }
        if (usesFiniteFloat64Truncation) writeFiniteFloat64Truncation(output)
        writeTextConversions(output)
        for ((type, name) in proofCallables) {
            val parameter = type.parameter?.let { "ignored: ${typeName(it)}" }.orEmpty()
            val result = proofCarrier(type.result)
            output.appendLine("    private object $name : ${typeName(type)} {")
            output.appendLine("        override fun invoke($parameter): ${typeName(type.result)} = $result")
            output.appendLine("    }")
        }
        if (!declaresCarriers) return
        for ((type, name) in interfaces) {
            val parameter = type.parameter?.let { "value: ${typeName(it)}" }.orEmpty()
            output.appendLine("    $internalVisibility interface ${localType(name)} { fun invoke($parameter): ${typeName(type.result)} }")
        }
        for ((type, name) in records) {
            val fields = type.fields.mapIndexed { slot, field -> "val f$slot: ${typeName(field)}" }
            output.appendLine("    $internalVisibility class ${localType(name)}(${fields.joinToString()})")
        }
        for ((type, name) in variants) {
            output.appendLine("    $internalVisibility sealed interface ${localType(name)}")
            for ((tag, constructor) in type.constructors.withIndex()) {
                val case = variantCaseName(type, tag)
                if (constructor.fields.isEmpty()) {
                    output.appendLine("    $internalVisibility object $case : ${localType(name)}")
                } else {
                    val fields = type.fieldTypes(tag).mapIndexed { slot, field -> "val f$slot: ${typeName(field)}" }
                    output.appendLine("    $internalVisibility class $case(${fields.joinToString()}) : ${localType(name)}")
                }
            }
        }
    }

    private fun writeFiniteFloat64Truncation(output: StringBuilder) {
        val result = typeName(float64TruncatedIntLayout.type)
        output.appendLine("    private fun $finiteFloat64Truncation(value: kotlin.Double): $result {")
        output.appendLine("        val bits = value.toRawBits()")
        output.appendLine("        val exponent = ((bits ushr 52) and 0x7ffL).toInt()")
        output.appendLine("        val fraction = bits and 0x000f_ffff_ffff_ffffL")
        output.appendLine("        val significand = if (exponent == 0) fraction else fraction or 0x0010_0000_0000_0000L")
        output.appendLine("        val shift = if (exponent == 0) -1074 else exponent - 1075")
        // Shift the nonnegative significand before applying the sign, so truncation is toward zero.
        output.appendLine("        val magnitude = java.math.BigInteger.valueOf(significand).shiftLeft(shift)")
        output.appendLine("        val integer = if (bits < 0L) magnitude.negate() else magnitude")
        output.appendLine("        val exact = significand == 0L || shift + java.lang.Long.numberOfTrailingZeros(significand) >= 0")
        output.appendLine("        return $result(integer, exact)")
        output.appendLine("    }")
    }

    private fun writeTextConversions(output: StringBuilder) {
        for ((layout, name) in packedText) {
            val units = typeName(layout.units)
            val cons = variantCaseName(layout.units, layout.consTag)
            val codeUnit = variantField("cursor", layout.units.fieldProjection(layout.consTag, 0))
            output.appendLine("    private fun $name(value: $units): kotlin.String {")
            output.appendLine("        val text = StringBuilder()")
            output.appendLine("        var cursor = value")
            output.appendLine("        while (cursor is $cons) {")
            output.appendLine("            text.append($codeUnit)")
            output.appendLine("            cursor = cursor.f1")
            output.appendLine("        }")
            output.appendLine("        return text.toString()")
            output.appendLine("    }")
        }
        for ((layout, name) in unpackedText) {
            val units = typeName(layout.units)
            val nil = variantCaseValue(layout.units, layout.nilTag)
            val cons = variantCaseName(layout.units, layout.consTag)
            output.appendLine("    private fun $name(value: kotlin.String): $units {")
            output.appendLine("        var units: $units = $nil")
            output.appendLine("        for (index in value.indices.reversed()) units = $cons(value[index], units)")
            output.appendLine("        return units")
            output.appendLine("    }")
        }
    }
}

private fun String.kotlinTextExpression(): String = if (length <= 12_000) kotlinLiteral() else {
    // Each UTF-16 code unit needs at most three modified-UTF-8 bytes in a classfile constant.
    chunked(12_000).joinToString(", ", "listOf(", ").joinToString(\"\")", transform = String::kotlinLiteral)
}
