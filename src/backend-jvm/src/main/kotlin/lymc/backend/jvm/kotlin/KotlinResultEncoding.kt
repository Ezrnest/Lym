package lymc.backend.jvm.kotlin

import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmCommandScalar
import lymc.backend.jvm.ir.JvmMatchProjection
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.fieldProjection
import lymc.launcher.JvmCommandLineAbi

/** Emits typed reads and defers recursive result traversal to an explicit work stack. */
internal class KotlinResultEncoding(
    private val source: StringBuilder,
    private val typeName: (JvmValueType) -> String,
    private val casePattern: (JvmValueType.Variant, Int) -> String,
    private val variantField: (String, JvmMatchProjection.VariantField) -> String,
) {
    private val variants = linkedMapOf<JvmCommandResult.Variant, String>()
    private val pending = ArrayDeque<JvmCommandResult.Variant>()
    private var nextArray = 0
    var emitsText = false
        private set

    fun write(result: JvmCommandResult, kotlinType: String) {
        source.appendLine("""
            |    private class ResultEncoding {
            |        private val tokens = ArrayList<Any>()
            |        private val pending = ArrayDeque<() -> Unit>()
            |        fun emit(tag: String, payload: Any? = null) {
            |            tokens.add(tag)
            |            if (payload != null) tokens.add(payload)
            |        }
            |        fun begin(tag: String, payload: Any? = null) {
            |            emit(tag, payload)
            |            later { emit("${JvmCommandLineAbi.END}") }
            |        }
            |        fun later(action: () -> Unit) { pending.addLast(action) }
            |        fun finish(): List<Any> {
            |            while (pending.isNotEmpty()) pending.removeLast().invoke()
            |            return tokens
            |        }
            |    }
            |    private fun encodeResult(value: $kotlinType): List<Any> = ResultEncoding().apply {
        """.trimMargin())
        tokens(result, "value", "        ")
        source.appendLine("    }.finish()")
        while (pending.isNotEmpty()) {
            val variant = pending.removeFirst()
            writeVariant(variant, variants.getValue(variant))
        }
        if (nextArray > 0) source.appendLine("""
            |    private fun ResultEncoding.arrayItems(size: Int, index: Int, writeItem: (Int) -> Unit) {
            |        if (index == size) return
            |        later { arrayItems(size, index + 1, writeItem) }
            |        writeItem(index)
            |    }
        """.trimMargin())
    }

    private fun encoder(variant: JvmCommandResult.Variant): String = variants.getOrPut(variant) {
        pending.addLast(variant)
        "writeVariant${variants.size}"
    }

    private fun tokens(result: JvmCommandResult, value: String, indent: String, self: JvmCommandResult.Variant? = null) {
        when (result) {
            is JvmCommandResult.Scalar -> {
                if (result.kind == JvmCommandScalar.TEXT) emitsText = true
                line(indent, "emit(\"${result.kind.resultTag}\", ${result.kind.resultPayload(value)})")
            }
            is JvmCommandResult.BooleanTag -> line(indent,
                "begin(\"${JvmCommandLineAbi.CONSTRUCTOR}\", if ($value) ${result.whenTrue.kotlinLiteral()} else ${result.whenFalse.kotlinLiteral()})")
            is JvmCommandResult.Record -> {
                when (val format = result.format) {
                    JvmCommandResult.RecordFormat.Pair -> line(indent, "begin(\"${JvmCommandLineAbi.PAIR}\")")
                    is JvmCommandResult.RecordFormat.Constructor -> constructor(indent, format.name)
                }
                children(result.fields, value, indent)
            }
            is JvmCommandResult.NativeArray -> {
                val slot = nextArray++
                val array = "array$slot"
                val index = "index$slot"
                val element = "element$slot"
                line(indent, "val $array = $value")
                line(indent, "begin(\"${JvmCommandLineAbi.ARRAY}\")")
                line(indent, "arrayItems($array.size, 0) { $index ->")
                line("$indent    ", "val $element = $array[$index]")
                tokens(result.element, element, "$indent    ", self)
                line(indent, "}")
            }
            is JvmCommandResult.Variant -> line(indent, "${encoder(result)}($value)")
            JvmCommandResult.UnitResult -> line(indent, "emit(\"${JvmCommandLineAbi.UNIT}\")")
            JvmCommandResult.Self -> line(indent, "${encoder(checkNotNull(self))}($value)")
            is JvmCommandResult.Peer -> line(indent, "${encoder(checkNotNull(self).peer(result.classifier))}($value)")
        }
    }

    private fun children(
        fields: List<JvmCommandResult.Field>, value: String, indent: String, self: JvmCommandResult.Variant? = null,
        readField: (Int) -> String = { "$value.f$it" },
    ) {
        for (field in fields.asReversed()) {
            val operand = field.slot?.let(readField) ?: value
            line(indent, "later {")
            tokens(field.result, operand, "$indent    ", self)
            line(indent, "}")
        }
    }

    private fun writeVariant(result: JvmCommandResult.Variant, name: String) {
        val carrier = typeName(result.type)
        val list = result.list
        if (list != null) {
            writeList(result, list, name, carrier)
            return
        }
        line("    ", "private fun ResultEncoding.$name(value: $carrier) {")
        line("        ", "when (value) {")
        for ((tag, case) in result.cases.withIndex()) {
            line("            ", "${casePattern(result.type, tag)} -> {")
            constructor("                ", case.displayName)
            children(case.fields, "value", "                ", result) { slot ->
                variantField("value", result.type.fieldProjection(tag, slot))
            }
            line("            ", "}")
        }
        line("        ", "}")
        line("    ", "}")
    }

    private fun writeList(
        result: JvmCommandResult.Variant, list: JvmCommandResult.ListDisplay, name: String, carrier: String,
    ) {
        val empty = casePattern(result.type, list.empty)
        val cons = casePattern(result.type, list.cons)
        line("    ", "private fun ResultEncoding.$name(value: $carrier) {")
        if (!list.storesHead) {
            line("        ", "var current = value")
            line("        ", "var length = 0")
            line("        ", "while (current $cons) { length = java.lang.Math.incrementExact(length); current = current.f0 }")
            line("        ", "emit(\"${JvmCommandLineAbi.ERASED_LIST}\", length)")
            line("    ", "}")
            return
        }
        val items = "${name}Items"
        val (head, tail) = result.cases[list.cons].fields
        line("        ", "begin(\"${JvmCommandLineAbi.LIST}\")")
        line("        ", "$items(value)")
        line("    ", "}")
        line("    ", "private fun ResultEncoding.$items(value: $carrier) {")
        line("        ", "when (value) {")
        line("            ", "$empty -> Unit")
        line("            ", "$cons -> {")
        line("                ", "later { $items(value.f${tail.slot}) }")
        tokens(head.result, variantField("value", result.type.fieldProjection(list.cons, checkNotNull(head.slot))), "                ")
        line("            ", "}")
        line("        ", "}")
        line("    ", "}")
    }

    private fun constructor(indent: String, name: String) =
        line(indent, "begin(\"${JvmCommandLineAbi.CONSTRUCTOR}\", ${name.kotlinLiteral()})")

    private fun line(indent: String, code: String) { source.appendLine(indent + code) }
}

internal fun String.kotlinLiteral(): String = buildString {
    append('"')
    for (unit in this@kotlinLiteral) {
        if (unit in ' '..'~' && unit != '"' && unit != '\\' && unit != '$') append(unit)
        else append("\\u").append(unit.code.toString(16).padStart(4, '0'))
    }
    append('"')
}
