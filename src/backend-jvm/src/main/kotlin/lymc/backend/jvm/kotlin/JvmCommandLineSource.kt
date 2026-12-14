package lymc.backend.jvm.kotlin

import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmCommandScalar
import lymc.backend.jvm.ir.JvmStringArguments
import lymc.backend.jvm.ir.JvmMatchProjection
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValueType
import lymc.launcher.JvmCommandLineAbi

internal val JvmCommandScalar.resultTag: String
    get() = when (this) {
        JvmCommandScalar.BOOL -> JvmCommandLineAbi.BOOL
        JvmCommandScalar.NAT -> JvmCommandLineAbi.NAT
        JvmCommandScalar.INT -> JvmCommandLineAbi.INT
        JvmCommandScalar.SIZE -> JvmCommandLineAbi.SIZE
        JvmCommandScalar.UINT16 -> JvmCommandLineAbi.UINT16
        JvmCommandScalar.INT32 -> JvmCommandLineAbi.INT32
        JvmCommandScalar.INT64 -> JvmCommandLineAbi.INT64
        JvmCommandScalar.FLOAT64 -> JvmCommandLineAbi.FLOAT64
        JvmCommandScalar.TEXT -> JvmCommandLineAbi.TEXT
    }

internal fun JvmCommandScalar.resultPayload(value: String): String = if (this == JvmCommandScalar.UINT16) "($value).code" else value

internal fun StringBuilder.writeCommandLineEntry(
    arguments: JvmStringArguments?,
    method: JvmStaticMethod,
    convertsSize: Boolean,
    typeName: (JvmValueType) -> String,
    constructVariant: (JvmValueType.Variant, Int, List<String>) -> String,
) {
    appendLine("    @kotlin.jvm.JvmStatic")
    appendLine("    fun ${JvmCommandLineAbi.MAIN}(args: Array<String>) {")
    val argument = if (arguments == null) {
        appendLine("        if (args.isNotEmpty()) {")
        appendLine("            System.err.println(\"execution error: expected 0 arguments, got \${args.size}\")")
        appendLine("            kotlin.system.exitProcess(1)")
        appendLine("        }")
        ""
    } else {
        val empty = constructVariant(arguments.type, arguments.empty, emptyList())
        val cons = constructVariant(arguments.type, arguments.cons, listOf("args[index]", "arguments"))
        appendLine("        var arguments: ${typeName(arguments.type)} = $empty")
        appendLine("        for (index in args.indices.reversed()) arguments = $cons")
        "arguments"
    }
    if (convertsSize) appendLine("        try {")
    val indent = if (convertsSize) "            " else "        "
    appendLine("${indent}println(\"result: \" + displayReturnValue(`${method.methodName}`($argument)))")
    if (convertsSize) {
        appendLine("        } catch (failure: ExecutionCapacityError) {")
        appendLine("            System.err.println(\"system Error: \" + failure.message)")
        appendLine("            kotlin.system.exitProcess(1)")
        appendLine("        }")
    }
    appendLine("    }")
}

internal fun StringBuilder.writeJvmResultFormatter(
    result: JvmCommandResult,
    kotlinType: String,
    typeName: (JvmValueType) -> String,
    variantCasePattern: (JvmValueType.Variant, Int) -> String,
    variantField: (String, JvmMatchProjection.VariantField) -> String,
) {
    val display = when (result) {
        is JvmCommandResult.Scalar -> {
            val payload = result.kind.resultPayload("value")
            if (result.kind == JvmCommandScalar.TEXT) {
                writeTextDisplay()
                "displayText($payload, nested = false)"
            } else "$payload.toString()"
        }
        JvmCommandResult.UnitResult -> "\"unit\""
        is JvmCommandResult.Record, is JvmCommandResult.NativeArray, is JvmCommandResult.Variant, is JvmCommandResult.BooleanTag -> {
            val encoding = KotlinResultEncoding(this, typeName, variantCasePattern, variantField)
            encoding.write(result, kotlinType)
            writeResultDisplay(encoding.emitsText)
            "displayResult(encodeResult(value))"
        }
        JvmCommandResult.Self, is JvmCommandResult.Peer -> error("the checked entry result cannot be a recursive field")
    }
    appendLine("    private fun displayReturnValue(value: $kotlinType): String = $display")
}

// Render the checked result iteratively, including lists deeper than the JVM stack.
private fun StringBuilder.writeResultDisplay(textResults: Boolean) {
    val textCase = if (textResults) {
        writeTextDisplay()
        "\"${JvmCommandLineAbi.TEXT}\" -> append(displayText(tokens[index++] as String, fields.isNotEmpty()))"
    } else ""
    appendLine("""
            private class DisplayFrame(val close: Char, var first: Boolean = true)

            private fun displayResult(tokens: List<Any>): String = buildString {
                val fields = ArrayDeque<DisplayFrame>()
                var index = 0
                while (index < tokens.size) {
                    val tag = tokens[index++]
                    if (tag == "${JvmCommandLineAbi.END}") {
                        append(fields.removeLast().close)
                        continue
                    }
                    fields.lastOrNull()?.let { frame ->
                        if (!frame.first) append(", ")
                        frame.first = false
                    }
                    when (tag) {
                        "${JvmCommandLineAbi.BOOL}", "${JvmCommandLineAbi.NAT}", "${JvmCommandLineAbi.INT}",
                        "${JvmCommandLineAbi.SIZE}", "${JvmCommandLineAbi.UINT16}",
                        "${JvmCommandLineAbi.INT32}", "${JvmCommandLineAbi.INT64}", "${JvmCommandLineAbi.FLOAT64}" -> append(tokens[index++])
                        $textCase
                        "${JvmCommandLineAbi.UNIT}" -> append("unit")
                        "${JvmCommandLineAbi.PAIR}", "${JvmCommandLineAbi.ARRAY}", "${JvmCommandLineAbi.CONSTRUCTOR}" -> {
                            if (tag == "${JvmCommandLineAbi.ARRAY}") append("Array")
                            if (tag == "${JvmCommandLineAbi.CONSTRUCTOR}") {
                                append(tokens[index++])
                                if (tokens[index] == "${JvmCommandLineAbi.END}") {
                                    index++
                                    continue
                                }
                            }
                            append('(')
                            fields.addLast(DisplayFrame(')'))
                        }
                        "${JvmCommandLineAbi.LIST}" -> {
                            append('[')
                            fields.addLast(DisplayFrame(']'))
                        }
                        "${JvmCommandLineAbi.ERASED_LIST}" -> append("List(length=").append(tokens[index++]).append(')')
                        else -> error("invalid JVM result tag")
                    }
                }
            }
    """.trimIndent().prependIndent("    "))
}

// Standalone display follows RuntimeValue.render and retains isolated UTF-16 code units.
private fun StringBuilder.writeTextDisplay() {
    appendLine("""
            private fun displayText(value: String, nested: Boolean): String {
                fun isPair(index: Int): Boolean = value[index].isHighSurrogate() &&
                    value.getOrNull(index + 1)?.isLowSurrogate() == true
                if (!nested) {
                    var index = 0
                    while (index < value.length) {
                        if (isPair(index)) index += 2
                        else if (value[index].isSurrogate()) break
                        else index++
                    }
                    if (index == value.length) return value
                }
                return buildString {
                    append('"')
                    var index = 0
                    while (index < value.length) {
                        if (isPair(index)) {
                            append(value[index++])
                            append(value[index++])
                        } else {
                            val unit = value[index++]
                            append(when (unit) {
                                '\\' -> "\\\\"
                                '"' -> "\\\""
                                '\'' -> "\\'"
                                '\n' -> "\\n"
                                '\r' -> "\\r"
                                '\t' -> "\\t"
                                else -> if (unit.isSurrogate() || unit.isISOControl()) {
                                    "\\u" + unit.code.toString(16).padStart(4, '0')
                                } else unit.toString()
                            })
                        }
                    }
                    append('"')
                }
            }
    """.trimIndent().prependIndent("    "))
}
