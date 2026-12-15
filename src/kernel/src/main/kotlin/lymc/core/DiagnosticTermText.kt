package lymc.core

import java.math.BigInteger

/** Stop visiting the term as soon as the display budget is exhausted, including shared subtrees. */
internal class DiagnosticTermText private constructor() {
    private val output = StringBuilder()
    private var depth = 0
    private object Full : RuntimeException(null, null, false, false)

    fun text(value: String) {
        val remaining = LIMIT - output.length
        if (value.length <= remaining) {
            output.append(value)
        } else {
            output.append(value, 0, remaining)
            throw Full
        }
    }

    fun node(body: () -> Unit) {
        if (depth == 32) {
            text("…")
            return
        }
        depth++
        body()
        depth--
    }

    fun binder(kind: String, name: String?, domain: () -> Unit, body: () -> Unit) {
        text(kind)
        text(name ?: "_")
        text(" : ")
        domain()
        text(". ")
        body()
        text(")")
    }

    fun surround(prefix: String, child: () -> Unit, suffix: String) {
        text(prefix)
        child()
        text(suffix)
    }

    fun pair(prefix: String, left: () -> Unit, separator: String, right: () -> Unit) {
        surround(prefix, {
            left()
            text(separator)
            right()
        }, ")")
    }

    fun binding(name: String?, type: () -> Unit, value: () -> Unit, body: () -> Unit) {
        text("(let ")
        text(name ?: "_")
        text(" : ")
        type()
        text(" = ")
        value()
        text(" in ")
        body()
        text(")")
    }

    fun projection(target: () -> Unit, name: String) = pair("(", target, ".", { text(name) })

    fun <T> constant(name: LName, levels: List<T>, level: (T) -> Unit) {
        text(name.value)
        if (levels.isEmpty()) return
        text(".{")
        levels.forEachIndexed { i, value ->
            if (i != 0) text(",")
            level(value)
        }
        text("}")
    }

    fun literal(value: CoreLiteral, wrapNat: Boolean) {
        fun integer(number: BigInteger) {
            val bits = number.bitLength()
            text(if (bits > 256) "…($bits bits)" else number.toString())
        }
        when (value) {
            is CoreLiteral.TextValue -> {
                val preview = if (value.value.length <= 128) value else CoreLiteral.TextValue(value.value.take(128) + "…")
                text(preview.renderSource())
            }
            is CoreLiteral.NatValue -> {
                if (wrapNat) text("Nat(")
                integer(value.value)
                if (wrapNat) text(")")
            }
            is CoreLiteral.IntValue -> integer(value.value)
            is CoreLiteral.ScalarValue -> text(value.renderScalar())
        }
    }

    companion object {
        private const val LIMIT = 1024

        fun render(body: DiagnosticTermText.() -> Unit): String {
            val writer = DiagnosticTermText()
            try {
                writer.body()
            } catch (_: Full) {
                writer.output.setCharAt(LIMIT - 1, '…')
            }
            return writer.output.toString()
        }
    }
}

/** Bounded rendering for diagnostics, including terms constructed by recursive searches. */
fun LymTerm.renderDiagnostic(): String = DiagnosticTermText.render { term(this@renderDiagnostic) }

private fun DiagnosticTermText.term(value: LymTerm): Unit = node {
    when (value) {
        is LymTerm.BVar -> {
            value.nameHint?.let(::text)
            text("#${value.index}")
        }
        is LymTerm.Sort -> if (value.level == PROP_SORT_LEVEL) text("Prop") else surround("Sort ", { level(value.level) }, "")
        is LymTerm.Const -> constant(value.name, value.levels, ::level)
        is LymTerm.App -> pair("(", { term(value.function) }, " ", { term(value.argument) })
        is LymTerm.Pi -> binder("(Pi ", value.nameHint, { term(value.domain) }, { term(value.codomain) })
        is LymTerm.Lam -> binder("(lambda ", value.nameHint, { term(value.domain) }, { term(value.body) })
        is LymTerm.Let -> binding(value.nameHint, { term(value.type) }, { term(value.value) }, { term(value.body) })
        is LymTerm.Literal -> literal(value.value, wrapNat = true)
        is LymTerm.Proj -> projection({ term(value.target) }, value.fieldName)
    }
}

/** Level constraints display the callee's unknowns separately from the caller's parameters. */
fun CoreLevel.renderDiagnostic(parameter: (Int) -> String): String =
    DiagnosticTermText.render { level(this@renderDiagnostic, parameter) }

private fun DiagnosticTermText.level(value: CoreLevel): Unit = level(value) { "u$it" }

private fun DiagnosticTermText.level(value: CoreLevel, parameter: (Int) -> String): Unit = node {
    when (value) {
        is CoreLevel.Fixed -> text(value.value.toString())
        is CoreLevel.Param -> text(parameter(value.id))
        is CoreLevel.Succ -> surround("(", { level(value.level, parameter) }, " + 1)")
        is CoreLevel.Max -> pair("max(", { level(value.left, parameter) }, ", ", { level(value.right, parameter) })
        is CoreLevel.IMax -> pair("imax(", { level(value.left, parameter) }, ", ", { level(value.right, parameter) })
    }
}
