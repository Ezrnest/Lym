package lymc.core

fun LymTerm.render(): String = when (this) {
    is LymTerm.BVar -> nameHint?.let { "$it#$index" } ?: "#$index"
    is LymTerm.Sort -> level.renderSort()
    is LymTerm.Const -> renderCoreConst(name, levels)
    is LymTerm.App -> "(${function.render()} ${argument.render()})"
    is LymTerm.Pi -> "(Pi ${nameHint.renderBinderName()} : ${domain.render()}. ${codomain.render()})"
    is LymTerm.Lam -> "(lambda ${nameHint.renderBinderName()} : ${domain.render()}. ${body.render()})"
    is LymTerm.Let -> "(let ${nameHint.renderBinderName()} : ${type.render()} = ${value.render()} in ${body.render()})"
    is LymTerm.Literal -> value.render()
    is LymTerm.Proj -> "(${target.render()}.$fieldName)"
}

private fun String?.renderBinderName(): String =
    this ?: "_"

private fun renderCoreConst(name: LName, levels: List<CoreLevel>): String =
    if (levels.isEmpty()) name.value else "${name.value}.{${levels.joinToString(",") { it.render() }}}"

private fun CoreLiteral.render(): String = when (this) {
    is CoreLiteral.ScalarValue -> renderScalar()
    is CoreLiteral.TextValue -> renderSource()
    is CoreLiteral.NatValue -> "Nat($value)"
    is CoreLiteral.IntValue -> value.toString()
}

private fun CoreLevel.renderSort(): String =
    if (normalize() == PROP_SORT_LEVEL) {
        "Prop"
    } else {
        "Sort ${render()}"
    }

fun CoreLevel.render(): String = when (this) {
    is CoreLevel.Fixed -> value.toString()
    is CoreLevel.Param -> "u$id"
    is CoreLevel.Succ -> "(${level.render()} + 1)"
    is CoreLevel.Max -> "max(${left.render()}, ${right.render()})"
    is CoreLevel.IMax -> "imax(${left.render()}, ${right.render()})"
}

internal fun List<Int>.renderUniverseParameterList(): String =
    joinToString(prefix = "[", postfix = "]") { "?u$it" }
