package lymc.frontend.ast

import lymc.frontend.SourceSpan

/** Recover the pattern in an argument position parsed by the proof pattern grammar. */
fun Expr.proofArgumentPattern(fail: (String, SourceSpan) -> Nothing): Pattern {
    fun headName(expr: Expr): String = when (expr) {
        is Expr.Name -> expr.value
        is Expr.BoolLiteral -> expr.value.toString()
        is Expr.Field -> expr.render()
        is Expr.TypeApply -> headName(expr.callee)
        else -> fail("expected constructor name in pattern, found ${expr.render()}", expr.span)
    }

    fun pattern(expr: Expr, root: Boolean): Pattern = when (expr) {
        is Expr.Binary if expr.op == ":" -> {
            val name = (expr.left as? Expr.Name)?.value ?: fail("pattern alias requires a plain binding name", expr.left.span)
            Pattern.Alias(name, pattern(expr.right, root = true), expr.span)
        }
        is Expr.Hole -> Pattern.Wildcard(expr.span)
        is Expr.BoolLiteral -> Pattern.Constructor(expr.value.toString(), emptyList(), expr.span)
        is Expr.UnitLiteral -> Pattern.Constructor("unit", emptyList(), expr.span)
        is Expr.Name -> if (root) {
            Pattern.Constructor(expr.value, emptyList(), expr.span, expr.resolution?.shortPatternCandidates)
        } else Pattern.Binding(expr.value, expr.span)
        is Expr.Field -> if (root) Pattern.Constructor(expr.render(), emptyList(), expr.span)
            else fail("nested constructor '${expr.render()}' requires parentheses, for example ${expr.render()}()", expr.span)
        is Expr.Call -> Pattern.Constructor(headName(expr.callee), expr.args.map { pattern(it, root = false) },
            expr.span, (expr.callee as? Expr.Name)?.resolution?.shortPatternCandidates)
        else -> fail("expected constructor pattern, found ${expr.render()}", expr.span)
    }

    return pattern(this, root = true)
}
