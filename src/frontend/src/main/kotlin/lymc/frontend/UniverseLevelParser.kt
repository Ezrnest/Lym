package lymc.frontend

import lymc.frontend.ast.LevelAst

/** Shared by type syntax and explicit constant universe applications. */
internal class UniverseLevelParser(
    private val tokens: List<Token>,
    var index: Int,
    private val diagnostics: DiagnosticBag,
) {
    fun parse(): LevelAst {
        var result = atom()
        while (peek()?.isSymbol("+") == true) {
            index++
            val amount = peek()
            if (amount?.kind != TokenKind.INT || amount.text != "1") {
                diagnostics.error("universe successor must be '+ 1'", amount?.span ?: result.span)
                if (amount?.kind == TokenKind.INT) index++
                break
            }
            index++
            result = LevelAst.Succ(result, SourceSpan(result.span.start, amount.span.end))
        }
        return result
    }

    private fun atom(): LevelAst {
        val token = tokens.getOrElse(index) { tokens.last() }
        index++
        return when {
            token.kind == TokenKind.INT -> {
                val value = token.text.toIntOrNull()
                if (value == null || value < 0 || value == Int.MAX_VALUE) {
                    diagnostics.error("universe level must be a non-negative supported integer", token.span)
                }
                LevelAst.Fixed(value?.takeIf { it >= 0 && it < Int.MAX_VALUE } ?: 0, token.span)
            }
            token.isSymbol("(") -> {
                val level = parse()
                expect(")", token.span)
                level
            }
            token.kind == TokenKind.IDENT -> {
                if (token.text in setOf("max", "imax") && peek()?.isSymbol("(") == true) {
                    index++
                    val left = parse()
                    expect(",", token.span)
                    val right = parse()
                    val end = expect(")", token.span)
                    val span = SourceSpan(token.span.start, end.end)
                    if (token.text == "max") LevelAst.Max(left, right, span) else LevelAst.IMax(left, right, span)
                } else LevelAst.Name(token.text, token.span)
            }
            else -> {
                diagnostics.error("expected universe level", token.span)
                LevelAst.Fixed(0, token.span)
            }
        }
    }

    private fun peek(): Token? = tokens.getOrNull(index)

    private fun expect(symbol: String, fallback: SourceSpan): SourceSpan {
        val token = peek()
        if (token?.isSymbol(symbol) == true) {
            index++
            return token.span
        }
        diagnostics.error("expected '$symbol' in universe level", token?.span ?: fallback)
        return token?.span ?: fallback
    }
}
