package lymc.frontend

enum class TokenKind {
    IDENT,
    INT,
    STRING,
    CHAR,
    KEYWORD,
    SYMBOL,
    EOF,
}

data class Token(
    val kind: TokenKind,
    val text: String,
    val span: SourceSpan,
    val error: String? = null,
    /** A bare @ may be an infix only with actual whitespace on both sides. */
    val spacedAt: Boolean = false,
) {
    fun isKeyword(value: String): Boolean = kind == TokenKind.KEYWORD && text == value
    fun isSymbol(value: String): Boolean = kind == TokenKind.SYMBOL && text == value
}

class Lexer(private val source: SourceFile) {
    private val text = source.text
    private val tokens = mutableListOf<Token>()
    private var index = 0
    private var line = 1
    private var column = 1

    fun lex(): List<Token> {
        while (!isAtEnd()) {
            val c = peek()
            when {
                c.isWhitespace() -> advance()
                c == '/' && peekNext() == '/' -> skipLineComment()
                c == '/' && peekNext() == '*' -> {
                    val start = mark()
                    if (!skipBlockComment()) {
                        tokens += Token(TokenKind.EOF, "<eof>", span(start), "unterminated block comment")
                        return tokens
                    }
                }
                isIdentifierStart(c) -> lexIdentifier()
                c.isDigit() -> lexInt()
                c == '"' -> lexString()
                c == '\'' -> lexChar()
                else -> lexSymbol()
            }
        }
        val loc = mark()
        tokens += token(TokenKind.EOF, "<eof>", SourceSpan(loc, loc))
        return tokens
    }

    private fun lexIdentifier() {
        val start = mark()
        while (!isAtEnd() && isIdentifierPart(peek())) {
            advance()
        }
        val raw = text.substring(start.offset, index)
        val kind = if (raw in keywords) TokenKind.KEYWORD else TokenKind.IDENT
        tokens += token(kind, raw, span(start))
    }

    private fun lexInt() {
        val start = mark()
        while (!isAtEnd() && peek().isDigit()) {
            advance()
        }
        tokens += token(TokenKind.INT, text.substring(start.offset, index), span(start))
    }

    private fun lexString() = lexQuoted('"', TokenKind.STRING)

    private fun lexChar() = lexQuoted('\'', TokenKind.CHAR)

    private fun lexQuoted(quote: Char, kind: TokenKind) {
        val start = mark()
        advance()
        val builder = StringBuilder()
        var error: String? = null
        while (!isAtEnd() && peek() != quote) {
            val c = advance()
            if (c == '\\' && !isAtEnd()) {
                val escaped = advance()
                when (escaped) {
                    'n' -> builder.append('\n')
                    'r' -> builder.append('\r')
                    't' -> builder.append('\t')
                    'b' -> builder.append('\b')
                    'f' -> builder.append('\u000c')
                    '\'', '"', '\\' -> builder.append(escaped)
                    'u' -> {
                        val digits = text.substring(index, (index + 4).coerceAtMost(text.length))
                        val code = digits.takeIf { it.length == 4 && it.all { digit -> digit.digitToIntOrNull(16) != null } }
                            ?.toIntOrNull(16)
                        if (code == null) {
                            error = error ?: "Unicode escape requires four hexadecimal digits"
                        } else {
                            repeat(4) { advance() }
                            builder.append(code.toChar())
                        }
                    }
                    else -> error = error ?: "unknown escape sequence \\$escaped"
                }
            } else {
                builder.append(c)
            }
        }
        if (!isAtEnd()) {
            advance()
        } else {
            error = error ?: "unterminated ${if (kind == TokenKind.CHAR) "character" else "string"} literal"
        }
        if (kind == TokenKind.CHAR && builder.length != 1) {
            error = error ?: "character literal must contain exactly one UTF-16 code unit"
        }
        tokens += Token(kind, builder.toString(), span(start), error)
    }

    private fun lexSymbol() {
        val start = mark()
        if (text.startsWith("..<", index)) {
            repeat(3) { advance() }
            tokens += token(TokenKind.SYMBOL, "..<", span(start))
            return
        }
        val two = if (index + 1 < text.length) text.substring(index, index + 2) else ""
        if (two in twoCharSymbols) {
            advance()
            advance()
            tokens += token(TokenKind.SYMBOL, two, span(start))
            return
        }
        val c = advance()
        if (c.isHighSurrogate() && !isAtEnd() && peek().isLowSurrogate()) advance()
        val spacedAt = c == '@' && text.getOrNull(start.offset - 1)?.isWhitespace() == true &&
            text.getOrNull(index)?.isWhitespace() == true
        tokens += Token(TokenKind.SYMBOL, text.substring(start.offset, index), span(start), spacedAt = spacedAt)
    }

    private fun skipLineComment() {
        while (!isAtEnd() && peek() != '\n') {
            advance()
        }
    }

    private fun skipBlockComment(): Boolean {
        advance()
        advance()
        while (!isAtEnd()) {
            if (peek() == '*' && peekNext() == '/') {
                advance()
                advance()
                return true
            }
            advance()
        }
        return false
    }

    private fun mark(): SourceLocation = SourceLocation(index, line, column, source.path)

    private fun span(start: SourceLocation): SourceSpan = SourceSpan(start, mark())

    private fun token(kind: TokenKind, text: String, span: SourceSpan): Token =
        Token(kind, text, span)

    private fun isAtEnd(): Boolean = index >= text.length

    private fun peek(): Char = text[index]

    private fun peekNext(): Char = if (index + 1 < text.length) text[index + 1] else '\u0000'

    private fun advance(): Char {
        val c = text[index]
        index += 1
        if (c == '\n') {
            line += 1
            column = 1
        } else {
            column += 1
        }
        return c
    }

    companion object {
        private val keywords = setOf(
            "package",
            "import",
            "as",
            "public",
            "private",
            "protected",
            "internal",
            "trusted",
            "fun",
            "mutual",
            "operator",
            "context",
            "withContext",
            "theorem",
            "axiom",
            "law",
            "proof",
            "val",
            "var",
            "ghost",
            "type",
            "class",
            "open",
            "abstract",
            "override",
            "inductive",
            "case",
            "object",
            "interface",
            "if",
            "else",
            "when",
            "is",
            "in",
            "return",
            "throw",
            "try",
            "catch",
            "finally",
            "while",
            "for",
            "break",
            "continue",
            "result",
            "check",
            "by",
            "with",
            "where",
            "forall",
            "exists",
            "true",
            "false",
            "this",
            "super",
            "Prop",
            "Type",
            "Sort",
            "universe",
            "Unit",
            "Nothing",
            "False",
            "Bool",
            "Int",
            "Nat",
            "unit",
        )

        // Keep |> and @@ intact during delimiter scans. Neither has a built-in operator binding.
        private val twoCharSymbols = setOf("==", "!=", "<=", ">=", "&&", "||", "->", "=>", "<-", "|>", "@@")

        internal fun isIdentifier(text: String): Boolean =
            text.isNotEmpty() && isIdentifierStart(text.first()) && text.all(::isIdentifierPart) && text !in keywords

        private fun isIdentifierStart(c: Char): Boolean =
            c == '_' || c.isLetter()

        private fun isIdentifierPart(c: Char): Boolean =
            isIdentifierStart(c) || c.isDigit() || c == '\'' || c.isMathlibNumericSuffix()

        private fun Char.isMathlibNumericSuffix(): Boolean =
            this in '\u2080'..'\u2089' ||
                this in '\u2070'..'\u2079' ||
                this == '\u00B9' ||
                this == '\u00B2' ||
                this == '\u00B3'
    }
}
