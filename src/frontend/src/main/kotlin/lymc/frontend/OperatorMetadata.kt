package lymc.frontend

internal const val missingOperatorSpecMessage = "operator declaration requires operator(\"token\") or operator(\"token\", fixity)"

enum class SourceOperatorFixity {
    PREFIX,
    INFIX,
    INFIXL,
    INFIXR,
    ;

    val arity: Int
        get() = when (this) {
            PREFIX -> 1
            INFIX, INFIXL, INFIXR -> 2
        }

    val isRightAssociative: Boolean
        get() = this == INFIXR

    val sourceName: String
        get() = name.lowercase()

    companion object {
        fun fromSource(text: String): SourceOperatorFixity? =
            entries.firstOrNull { it.sourceName == text }

        fun displayValues(): String =
            entries.joinToString { it.sourceName }
    }
}

data class SourceOperatorSpec(
    val token: String,
    /** A built-in symbol may take its fixity from the number of operands. */
    val fixity: SourceOperatorFixity?,
    val precedence: Int?,
    val span: SourceSpan,
)

data class SourceOperatorMetadata(
    val token: String,
    val canonicalName: String,
    val arity: Int,
    val fixity: SourceOperatorFixity,
    val precedence: Int,
    val isBuiltin: Boolean = true,
)

data class SourceOperatorDeclarationMetadata(
    val token: String,
    val canonicalName: String,
    val arity: Int,
    val fixity: SourceOperatorFixity,
    val precedence: Int,
    val callableName: String,
    val span: SourceSpan,
)

object SourceOperators {
    private val fixedOperators = listOf(
        SourceOperatorMetadata("+", "unaryPlus", 1, SourceOperatorFixity.PREFIX, 80),
        SourceOperatorMetadata("+", "plus", 2, SourceOperatorFixity.INFIXL, 65),
        SourceOperatorMetadata("-", "unaryMinus", 1, SourceOperatorFixity.PREFIX, 80),
        SourceOperatorMetadata("-", "minus", 2, SourceOperatorFixity.INFIXL, 65),
        SourceOperatorMetadata("*", "times", 2, SourceOperatorFixity.INFIXL, 70),
        SourceOperatorMetadata("/", "div", 2, SourceOperatorFixity.INFIXL, 70),
        SourceOperatorMetadata("%", "rem", 2, SourceOperatorFixity.INFIXL, 70),
        SourceOperatorMetadata("<", "lt", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata("<=", "le", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata("≤", "le", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata(">", "gt", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata(">=", "ge", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata("≥", "ge", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata("==", "valueEquals", 2, SourceOperatorFixity.INFIX, 50),
        SourceOperatorMetadata("&&", "and", 2, SourceOperatorFixity.INFIXR, 35),
        SourceOperatorMetadata("∧", "and", 2, SourceOperatorFixity.INFIXR, 35),
        SourceOperatorMetadata("||", "or", 2, SourceOperatorFixity.INFIXR, 30),
        SourceOperatorMetadata("∨", "or", 2, SourceOperatorFixity.INFIXR, 30),
        SourceOperatorMetadata("!", "not", 1, SourceOperatorFixity.PREFIX, 40),
        SourceOperatorMetadata("¬", "not", 1, SourceOperatorFixity.PREFIX, 40),
        SourceOperatorMetadata("->", "imp", 2, SourceOperatorFixity.INFIXR, 25),
        SourceOperatorMetadata("↔", "iff", 2, SourceOperatorFixity.INFIX, 20),
    )

    private val byTokenAndArity = fixedOperators.associateBy { OperatorKey(it.token, it.arity) }
    private val byTokenFixityAndArity = fixedOperators.associateBy { OperatorFixityKey(it.token, it.fixity, it.arity) }
    private val byToken = fixedOperators.groupBy { it.token }
    val all: List<SourceOperatorMetadata> = fixedOperators

    fun forToken(token: String, arity: Int): SourceOperatorMetadata? =
        byTokenAndArity[OperatorKey(token, arity)]

    fun forTokenAndFixity(token: String, fixity: SourceOperatorFixity): SourceOperatorMetadata? =
        byTokenFixityAndArity[OperatorFixityKey(token, fixity, fixity.arity)]

    fun allowedFixities(token: String): Set<SourceOperatorFixity> =
        byToken[token].orEmpty().map { it.fixity }.toSet()

    fun canonicalNameForToken(token: String, arity: Int): String? =
        forToken(token, arity)?.canonicalName ?: customCanonicalName(token, arity)

    internal fun tokenForCanonicalName(name: String, arity: Int): String? {
        all.firstOrNull { it.arity == arity && it.canonicalName == name }?.let { return it.token }
        val prefix = customCanonicalName("", arity)
        if (!name.startsWith(prefix)) return null
        return name.removePrefix(prefix).takeIf { it.isNotBlank() && it != "#" && it !in byToken }
    }

    fun syntaxMetadataForSpec(spec: SourceOperatorSpec): SourceOperatorMetadata? {
        val fixity = spec.fixity ?: return null // Only built-ins, already present in the parser's table.
        return if (spec.token == "#") null else forTokenAndFixity(spec.token, fixity)
            ?: spec.precedence?.let { precedence ->
                SourceOperatorMetadata(
                    token = spec.token,
                    canonicalName = customCanonicalName(spec.token, fixity.arity),
                    arity = fixity.arity,
                    fixity = fixity,
                    precedence = precedence,
                    isBuiltin = false,
                )
            }
    }

    fun parserOperatorsFrom(tokens: List<Token>): List<SourceOperatorMetadata> {
        val custom = mutableListOf<SourceOperatorMetadata>()
        var index = 0
        while (index < tokens.size) {
            val token = tokens[index]
            if (token.isKeyword("operator") && tokens.getOrNull(index + 1)?.isSymbol("(") == true) {
                val operatorToken = tokens.getOrNull(index + 2)
                val comma = tokens.getOrNull(index + 3)
                val fixityToken = tokens.getOrNull(index + 4)
                val maybeSecondComma = tokens.getOrNull(index + 5)
                val maybePrecedence = tokens.getOrNull(index + 6)
                if (
                    operatorToken?.kind == TokenKind.STRING &&
                    comma?.isSymbol(",") == true &&
                    (fixityToken?.kind == TokenKind.IDENT || fixityToken?.kind == TokenKind.KEYWORD)
                ) {
                    val fixity = SourceOperatorFixity.fromSource(fixityToken.text)
                    val precedence = if (maybeSecondComma?.isSymbol(",") == true) {
                        maybePrecedence?.text?.toIntOrNull()
                    } else {
                        null
                    }
                    if (fixity != null) {
                        syntaxMetadataForSpec(SourceOperatorSpec(operatorToken.text, fixity, precedence, token.span))
                            ?.takeIf { !it.isBuiltin }
                            ?.let { custom += it }
                    }
                }
            }
            index += 1
        }
        return (fixedOperators + custom).distinctBy { OperatorKey(it.token, it.arity) }
    }

    fun forDeclaration(
        callableName: String,
        arity: Int,
        span: SourceSpan,
        spec: SourceOperatorSpec?,
    ): SourceOperatorDeclarationMetadata? {
        val metadata = spec?.let { metadataForDeclaredSpec(it, arity) } ?: return null
        return SourceOperatorDeclarationMetadata(
            token = metadata.token,
            canonicalName = metadata.canonicalName,
            arity = metadata.arity,
            fixity = metadata.fixity,
            precedence = metadata.precedence,
            callableName = callableName,
            span = span,
        )
    }

    fun unsupportedDeclarationMessage(arity: Int, spec: SourceOperatorSpec?): String =
        if (spec == null) missingOperatorSpecMessage else unsupportedSpecMessage(spec, arity)

    private fun metadataForDeclaredSpec(spec: SourceOperatorSpec, arity: Int): SourceOperatorMetadata? {
        if (spec.fixity == null) return forToken(spec.token, arity)?.takeIf { spec.precedence == null }
        if (spec.fixity.arity != arity) return null
        val builtinFixities = allowedFixities(spec.token)
        if (builtinFixities.isNotEmpty()) {
            if (spec.precedence != null) return null
            return forTokenAndFixity(spec.token, spec.fixity)
        }
        return spec.precedence?.let { precedence ->
            SourceOperatorMetadata(
                token = spec.token,
                canonicalName = customCanonicalName(spec.token, arity),
                arity = arity,
                fixity = spec.fixity,
                precedence = precedence,
                isBuiltin = false,
            )
        }
    }

    private fun unsupportedSpecMessage(spec: SourceOperatorSpec, arity: Int): String {
        if (spec.fixity == null) {
            return if (allowedFixities(spec.token).isEmpty()) "custom operator '${spec.token}' must specify fixity and precedence"
                else "built-in operator '${spec.token}' does not support arity $arity"
        }
        if (spec.fixity.arity != arity) {
            return "operator '${spec.token}' with ${spec.fixity.sourceName} expects ${spec.fixity.arity} value parameter(s), found $arity"
        }
        val builtinFixities = allowedFixities(spec.token)
        if (builtinFixities.isNotEmpty()) {
            if (spec.precedence != null) {
                return "built-in operator '${spec.token}' must not specify precedence; use operator(\"${spec.token}\", ${spec.fixity.sourceName})"
            }
            val allowed = builtinFixities.map { it.sourceName }.sorted().joinToString()
            return "built-in operator '${spec.token}' does not allow fixity ${spec.fixity.sourceName}; allowed: $allowed"
        }
        if (spec.precedence == null) {
            return "custom operator '${spec.token}' must specify precedence; use operator(\"${spec.token}\", ${spec.fixity.sourceName}, <precedence>)"
        }
        return "operator '${spec.token}' is not a supported source operator"
    }

    private fun customCanonicalName(token: String, arity: Int): String =
        "operator/$arity/$token"
}

private data class OperatorKey(
    val value: String,
    val arity: Int,
)

private data class OperatorFixityKey(
    val value: String,
    val fixity: SourceOperatorFixity,
    val arity: Int,
)
