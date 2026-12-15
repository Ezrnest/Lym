package lymc.frontend

internal const val missingOperatorSpecMessage = "operator declaration requires operator(\"token\") or operator(\"token\", fixity)"

enum class SourceOperatorFixity {
    PREFIX,
    INFIX,
    INFIXL,
    INFIXR,
    POSTFIX,
    ;

    val arity: Int
        get() = when (this) {
            PREFIX, POSTFIX -> 1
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
        SourceOperatorMetadata("^", "pow", 2, SourceOperatorFixity.INFIXR, 85),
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

    private val byPosition = fixedOperators.associateBy { it.position }
    private val byTokenFixityAndArity = fixedOperators.associateBy { OperatorFixityKey(it.token, it.fixity, it.arity) }
    private val byToken = fixedOperators.groupBy { it.token }
    val all: List<SourceOperatorMetadata> = fixedOperators

    fun forToken(token: String, arity: Int): SourceOperatorMetadata? =
        byPosition[OperatorPositionKey(token, prefix = arity == 1)]?.takeIf { it.arity == arity }

    fun forTokenAndFixity(token: String, fixity: SourceOperatorFixity): SourceOperatorMetadata? =
        byTokenFixityAndArity[OperatorFixityKey(token, fixity, fixity.arity)]

    fun allowedFixities(token: String): Set<SourceOperatorFixity> =
        byToken[token].orEmpty().map { it.fixity }.toSet()

    fun canonicalNameForToken(token: String, arity: Int, postfix: Boolean = false): String? =
        if (postfix) postfixName(token).takeIf { arity == 1 }
        else forToken(token, arity)?.canonicalName ?: customCanonicalName(token, arity)

    fun tokenForCanonicalName(name: String, arity: Int): String? {
        if (arity !in 1..2) return null
        all.firstOrNull { it.arity == arity && it.canonicalName == name }?.let { return it.token }
        val fixity = when {
            arity == 2 -> SourceOperatorFixity.INFIX
            name.startsWith(postfixName("")) -> SourceOperatorFixity.POSTFIX
            else -> SourceOperatorFixity.PREFIX
        }
        val prefix = if (fixity == SourceOperatorFixity.POSTFIX) postfixName("") else customCanonicalName("", arity)
        if (!name.startsWith(prefix)) return null
        return name.removePrefix(prefix).takeIf { customOperator(it, fixity, 0) != null }
    }

    private fun postfixName(token: String) = "operator/postfix/$token"

    /** A prefix such as ! leaves its position after an operand available. */
    private fun usesBuiltinSyntax(token: String, fixity: SourceOperatorFixity): Boolean =
        token in byToken && (fixity != SourceOperatorFixity.POSTFIX || forToken(token, 2) != null)

    /** Delimiters, comment introducers and fixed syntax must stay visible to the lexer. */
    private fun invalidCustomSpelling(token: String, fixity: SourceOperatorFixity): String? {
        if (Lexer.isIdentifier(token)) return when {
            token == "_" || token == "using" || token == "gives" -> "operator '$token' is reserved for language syntax"
            fixity == SourceOperatorFixity.POSTFIX -> "postfix operator '$token' requires a symbol"
            else -> null
        }
        if (token == "@") return if (fixity.arity == 2) null else "operator '@' is only available as an infix"
        if (token == "|>" || token == "@@") return null
        if (token.isEmpty()) return "custom operator requires a nonempty symbol"
        if (token == "|" || token.contains("//") || token.contains("/*") || token.contains("*/")) {
            return "operator '$token' is reserved for language syntax"
        }
        var index = 0
        while (index < token.length) {
            val point = token.codePointAt(index)
            if (point < 128) {
                if (point.toChar() !in "+-*/%!&|^~$") return "operator '$token' contains a reserved or invalid character"
            } else when (Character.getType(point).toByte()) {
                Character.MATH_SYMBOL, Character.CURRENCY_SYMBOL, Character.MODIFIER_SYMBOL,
                Character.OTHER_SYMBOL, Character.OTHER_PUNCTUATION, Character.DASH_PUNCTUATION -> Unit
                else -> return "operator '$token' requires visible symbols or punctuation"
            }
            index += Character.charCount(point)
        }
        return null
    }

    /** Shared construction for file-local syntax and imported library metadata. */
    fun customOperator(token: String, fixity: SourceOperatorFixity, precedence: Int): SourceOperatorMetadata? {
        if (usesBuiltinSyntax(token, fixity) || invalidCustomSpelling(token, fixity) != null ||
            precedence !in 0 until Int.MAX_VALUE) return null
        val name = if (fixity == SourceOperatorFixity.POSTFIX) postfixName(token) else customCanonicalName(token, fixity.arity)
        return SourceOperatorMetadata(token, name, fixity.arity, fixity, precedence,
            isBuiltin = false)
    }

    fun syntaxMetadataForSpec(spec: SourceOperatorSpec): SourceOperatorMetadata? {
        val fixity = spec.fixity ?: return null // Only built-ins, already present in the parser's table.
        return metadataForDeclaredSpec(spec, fixity.arity)
    }

    /** Index the operator keyword in the original token stream, before parsing any expressions. */
    fun declaredOperators(tokens: List<Token>): List<Pair<Int, SourceOperatorMetadata>> = buildList {
        for (index in tokens.indices) {
            if (!tokens[index].isKeyword("operator") || index + 7 >= tokens.size) continue
            if (!tokens[index + 1].isSymbol("(") || tokens[index + 2].kind != TokenKind.STRING ||
                !tokens[index + 3].isSymbol(",") || !tokens[index + 5].isSymbol(",") ||
                tokens[index + 6].kind != TokenKind.INT || !tokens[index + 7].isSymbol(")")) continue
            val fixity = tokens[index + 4].takeIf { it.kind == TokenKind.IDENT || it.kind == TokenKind.KEYWORD }
                ?.text?.let(SourceOperatorFixity::fromSource) ?: continue
            val precedence = tokens[index + 6].text.toIntOrNull() ?: continue
            val metadata = customOperator(tokens[index + 2].text, fixity, precedence) ?: continue
            add(index to metadata)
        }
    }

    fun parserOperatorsFrom(
        tokens: List<Token>, diagnostics: DiagnosticBag = DiagnosticBag(),
        importedOperators: List<SourceOperatorMetadata> = emptyList(),
    ): List<SourceOperatorMetadata> {
        val local = declaredOperators(tokens)
        if (local.isEmpty() && importedOperators.isEmpty()) return fixedOperators
        val visible = byPosition.toMutableMap()
        fun register(metadata: SourceOperatorMetadata, span: SourceSpan?) {
            val key = metadata.position
            val previous = visible.putIfAbsent(key, metadata)
            if (previous != null && previous != metadata) {
                diagnostics.error("conflicting operator syntax for '${metadata.token}': " +
                    "${previous.fixity.sourceName} ${previous.precedence} and ${metadata.fixity.sourceName} ${metadata.precedence}", span)
            }
        }
        val header = tokens.firstOrNull { it.isKeyword("import") } ?: tokens.firstOrNull()
        for (metadata in importedOperators) {
            val checked = if (metadata.isBuiltin) forToken(metadata.token, metadata.arity)
                else customOperator(metadata.token, metadata.fixity, metadata.precedence)
            if (checked != metadata) diagnostics.error("invalid imported operator '${metadata.token}'", header?.span)
            else register(metadata, header?.span)
        }
        for ((index, metadata) in local) register(metadata, tokens[index].span)
        return visible.values.toList()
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
        if (usesBuiltinSyntax(spec.token, spec.fixity)) {
            if (spec.precedence != null) return null
            return forTokenAndFixity(spec.token, spec.fixity)
        }
        return spec.precedence?.let { customOperator(spec.token, spec.fixity, it) }
    }

    private fun unsupportedSpecMessage(spec: SourceOperatorSpec, arity: Int): String {
        if (spec.token !in byToken) invalidCustomSpelling(spec.token, spec.fixity ?: SourceOperatorFixity.INFIX)
            ?.let { return it }
        if (spec.fixity == null) {
            return if (allowedFixities(spec.token).isEmpty()) "custom operator '${spec.token}' must specify fixity and precedence"
                else "built-in operator '${spec.token}' does not support arity $arity"
        }
        if (spec.fixity.arity != arity) {
            return "operator '${spec.token}' with ${spec.fixity.sourceName} expects ${spec.fixity.arity} value parameter(s), found $arity"
        }
        val builtinFixities = allowedFixities(spec.token)
        if (usesBuiltinSyntax(spec.token, spec.fixity)) {
            if (spec.precedence != null) {
                return "built-in operator '${spec.token}' must not specify precedence; use operator(\"${spec.token}\", ${spec.fixity.sourceName})"
            }
            val allowed = builtinFixities.map { it.sourceName }.sorted().joinToString()
            return "built-in operator '${spec.token}' does not allow fixity ${spec.fixity.sourceName}; allowed: $allowed"
        }
        if (spec.precedence == null) {
            return "custom operator '${spec.token}' must specify precedence; use operator(\"${spec.token}\", ${spec.fixity.sourceName}, <precedence>)"
        }
        if (spec.precedence !in 0 until Int.MAX_VALUE) return "operator precedence must be between 0 and ${Int.MAX_VALUE - 1}"
        return "operator '${spec.token}' is not a supported source operator"
    }

    private fun customCanonicalName(token: String, arity: Int): String =
        "operator/$arity/$token"
}

// Infix and postfix compete for the same token following an operand.
private data class OperatorPositionKey(val token: String, val prefix: Boolean)

private val SourceOperatorMetadata.position: OperatorPositionKey
    get() = OperatorPositionKey(token, fixity == SourceOperatorFixity.PREFIX)

private data class OperatorFixityKey(
    val value: String,
    val fixity: SourceOperatorFixity,
    val arity: Int,
)
