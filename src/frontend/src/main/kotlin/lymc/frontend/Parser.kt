package lymc.frontend

import lymc.frontend.ast.*

private fun callableModifier(token: Token): FunModifier? = when (token.text) {
    "pure" -> FunModifier.PURE
    "terminating" -> FunModifier.TERMINATING
    "total" -> FunModifier.TOTAL
    else -> null
}

private fun startsCallableType(tokens: List<Token>, index: Int): Boolean =
    tokens.getOrNull(index)?.isKeyword("fun") == true && tokens.getOrNull(index + 1)?.isSymbol("(") == true

private fun Token?.isSpecificationName(): Boolean = this?.kind == TokenKind.IDENT || this?.kind == TokenKind.KEYWORD

private fun Token.withSpecificationPrefix(prefix: Token): Token =
    copy(span = SourceSpan(prefix.span.start, span.end))

/** Compound symbols are contiguous. Word operators require a same-line gap from their operands. */
private class OperatorSpelling(val metadata: SourceOperatorMetadata) {
    val parts = if (metadata.isBuiltin || metadata.token.length == 1) listOf(metadata.token)
        else Lexer(SourceFile("<operator>", metadata.token)).lex().dropLast(1).map { it.text }

    fun matches(tokens: List<Token>, index: Int): Boolean {
        val first = tokens[index]
        if (first.kind == TokenKind.IDENT) {
            val next = tokens.getOrNull(index + 1) ?: return false
            if (next.span.start.line != first.span.end.line || next.span.start.offset == first.span.end.offset) return false
            if (metadata.fixity == SourceOperatorFixity.PREFIX) {
                // Keep a bare function value and explicit f(x), f<T>, f.x and f - x intact.
                return when (next.kind) {
                    TokenKind.IDENT, TokenKind.INT, TokenKind.CHAR, TokenKind.STRING -> true
                    TokenKind.KEYWORD -> next.text in setOf("true", "false", "this", "super", "unit", "result", "Nat",
                        "Int", "Bool", "Unit", "Nothing", "Prop", "Type", "Sort", "False")
                    else -> next.isSymbol("(")
                }
            }
            val left = tokens.getOrNull(index - 1) ?: return false
            return left.span.end.line == first.span.start.line && left.span.end.offset < first.span.start.offset
        }
        if (metadata.fixity == SourceOperatorFixity.POSTFIX &&
            tokens.getOrNull(index - 1)?.span?.end?.offset != first.span.start.offset) return false
        if (metadata.token == "@") {
            val at = tokens[index]
            val line = at.span.start.line
            return at.spacedAt && tokens.getOrNull(index - 1)?.span?.end?.line == line &&
                tokens.getOrNull(index + 1)?.span?.start?.line == line
        }
        for (offset in 1 until parts.size) {
            val part = tokens.getOrNull(index + offset) ?: return false
            if (!part.isSymbol(parts[offset]) ||
                tokens[index + offset - 1].span.end.offset != part.span.start.offset) return false
        }
        return true
    }
}

private class OperatorPosition(operators: List<SourceOperatorMetadata>) {
    private val candidates = operators.sortedByDescending { it.token.length }.map(::OperatorSpelling).groupBy { it.parts.first() }

    fun match(tokens: List<Token>, index: Int): OperatorSpelling? {
        val first = tokens.getOrNull(index) ?: return null
        if (first.kind != TokenKind.SYMBOL && first.kind != TokenKind.IDENT) return null
        return candidates[first.text]?.firstOrNull { it.matches(tokens, index) }
    }
}

/** One binding table for terms, type annotations and the embedded terms of callable signatures. */
private class OperatorSyntax(operators: List<SourceOperatorMetadata>) {
    val arrow = operators.first { it.token == "->" }
    private val inequality = operators.first { it.token == "==" }.copy(token = "!=")
    private val range = SourceOperatorMetadata("..<", "range", 2, SourceOperatorFixity.INFIXL, 55)
    private val continuation = OperatorPosition(operators.filter { it.fixity != SourceOperatorFixity.PREFIX } + inequality + range)
    private val leading = OperatorPosition(operators.filter { it.fixity == SourceOperatorFixity.PREFIX })

    fun prefix(tokens: List<Token>, index: Int): OperatorSpelling? {
        val candidate = leading.match(tokens, index) ?: return null
        // A declared prefix function can itself be the left operand in "sqrt compose g".
        if (tokens[index].kind == TokenKind.IDENT && continuation.match(tokens, index + 1) != null) return null
        return candidate
    }

    fun afterOperand(tokens: List<Token>, index: Int, minimum: Int): OperatorSpelling? =
        continuation.match(tokens, index)?.takeIf { it.metadata.precedence >= minimum }
}

private val SourceOperatorMetadata.rightMinimum: Int
    get() = if (fixity.isRightAssociative) precedence else precedence + 1

// Angle brackets can delimit type arguments or compare values. A comparison nested in
// parentheses or a predicate block cannot close the surrounding application.
private fun OperatorSyntax.matchingAngleIndex(tokens: List<Token>, index: Int): Int? {
    var depth = 0
    var paren = 0
    var brace = 0
    for (offset in index until tokens.size) {
        val token = tokens[offset]
        if (paren == 0 && brace == 0) {
            when {
                token.isSymbol(")") || token.isSymbol("]") || token.isSymbol("}") || token.isSymbol(";") ||
                    token.isSymbol("=") || token.isKeyword("return") || token.isKeyword("val") ||
                    token.isKeyword("var") || token.isKeyword("fun") && !startsCallableType(tokens, offset) ||
                    token.isKeyword("check") || token.isKeyword("while") || token.isKeyword("for") -> return null
                token.isSymbol("<") -> depth++
                token.isSymbol(">") -> {
                    depth--
                    if (depth == 0) {
                        // x < y && z > w has another operand, unlike f<P && Q>(x).
                        val next = tokens.getOrNull(offset + 1)
                        if (next != null && next.span.start.line == token.span.end.line &&
                            (next.kind == TokenKind.INT || next.kind == TokenKind.IDENT && afterOperand(tokens, offset + 1, 0) == null ||
                                next.isKeyword("true") || next.isKeyword("false"))) return null
                        return offset
                    }
                }
            }
        }
        if (token.isSymbol("(")) paren++
        if (token.isSymbol(")")) paren--
        if (token.isSymbol("{")) brace++
        if (token.isSymbol("}")) brace--
        if (token.kind == TokenKind.EOF) return null
    }
    return null
}

class Parser private constructor(
    private val tokens: List<Token>,
    private val diagnostics: DiagnosticBag,
    private val operatorSyntax: OperatorSyntax,
    private val contractImports: ContractImports = ContractImports(),
) {
    constructor(
        tokens: List<Token>, diagnostics: DiagnosticBag = DiagnosticBag(),
        importedOperators: List<SourceOperatorMetadata> = emptyList(),
    ) : this(tokens, diagnostics, OperatorSyntax(SourceOperators.parserOperatorsFrom(tokens, diagnostics, importedOperators))) {
        for (token in tokens) token.error?.let { diagnostics.error(it, token.span) }
    }

    private var index = 0
    private val totalSource = tokens.firstOrNull()?.span?.permitsLanguageExceptions == false

    /** Read the package and imports without requiring expression syntax from the imported modules. */
    fun parseHeader(): Program {
        val start = current().span.start
        val isTrusted = matchKeyword("trusted")
        val packageName = if (isTrusted) {
            expectKeyword("package")
            parseQualifiedName()
        } else if (matchKeyword("package")) {
            parseQualifiedName()
        } else {
            null
        }

        val imports = mutableListOf<ImportDecl>()
        while (checkKeyword("import") || (checkKeyword("public") && peek(1).isKeyword("import"))) {
            imports += parseImport()
        }
        val end = if (index == 0) start else previousOrCurrent().span.end
        return Program(packageName, isTrusted, imports, emptyList(), SourceSpan(start, end), sourcePath = start.sourcePath)
    }

    fun parseProgram(): Pair<Program, List<Diagnostic>> {
        val start = current().span.start
        val header = parseHeader()
        val declarations = mutableListOf<Decl>()
        val nativeBindings = mutableListOf<NativeBindingDecl>()
        val universes = mutableListOf<UniverseParam>()
        while (matchKeyword("universe")) {
            do {
                val span = current().span
                val name = expectIdentifier("universe parameter")
                if (universes.any { it.name == name }) diagnostics.error("duplicate universe parameter '$name'", span)
                universes += UniverseParam(name, span)
            } while (matchSymbol(","))
            matchSymbol(";")
        }
        while (!check(TokenKind.EOF)) {
            when {
                checkKeyword("mutual") -> if (startsMutualInductives()) declarations += parseMutualInductives()
                    else declarations += parseMutualGroup()
                checkNativeBinding() -> {
                    val binding = parseNativeBinding()
                    if (!header.isTrusted) diagnostics.error("native binding requires an explicit trusted package", binding.span)
                    nativeBindings += binding
                }
                else -> {
                    val declaration = parseTopDecl()
                    if (declaration is FormalInterfaceDecl && !declaration.reference) {
                        declarations += declaration.withDerivedMembers(diagnostics)
                    } else declarations += declaration
                }
            }
        }

        val end = previousOrCurrent().span.end
        return header.copy(
            imports = header.imports + contractImports.declarations,
            declarations = declarations,
            span = SourceSpan(start, end),
            universeParameters = universes,
            nativeBindings = nativeBindings,
        ) to diagnostics.all()
    }

    private fun checkNativeBinding(): Boolean =
        current().kind == TokenKind.IDENT && current().text == "native" && peek(1).kind == TokenKind.IDENT

    private fun checkRuleGroup(): Boolean = check(TokenKind.IDENT) && current().text == "rulegroup"

    /** These identifiers can also finish a type. Only a declaration header ends the previous type. */
    private fun contextualDeclarationStart(): Boolean =
        isRefInterfaceStart() || (checkNativeBinding() && peek(2).isKeyword("for")) ||
            (checkRuleGroup() && peek(1).kind in setOf(TokenKind.IDENT, TokenKind.KEYWORD) && peek(2).isSymbol("{"))

    private fun parseNativeBinding(): NativeBindingDecl {
        val start = advance().span.start
        val name = expectIdentifier("native binding name")
        expectKeyword("for")
        val reference = parseQualifiedName()
        fun expectWord(expected: String) {
            if (current().kind == TokenKind.IDENT && current().text == expected) advance()
            else diagnostics.error("expected '$expected' in native binding", current().span)
        }
        fun expectString(field: String): String {
            if (check(TokenKind.STRING)) return advance().text
            diagnostics.error("expected quoted $field in native binding", current().span)
            return ""
        }
        expectWord("using")
        expectWord("jvm")
        val artifact = expectString("host JAR path")
        val sha256 = expectString("SHA-256")
        val entry = expectString("host class and method")
        expectWord("assumes")
        val axiom = expectIdentifier("native equivalence axiom name")
        val end = previousOrCurrent().span.end
        matchSymbol(";")
        return NativeBindingDecl(name, reference, artifact, sha256, entry, axiom, SourceSpan(start, end))
    }

    private fun parseImport(): ImportDecl {
        val start = current().span.start
        val isPublic = matchKeyword("public")
        expectKeyword("import")
        val name = parseQualifiedName(allowStar = true)
        val alias = if (matchKeyword("as")) expectIdentifier("import alias") else null
        return ImportDecl(name, isPublic, alias, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseFunModifiers(inClass: Boolean = false): ParsedFunModifiers {
        val modifiers = mutableSetOf<FunModifier>()
        var operatorSpec: SourceOperatorSpec? = null
        val modifierSpans = mutableMapOf<FunModifier, SourceSpan>()
        val classModifiers = mutableSetOf<String>()
        while (checkKeyword("operator") || functionModifier(current()) != null ||
            inClass && current().text in classMethodModifiers) {
            if (inClass && current().text in classMethodModifiers) {
                val token = advance()
                if (!classModifiers.add(token.text)) diagnostics.error("duplicate ${token.text} modifier", token.span)
                continue
            }
            val modifier = functionModifier(current())
            if (modifier != null) {
                val token = advance()
                if (!modifiers.add(modifier)) diagnostics.error("duplicate ${token.text} modifier", token.span)
                modifierSpans[modifier] = token.span
                continue
            }
            val operator = advance()
            if (!modifiers.add(FunModifier.OPERATOR)) {
                diagnostics.error("duplicate operator(...) modifier", operator.span)
            }
            if (checkSymbol("(")) {
                operatorSpec = parseOperatorSpec(operator.span.start)
            } else {
                diagnostics.error(missingOperatorSpecMessage, operator.span)
            }
        }
        return ParsedFunModifiers(modifiers, operatorSpec, modifierSpans, classModifiers)
    }

    private fun functionModifier(token: Token): FunModifier? =
        FunModifier.GHOST.takeIf { token.isKeyword("ghost") }

    private fun isModifiedFunctionStart(): Boolean {
        if (functionModifier(current()) == null) return false
        var offset = 1
        while (functionModifier(peek(offset)) != null) offset++
        return peek(offset).isKeyword("operator") || peek(offset).isKeyword("fun") && !peek(offset + 1).isSymbol("(")
    }

    private fun parseOperatorSpec(start: SourceLocation): SourceOperatorSpec {
        expectSymbol("(")
        val token = current()
        val operatorToken = if (token.kind == TokenKind.STRING) {
            advance().text.also {
                if (it == "#") diagnostics.error("operator '#' is reserved for specifications", token.span)
            }
        } else {
            diagnostics.error("expected operator token string literal", token.span)
            advance()
            "<error>"
        }
        if (checkSymbol(")")) {
            return checkedOperatorSpec(SourceOperatorSpec(operatorToken, null, null, SourceSpan(start, advance().span.end)))
        }
        expectSymbol(",")
        val fixityToken = current()
        val fixityText = if (fixityToken.kind == TokenKind.IDENT || fixityToken.kind == TokenKind.KEYWORD) {
            advance().text
        } else {
            diagnostics.error("expected operator fixity (${SourceOperatorFixity.displayValues()})", fixityToken.span)
            advance()
            "<error>"
        }
        val fixity = SourceOperatorFixity.fromSource(fixityText)
            ?: SourceOperatorFixity.INFIX.also {
                diagnostics.error(
                    "unknown operator fixity '$fixityText'; expected one of ${SourceOperatorFixity.displayValues()}",
                    fixityToken.span,
                )
            }
        val precedence = if (matchSymbol(",")) {
            val precedenceToken = current()
            if (precedenceToken.kind == TokenKind.INT) {
                advance().text.toIntOrNull()
            } else {
                diagnostics.error("expected operator precedence integer", precedenceToken.span)
                advance()
                null
            }
        } else {
            null
        }
        val end = expectSymbol(")").span.end
        return checkedOperatorSpec(SourceOperatorSpec(operatorToken, fixity, precedence, SourceSpan(start, end)))
    }

    private fun checkedOperatorSpec(spec: SourceOperatorSpec): SourceOperatorSpec {
        if (spec.token != "#" && SourceOperators.allowedFixities(spec.token).isEmpty() && SourceOperators.syntaxMetadataForSpec(spec) == null) {
            diagnostics.error(SourceOperators.unsupportedDeclarationMessage(spec.fixity?.arity ?: 2, spec), spec.span)
        }
        return spec
    }

    private fun rejectModifiersOnNonFun(parsedModifiers: ParsedFunModifiers, target: String) {
        if (parsedModifiers.operatorSpec != null) {
            diagnostics.error("operator(...) is currently only supported on fun declarations, not $target", parsedModifiers.operatorSpec.span)
        }
        for ((modifier, span) in parsedModifiers.modifierSpans) {
            diagnostics.error("${modifier.keyword} is only supported on fun declarations, not $target", span)
        }
    }

    private fun startsMutualInductives(): Boolean {
        if (!peek(1).isSymbol("{")) return false
        var offset = 2
        while (peek(offset).isSymbol(";")) offset++
        if (peek(offset).text in setOf("public", "private", "internal", "protected")) offset++
        return peek(offset).isKeyword("inductive")
    }

    private fun parseMutualInductives(): MutualInductiveDecl {
        val start = expectKeyword("mutual").span.start
        expectSymbol("{")
        val families = mutableListOf<InductiveClassDecl>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (matchSymbol(";")) continue
            val memberStart = current().span.start
            val visibility = parseVisibility() ?: Visibility.INTERNAL
            if (!checkKeyword("inductive")) {
                diagnostics.error("mutual inductive block requires an inductive class declaration", current().span)
                while (!check(TokenKind.EOF) && !checkSymbol("}") && !checkKeyword("inductive")) {
                    if (checkSymbol("{")) skipBalanced("{", "}") else advance()
                }
                continue
            }
            val family = parseInductiveClassDecl(memberStart, visibility)
            if (family.constructors.any { it.isPrimary }) {
                diagnostics.error("mutual inductive classes require explicit cases", family.span)
            }
            families += family
        }
        val span = SourceSpan(start, expectSymbol("}").span.end)
        if (families.size < 2) diagnostics.error("mutual inductive block requires at least two families", span)
        return MutualInductiveDecl(families, span)
    }

    private fun parseMutualGroup(local: Boolean = false): List<FunDecl> {
        val start = expectKeyword("mutual").span.start
        expectSymbol("{")
        val members = mutableListOf<FunDecl>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (matchSymbol(";")) continue
            val memberStart = current().span.start
            val visibility = parseVisibility()
            if (local && visibility != null)
                diagnostics.error("local functions do not have visibility modifiers", previousOrCurrent().span)
            val modifiers = parseFunModifiers()
            if (!checkKeyword("fun")) {
                diagnostics.error("mutual block requires a checked fun declaration", current().span)
                if (!checkSymbol("}") && !check(TokenKind.EOF)) advance()
                continue
            }
            val member = parseFunDecl(modifiers.modifiers, memberStart, visibility ?: if (local) Visibility.PRIVATE else Visibility.INTERNAL,
                operatorSpec = modifiers.operatorSpec, requireResultType = true)
            if (member.wellFoundedDecrease != null && (local || member.isTotal)) {
                diagnostics.error("a mutual relation needs top-level effect functions", member.wellFoundedDecrease.span)
            } else if (!member.hasDecreaseClause && member.requiresTermination) {
                diagnostics.error("mutual function '${member.name}' requires a decreases clause", member.span)
            }
            members += member
        }
        val span = SourceSpan(start, expectSymbol("}").span.end)
        if (members.isEmpty()) diagnostics.error("mutual block requires at least one function", span)
        return members.map { it.copy(mutualGroup = span) }
    }

    private fun parseTopDecl(): Decl {
        val visibilityStart = current().span.start
        var tacticAnnotation: SourceSpan? = null
        var intrinsic: IntrinsicAnnotation? = null
        var decisionFor: DecisionAnnotation? = null
        var coercionRoles: Set<CoercionRole>? = null
        var quotientAnnotation: SourceSpan? = null
        while (matchSymbol("@")) {
            val annotationStart = previousOrCurrent().span.start
            val annotation = expectIdentifier("declaration annotation")
            val span = SourceSpan(annotationStart, previousOrCurrent().span.end)
            when (annotation) {
                "tactic" -> if (tacticAnnotation == null) tacticAnnotation = span
                    else diagnostics.error("duplicate @tactic annotation", span)
                "intrinsic" -> {
                    val binding = parseIntrinsicAnnotation(annotationStart)
                    if (intrinsic == null) intrinsic = binding
                    else diagnostics.error("duplicate @intrinsic annotation", binding.span)
                }
                "primitive" -> {
                    expectSymbol("(")
                    val kind = if (check(TokenKind.STRING)) advance().text else {
                        diagnostics.error("@primitive requires a string identifier", current().span)
                        ""
                    }
                    val range = SourceSpan(annotationStart, expectSymbol(")").span.end)
                    if (kind != "quotient") diagnostics.error("unknown kernel primitive '$kind'", range)
                    if (quotientAnnotation == null) quotientAnnotation = range
                    else diagnostics.error("duplicate @primitive annotation", range)
                }
                "decisionFor" -> {
                    expectSymbol("(")
                    val proposition = parseExpression()
                    val range = SourceSpan(annotationStart, expectSymbol(")").span.end)
                    if (decisionFor == null) decisionFor = DecisionAnnotation(proposition, range)
                    else diagnostics.error("duplicate @decisionFor annotation", range)
                }
                "coercion" -> {
                    val roles = parseCoercionRoles()
                    if (coercionRoles == null) coercionRoles = roles
                    else diagnostics.error("duplicate @coercion annotation", span)
                }
                else -> diagnostics.error("unknown declaration annotation '@$annotation'", span)
            }
        }
        val visibility = parseVisibility()
        val modality = parseClassModality()
        val instance = current().text == "instance" && peek(1).isKeyword("fun")
        if (instance) {
            val modifier = advance()
            if (visibility != Visibility.PUBLIC) diagnostics.error("instance fun requires public visibility", modifier.span)
        }

        val parsedModifiers = parseFunModifiers()
        val modifiers = parsedModifiers.modifiers
        if (!checkKeyword("fun")) {
            rejectModifiersOnNonFun(parsedModifiers, current().text)
            tacticAnnotation?.let { diagnostics.error("@tactic applies to a top-level fun declaration", it) }
            intrinsic?.let { diagnostics.error("@intrinsic applies to a top-level fun declaration", it.span) }
            decisionFor?.let { diagnostics.error("@decisionFor applies to a top-level fun declaration", it.span) }
        }
        if (modality != ClassModality.FINAL && !checkKeyword("class")) {
            diagnostics.error("open and abstract class modifiers require an ordinary class declaration", current().span)
        }
        if (coercionRoles != null && !checkKeyword("val")) {
            diagnostics.error("@coercion applies to public extension properties and inductive constructor fields", current().span)
        }
        quotientAnnotation?.let {
            if (!checkKeyword("type")) diagnostics.error("@primitive(\"quotient\") applies to a type declaration", it)
        }

        return when {
            checkKeyword("fun") -> parseFunDecl(
                modifiers,
                visibilityStart,
                visibility ?: Visibility.INTERNAL,
                operatorSpec = parsedModifiers.operatorSpec,
                tacticAnnotation = tacticAnnotation,
                intrinsic = intrinsic,
                decisionFor = decisionFor,
                allowProofBody = true,
                allowExceptionalEnsures = true,
                isInstance = instance,
            )
            checkKeyword("val") -> parseTopVal(visibilityStart, visibility, coercionRoles.orEmpty())
            checkKeyword("theorem") -> parseProofDecl(visibilityStart, visibility ?: Visibility.PUBLIC)
            checkRuleGroup() -> parseRuleGroup(visibilityStart, visibility ?: Visibility.INTERNAL)
            checkKeyword("axiom") -> parseAxiomDecl(visibilityStart, visibility ?: Visibility.INTERNAL)
            checkKeyword("inductive") -> parseInductiveClassDecl(visibilityStart, visibility ?: Visibility.INTERNAL)
            checkKeyword("class") -> parseClassDecl(visibilityStart, visibility ?: Visibility.INTERNAL, modality)
            isRefInterfaceStart() -> {
                advance()
                parseFormalInterfaceDecl(modifiers, visibilityStart, visibility ?: Visibility.INTERNAL, reference = true)
            }
            checkKeyword("interface") -> parseFormalInterfaceDecl(modifiers, visibilityStart, visibility ?: Visibility.INTERNAL)
            checkKeyword("object") -> parseFormalObjectDecl(modifiers, visibilityStart, visibility ?: Visibility.INTERNAL)
            checkKeyword("type") -> if (quotientAnnotation == null) parseTypeAliasDecl(visibilityStart, visibility ?: Visibility.INTERNAL)
                else parseQuotientDecl(visibilityStart, visibility ?: Visibility.INTERNAL)
            else -> {
                val token = advance()
                diagnostics.error("unexpected top-level token '${token.text}'", token.span)
                UnsupportedDecl(token.text, "unexpected top-level token", token.span)
            }
        }
    }

    private fun parseIntrinsicAnnotation(start: SourceLocation): IntrinsicAnnotation {
        expectSymbol("(")
        val id = if (check(TokenKind.STRING)) advance().text else {
            diagnostics.error("@intrinsic requires a string identifier", current().span)
            ""
        }
        return IntrinsicAnnotation(id, SourceSpan(start, expectSymbol(")").span.end))
    }

    private fun parseRuleGroup(start: SourceLocation, visibility: Visibility): RuleGroupDecl {
        advance()
        val name = expectIdentifier("rule group name")
        expectSymbol("{")
        val members = mutableListOf<RuleGroupMember>()
        while (!checkSymbol("}") && !check(TokenKind.EOF)) {
            val memberStart = current().span.start
            val target = parseQualifiedName()
            members += RuleGroupMember(target, SourceSpan(memberStart, previousOrCurrent().span.end))
            if (!matchSymbol(",")) break
        }
        val span = SourceSpan(start, expectSymbol("}").span.end)
        if (members.isEmpty()) diagnostics.error("rule group requires at least one checked theorem", span)
        return RuleGroupDecl(name, members, span, visibility)
    }

    private fun parseFunDecl(
        modifiers: Set<FunModifier>,
        start: SourceLocation,
        visibility: Visibility = Visibility.INTERNAL,
        returnStopSymbols: Set<String> = setOf("{", "=", ")"),
        returnStopKeywords: Set<String> = setOf("by"),
        operatorSpec: SourceOperatorSpec? = null,
        requireResultType: Boolean = false,
        tacticAnnotation: SourceSpan? = null,
        intrinsic: IntrinsicAnnotation? = null,
        decisionFor: DecisionAnnotation? = null,
        allowProofBody: Boolean = false,
        allowExceptionalEnsures: Boolean = false,
        isInstance: Boolean = false,
        recordReceiverUniverse: ((LevelAst) -> Unit)? = null,
        getter: Param? = null,
    ): FunDecl {
        val functionModifiers = modifiers.toMutableSet()
        val (methodName, typeParams) = if (getter == null) {
            expectKeyword("fun")
            parseCallableName("function")
        } else {
            advance() // contextual get
            getter.name to emptyList()
        }
        val params = parseParamList()
        if (getter != null && (params.isNotEmpty() || checkSymbol("("))) {
            diagnostics.error("a computed property requires a single empty get() parameter list", getter.span)
        }
        val receiver = receiverParameter(params)
        val groups = buildList {
            while (checkSymbol("(")) {
                val open = current().span.start
                val parameters = parseParamList()
                for (parameter in parameters) if (parameter.name == "this") {
                    diagnostics.error("receiver 'this' must be the first parameter of the first group", parameter.span)
                }
                add(ParameterGroup(open, parameters))
            }
        }
        val name = if (receiver == null) methodName else extensionName(methodName, typeParams, params)
        var returnType: TypeAst = getter?.type ?: TypeAst.Name(listOf("Unit"), previousOrCurrent().span)
        if (getter == null && matchSymbol(":")) {
            if (check(TokenKind.IDENT) && peek(1).isSymbol(":")) {
                val name = advance()
                diagnostics.error("named return values have been removed, use 'result' in ensures", name.span)
                expectSymbol(":")
            }
            returnType = parseTypeAstUntil(stopSymbols = returnStopSymbols, stopKeywords = returnStopKeywords,
                stopAtSpecification = true)
        } else if (tacticAnnotation != null) {
            diagnostics.error("@tactic function '$name' requires an explicit return type", tacticAnnotation)
        } else if (requireResultType) {
            diagnostics.error("mutual function '$name' requires an explicit return type", current().span)
        }
        var throwsTypes: List<TypeAst>? = null
        var noThrow = false
        var noThrowProof: ProofBlock? = null
        var transparent: SourceSpan? = null
        var receiverUniverse: LevelAst? = null
        var firstThrows: Token? = null
        val access = AccessClauses()
        val noEscape = mutableListOf<NoEscapeClause>()
        val contracts = mutableListOf<Contract>()
        val protocol = ContractProtocol(diagnostics)
        var decreases: DecreaseClause? = null
        var wellFoundedDecrease: WellFoundedDecreaseClause? = null
        while (true) {
            val guarantee = specificationName()?.let(::callableModifier)
            if (guarantee != null) {
                val token = advanceSpecification()
                if (!functionModifiers.add(guarantee)) diagnostics.error("duplicate ${token.text} modifier", token.span)
                continue
            }
            if (isAccessStart()) {
                parseAccess(advanceSpecification(), access, callableType = false)
                continue
            }
            if (isContractStart()) {
                val clause = parseContract(allowExceptionalEnsures)
                if (clause is Requires) protocol.requirement(clause.span)
                contracts += clause
                continue
            }
            if (isFunctionDecreaseStart()) {
                val alreadyPresent = decreases != null || wellFoundedDecrease != null
                if (peek(2).isSymbol("(")) {
                    val clause = parseWellFoundedDecreaseClause()
                    if (alreadyPresent) diagnostics.error("function permits only one decreases clause", clause.span)
                    else wellFoundedDecrease = clause
                } else {
                    val clause = parseDecreaseClause()
                    if (alreadyPresent) diagnostics.error("function permits only one decreases clause", clause.span)
                    else decreases = clause
                }
                continue
            }
            when (specificationName()?.text) {
                "transparent" -> {
                    val clause = advanceSpecification()
                    if (transparent != null) diagnostics.error("duplicate transparent clause", clause.span)
                    transparent = clause.span
                }
                "receiverUniverse" -> {
                    val clause = advanceSpecification()
                    val level = parseUniverseArguments().singleOrNull()
                    when {
                        level == null -> diagnostics.error("#receiverUniverse expects one universe level", clause.span)
                        recordReceiverUniverse == null -> diagnostics.error("#receiverUniverse belongs to a class method", clause.span)
                        receiverUniverse != null -> diagnostics.error("duplicate receiverUniverse clause", clause.span)
                        else -> receiverUniverse = level
                    }
                }
                "noescape" -> {
                    val modifier = advanceSpecification()
                    expectSymbol("(")
                    val parameter = expectIdentifier("noescape parameter")
                    val span = SourceSpan(modifier.span.start, expectSymbol(")").span.end)
                    if (noEscape.any { it.parameter == parameter }) {
                        diagnostics.error("duplicate noescape clause for '$parameter'", span)
                    } else noEscape += NoEscapeClause(parameter, span)
                }
                "throws" -> {
                    val modifier = advanceSpecification()
                    if (noThrow) diagnostics.error("throws and nothrow are mutually exclusive", modifier.span)
                    if (firstThrows == null) firstThrows = modifier
                    if (throwsTypes != null) diagnostics.error("duplicate throws clause", modifier.span)
                    throwsTypes = parseDeclaredErrorTypes(returnStopSymbols, returnStopKeywords)
                }
                "nothrow" -> {
                    val modifier = advanceSpecification()
                    if (throwsTypes != null) diagnostics.error("throws and nothrow are mutually exclusive", modifier.span)
                    if (noThrow) diagnostics.error("duplicate nothrow clause", modifier.span)
                    noThrow = true
                    if (matchKeyword("by")) {
                        if (checkKeyword("proof")) noThrowProof = parseProofBlock()
                        else diagnostics.error("expected 'proof' after 'nothrow by'", current().span)
                    }
                }
                else -> {
                    if (isNamedSpecification(specificationName(), peek(2))) {
                        contracts += parseNamedSpecification(groups.lastOrNull()?.params ?: params, protocol, allowProof = true)
                        continue
                    }
                    if (checkSymbol("#")) rejectSpecification("function declaration")
                    break
                }
            }
        }
        if (protocol.total) functionModifiers += FunModifier.TOTAL
        if (protocol.observesState && (totalSource || FunModifier.TOTAL in functionModifiers || FunModifier.GHOST in functionModifiers)) {
            diagnostics.error("an observed state protocol needs a program declaration", contracts.last().span)
        }
        protocol.failure(noThrow)?.let { clause ->
            if (!allowExceptionalEnsures) diagnostics.error("ensures throws is unavailable in this declaration", clause.span)
            contracts += clause
        }
        firstThrows?.let { clause ->
            if (totalSource) diagnostics.error("throws is unavailable in .lymx source", clause.span)
            else if (FunModifier.TOTAL in functionModifiers || FunModifier.GHOST in functionModifiers) {
                diagnostics.error("total function '$name' cannot declare throws", clause.span)
            }
        }
        if (totalSource) functionModifiers += FunModifier.TOTAL
        receiverUniverse?.let { recordReceiverUniverse?.invoke(it) }
        if (transparent != null && FunModifier.TOTAL !in functionModifiers && FunModifier.GHOST !in functionModifiers &&
            !(FunModifier.PURE in functionModifiers && FunModifier.TERMINATING in functionModifiers && noThrow)) {
            diagnostics.error("#transparent requires a pure, terminating function with no escaping exception", transparent)
        }
        val proofBody = if (allowProofBody && matchKeyword("by")) parseProofBlock() else null
        val body = when {
            proofBody != null -> null
            matchSymbol("=") -> parseExpression()
            checkSymbol("{") -> parseBlock()
            else -> null
        }
        val declaration = FunDecl(
            name = name,
            transparent = transparent != null,
            modifiers = if (receiver == null) functionModifiers else functionModifiers + FunModifier.EXTENSION,
            typeParams = typeParams,
            params = params,
            returnType = returnType,
            contracts = contracts,
            body = body,
            span = SourceSpan(start, previousOrCurrent().span.end),
            visibility = visibility,
            operatorSpec = operatorSpec,
            extensionMemberName = methodName.takeIf { receiver != null },
            throwsTypes = throwsTypes,
            noThrow = noThrow,
            noThrowProof = noThrowProof,
            decreases = decreases,
            wellFoundedDecrease = wellFoundedDecrease,
            tacticAnnotation = tacticAnnotation,
            intrinsic = intrinsic,
            decisionFor = decisionFor,
            proofBody = proofBody,
            effects = access.effects,
            reads = access.reads,
            modifies = access.modifies,
            noEscape = noEscape,
            isInstance = isInstance,
        )
        return if (groups.isEmpty()) declaration else declaration.withParameterGroups(groups, diagnostics)
    }

    private fun parseAccess(keyword: Token, access: AccessClauses, callableType: Boolean) {
        val conflict = access.conflict(keyword.text)
        if (conflict != null) diagnostics.error("duplicate ${keyword.text} clause, first bound at $conflict", keyword.span)
        if (keyword.text == "effects") {
            expectSymbol("(")
            val value = parseExpression()
            expectSymbol(")")
            if (conflict == null) access.effects = value
        } else {
            val clause = parseFootprintClause(keyword, callableType)
            if (conflict == null) {
                if (keyword.text == "reads") access.reads = clause else access.modifies = clause
            }
        }
    }

    private fun parseFootprintClause(keyword: Token, callableType: Boolean): FootprintClause {
        if (checkSymbol("*")) {
            val end = advance().span.end
            if (!callableType && checkSymbol(",")) diagnostics.error("'*' must be the entire ${keyword.text} footprint", current().span)
            return FootprintClause(null, SourceSpan(keyword.span.start, end))
        }
        if (!matchSymbol("{")) {
            diagnostics.error("expected '*' or '{' after '${keyword.text}'", current().span)
            return FootprintClause(emptyList(), keyword.span)
        }
        val places = mutableListOf<Expr>()
        while (!checkSymbol("}") && current().kind != TokenKind.EOF) {
            val root = current()
            if (root.kind == TokenKind.IDENT && root.text != "_" || root.isKeyword("this") || root.isKeyword("super")) {
                // Use ordinary application syntax, including type arguments and
                // array intervals. Elaboration checks the allowed address paths.
                places += parseExpression()
            } else {
                val message = if (root.isSymbol("*")) "'*' must appear outside braces in a ${keyword.text} footprint"
                    else "expected an object name or field path in '${keyword.text}'"
                diagnostics.error(message, advance().span)
            }
            if (!matchSymbol(",")) break
        }
        return FootprintClause(places, SourceSpan(keyword.span.start, expectSymbol("}").span.end))
    }

    private fun parseDeclaredErrorTypes(stopSymbols: Set<String>, stopKeywords: Set<String>): List<TypeAst> {
        if (!matchSymbol("{")) {
            return listOf(parseTypeAstUntil(stopSymbols, stopKeywords, stopAtSpecification = true))
        }
        val types = mutableListOf<TypeAst>()
        if (checkSymbol("}")) diagnostics.error("throws requires at least one error type", current().span)
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            types += parseTypeAstUntil(stopSymbols = setOf(",", "}", "="), stopKeywords = stopKeywords)
            if (!matchSymbol(",")) break
        }
        expectSymbol("}")
        return types
    }

    private fun extensionName(member: String, typeParams: List<TypeParam>, params: List<Param>, property: Boolean = false): String =
        "${params.first().type.headName()}.$member\$overload${sourceCallableSignature(typeParams, params, property)}"

    private fun parseCallableName(kind: String): Pair<String, List<TypeParam>> {
        if (checkSymbol("<")) {
            diagnostics.error("type parameters must follow the $kind name, as in name<A>(...)", current().span)
            parseTypeParams()
        }
        val name = expectIdentifier("$kind name")
        val parameters = parseTypeParams()
        if (!checkSymbol(".")) return name to parameters

        // Recover at the member name so the old receiver spelling gives one focused diagnostic.
        diagnostics.error("declare the receiver as the first parameter 'this: $name' after the $kind name", current().span)
        var member = name
        while (matchSymbol(".")) {
            if (checkSymbol("{")) parseUniverseArguments() else member = expectIdentifier("$kind name")
            parseTypeParams()
        }
        return member to emptyList()
    }

    private fun receiverParameter(params: List<Param>): Param? {
        for ((position, parameter) in params.withIndex()) {
            if (parameter.name != "this") continue
            if (position != 0) diagnostics.error("receiver 'this' must be the first parameter", parameter.span)
            if (parameter.isGhost || parameter.isContext) {
                diagnostics.error("receiver 'this' cannot be a ghost or context parameter", parameter.span)
            }
        }
        return params.firstOrNull()?.takeIf { it.name == "this" }
    }

    private fun parseCoercionRoles(): Set<CoercionRole> {
        if (!matchSymbol("(")) {
            diagnostics.error("expected '(' after @coercion", current().span)
            return emptySet()
        }
        val roles = mutableSetOf<CoercionRole>()
        do {
            if (checkSymbol(")") || check(TokenKind.EOF)) {
                diagnostics.error("expected @coercion role 'type', 'call' or 'value'", current().span)
                break
            }
            val span = current().span
            val name = expectIdentifier("@coercion role")
            val role = when (name) {
                "type" -> CoercionRole.TYPE
                "call" -> CoercionRole.CALL
                "value" -> CoercionRole.VALUE
                else -> null
            }
            if (role == null) diagnostics.error("unknown @coercion role '$name'", span)
            else if (!roles.add(role)) diagnostics.error("duplicate @coercion role '$name'", span)
        } while (matchSymbol(","))
        expectSymbol(")")
        return roles
    }

    private fun parseTopVal(start: SourceLocation, explicitVisibility: Visibility?, coercionRoles: Set<CoercionRole>): Decl {
        expectKeyword("val")
        val (name, typeParams) = parseCallableName("value")
        val receiver = if (checkSymbol("(")) {
            val open = current()
            val parameters = parseParamList()
            val parameter = receiverParameter(parameters)
            if (parameters.size != 1 || parameter == null) {
                diagnostics.error("extension val requires exactly one receiver parameter '(this: T)'", open.span)
            }
            parameter
        } else null
        val type = if (matchSymbol(":")) parseTypeAstUntil(stopSymbols = setOf("="), stopAtSpecification = true) else null
        if (receiver == null && typeParams.isNotEmpty()) {
            diagnostics.error("type parameters on val require a receiver", SourceSpan(start, previousOrCurrent().span.end))
        }
        if (receiver != null && type == null) diagnostics.error("extension val requires an explicit result type", current().span)
        val clause = specificationName()
        val transparent = clause?.text == "transparent"
        if (clause != null) {
            advanceSpecification()
            if (!transparent) diagnostics.error("val only supports #transparent", clause.span)
        }
        expectSymbol("=")
        val value = parseExpression()
        val span = SourceSpan(start, previousOrCurrent().span.end)
        val visibility = explicitVisibility ?: Visibility.INTERNAL
        if (coercionRoles.isNotEmpty() && (receiver == null || visibility != Visibility.PUBLIC)) {
            diagnostics.error("@coercion on a property requires a public extension val", span)
        }
        return if (receiver == null) TopValDecl(name, type, value, span, visibility, transparent)
        else FunDecl(
            name = extensionName(name, typeParams, listOf(receiver), property = true),
            modifiers = setOf(FunModifier.EXTENSION, FunModifier.TOTAL),
            typeParams = typeParams,
            params = listOf(receiver),
            returnType = type ?: TypeAst.Error(span),
            contracts = emptyList(),
            body = value,
            span = span,
            visibility = visibility,
            extensionMemberName = name,
            isExtensionProperty = true,
            transparent = transparent || CoercionRole.TYPE in coercionRoles,
            coercionRoles = coercionRoles,
        )
    }

    private fun parseTheoremParameters(): List<Param> = if (checkSymbol(":")) emptyList() else parseParamList()

    private fun parseProofDecl(start: SourceLocation, visibility: Visibility): ProofDecl {
        expectKeyword("theorem")
        val name = parseQualifiedName()
        val typeParams = parseTypeParams()
        val params = parseTheoremParameters()
        expectSymbol(":")
        val proposition = parseExpression()
        expectKeyword("by")
        val proof = parseProofBlock()
        return ProofDecl(name, typeParams, params, proposition, proof, SourceSpan(start, previousOrCurrent().span.end), visibility)
    }

    private fun parseAxiomDecl(start: SourceLocation, visibility: Visibility): AxiomDecl {
        expectKeyword("axiom")
        val name = parseQualifiedName()
        val typeParams = parseTypeParams()
        val params = parseParamList()
        expectSymbol(":")
        val proposition = parseExpression()
        return AxiomDecl(name, typeParams, params, proposition, SourceSpan(start, previousOrCurrent().span.end), visibility)
    }

    private fun parseTypeAliasDecl(start: SourceLocation, visibility: Visibility): TypeAliasDecl {
        expectKeyword("type")
        val name = expectIdentifier("type alias name")
        val typeParams = parseTypeParams()
        val params = if (checkSymbol("(")) parseParamList() else emptyList()
        expectSymbol("=")
        val body = parseTypeAstUntil(
            stopSymbols = setOf(";"),
            stopAtDeclaration = true,
        )
        matchSymbol(";")
        return TypeAliasDecl(name, params, body, SourceSpan(start, previousOrCurrent().span.end), visibility, typeParams)
    }

    private fun parseQuotientDecl(start: SourceLocation, visibility: Visibility): QuotientDecl {
        expectKeyword("type")
        val name = expectIdentifier("quotient type name")
        val params = parseParamList()
        expectSymbol(":")
        val sort = parseTypeAstUntil(stopSymbols = setOf(";", "@"), stopAtDeclaration = true)
        matchSymbol(";")
        return QuotientDecl(name, params, sort, SourceSpan(start, previousOrCurrent().span.end), visibility)
    }

    private fun parseFormalInterfaceDecl(
        modifiers: Set<FunModifier>, start: SourceLocation, visibility: Visibility, reference: Boolean = false,
    ): FormalInterfaceDecl {
        expectKeyword("interface")
        val name = expectIdentifier("interface name")
        validateFormalOnlyModifiers(kind = "interface", name = name, modifiers = modifiers, span = SourceSpan(start, previousOrCurrent().span.end))
        val typeParams = parseTypeParams(allowOutput = !reference)
        val parents = mutableListOf<InterfaceParent>()
        if (matchSymbol(":")) {
            do {
                val type = parseTypeAstUntil(stopSymbols = setOf(",", "{"), stopKeywords = setOf("as"), stopAtDeclaration = true)
                val role = if (matchKeyword("as")) expectIdentifier("parent role") else null
                parents += InterfaceParent(type, role, SourceSpan(type.span.start, previousOrCurrent().span.end))
            } while (matchSymbol(","))
        }
        val members = if (checkSymbol("{")) {
            parseFormalMembers(ownerName = name, ownerKind = "interface", allowExceptionalEnsures = reference)
        } else {
            emptyList()
        }
        return FormalInterfaceDecl(name, typeParams, parents, SourceSpan(start, previousOrCurrent().span.end), members, visibility, reference)
    }

    private fun isRefInterfaceStart(): Boolean =
        check(TokenKind.IDENT) && current().text == "ref" && peek(1).isKeyword("interface")

    private fun parseFormalObjectDecl(modifiers: Set<FunModifier>, start: SourceLocation, visibility: Visibility): FormalObjectDecl {
        expectKeyword("object")
        val name = expectIdentifier("object name")
        validateFormalOnlyModifiers(kind = "object", name = name, modifiers = modifiers, span = SourceSpan(start, previousOrCurrent().span.end))
        val typeParams = parseTypeParams()
        val targetType = if (matchSymbol(":")) {
            parseTypeAstUntil(stopSymbols = setOf("{", "="), stopAtDeclaration = true)
        } else {
            null
        }
        val members = if (checkSymbol("{")) {
            parseFormalMembers(ownerName = name, ownerKind = "object")
        } else {
            emptyList()
        }
        if (matchSymbol("=")) {
            diagnostics.error("object declarations do not accept a trailing initializer", previousOrCurrent().span)
            parseExpression()
        }
        return FormalObjectDecl(name, typeParams, targetType, SourceSpan(start, previousOrCurrent().span.end), members, visibility)
    }

    private fun parseFormalMembers(ownerName: String, ownerKind: String, allowExceptionalEnsures: Boolean = false): List<FormalMember> {
        expectSymbol("{")
        val members = mutableListOf<FormalMember>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (matchSymbol(";") || matchSymbol(",")) {
                continue
            }
            val firstToken = current()
            val start = firstToken.span.start
            val visibility = parseVisibility() ?: Visibility.PUBLIC
            val decision = if (checkSymbol("@") && peek(1).text == "decisionFor") {
                advance()
                advance()
                expectSymbol("(")
                val id = current()
                val target = Expr.Name(expectIdentifier("relation member"), id.span)
                val span = SourceSpan(start, expectSymbol(")").span.end)
                if (ownerKind != "interface" || allowExceptionalEnsures)
                    diagnostics.error("@decisionFor requires a record method", span)
                DecisionAnnotation(target, span)
            } else null
            val instance = isInstanceMemberStart()
            if (instance) {
                val modifier = advance()
                if (ownerKind != "interface" || allowExceptionalEnsures)
                    diagnostics.error("instance members require a record interface", modifier.span)
            }
            val parsedModifiers = parseFunModifiers()
            val modifiers = parsedModifiers.modifiers
            if (!checkKeyword("fun")) {
                rejectModifiersOnNonFun(parsedModifiers, current().text)
            }
            if (decision != null && !checkKeyword("fun")) diagnostics.error("@decisionFor requires a method", decision.span)
            members += when {
                checkKeyword("context") || checkKeyword("val") -> parseFormalValMember(start, ownerKind, visibility).copy(isInstance = instance)
                checkKeyword("fun") -> FormalFunMember(
                    parseFunDecl(
                        modifiers = modifiers,
                        start = start,
                        visibility = visibility,
                        returnStopSymbols = setOf("{", "=", "}", ";"),
                        returnStopKeywords = formalMemberStartKeywords + "by",
                        operatorSpec = parsedModifiers.operatorSpec,
                        allowExceptionalEnsures = allowExceptionalEnsures,
                        isInstance = instance,
                        decisionFor = decision,
                    ),
                )
                checkKeyword("theorem") -> {
                    val member = parseFormalProofMember(start, visibility)
                    if (ownerKind == "interface" && visibility != Visibility.PUBLIC) {
                        diagnostics.error(
                            "interface theorem member '$ownerName.${member.name}' must be public",
                            firstToken.span,
                        )
                    }
                    member
                }
                else -> parseUnsupportedFormalMember(ownerName, start)
            }
            matchSymbol(";")
            matchSymbol(",")
        }
        expectSymbol("}")
        return members
    }

    private fun parseFormalValMember(start: SourceLocation, ownerKind: String, visibility: Visibility): FormalValMember {
        val isContext = matchKeyword("context")
        expectKeyword("val")
        val name = expectIdentifier(if (isContext) "context value name" else "value name")
        expectSymbol(":")
        val type = parseTypeAstUntil(
            stopSymbols = setOf("=", "}", ";"),
            stopKeywords = formalMemberStartKeywords,
        )
        val value = if (matchSymbol("=")) {
            parseExpression()
        } else {
            if (ownerKind == "object") {
                val kind = if (isContext) "context val" else "val"
                diagnostics.error("object $kind '$name' requires a body", previousOrCurrent().span)
            }
            null
        }
        return FormalValMember(name, type, value, SourceSpan(start, previousOrCurrent().span.end), isContext, visibility)
    }

    private fun parseFormalProofMember(start: SourceLocation, visibility: Visibility, keyword: String = "theorem"): FormalProofMember {
        expectKeyword(keyword)
        val name = expectIdentifier("theorem member name")
        val typeParams = parseTypeParams()
        val params = parseTheoremParameters()
        expectSymbol(":")
        val proposition = parseExpression()
        val proof = if (matchKeyword("by")) parseProofBlock() else null
        return FormalProofMember(name, typeParams, params, proposition, proof, SourceSpan(start, previousOrCurrent().span.end), visibility)
    }

    private fun parseUnsupportedFormalMember(ownerName: String, start: SourceLocation): UnsupportedFormalMember {
        val token = advance()
        diagnostics.error("unsupported formal member '${token.text}' in $ownerName", token.span)
        var depth = 0
        while (!check(TokenKind.EOF)) {
            if (depth == 0 && (checkSymbol(";") || checkSymbol("}") || isFormalMemberStart())) break
            if (checkSymbol("{")) depth += 1
            if (checkSymbol("}")) {
                if (depth == 0) break
                depth -= 1
            }
            advance()
        }
        return UnsupportedFormalMember("unsupported formal member '${token.text}'", SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun validateFormalOnlyModifiers(
        kind: String,
        name: String,
        modifiers: Set<FunModifier>,
        span: SourceSpan,
    ) {
        for (modifier in modifiers) {
            diagnostics.error("modifier '${modifier.keyword}' is not valid on $kind '$name'", span)
        }
    }

    private fun parseClassModality(): ClassModality {
        var modality = ClassModality.FINAL
        while (checkKeyword("open") || checkKeyword("abstract")) {
            val token = advance()
            if (modality != ClassModality.FINAL) {
                diagnostics.error("a class may have only one of open or abstract", token.span)
            } else {
                modality = if (token.isKeyword("open")) ClassModality.OPEN else ClassModality.ABSTRACT
            }
        }
        return modality
    }

    private fun parseClassDecl(start: SourceLocation, visibility: Visibility, modality: ClassModality): ClassDecl {
        expectKeyword("class")
        val name = expectIdentifier("class name")
        val typeParams = parseTypeParams()
        expectSymbol("(")
        val parameters = mutableListOf<ClassParameter>()
        while (!checkSymbol(")") && !check(TokenKind.EOF)) {
            parameters += parseClassParameter(setOf(",", ")"), inBody = false)
            if (!matchSymbol(",")) break
        }
        expectSymbol(")")
        var parent: ClassParent? = null
        val interfaces = mutableListOf<TypeAst>()
        if (matchSymbol(":")) {
            do {
                val type = parseNominalType()
                if (checkSymbol("(")) {
                    val arguments = parseCallArguments(allowNamed = false)
                    val span = SourceSpan(type.span.start, previousOrCurrent().span.end)
                    if (parent != null || interfaces.isNotEmpty()) {
                        diagnostics.error("the direct parent class must be unique and precede interfaces", span)
                    } else {
                        parent = ClassParent(type, arguments.values, span)
                    }
                } else {
                    interfaces += type
                }
            } while (matchSymbol(","))
        }
        val members = mutableListOf<ClassMember>()
        if (matchSymbol("{")) {
            while (!checkSymbol("}") && !check(TokenKind.EOF)) {
                if (matchSymbol(";")) continue
                val memberStart = current().span.start
                if (isClassInitializerStart()) {
                    advance()
                    val block = parseBlock()
                    members += ClassInitBlock(block, SourceSpan(memberStart, block.span.end))
                } else if (checkKeyword("mutual")) {
                    members += parseClassMutualGroup(visibility, modality)
                } else {
                    val intrinsic = if (checkSymbol("@") && peek(1).text == "intrinsic") {
                        advance()
                        advance()
                        parseIntrinsicAnnotation(memberStart)
                    } else null
                    val memberVisibility = parseVisibility(allowProtected = true)
                    if (intrinsic != null && !checkKeyword("fun")) {
                        diagnostics.error("@intrinsic applies to a class method", intrinsic.span)
                    }
                    if (specificationName()?.text == "invariant") {
                        advanceSpecification()
                        val spelling = expectIdentifier("class invariant name")
                        val condition = parseBracedExpr()
                        val span = SourceSpan(memberStart, previousOrCurrent().span.end)
                        val parameter = Param(spelling, TypeAst.Sort(SortName.PROP, span), isGhost = true, span,
                            fieldVisibility = memberVisibility ?: Visibility.PRIVATE)
                        members += ClassFieldInitializer(ClassField(parameter, mutable = false), condition, invariant = true)
                    } else if (checkKeyword("val") || checkKeyword("var") ||
                        checkKeyword("ghost") && (peek(1).isKeyword("val") || peek(1).isKeyword("var"))) {
                        val parameter = parseClassParameter(setOf("=", "}", ";"), inBody = true, memberStart, memberVisibility)
                        if (isGetterStart()) {
                            members += parseClassGetter(memberStart, visibility, memberVisibility, parameter)
                        } else {
                            expectSymbol("=")
                            val value = parseExpression()
                            parameter.field?.let { members += ClassFieldInitializer(it, value) }
                        }
                    } else if (checkKeyword("law") || checkKeyword("theorem")) {
                        val law = parseFormalProofMember(memberStart, memberVisibility ?: visibility, current().text)
                        if (law.proof == null) diagnostics.error("class law '${law.name}' requires a proof", law.span)
                        members += ClassLaw(law)
                    } else {
                        val modifiers = parseFunModifiers(inClass = true)
                        if (checkKeyword("fun")) {
                            val method = parseClassMethod(memberStart, visibility, memberVisibility, modality, modifiers, intrinsic)
                            members += if (method.declaration.isGhost) observationFunction(method) else method
                        } else if (!checkSymbol("}")) parseUnsupportedFormalMember(name, memberStart)
                        else diagnostics.error("expected a class member", current().span)
                    }
                }
            }
            expectSymbol("}")
        }
        val declaration = ClassDecl(name, typeParams, parameters, SourceSpan(start, previousOrCurrent().span.end), visibility,
            members, modality, parent, interfaces)
        for (method in declaration.methods) {
            if (method.isGetter && declaration.fields.any { it.name == method.name }) {
                diagnostics.error("computed property '${method.name}' conflicts with a field of '$name'", method.span)
            }
        }
        return declaration
    }

    private fun parseClassMutualGroup(ownerVisibility: Visibility, modality: ClassModality): List<ClassMethod> {
        val start = expectKeyword("mutual").span.start
        expectSymbol("{")
        val members = mutableListOf<ClassMethod>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (matchSymbol(";")) continue
            val memberStart = current().span.start
            val visibility = parseVisibility(allowProtected = true)
            val modifiers = parseFunModifiers(inClass = true)
            if (checkKeyword("fun")) {
                val method = parseClassMethod(memberStart, ownerVisibility, visibility, modality, modifiers)
                if (method.declaration.isGhost) diagnostics.error("logical observations cannot be mutually recursive", method.span)
                members += method
            } else {
                diagnostics.error("class mutual block requires a checked method", current().span)
                advance()
            }
        }
        val span = SourceSpan(start, expectSymbol("}").span.end)
        if (members.size < 2) diagnostics.error("class mutual block requires at least two methods", span)
        return members.map { it.copy(declaration = it.declaration.copy(mutualGroup = span)) }
    }

    /** Parameterized observations are function-valued properties of one heap version. */
    private fun observationFunction(method: ClassMethod): ClassMember {
        val function = method.declaration
        val body = function.body
        if (body == null || function.modifiers.any { it != FunModifier.GHOST && it != FunModifier.TOTAL } || function.typeParams.isNotEmpty() ||
            function.parameterGroupSizes.isNotEmpty() || function.params.isEmpty() || function.params.any { it.isContext } ||
            function.contracts.isNotEmpty() || function.hasAccessClause ||
            function.hasDecreaseClause || function.throwsTypes != null || function.noThrow || function.tacticAnnotation != null ||
            function.noEscape.isNotEmpty() || function.coercionRoles.isNotEmpty() || function.decisionFor != null ||
            function.intrinsic != null || method.isOpen || method.isOverride || method.isAbstract) {
            diagnostics.error("a ghost method needs one nonempty parameter list and an ordinary logical definition", method.span)
            return method
        }
        val type = function.params.foldRight(function.returnType) { param, result ->
            TypeAst.Pi(param.name, param.type, result, function.span, param.isGhost)
        }
        val field = Param(method.name, type, isGhost = true, method.span, fieldVisibility = method.declaredVisibility)
        return ClassFieldInitializer(ClassField(field, mutable = false), Expr.Lambda(function.params, body, method.span))
    }

    private fun parseClassMethod(start: SourceLocation, ownerVisibility: Visibility, visibility: Visibility?,
        modality: ClassModality, modifiers: ParsedFunModifiers, intrinsic: IntrinsicAnnotation? = null): ClassMethod {
        var receiverUniverse: LevelAst? = null
        val method = parseFunDecl(modifiers.modifiers, start, visibility ?: ownerVisibility,
            returnStopSymbols = setOf("{", "=", "}", ";", "@"),
            returnStopKeywords = classMemberStartKeywords + setOf("by", "mutual"),
            operatorSpec = modifiers.operatorSpec, intrinsic = intrinsic, allowProofBody = true,
            allowExceptionalEnsures = true, recordReceiverUniverse = { receiverUniverse = it })
        val isOpen = "open" in modifiers.classModifiers
        val isAbstract = "abstract" in modifiers.classModifiers
        val isOverride = "override" in modifiers.classModifiers
        receiverUniverse?.takeUnless { isOpen && !isOverride && !method.isPure }?.let {
            diagnostics.error("#receiverUniverse belongs to an open stateful slot declaration", it.span)
        }
        if (method.extensionMemberName != null || modifiers.operatorSpec != null) {
            diagnostics.error("class methods use their class receiver and cannot be operator functions", method.span)
        }
        if (isAbstract) {
            if (modality != ClassModality.ABSTRACT) diagnostics.error("abstract method requires an abstract class", method.span)
            if (method.body != null || method.proofBody != null) diagnostics.error("abstract method cannot have a body", method.span)
            if (isOpen || isOverride) diagnostics.error("abstract method has conflicting modifiers", method.span)
        } else {
            if (isOpen && modality == ClassModality.FINAL) diagnostics.error("open method requires an open or abstract class", method.span)
            if (method.body == null && method.proofBody == null && intrinsic == null) {
                diagnostics.error("class method '${method.name}' requires a body", method.span)
            }
        }
        if ((isOpen || isAbstract || isOverride) && visibility == Visibility.PRIVATE) {
            diagnostics.error("private method cannot be open, abstract or override", method.span)
        }
        for (parameter in method.params) if (parameter.name == "this" || parameter.name == "super") {
            diagnostics.error("'${parameter.name}' is reserved in class methods", parameter.span)
        }
        return ClassMethod(method.name, method, visibility, isOpen, isAbstract, isOverride, receiverUniverse)
    }

    private fun isGetterStart(): Boolean =
        check(TokenKind.IDENT) && current().text == "get" && peek(1).isSymbol("(")

    private fun parseClassGetter(
        start: SourceLocation, ownerVisibility: Visibility, visibility: Visibility?, property: ClassParameter,
    ): ClassMethod {
        val header = property.parameter
        if (header.isGhost || property.mutableField != false) {
            diagnostics.error("a computed property requires a non-ghost val declaration", header.span)
        }
        val function = parseFunDecl(emptySet(), start, visibility ?: ownerVisibility,
            returnStopSymbols = setOf("{", "=", "}", ";", "@"),
            returnStopKeywords = classMemberStartKeywords + "mutual",
            allowExceptionalEnsures = true, getter = header)
        if (function.body == null) diagnostics.error("computed property '${header.name}' requires a getter body", function.span)
        val writes = function.modifies
        if (function.effects != null || writes != null && writes.places?.isEmpty() != true) {
            diagnostics.error("a read-only getter must have an empty #modifies bound", function.span)
        }
        val checked = if (function.isTotal || function.effects != null || writes != null) function
            else function.copy(modifies = FootprintClause(emptyList(), header.span))
        return ClassMethod(header.name, checked, visibility, isGetter = true)
    }

    private fun isClassInitializerStart(): Boolean =
        check(TokenKind.IDENT) && current().text == "init" && peek(1).isSymbol("{")

    private fun parseClassParameter(stops: Set<String>, inBody: Boolean, start: SourceLocation = current().span.start,
        visibility: Visibility? = parseVisibility(allowProtected = true)): ClassParameter {
        val ghost = matchKeyword("ghost")
        val mutable = when {
            matchKeyword("var") -> true
            matchKeyword("val") -> false
            else -> null
        }
        if (mutable == null && (inBody || visibility != null)) {
            diagnostics.error("class field requires 'val' or 'var'", current().span)
        }
        val name = expectIdentifier(if (mutable == null) "constructor parameter name" else "class field name")
        if (ghost && mutable == true) {
            diagnostics.error("ghost fields must be immutable", SourceSpan(start, previousOrCurrent().span.end))
        }
        expectSymbol(":")
        val type = parseTypeAstUntil(stopSymbols = stops, stopBeforeNextNamedParam = !inBody, stopAtGetter = inBody)
        return ClassParameter(Param(name, type, ghost, SourceSpan(start, previousOrCurrent().span.end),
            fieldVisibility = visibility), mutable)
    }

    private fun parseInductiveClassDecl(start: SourceLocation, visibility: Visibility): InductiveClassDecl {
        expectKeyword("inductive")
        expectKeyword("class")
        val name = expectIdentifier("inductive class name")
        val typeParams = parseTypeParams()
        val primaryFields = if (checkSymbol("(")) {
            parseConstructorParamList("use an explicit case for a nullary constructor")
        } else null
        val sort = if (matchSymbol(":")) {
            parseTypeAstUntil(stopSymbols = setOf("{"), stopAtDeclaration = true)
        } else {
            null
        }
        val constructors = mutableListOf<InductiveCaseDecl>()
        if (primaryFields != null) {
            constructors += primaryConstructor(name, typeParams, primaryFields, SourceSpan(start, previousOrCurrent().span.end))
            if (checkSymbol("{")) {
                diagnostics.error(
                    "primary constructor inductive class cannot also declare explicit cases; use either '(...)' or a '{ case ... }' block",
                    current().span,
                )
                skipBalanced("{", "}")
            }
        } else {
            expectSymbol("{")
            while (!check(TokenKind.EOF) && !checkSymbol("}")) {
                val constructorVisibility = parseVisibility()
                when {
                    checkKeyword("case") -> constructors += parseInductiveCaseDecl(name, constructorVisibility)
                    constructorVisibility != null -> diagnostics.error("expected 'case' after constructor visibility", current().span)
                    matchSymbol(";") || matchSymbol(",") -> Unit
                    else -> {
                        val token = advance()
                        diagnostics.error("expected inductive case declaration, found '${token.text}'", token.span)
                    }
                }
            }
            expectSymbol("}")
        }
        return InductiveClassDecl(
            name = name,
            typeParams = typeParams,
            sort = sort,
            constructors = constructors,
            span = SourceSpan(start, previousOrCurrent().span.end),
            visibility = visibility,
        )
    }

    private fun primaryConstructor(
        inductiveName: String,
        typeParams: List<TypeParam>,
        fields: List<Param>,
        span: SourceSpan,
    ): InductiveCaseDecl {
        val returnName = TypeAst.Name(listOf(inductiveName), span)
        val returnType = if (typeParams.isEmpty()) {
            returnName
        } else {
            TypeAst.App(
                returnName,
                typeParams.map { TypeAst.Name(listOf(it.name), it.span) },
                span,
            )
        }
        return InductiveCaseDecl(
            name = "$inductiveName.intro",
            typeParams = emptyList(),
            fields = fields,
            returnType = returnType,
            isObject = fields.isEmpty(),
            span = span,
            isPrimary = true,
        )
    }

    private fun parseInductiveCaseDecl(owner: String, visibility: Visibility?): InductiveCaseDecl {
        val start = current().span.start
        expectKeyword("case")
        val name = parseQualifiedName()
        if ('.' in name) {
            diagnostics.error("case declarations use the constructor's short name", SourceSpan(start, previousOrCurrent().span.end))
        }
        val typeParams = parseTypeParams()
        val fields = if (checkSymbol("(")) {
            parseConstructorParamList("omit parentheses for a nullary constructor")
        } else emptyList()
        expectSymbol(":")
        val returnType = parseTypeAstUntil(
            stopSymbols = setOf("}", ";"),
            stopKeywords = setOf("case", "private", "internal", "public"),
        )
        matchSymbol(";")
        return InductiveCaseDecl(
            name = "$owner.${name.substringAfterLast('.')}",
            typeParams = typeParams,
            fields = fields,
            returnType = returnType,
            isObject = fields.isEmpty(),
            span = SourceSpan(start, previousOrCurrent().span.end),
            visibility = visibility,
        )
    }

    private fun parseTypeParams(allowOutput: Boolean = false): List<TypeParam> {
        if (!matchSymbol("<")) return emptyList()
        val params = mutableListOf<TypeParam>()
        var depth = 1
        var paren = 0
        var brace = 0
        val currentParam = mutableListOf<Token>()
        while (!check(TokenKind.EOF) && depth > 0) {
            val token = advance()
            when {
                token.isSymbol("(") -> { paren += 1; currentParam += token }
                token.isSymbol(")") -> { paren -= 1; currentParam += token }
                token.isSymbol("{") -> { brace += 1; currentParam += token }
                token.isSymbol("}") -> { brace -= 1; currentParam += token }
                token.isSymbol("<") && brace == 0 && paren == 0 -> {
                    depth += 1
                    currentParam += token
                }
                token.isSymbol(">") && brace == 0 && paren == 0 -> {
                    depth -= 1
                    if (depth == 0) {
                        parseTypeParam(currentParam, allowOutput)?.let { params += it }
                    } else {
                        currentParam += token
                    }
                }
                token.isSymbol(",") && depth == 1 && paren == 0 && brace == 0 -> {
                    parseTypeParam(currentParam, allowOutput)?.let { params += it }
                    currentParam.clear()
                }
                else -> currentParam += token
            }
        }
        return params
    }

    private fun parseTypeParam(tokens: List<Token>, allowOutput: Boolean): TypeParam? {
        if (tokens.isEmpty()) return null
        val colon = tokens.indexOfFirst { it.isSymbol(":") }
        val isOutput = allowOutput && tokens.first().text == "out" && tokens.getOrNull(1)?.kind == TokenKind.IDENT
        val nameToken = tokens.getOrNull(if (isOutput) 1 else 0)
        if (nameToken == null || (nameToken.kind != TokenKind.IDENT && nameToken.kind != TokenKind.KEYWORD)) {
            diagnostics.error("expected type parameter name", tokens.first().span)
            return null
        }
        val span = SourceSpan(tokens.first().span.start, tokens.last().span.end)
        val bound = if (colon >= 0) {
            parseTypeTokens(tokens.drop(colon + 1), fallbackSpan = span)
        } else {
            TypeAst.Sort(SortName.TYPE, span)
        }
        return TypeParam(nameToken.text, bound, span, isOutput)
    }

    private fun parseParamList(): List<Param> {
        expectSymbol("(")
        val params = mutableListOf<Param>()
        if (!checkSymbol(")")) {
            do {
                val start = current().span.start
                val ghostPrefix = matchKeyword("ghost")
                val isContext = matchKeyword("context")
                val isGhost = ghostPrefix || isContext && matchKeyword("ghost")
                val name = expectIdentifier("parameter name")
                expectSymbol(":")
                val type = parseTypeAstUntil(stopSymbols = setOf(",", ")"))
                params += Param(name, type, isGhost, SourceSpan(start, previousOrCurrent().span.end), isContext = isContext)
            } while (matchSymbol(","))
        }
        expectSymbol(")")
        return params
    }

    private fun parseConstructorParamList(emptyMessage: String): List<Param> {
        val start = expectSymbol("(").span.start
        val params = mutableListOf<Param>()
        while (!check(TokenKind.EOF) && !checkSymbol(")")) {
            val start = current().span.start
            var coercionRoles: Set<CoercionRole>? = null
            while (matchSymbol("@")) {
                val annotation = current()
                if (expectIdentifier("constructor field annotation") != "coercion") {
                    diagnostics.error("unknown constructor field annotation '@${annotation.text}'", annotation.span)
                    if (checkSymbol("(")) skipBalanced("(", ")")
                    continue
                }
                val roles = parseCoercionRoles()
                if (coercionRoles == null) coercionRoles = roles
                else diagnostics.error("duplicate @coercion annotation", annotation.span)
            }
            val visibility = parseVisibility()
            if (checkKeyword("val") || checkKeyword("var")) {
                val modifier = advance()
                diagnostics.error("constructor fields do not accept '${modifier.text}'", modifier.span)
            }
            val isGhost = matchKeyword("ghost")
            val name = expectIdentifier("constructor field name")
            expectSymbol(":")
            val type = parseTypeAstUntil(stopSymbols = setOf(",", ")"), stopBeforeNextNamedParam = true)
            params += Param(name, type, isGhost, SourceSpan(start, previousOrCurrent().span.end), fieldVisibility = visibility,
                coercionRoles = coercionRoles.orEmpty())
            if (!matchSymbol(",") && !checkSymbol(")") && !check(TokenKind.EOF)) {
                diagnostics.error("expected ',' between constructor fields", current().span)
            }
        }
        val end = expectSymbol(")").span.end
        if (params.isEmpty()) diagnostics.error(emptyMessage, SourceSpan(start, end))
        return params
    }

    private fun parseContract(allowExceptionalEnsures: Boolean = false): Contract {
        val keyword = advanceSpecification()
        val start = keyword.span.start
        return when (keyword.text) {
            "requires" -> {
                val isStatic = current().text == "static" && check(TokenKind.IDENT)
                if (isStatic) advance()
                var proofName: String? = null
                val expr = if (checkSymbol("(")) {
                    rejectParenthesizedRequirement(isStatic)
                } else {
                    expectSymbol("{")
                    if (peek(1).isSymbol(":")) {
                        proofName = expectIdentifier("precondition proof name")
                        advance()
                    }
                    parseExpression().also { expectSymbol("}") }
                }
                val error = if (matchKeyword("else")) {
                    expectKeyword("throw")
                    parseExpression()
                } else null
                Requires(expr, SourceSpan(start, previousOrCurrent().span.end), proofName, error, isStatic)
            }
            "ensures" -> {
                val exceptional = check(TokenKind.IDENT) && current().text == "throws"
                if (exceptional) advance()
                val expr = parseBracedExpr()
                val proof = if (matchKeyword("by")) parseProofBlock() else null
                val span = SourceSpan(start, previousOrCurrent().span.end)
                if (exceptional) {
                    if (!allowExceptionalEnsures) diagnostics.error("ensures throws is unavailable in this declaration", span)
                    ExceptionalEnsures(expr, span, proof)
                } else Ensures(expr, span, proof)
            }
            "invariant" -> {
                val expr = parseBracedExpr()
                Invariant(expr, SourceSpan(start, previousOrCurrent().span.end))
            }
            else -> {
                diagnostics.error("expected contract clause", keyword.span)
                Requires(Expr.BoolLiteral(true, keyword.span), keyword.span)
            }
        }
    }

    private fun rejectParenthesizedRequirement(isStatic: Boolean): Expr {
        val open = current().span
        val split = peek(2).isSymbol(")") && peek(3).isSymbol("{")
        val binder = if (split || peek(2).isSymbol(":")) "${peek(1).text}: " else ""
        val prefix = if (isStatic) "#requires static" else "#requires"
        val message = "preconditions use braces, write '$prefix { ${binder}condition }'"
        diagnostics.error(message, open)
        skipBalanced("(", ")")
        if (split) skipBalanced("{", "}")
        return Expr.Unsupported(message, SourceSpan(open.start, previousOrCurrent().span.end))
    }

    private fun parseBracedExpr(): Expr {
        expectSymbol("{")
        val expr = parseExpression()
        expectSymbol("}")
        return expr
    }

    private fun parseBlock(): Expr.Block {
        val start = current().span.start
        expectSymbol("{")
        return parseBlockContents(start)
    }

    private data class ConstructorBinding(val statements: List<Stmt>, val pattern: Pattern,
        val initializer: Expr, val start: SourceLocation)

    private fun parseBlockContents(start: SourceLocation): Expr.Block {
        var statements = mutableListOf<Stmt>()
        var bindings: MutableList<ConstructorBinding>? = null
        var result: Expr? = null
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (startsConstructorBinding()) {
                val bindingStart = advance().span.start
                val pattern = parsePattern()
                expectSymbol("=")
                val initializer = parseExpression()
                val pending = bindings ?: mutableListOf<ConstructorBinding>().also { bindings = it }
                pending += ConstructorBinding(statements, pattern, initializer, bindingStart)
                statements = mutableListOf()
                matchSymbol(";")
            } else if (isStatementStart()) {
                statements += parseStatement()
                matchSymbol(";")
            } else {
                val expression = parseExpression()
                val assignment = parseAssignmentAfter(expression)
                if (assignment == null && checkSymbol("}")) {
                    result = expression
                    break
                } else {
                    statements += assignment ?: ExprStmt(expression, expression.span)
                    matchSymbol(";")
                }
            }
        }
        expectSymbol("}")
        val span = SourceSpan(start, previousOrCurrent().span.end)
        var continuation = Expr.Block(statements, result, span)
        for (binding in bindings.orEmpty().asReversed()) {
            val branchSpan = SourceSpan(binding.start, span.end)
            val branch = WhenCase(binding.pattern, continuation, branchSpan)
            val whenValue = Expr.When(binding.initializer, listOf(branch), branchSpan, isLocalBinding = true)
            continuation = Expr.Block(binding.statements, whenValue, span)
        }
        return continuation
    }

    private fun startsConstructorBinding(): Boolean {
        if (!checkKeyword("val") || peek(1).kind != TokenKind.IDENT) return false
        var offset = 2
        while (peek(offset).isSymbol(".") && peek(offset + 1).kind == TokenKind.IDENT) offset += 2
        return peek(offset).isSymbol("(")
    }

    private fun parseStatement(): Stmt {
        val start = current().span.start
        return when {
            checkKeyword("ghost") && peek(1).isKeyword("val") -> parseValStmt(isGhostPrefix = true)
            checkKeyword("ghost") -> {
                advance()
                val statement = parseStatement()
                GhostStmt(statement, SourceSpan(start, statement.span.end))
            }
            checkKeyword("val") -> parseValStmt(isGhostPrefix = false)
            checkKeyword("var") -> parseVarStmt()
            checkKeyword("fun") -> {
                val declaration = parseFunDecl(emptySet(), start, visibility = Visibility.PRIVATE, allowExceptionalEnsures = true)
                LocalFunStmt(listOf(declaration), declaration.span)
            }
            checkKeyword("mutual") -> {
                val declarations = parseMutualGroup(local = true)
                LocalFunStmt(declarations, SourceSpan(start, previousOrCurrent().span.end))
            }
            checkKeyword("return") -> {
                advance()
                val value = if (checkSymbol("}") || checkSymbol(";") || check(TokenKind.EOF)) null else parseExpression()
                ReturnStmt(value, SourceSpan(start, previousOrCurrent().span.end))
            }
            checkKeyword("while") -> parseWhileStmt()
            checkKeyword("for") -> parseForStmt()
            checkKeyword("break") -> BreakStmt(advance().span)
            checkKeyword("continue") -> ContinueStmt(advance().span)
            check(TokenKind.IDENT) && peek(1).isSymbol("=") -> {
                val name = advance().text
                expectSymbol("=")
                val value = parseExpression()
                AssignStmt(name, value, SourceSpan(start, previousOrCurrent().span.end))
            }
            else -> parseExpressionStatement()
        }
    }

    private fun parseExpressionStatement(): Stmt {
        val expression = parseExpression()
        return parseAssignmentAfter(expression) ?: ExprStmt(expression, expression.span)
    }

    private fun parseAssignmentAfter(target: Expr): Stmt? {
        if (!matchSymbol("=")) return null
        val value = parseExpression()
        val span = SourceSpan(target.span.start, value.span.end)
        return when (target) {
            is Expr.Field -> FieldAssignStmt(target, value, span)
            is Expr.Index -> ExprStmt(Expr.Call(Expr.Field(target.target, "set", target.span), listOf(target.index, value), span), span)
            else -> {
                diagnostics.error("expected a variable, field or indexed assignment target", target.span)
                ExprStmt(value, span)
            }
        }
    }

    private fun parseValStmt(isGhostPrefix: Boolean): Stmt {
        val start = current().span.start
        if (isGhostPrefix) {
            expectKeyword("ghost")
        }
        expectKeyword("val")
        if (checkSymbol("(")) {
            val bindings = parsePairBindings()
            expectSymbol("=")
            val value = parseExpression()
            return DestructureValStmt(bindings, value, isGhostPrefix, SourceSpan(start, value.span.end))
        }
        val name = expectIdentifier("value name")
        val type = if (matchSymbol(":")) parseTypeAstUntil(stopSymbols = setOf("=")) else null
        expectSymbol("=")
        val value = parseExpression()
        return ValStmt(name, type, value, isGhostPrefix, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseVarStmt(): VarStmt {
        val start = current().span.start
        expectKeyword("var")
        val name = expectIdentifier("variable name")
        val type = if (matchSymbol(":")) parseTypeAstUntil(stopSymbols = setOf("=")) else null
        expectSymbol("=")
        val value = parseExpression()
        return VarStmt(name, type, value, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseWhileStmt(): WhileStmt {
        val start = current().span.start
        expectKeyword("while")
        expectSymbol("(")
        val condition = parseExpression()
        expectSymbol(")")
        val contracts = mutableListOf<Contract>()
        var decreases: DecreaseClause? = null
        while (true) {
            when {
                isLoopExitStart() -> contracts += parseLoopExit()
                isContractStart() -> contracts += parseContract()
                isDecreaseStart() -> {
                    val clause = parseDecreaseClause()
                    if (decreases != null) diagnostics.error("while permits only one decreases clause", clause.span)
                    else decreases = clause
                }
                else -> {
                    if (checkSymbol("#")) rejectSpecification("while loop")
                    break
                }
            }
        }
        val body = if (checkSymbol("{")) parseBlock() else Expr.Block(listOf(parseStatement()), null, current().span)
        return WhileStmt(condition, contracts, body, SourceSpan(start, previousOrCurrent().span.end), decreases)
    }

    private fun parsePairBindings(): List<String> {
        expectSymbol("(")
        val names = mutableListOf<String>()
        if (!checkSymbol(")")) do {
            names += expectIdentifier("destructuring binding")
        } while (matchSymbol(","))
        expectSymbol(")")
        if (names.size != 2) diagnostics.error("destructuring requires exactly two bindings", previousOrCurrent().span)
        if (names.filter { it != "_" }.distinct().size != names.count { it != "_" }) {
            diagnostics.error("destructuring bindings must have distinct names", previousOrCurrent().span)
        }
        return names
    }

    private fun parseForStmt(): ForStmt {
        val start = expectKeyword("for").span.start
        expectSymbol("(")
        val pattern = parsePattern(allowBareBinding = true)
        fun names(bound: Pattern): List<String> = when (bound) {
            is Pattern.Binding -> listOf(bound.name)
            is Pattern.Constructor -> bound.args.flatMap(::names)
            is Pattern.Alias -> listOf(bound.name) + names(bound.pattern)
            is Pattern.Wildcard -> emptyList()
        }
        val elementNames = names(pattern)
        if (elementNames.size != elementNames.distinct().size) diagnostics.error("for pattern requires distinct names", pattern.span)
        expectKeyword("in")
        val iterable = parseExpression()
        expectSymbol(")")
        val traversal = Expr.Call(Expr.Field(iterable, "traversal", iterable.span), emptyList(), iterable.span)
        fun clause(name: String): Boolean {
            if (!check(TokenKind.IDENT) || current().text != name || !peek(1).isSymbol("(")) return false
            advance()
            expectSymbol("(")
            return true
        }
        fun binding(): String? = expectIdentifier("loop binding").takeUnless { it == "_" }
        fun transition(): ForTransition {
            val next = binding()
            expectSymbol(",")
            val evidence = binding()
            expectSymbol(")")
            return ForTransition(next, evidence)
        }
        val progress = if (clause("progress")) {
            val count = binding()
            expectSymbol(",")
            val position = binding()
            expectSymbol(")")
            ForProgress(count, position)
        } else null
        val yielded = if (clause("yield")) transition() else null
        val completion = if (clause("done")) binding().also { expectSymbol(")") } else null
        val contracts = mutableListOf<Contract>()
        while (isLoopExitStart() || isContractStart()) {
            contracts += if (isLoopExitStart()) parseLoopExit() else parseContract()
        }
        if (checkSymbol("#")) rejectSpecification("for loop")
        val body = if (checkSymbol("{")) parseBlock() else {
            val statement = parseStatement()
            Expr.Block(listOf(statement), null, statement.span)
        }
        return ForStmt(pattern, traversal, contracts, body, SourceSpan(start, body.span.end), progress, yielded, completion)
    }

    private fun isLoopExitStart(): Boolean =
        specificationName()?.text == "exits" && peek(2).isSymbol("{")

    private fun parseLoopExit(): Exits {
        val start = advanceSpecification().span.start
        val goal = parseBracedExpr()
        val proof = if (matchKeyword("by")) parseProofBlock() else null
        return Exits(goal, SourceSpan(start, previousOrCurrent().span.end), proof)
    }

    private fun parseExpression(minPrecedence: Int = 0): Expr {
        var expr = parsePrefix()
        var trailingCall: Expr.Call? = null
        while (true) {
            if (atCallEvidence(expr.span)) {
                val call = when (expr) {
                    is Expr.Call -> expr
                    is Expr.Index -> expr.getCall()
                    else -> null
                }
                if (call != null) {
                    expr = parseCallEvidence(call)
                    continue
                }
            }
            if (matchSymbol(".")) {
                if (checkSymbol("{")) {
                    expr = parseUniverseApplication(expr)
                    continue
                }
                val name = expectIdentifier("field name")
                expr = Expr.Field(expr, name, SourceSpan(expr.span.start, previousOrCurrent().span.end))
                continue
            }

            parseTypeApplyPostfix()?.let { args ->
                expr = attachTypeArguments(expr, args)
                continue
            }

            if (checkSymbol("(")) {
                val arguments = parseCallArguments()
                expr = Expr.Call(expr, arguments.values, SourceSpan(expr.span.start, previousOrCurrent().span.end),
                    argumentNames = arguments.names)
                continue
            }

            if (matchSymbol("[")) {
                val selected = parseExpression()
                val end = expectSymbol("]").span.end
                expr = Expr.Index(expr, selected, SourceSpan(expr.span.start, end))
                continue
            }

            if (checkSymbol("{") && looksLikeLambda()) {
                val lambda = parseLambda()
                if (expr === trailingCall) diagnostics.error("only the last argument may be a trailing lambda", lambda.span)
                val span = SourceSpan(expr.span.start, lambda.span.end)
                val call = if (expr is Expr.Call) {
                    val names = if (expr.argumentNames.isEmpty()) emptyList() else {
                        diagnostics.error(positionalAfterNamed, lambda.span)
                        expr.argumentNames + null
                    }
                    expr.copy(args = expr.args + lambda, span = span, argumentNames = names)
                } else Expr.Call(expr, listOf(lambda), span)
                trailingCall = call
                expr = call
                continue
            }

            if (checkKeyword("as") && minPrecedence <= castPrecedence) {
                advance()
                val safe = matchSymbol("?")
                val target = parseNominalType()
                val span = SourceSpan(expr.span.start, target.span.end)
                expr = if (safe) Expr.SafeCast(expr, target, span) else Expr.InterfaceCast(expr, target, span)
                continue
            }

            val operator = operatorSyntax.afterOperand(tokens, index, minPrecedence) ?: break
            index += operator.parts.size
            val op = operator.metadata.token
            if (operator.metadata.fixity == SourceOperatorFixity.POSTFIX) {
                expr = Expr.Unary(op, expr, SourceSpan(expr.span.start, previousOrCurrent().span.end), postfix = true)
                continue
            }
            val right = parseExpression(operator.metadata.rightMinimum)
            val span = SourceSpan(expr.span.start, right.span.end)
            expr = if (op == "..<") Expr.Range(expr, right, span) else Expr.Binary(expr, op, right, span)
        }
        return expr
    }

    private fun parseCallArguments(allowNamed: Boolean = true): ParsedCallArguments<Expr> {
        expectSymbol("(")
        val arguments = ParsedCallArguments<Expr>(diagnostics)
        if (!checkSymbol(")")) {
            do {
                val label = current().callArgumentLabel(peek(1))
                if (label != null) {
                    advance()
                    advance()
                    if (!allowNamed) diagnostics.error("named arguments are not supported in a parent constructor invocation", label.span)
                }
                val value = parseExpression()
                arguments.add(value, value.span, label)
            } while (matchSymbol(","))
        }
        expectSymbol(")")
        return arguments
    }

    private fun parseUniverseApplication(callee: Expr): Expr.TypeApply {
        val levels = parseUniverseArguments()
        return Expr.TypeApply(callee, emptyList(), SourceSpan(callee.span.start, previousOrCurrent().span.end), levels)
    }

    private fun attachTypeArguments(callee: Expr, arguments: List<TypeAst>): Expr.TypeApply {
        val span = SourceSpan(callee.span.start, previousOrCurrent().span.end)
        val levels = (callee as? Expr.TypeApply)?.takeIf { it.universeArgs != null && it.args.isEmpty() }
        return levels?.copy(args = arguments, span = span) ?: Expr.TypeApply(callee, arguments, span)
    }

    private fun parseUniverseArguments(): List<LevelAst> {
        expectSymbol("{")
        val levels = mutableListOf<LevelAst>()
        if (!checkSymbol("}")) do {
            val parser = UniverseLevelParser(tokens, index, diagnostics)
            levels += parser.parse()
            index = parser.index
        } while (matchSymbol(","))
        expectSymbol("}")
        return levels
    }

    private fun parseNominalType(): TypeAst {
        val start = current().span.start
        val name = parseQualifiedName(stopAtUniverseArguments = true)
        var type: TypeAst = TypeAst.Name(name.split('.'), SourceSpan(start, previousOrCurrent().span.end))
        if (checkSymbol(".") && peek(1).isSymbol("{")) {
            advance()
            val levels = parseUniverseArguments()
            type = TypeAst.App(type, emptyList(), SourceSpan(start, previousOrCurrent().span.end), levels)
        }
        val arguments = parseTypeApplyPostfix()
        return if (arguments == null) type else TypeAst.App(type, arguments, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun atCallEvidence(span: SourceSpan): Boolean =
        current().text in callEvidenceKeywords && current().span.start.line == span.end.line && peek(1).isSymbol("(")

    private fun parseCallEvidence(call: Expr.Call): Expr.Call {
        val keyword = advance()
        expectSymbol("(")
        if (keyword.text == "using") {
            if (call.gives != null || call.using.isNotEmpty()) {
                diagnostics.error("write a single using clause before gives", keyword.span)
            }
            val arguments = mutableListOf<RequireArgument>()
            do {
                val name = if (check(TokenKind.IDENT) && peek(1).isSymbol("=")) advance().text.also { expectSymbol("=") }
                    else null
                arguments += RequireArgument(name, parseExpression())
            } while (matchSymbol(","))
            return call.copy(using = arguments, span = SourceSpan(call.span.start, expectSymbol(")").span.end))
        }
        if (call.gives != null) diagnostics.error("write a single gives clause", keyword.span)
        val name = expectIdentifier("postcondition proof name")
        val proposition = if (matchSymbol(":")) parseExpression() else null
        val end = expectSymbol(")").span.end
        return call.copy(gives = EnsuresBinding(name, proposition, SourceSpan(keyword.span.start, end)),
            span = SourceSpan(call.span.start, end))
    }

    private fun parsePrefix(): Expr {
        val token = current()
        operatorSyntax.prefix(tokens, index)?.let { operator ->
            index += operator.parts.size
            val expr = parseExpression(operator.metadata.precedence)
            return Expr.Unary(operator.metadata.token, expr, SourceSpan(token.span.start, expr.span.end))
        }
        return when {
            token.kind == TokenKind.KEYWORD && token.text in setOf("Type", "Prop", "Sort") -> {
                advance()
                val name = when (token.text) { "Prop" -> SortName.PROP; "Sort" -> SortName.SORT; else -> SortName.TYPE }
                val level = if (name != SortName.PROP && (current().kind in setOf(TokenKind.IDENT, TokenKind.INT) || checkSymbol("("))) {
                    val parser = UniverseLevelParser(tokens, index, diagnostics)
                    parser.parse().also { index = parser.index }
                } else null
                if (name == SortName.SORT && level == null) diagnostics.error("Sort requires a universe level", token.span)
                Expr.Sort(TypeAst.Sort(name, SourceSpan(token.span.start, previousOrCurrent().span.end), level))
            }
            matchKeyword("check") -> {
                if (checkSymbol("(")) {
                    diagnostics.error("bind check evidence with 'val name = check { ... }'", current().span)
                    skipBalanced("(", ")")
                }
                val proposition = parseBracedExpr()
                val proof = if (matchKeyword("by")) parseProofBlock() else null
                Expr.Check(proposition, proof, SourceSpan(token.span.start, previousOrCurrent().span.end))
            }
            matchKeyword("if") -> parseIf(token.span.start)
            matchKeyword("when") -> parseWhen(token.span.start)
            matchKeyword("throw") -> {
                if (totalSource) diagnostics.error("throw is unavailable in .lymx source", token.span)
                val value = parseExpression()
                Expr.Throw(value, SourceSpan(token.span.start, value.span.end))
            }
            matchKeyword("try") -> {
                if (totalSource) diagnostics.error("try/catch is unavailable in .lymx source", token.span)
                parseTry(token.span.start)
            }
            matchKeyword("withContext") -> parseWithContext(token.span.start)
            matchSymbol("{") -> {
                retreat()
                if (looksLikeLambda()) parseLambda() else parseBlock()
            }
            matchSymbol("[") -> {
                val elements = mutableListOf<Expr>()
                while (!check(TokenKind.EOF) && !checkSymbol("]")) {
                    elements += parseExpression()
                    if (!matchSymbol(",")) break
                }
                val end = expectSymbol("]").span.end
                Expr.ListLiteral(elements, SourceSpan(token.span.start, end))
            }
            matchSymbol("(") -> {
                if (peek(1).isSymbol(":")) {
                    val start = current().span.start
                    val name = expectIdentifier("dependent function parameter")
                    expectSymbol(":")
                    val type = parseTypeAstUntil(stopSymbols = setOf(")"))
                    val end = expectSymbol(")").span.end
                    expectSymbol("->")
                    val body = parseExpression(operatorSyntax.arrow.rightMinimum)
                    Expr.Pi(Param(name, type, false, SourceSpan(start, end)), body, SourceSpan(token.span.start, body.span.end))
                } else {
                    val expr = parseExpression()
                    if (matchSymbol(",")) {
                        val second = parseExpression()
                        val end = expectSymbol(")").span.end
                        Expr.PairLiteral(expr, second, SourceSpan(token.span.start, end))
                    } else {
                        expectSymbol(")")
                        expr
                    }
                }
            }
            token.kind == TokenKind.INT -> {
                advance()
                token.readInteger(diagnostics) { Expr.IntLiteral(decimalMagnitude(token.text), token.span) }
                    ?: Expr.Unsupported("integer literal exceeds compiler capacity", token.span)
            }
            token.kind == TokenKind.STRING -> {
                advance()
                Expr.StringLiteral(token.text, token.span)
            }
            token.kind == TokenKind.CHAR -> {
                advance()
                Expr.CharLiteral(token.text.singleOrNull() ?: '\u0000', token.span)
            }
            token.isKeyword("true") || token.isKeyword("false") -> {
                advance()
                Expr.BoolLiteral(token.text == "true", token.span)
            }
            token.isKeyword("unit") -> {
                advance()
                Expr.UnitLiteral(token.span)
            }
            token.kind == TokenKind.IDENT || token.kind == TokenKind.KEYWORD -> {
                advance()
                if (token.kind == TokenKind.IDENT && token.text == "_") {
                    Expr.Hole(token.span)
                } else {
                    Expr.Name(token.text, token.span)
                }
            }
            else -> {
                advance()
                diagnostics.error("expected expression, found '${token.text}'", token.span)
                Expr.Unsupported("expected expression", token.span)
            }
        }
    }

    private fun parseTypeApplyPostfix(): List<TypeAst>? {
        if (!checkSymbol("<")) return null
        operatorSyntax.matchingAngleIndex(tokens, index) ?: return null
        expectSymbol("<")
        val args = mutableListOf<TypeAst>()
        if (!checkSymbol(">")) {
            do {
                args += parseTypeArgumentUntil(stopSymbols = setOf(",", ">"))
            } while (matchSymbol(","))
        }
        expectSymbol(">")
        return args
    }

    private fun parseTypeArgumentUntil(stopSymbols: Set<String>): TypeAst {
        val start = current().span.start
        val parts = mutableListOf<Token>()
        var angle = 0
        var paren = 0
        var brace = 0
        while (!check(TokenKind.EOF)) {
            val token = current()
            if (angle == 0 && paren == 0 && brace == 0 && token.kind == TokenKind.SYMBOL && token.text in stopSymbols) break
            if (token.isSymbol("<") && brace == 0 && paren == 0 &&
                (angle > 0 || operatorSyntax.matchingAngleIndex(tokens, index) != null)) angle += 1
            if (token.isSymbol(">") && brace == 0 && paren == 0 && angle > 0) angle -= 1
            if (token.isSymbol("(")) paren += 1
            if (token.isSymbol(")") && paren > 0) paren -= 1
            if (token.isSymbol("{")) brace += 1
            if (token.isSymbol("}") && brace > 0) brace -= 1
            parts += advance()
        }
        val end = parts.lastOrNull()?.span?.end ?: current().span.end
        return parseTypeTokens(parts, SourceSpan(start, end))
    }

    private fun looksLikeLambda(): Boolean {
        if (!checkSymbol("{")) return false
        var depth = 0
        var offset = index
        while (offset < tokens.size) {
            val token = tokens[offset]
            if (token.isSymbol("{")) {
                depth += 1
            } else if (token.isSymbol("}")) {
                depth -= 1
                if (depth == 0) return false
            } else if (depth == 1 && token.isSymbol("->")) {
                return true
            }
            if (token.kind == TokenKind.EOF) return false
            offset += 1
        }
        return false
    }

    private fun parseLambda(): Expr.Lambda {
        val start = expectSymbol("{").span.start
        val params = if (matchSymbol("(")) {
            parseLambdaParamsUntil(")")
        } else {
            parseLambdaParamsUntil("->")
        }
        if (!checkSymbol("->")) {
            expectSymbol(")")
        }
        expectSymbol("->")
        val block = parseBlockContents(current().span.start)
        val body = if (block.statements.isEmpty() && block.result != null) block.result else block
        return Expr.Lambda(params, body, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseLambdaParamsUntil(close: String): List<Param> {
        val params = mutableListOf<Param>()
        if (!checkSymbol(close)) {
            do {
                val paramStart = current().span.start
                val isGhost = matchKeyword("ghost")
                val name = expectIdentifier("lambda parameter name")
                val type = if (matchSymbol(":")) {
                    parseTypeAstUntil(stopSymbols = setOf(",", close))
                } else {
                    TypeAst.Hole(SourceSpan(paramStart, previousOrCurrent().span.end))
                }
                params += Param(name, type, isGhost, SourceSpan(paramStart, previousOrCurrent().span.end))
            } while (matchSymbol(","))
        }
        if (close == ")") expectSymbol(")")
        return params
    }

    private fun parseIf(start: SourceLocation): Expr {
        expectSymbol("(")
        val condition = parseExpression()
        expectSymbol(")")
        val thenBranch = parseExpression()
        val elseBranch = if (matchKeyword("else")) parseExpression() else Expr.UnitLiteral(thenBranch.span)
        return Expr.If(condition, thenBranch, elseBranch, SourceSpan(start, elseBranch.span.end))
    }

    private fun parseWhen(start: SourceLocation): Expr {
        expectSymbol("(")
        val subject = parseExpression()
        expectSymbol(")")
        val motive = if (check(TokenKind.IDENT) && current().text == "motive") parseWhenMotive() else null
        val cases = parseValueCases("when branch", allowGuard = true)
        return Expr.When(subject, cases, SourceSpan(start, previousOrCurrent().span.end), motive)
    }

    private fun parseWhenMotive(): WhenMotive {
        val start = advance().span.start
        expectSymbol("(")
        val binders = mutableListOf<String>()
        if (!checkSymbol(")")) {
            do {
                val name = current()
                val binder = expectIdentifier("motive binder")
                if (binder != "_" && binder in binders) diagnostics.error("duplicate motive binder '$binder'", name.span)
                binders += binder
            } while (matchSymbol(","))
        }
        expectSymbol(")")
        expectSymbol("{")
        val result = parseTypeAstUntil(stopSymbols = setOf("}"))
        val end = expectSymbol("}").span.end
        return WhenMotive(binders, result, SourceSpan(start, end))
    }

    private fun parseTry(start: SourceLocation): Expr {
        if (!checkSymbol("{")) {
            diagnostics.error("try requires a block body", current().span)
            return Expr.Unsupported("try requires a block body", SourceSpan(start, previousOrCurrent().span.end))
        }
        val body = parseBlock()
        val handlers = if (matchKeyword("catch")) {
            parseValueCases("catch branch", allowTypedBinding = true).also {
                if (it.isEmpty()) diagnostics.error("catch requires at least one handler", current().span)
            }
        } else emptyList()
        val finalizer = if (matchKeyword("finally")) parseBlock() else null
        if (handlers.isEmpty() && finalizer == null) diagnostics.error("try requires catch or finally", current().span)
        return Expr.Try(body, handlers, SourceSpan(start, previousOrCurrent().span.end), finalizer)
    }

    private fun parseValueCases(context: String, allowGuard: Boolean = false, allowTypedBinding: Boolean = false): List<WhenCase> {
        expectSymbol("{")
        val cases = mutableListOf<WhenCase>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (matchSymbol(";") || matchSymbol(",")) {
                continue
            }
            val caseStart = current().span.start
            expectCaseKeyword(context)
            val pattern = if (allowTypedBinding && isTypedCatchBinding()) {
                val binding = expectIdentifier("exception binding")
                expectSymbol(":")
                val type = parseNominalType()
                Pattern.Binding(binding, SourceSpan(caseStart, type.span.end), type)
            } else parsePattern()
            val alternatives = buildList {
                while (matchSymbol("|")) {
                    if (!allowGuard) diagnostics.error("or-patterns are only supported in value-level when", previousOrCurrent().span)
                    add(parsePattern())
                }
            }
            val guard = if (matchKeyword("if")) {
                if (!allowGuard) diagnostics.error("pattern guards are only supported in value-level when", previousOrCurrent().span)
                parseExpression()
            } else null
            expectCaseArrow(context)
            val body = parseExpression()
            cases += WhenCase(pattern, body, SourceSpan(caseStart, body.span.end), guard, alternatives)
            matchSymbol(";")
            matchSymbol(",")
        }
        expectSymbol("}")
        return cases
    }

    private fun isTypedCatchBinding(): Boolean {
        if (!check(TokenKind.IDENT) || current().text == "_" || !peek(1).isSymbol(":") || peek(2).text == "_") return false
        var offset = 3
        while (peek(offset).isSymbol(".") && !peek(offset + 1).isSymbol("{")) offset += 2
        return !peek(offset).isSymbol("(")
    }

    private fun parseWithContext(start: SourceLocation): Expr {
        expectSymbol("(")
        val entries = mutableListOf<ContextEntry>()
        if (!checkSymbol(")")) {
            do {
                val entryStart = current().span.start
                val rule = if (peek(1).kind == TokenKind.IDENT) {
                    ScopedContextRule.entries.firstOrNull { it.keyword == current().text }
                } else null
                if (rule != null) advance()
                val name = if (rule == null && (check(TokenKind.IDENT) || check(TokenKind.KEYWORD)) && peek(1).isSymbol("=")) {
                    advance().text.also { expectSymbol("=") }
                } else {
                    null
                }
                val value = parseExpression()
                entries += ContextEntry(name, value, SourceSpan(entryStart, previousOrCurrent().span.end), rule)
            } while (matchSymbol(","))
        }
        expectSymbol(")")
        val body = if (checkSymbol("{")) {
            parseBlock()
        } else {
            diagnostics.error("withContext requires a block body", current().span)
            Expr.Unsupported("withContext requires a block body", current().span)
        }
        return Expr.WithContext(entries, body, SourceSpan(start, body.span.end))
    }

    private fun parsePattern(allowBareBinding: Boolean = false): Pattern {
        val start = current().span.start
        if (matchSymbol("(")) {
            val first = parsePattern(allowBareBinding = true)
            expectSymbol(",")
            val second = parsePattern(allowBareBinding = true)
            expectSymbol(")")
            return Pattern.Constructor("Pair.intro", listOf(first, second), SourceSpan(start, previousOrCurrent().span.end))
        }
        if (check(TokenKind.IDENT) && current().text == "_") {
            advance()
            return Pattern.Wildcard(SourceSpan(start, previousOrCurrent().span.end))
        }
        if (matchKeyword("else")) {
            diagnostics.error("wildcard pattern must be '_', not 'else'", previousOrCurrent().span)
            return Pattern.Wildcard(SourceSpan(start, previousOrCurrent().span.end))
        }
        if (matchKeyword("unit")) return Pattern.Constructor("unit", emptyList(), previousOrCurrent().span)
        val name = parseQualifiedName()
        if (matchSymbol(":")) {
            if ('.' in name || name == "true" || name == "false") {
                diagnostics.error("pattern alias requires a plain binding name", SourceSpan(start, previousOrCurrent().span.end))
            }
            val nested = parsePattern()
            if (nested !is Pattern.Constructor && nested !is Pattern.Wildcard) {
                diagnostics.error("pattern alias must name a constructor pattern or '_'", nested.span)
            }
            return Pattern.Alias(name, nested, SourceSpan(start, nested.span.end))
        }
        val args = mutableListOf<Pattern>()
        if (matchSymbol("(")) {
            if (!checkSymbol(")")) {
                do {
                    args += parsePattern(allowBareBinding = true)
                } while (matchSymbol(","))
            }
            expectSymbol(")")
            return Pattern.Constructor(name, args, SourceSpan(start, previousOrCurrent().span.end))
        }
        return if (allowBareBinding && name != "true" && name != "false") {
            if ('.' in name) diagnostics.error(
                "nested constructor '$name' requires parentheses, for example $name()", SourceSpan(start, previousOrCurrent().span.end))
            Pattern.Binding(name, SourceSpan(start, previousOrCurrent().span.end))
        } else {
            Pattern.Constructor(name, emptyList(), SourceSpan(start, previousOrCurrent().span.end))
        }
    }

    private fun parseProofBlock(): ProofBlock {
        val start = current().span.start
        expectKeyword("proof")
        return parseProofDelimitedBlock(start)
    }

    private fun parseProofActionBodyBlock(): ProofBlock {
        val start = current().span.start
        return parseProofDelimitedBlock(start)
    }

    private fun parseProofDelimitedBlock(start: SourceLocation): ProofBlock {
        expectSymbol("{")
        val statements = mutableListOf<ProofStmt>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            when (val statement = parseProofStmt()) {
                null -> Unit
                else -> statements += statement
            }
        }
        expectSymbol("}")
        return ProofBlock(statements, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseProofStmt(): ProofStmt? =
        when {
            matchSymbol(";") || matchSymbol(",") -> null
            checkSymbol("@") -> parseProofAction()
            checkKeyword("when") -> parseProofWhen()
            else -> parseUnsupportedProofStmt()
        }

    private fun parseProofAction(): ProofStmt.Action {
        val start = expectSymbol("@").span.start
        val nameStart = current().span.start
        val name = parseQualifiedName(stopAtUniverseArguments = true)
        val builtin = name in builtinProofActionNames
        var callee: Expr = Expr.Name(name, SourceSpan(nameStart, previousOrCurrent().span.end))
        if (matchSymbol(".")) callee = parseUniverseApplication(callee)
        parseTypeApplyPostfix()?.let { args ->
            callee = attachTypeArguments(callee, args)
        }
        if (builtin && callee is Expr.TypeApply) {
            diagnostics.error("@$name does not take type or universe arguments", callee.span)
        }
        expectSymbol("(")
        val args = mutableListOf<Expr>()
        if (!checkSymbol(")")) {
            do {
                val patternArgument = name == "intro" || name == "destruct" && args.size == 1
                args += if (patternArgument) patternExpression(parsePattern(allowBareBinding = name == "intro")) else parseExpression()
            } while (matchSymbol(","))
        }
        var call = Expr.Call(callee, args, SourceSpan(nameStart, expectSymbol(")").span.end))
        while (!builtin && atCallEvidence(call.span)) call = parseCallEvidence(call)
        var caseBlock: List<ProofCaseBranch>? = null
        var body: ProofBlock? = null
        if (checkSymbol("{")) {
            if (name == "induct" && proofTailLooksLikeCaseBlock()) {
                caseBlock = parseProofCaseBranches()
            } else {
                body = parseProofActionBodyBlock()
            }
        }
        return ProofStmt.Action(
            name = name,
            call = call,
            caseBlock = caseBlock,
            body = body,
            span = SourceSpan(start, previousOrCurrent().span.end),
        )
    }

    // Proof action arguments keep their existing expression representation;
    // ':' is accepted only by the pattern grammar, never as a value operator.
    private fun patternExpression(pattern: Pattern): Expr = when (pattern) {
        is Pattern.Binding -> Expr.Name(pattern.name, pattern.span)
        is Pattern.Wildcard -> Expr.Hole(pattern.span)
        is Pattern.Alias -> Expr.Binary(Expr.Name(pattern.name, pattern.span), ":", patternExpression(pattern.pattern), pattern.span)
        is Pattern.Constructor -> if (pattern.name == "unit") Expr.UnitLiteral(pattern.span)
            else Expr.Call(Expr.Name(pattern.name, pattern.span), pattern.args.map(::patternExpression), pattern.span)
    }

    private fun parseProofWhen(): ProofStmt.When {
        val start = expectKeyword("when").span.start
        expectSymbol("(")
        val subject = parseExpression()
        expectSymbol(")")
        val branches = parseProofCaseBranches()
        return ProofStmt.When(subject, branches, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseProofCaseBranches(): List<ProofCaseBranch> {
        expectSymbol("{")
        val branches = mutableListOf<ProofCaseBranch>()
        while (!check(TokenKind.EOF) && !checkSymbol("}")) {
            if (matchSymbol(";") || matchSymbol(",")) {
                continue
            }
            val start = current().span.start
            expectCaseKeyword("proof case branch")
            val pattern = parsePattern()
            val hypotheses = parseProofCaseInductionHypotheses()
            val annotations = hypotheses.map { it.second }
            expectCaseArrow("proof case branch")
            val proof = parseProofBranchBody()
            branches += ProofCaseBranch(
                pattern = pattern,
                proof = proof,
                span = SourceSpan(start, proof.span.end),
                inductionHypotheses = hypotheses.map { it.first },
                inductionHypothesisTypes = annotations.takeIf { types -> types.any { it != null } }.orEmpty(),
            )
            matchSymbol(";")
            matchSymbol(",")
        }
        expectSymbol("}")
        return branches
    }

    private fun parseProofBranchBody(): ProofBlock =
        when {
            checkKeyword("proof") -> parseProofBlock()
            checkSymbol("{") -> parseProofActionBodyBlock()
            checkSymbol("@") || checkKeyword("when") -> {
                val start = current().span.start
                val statement = parseProofStmt()
                    ?: ProofStmt.Unsupported("expected proof branch body", current().span)
                ProofBlock(listOf(statement), SourceSpan(start, statement.span.end))
            }
            else -> {
                val start = current().span.start
                val expr = parseExpression()
                ProofBlock(
                    listOf(
                        ProofStmt.Unsupported(
                            "proof branch body must be a proof action, proof-level when, or proof block; found '${expr.render()}'",
                            expr.span,
                        ),
                    ),
                    SourceSpan(start, expr.span.end),
                )
            }
        }

    private fun parseProofCaseInductionHypotheses(): List<Pair<String, Expr?>> {
        if (!matchKeyword("with")) return emptyList()
        val hypotheses = mutableListOf<Pair<String, Expr?>>()
        do {
            val name = expectIdentifier("induction hypothesis binding")
            val annotation = if (matchSymbol(":")) parseExpression() else null
            hypotheses += name to annotation
        } while (matchSymbol(","))
        return hypotheses
    }

    private fun expectCaseKeyword(context: String) {
        if (matchKeyword("case")) return
        if (matchKeyword("is")) {
            diagnostics.error("$context must start with 'case'; use 'case Constructor => ...'", previousOrCurrent().span)
            return
        }
        diagnostics.error("$context must start with 'case'", current().span)
    }

    private fun expectCaseArrow(context: String) {
        if (matchSymbol("=>")) return
        if (matchSymbol("->")) {
            diagnostics.error("$context must use '=>'; '->' is reserved for function and lambda arrows", previousOrCurrent().span)
            return
        }
        expectSymbol("=>")
    }

    private fun parseUnsupportedProofStmt(): ProofStmt? {
        val token = advance()
        if (token.isSymbol(";") || token.isSymbol(",")) return null
        if (token.isSymbol("{")) {
            skipBalancedAfterOpen("{", "}")
        }
        diagnostics.error("unexpected proof token '${token.text}'; proof actions must use '@name(...)'", token.span)
        return ProofStmt.Unsupported(
            "unexpected proof token '${token.text}'; proof actions must use '@name(...)'",
            token.span,
        )
    }

    private fun parseTypeAstUntil(
        stopSymbols: Set<String> = emptySet(),
        stopKeywords: Set<String> = emptySet(),
        stopBeforeNextNamedParam: Boolean = false,
        stopAtSpecification: Boolean = false,
        stopAtDeclaration: Boolean = false,
        stopAtGetter: Boolean = false,
    ): TypeAst {
        val start = current().span.start
        val parts = mutableListOf<Token>()
        var angle = 0
        var paren = 0
        var brace = 0
        while (!check(TokenKind.EOF)) {
            val token = current()
            if (stopAtGetter && angle == 0 && paren == 0 && brace == 0 && isGetterStart() &&
                parts.lastOrNull()?.let { !it.isSymbol("->") && !it.isSymbol(".") } == true) break
            if (stopAtSpecification && angle == 0 && paren == 0 && brace == 0 && token.isSymbol("#")) break
            if (angle == 0 && paren == 0 && brace == 0 && stopAtDeclaration &&
                parts.lastOrNull()?.let { !it.isSymbol("->") && !it.isSymbol(".") } == true && contextualDeclarationStart()) break
            if (angle == 0 && paren == 0 && brace == 0 &&
                (token.text in stopKeywords || (stopAtDeclaration && token.text in topDeclKeywords)) && !startsCallableType(tokens, index)) {
                if (token.kind == TokenKind.KEYWORD || isInstanceMemberStart() ||
                    isClassInitializerStart() && parts.lastOrNull()?.let { !it.isSymbol("->") && !it.isSymbol(".") } == true) break
            }
            if (angle == 0 && paren == 0 && brace == 0 && token.isSymbol("@") &&
                (parts.isEmpty() || operatorSyntax.afterOperand(tokens, index, 0) == null)) break
            if (angle == 0 && paren == 0 && brace == 0 && isModifiedFunctionStart() && !startsCallableType(tokens, index) &&
                parts.lastOrNull()?.let { !it.isSymbol("->") && !it.isSymbol(".") } == true) break
            // A universe application belongs to the type, even where a brace starts the declaration body.
            val startsUniverseArgs = token.isSymbol("{") && parts.lastOrNull()?.isSymbol(".") == true
            if (angle == 0 && paren == 0 && brace == 0 && token.kind == TokenKind.SYMBOL && token.text in stopSymbols && !startsUniverseArgs) break
            if (
                stopBeforeNextNamedParam &&
                angle == 0 &&
                paren == 0 &&
                brace == 0 &&
                parts.isNotEmpty() &&
                (token.kind == TokenKind.IDENT || token.kind == TokenKind.KEYWORD) &&
                peek(1).isSymbol(":")
            ) {
                break
            }
            if (token.isSymbol("<") && brace == 0 && paren == 0 &&
                (angle > 0 || operatorSyntax.matchingAngleIndex(tokens, index) != null)) angle += 1
            if (token.isSymbol(">") && brace == 0 && paren == 0 && angle > 0) angle -= 1
            if (token.isSymbol("(")) paren += 1
            if (token.isSymbol(")") && paren > 0) paren -= 1
            if (token.isSymbol("{")) brace += 1
            if (token.isSymbol("}") && brace > 0) brace -= 1
            parts += advance()
        }
        if (parts.isEmpty()) {
            diagnostics.error("expected type", current().span)
            return TypeAst.Error(current().span)
        }
        return parseTypeTokens(parts, SourceSpan(start, parts.last().span.end))
    }

    private fun parseTypeTokens(tokens: List<Token>, fallbackSpan: SourceSpan): TypeAst {
        if (tokens.isEmpty()) {
            diagnostics.error("expected type", fallbackSpan)
            return TypeAst.Error(fallbackSpan)
        }
        return TypeParser(tokens, diagnostics, fallbackSpan, operatorSyntax, ::parseCallablePredicate,
            ::parseCallableClause, ::parseCallableAccess).parse()
    }

    private fun embeddedParser(tokens: List<Token>): Parser {
        val end = tokens.last().span.end
        return Parser(tokens + Token(TokenKind.EOF, "<eof>", SourceSpan(end, end)), diagnostics, operatorSyntax, contractImports)
    }

    private fun parseCallablePredicate(tokens: List<Token>): Expr = embeddedParser(tokens).parseBracedExpr()

    private fun parseCallableAccess(keyword: Token, tokens: List<Token>, access: AccessClauses): Int {
        val parser = embeddedParser(tokens)
        parser.advance() // Access keyword, already resolved by the type parser.
        parser.parseAccess(keyword, access, callableType = true)
        return parser.index
    }

    private fun parseCallableClause(
        tokens: List<Token>, parameters: List<Param>, protocol: ContractProtocol,
    ): Pair<List<Contract>, Int> {
        val parser = embeddedParser(tokens)
        val clauses = if (parser.specificationName()?.text == "requires") {
            listOf(parser.parseContract().also { protocol.requirement(it.span) })
        } else parser.parseNamedSpecification(parameters, protocol, allowProof = false)
        return clauses to parser.index
    }

    private fun parseNamedSpecification(
        parameters: List<Param>, protocol: ContractProtocol, allowProof: Boolean,
    ): List<Contract> {
        val start = expectSymbol("#").span.start
        val complete = current().text == "satisfies"
        var state: Expr? = null
        val value = if (complete) {
            advance()
            expectSymbol("(")
            val specification = parseExpression()
            if (matchSymbol(",")) {
                if (current().text != "state") diagnostics.error("expected 'state = observation' in #satisfies", current().span)
                expectIdentifier("state")
                expectSymbol("=")
                state = parseExpression()
            }
            expectSymbol(")")
            specification
        } else {
            val name = parseQualifiedName(stopAtUniverseArguments = true)
            var callee: Expr = Expr.Name(name, SourceSpan(start, previousOrCurrent().span.end))
            if (checkSymbol(".") && peek(1).isSymbol("{")) {
                advance()
                callee = parseUniverseApplication(callee)
            }
            parseTypeApplyPostfix()?.let { callee = attachTypeArguments(callee, it) }
            val arguments = parseCallArguments()
            Expr.Call(callee, arguments.values, SourceSpan(start, previousOrCurrent().span.end), argumentNames = arguments.names)
        }
        val admission = if (checkKeyword("as") || checkKeyword("else")) {
            val labelled = matchKeyword("as")
            val isStatic = labelled && current().text == "static" && check(TokenKind.IDENT)
            if (isStatic) advance()
            val label = if (labelled) expectIdentifier("precondition proof name").takeUnless { it == "_" } else null
            val error = if (matchKeyword("else")) {
                expectKeyword("throw")
                parseExpression()
            } else null
            ContractProtocol.Admission(label, isStatic, error)
        } else null
        val span = SourceSpan(start, previousOrCurrent().span.end)
        val proof = if (allowProof && matchKeyword("by")) parseProofBlock() else null
        return protocol.instantiate(complete, parameters, value, state, admission, span, proof, contractImports)
    }

    private fun parseQualifiedName(allowStar: Boolean = false, stopAtUniverseArguments: Boolean = false): String {
        val parts = mutableListOf<String>()
        parts += expectIdentifier("qualified name")
        while (checkSymbol(".") && !(stopAtUniverseArguments && peek(1).isSymbol("{"))) {
            advance()
            if (allowStar && matchSymbol("*")) {
                parts += "*"
                break
            }
            parts += expectIdentifier("qualified name")
        }
        return parts.joinToString(".")
    }

    private fun skipBalanced(open: String, close: String) {
        if (!matchSymbol(open)) return
        skipBalancedAfterOpen(open, close)
    }

    private fun skipBalancedAfterOpen(open: String, close: String) {
        var depth = 1
        while (!check(TokenKind.EOF) && depth > 0) {
            if (matchSymbol(open)) {
                depth += 1
            } else if (matchSymbol(close)) {
                depth -= 1
            } else {
                advance()
            }
        }
    }

    private fun proofTailLooksLikeCaseBlock(): Boolean {
        if (!checkSymbol("{")) return false
        var offset = index + 1
        while (offset < tokens.size) {
            val token = tokens[offset]
            if (token.isSymbol(";") || token.isSymbol(",")) {
                offset += 1
                continue
            }
            return token.isKeyword("case") || token.isSymbol("}")
        }
        return false
    }

    private fun isStatementStart(): Boolean =
        checkKeyword("ghost") || checkKeyword("val") || checkKeyword("var") || checkKeyword("fun") ||
            checkKeyword("mutual") || checkKeyword("return") ||
            checkKeyword("while") ||
            checkKeyword("for") || checkKeyword("break") || checkKeyword("continue") ||
            (check(TokenKind.IDENT) && peek(1).isSymbol("="))

    private fun specificationName(): Token? =
        if (checkSymbol("#")) peek(1).takeIf { it.isSpecificationName() } else null

    private fun advanceSpecification(): Token {
        val prefix = expectSymbol("#")
        return advance().withSpecificationPrefix(prefix)
    }

    private fun rejectSpecification(context: String) {
        val prefix = advance()
        if (current().isSpecificationName()) {
            val name = advance().withSpecificationPrefix(prefix)
            diagnostics.error("unsupported specification '#${name.text}' in $context", name.span)
        } else diagnostics.error("expected specification name after '#'", prefix.span)
    }

    private fun isContractStart(): Boolean = specificationName()?.text in contractSpecifications

    private fun isAccessStart(): Boolean = specificationName()?.text in accessKeywords

    private fun isDecreaseStart(): Boolean =
        specificationName()?.text == "decreases" && peek(2).isSymbol("{")

    private fun isFunctionDecreaseStart(): Boolean =
        specificationName()?.text == "decreases" &&
            peek(2).let { it.isSymbol("{") || it.isSymbol("(") }

    private fun parseDecreaseClause(): DecreaseClause {
        val start = advanceSpecification().span.start
        val measure = parseBracedExpr()
        return DecreaseClause(measure, SourceSpan(start, previousOrCurrent().span.end))
    }

    private fun parseWellFoundedDecreaseClause(): WellFoundedDecreaseClause {
        val start = advanceSpecification().span.start
        expectSymbol("(")
        val parameter = expectIdentifier("well-founded decreases parameter")
        expectSymbol(",")
        val relation = parseExpression()
        expectSymbol(",")
        val witness = parseExpression()
        return WellFoundedDecreaseClause(parameter, relation, witness, SourceSpan(start, expectSymbol(")").span.end))
    }

    private fun isInstanceMemberStart(): Boolean =
        current().text == "instance" && (peek(1).isKeyword("fun") || peek(1).isKeyword("val"))

    private fun isFormalMemberStart(): Boolean =
        (checkSymbol("@") && peek(1).text == "decisionFor") || isInstanceMemberStart() || checkKeyword("public") || checkKeyword("private") || checkKeyword("internal") ||
            checkKeyword("operator") || isModifiedFunctionStart() ||
            checkKeyword("context") || checkKeyword("fun") || checkKeyword("val") ||
            checkKeyword("theorem")

    private fun expectIdentifier(context: String): String {
        val token = current()
        if (token.kind == TokenKind.IDENT || token.kind == TokenKind.KEYWORD) {
            advance()
            return token.text
        }
        diagnostics.error("expected $context", token.span)
        advance()
        return "<error>"
    }

    private fun expectKeyword(value: String): Token {
        val token = current()
        if (!matchKeyword(value)) {
            diagnostics.error("expected '$value'", token.span)
            return token
        }
        return previousOrCurrent()
    }

    private fun expectSymbol(value: String): Token {
        val token = current()
        if (!matchSymbol(value)) {
            diagnostics.error("expected '$value'", token.span)
            return token
        }
        return previousOrCurrent()
    }

    private fun parseVisibility(allowProtected: Boolean = false): Visibility? = when {
        matchKeyword("public") -> Visibility.PUBLIC
        matchKeyword("private") -> Visibility.PRIVATE
        matchKeyword("internal") -> Visibility.INTERNAL
        matchKeyword("protected") -> {
            if (!allowProtected) diagnostics.error("protected visibility is only available to class members", previousOrCurrent().span)
            Visibility.PROTECTED
        }
        else -> null
    }

    private fun matchKeyword(value: String): Boolean {
        if (checkKeyword(value)) {
            advance()
            return true
        }
        return false
    }

    private fun matchSymbol(value: String): Boolean {
        if (checkSymbol(value)) {
            advance()
            return true
        }
        return false
    }

    private fun checkKeyword(value: String): Boolean = current().isKeyword(value)

    private fun checkSymbol(value: String): Boolean = current().isSymbol(value)

    private fun check(kind: TokenKind): Boolean = current().kind == kind

    private fun current(): Token = tokens[index.coerceAtMost(tokens.lastIndex)]

    private fun peek(distance: Int): Token = tokens[(index + distance).coerceAtMost(tokens.lastIndex)]

    private fun previousOrCurrent(): Token = tokens[(index - 1).coerceAtLeast(0).coerceAtMost(tokens.lastIndex)]

    private fun advance(): Token {
        val token = current()
        if (!check(TokenKind.EOF)) index += 1
        return token
    }

    private fun retreat() {
        index = (index - 1).coerceAtLeast(0)
    }

    private val FunModifier.keyword: String
        get() = when (this) {
            FunModifier.OPERATOR -> "operator"
            FunModifier.EXTENSION -> "extension"
            FunModifier.PURE -> "pure"
            FunModifier.TERMINATING -> "terminating"
            FunModifier.TOTAL -> "total"
            FunModifier.GHOST -> "ghost"
        }

    private data class ParsedFunModifiers(
        val modifiers: Set<FunModifier>,
        val operatorSpec: SourceOperatorSpec?,
        val modifierSpans: Map<FunModifier, SourceSpan>,
        val classModifiers: Set<String>,
    )

    companion object {
        private val headerSyntax = OperatorSyntax(SourceOperators.all)

        /** A header does not need a scan of the file's operator declarations or its lexical diagnostics. */
        fun header(tokens: List<Token>): Program = Parser(tokens, DiagnosticBag(), headerSyntax).parseHeader()

        internal fun standaloneType(text: String, span: SourceSpan): TypeAst {
            val tokens = Lexer(SourceFile("<type>", text)).lex()
            val parser = Parser(tokens)
            if (parser.diagnostics.size != 0) return TypeAst.Error(span)
            return parser.parseTypeTokens(tokens.dropLast(1), span)
        }

        private const val castPrecedence = 75
        private val contractSpecifications = setOf("requires", "ensures", "invariant")
        private val callEvidenceKeywords = setOf("using", "gives")
        private val topDeclKeywords = setOf(
            "mutual",
            "public",
            "private",
            "internal",
            "operator",
            "fun",
            "val",
            "theorem",
            "axiom",
            "type",
            "class",
            "open",
            "abstract",
            "protected",
            "inductive",
            "interface",
            "object",
        )
        private val formalMemberStartKeywords = setOf(
            "instance",
            "public",
            "private",
            "internal",
            "operator",
            "context",
            "fun",
            "val",
            "theorem",
        )
        private val classMethodModifiers = setOf("open", "abstract", "override")
        private val classMemberStartKeywords = formalMemberStartKeywords + classMethodModifiers + setOf(
            "var", "init", "law", "protected",
        )

    }
}

private val accessKeywords = setOf("reads", "modifies", "effects")

/** #effects supplies both upper bounds, including an explicit wildcard. */
private class AccessClauses {
    var effects: Expr? = null
    var reads: FootprintClause? = null
    var modifies: FootprintClause? = null

    fun conflict(keyword: String): SourceSpan? = effects?.span ?: when (keyword) {
        "reads" -> reads?.span
        "modifies" -> modifies?.span
        else -> reads?.span ?: modifies?.span
    }
}

private val callableTypeSpecifications = setOf("nothrow", "throws", "ensures", "noescape")

private fun isNamedSpecification(name: Token?, following: Token?): Boolean {
    if (name == null || name.kind != TokenKind.IDENT) return false
    if (name.text == "satisfies") return true
    if (callableModifier(name) != null || name.text in callableTypeSpecifications || name.text in accessKeywords ||
        name.text in setOf("requires", "invariant", "decreases", "transparent", "receiverUniverse")) return false
    return following?.text in setOf("(", ".", "<")
}

private const val positionalAfterNamed = "positional argument cannot follow a named argument"

private fun Token?.callArgumentLabel(next: Token?): Token? =
    takeIf { (it?.kind == TokenKind.IDENT || it?.kind == TokenKind.KEYWORD) && next?.isSymbol("=") == true }

private class ParsedCallArguments<T>(private val diagnostics: DiagnosticBag) {
    val values = mutableListOf<T>()
    private var labels: MutableList<String?>? = null
    private var seen: MutableSet<String>? = null
    val names: List<String?> get() = labels.orEmpty()

    fun add(value: T, span: SourceSpan, label: Token?) {
        if (label == null) {
            labels?.let {
                diagnostics.error(positionalAfterNamed, span)
                it.add(null)
            }
        } else {
            val known = seen ?: hashSetOf<String>().also { seen = it }
            if (!known.add(label.text)) diagnostics.error("duplicate named argument '${label.text}'", label.span)
            val names = labels ?: MutableList<String?>(values.size) { null }.also { labels = it }
            names.add(label.text)
        }
        values += value
    }
}

private class TypeParser(
    private val tokens: List<Token>,
    private val diagnostics: DiagnosticBag,
    private val fallbackSpan: SourceSpan,
    private val operatorSyntax: OperatorSyntax,
    private val parseCallablePredicate: (List<Token>) -> Expr,
    private val parseCallableClause: (List<Token>, List<Param>, ContractProtocol) -> Pair<List<Contract>, Int>,
    private val parseCallableAccess: (Token, List<Token>, AccessClauses) -> Int,
) {
    private var index = 0

    fun parse(): TypeAst {
        val type = parseType()
        if (!isAtEnd()) {
            diagnostics.error("unexpected token '${peek()?.text}' in type", peek()?.span ?: fallbackSpan)
            return TypeAst.Error(fallbackSpan)
        }
        return type
    }

    private fun parseType(minPrecedence: Int = 0, closeAngle: Boolean = false): TypeAst {
        val prefix = operatorSyntax.prefix(tokens, index)
        var left = if (prefix != null) {
            val start = tokens[index].span.start
            index += prefix.parts.size
            val argument = parseType(prefix.metadata.precedence, closeAngle)
            TypeAst.Operator(null, prefix.metadata.token, argument, SourceSpan(start, argument.span.end))
        } else parseTypeSelectors(parsePrimaryType(closeAngle))
        while (!closeAngle || !peekIsSymbol(">")) {
            val spelling = operatorSyntax.afterOperand(tokens, index, minPrecedence) ?: break
            index += spelling.parts.size
            val operator = spelling.metadata
            if (operator.fixity == SourceOperatorFixity.POSTFIX) {
                val span = SourceSpan(left.span.start, tokens[index - 1].span.end)
                left = parseTypeSelectors(TypeAst.Operator(null, operator.token, left, span, postfix = true))
                continue
            }
            val right = parseType(operator.rightMinimum, closeAngle)
            val span = SourceSpan(left.span.start, right.span.end)
            left = when (operator.token) {
                "->" -> TypeAst.Pi(null, left, right, span,
                    parameterGroupSizes = totalParameterWidths(listOf(1), right))
                "==" -> TypeAst.Equality(left, right, span)
                else -> TypeAst.Operator(left, operator.token, right, span)
            }
        }
        return left
    }

    private fun parseTypeSelectors(base: TypeAst): TypeAst {
        var current = base
        while (peek()?.isSymbol("<") == true || peek()?.isSymbol("(") == true || peek()?.isSymbol(".") == true) {
            if (matchSymbol(".")) {
                if (!matchSymbol("{")) {
                    val field = advanceOrNull()
                    if (field == null || field.kind !in setOf(TokenKind.IDENT, TokenKind.KEYWORD)) {
                        diagnostics.error("expected member name after '.'", field?.span ?: fallbackSpan)
                        return TypeAst.Error(SourceSpan(current.span.start, field?.span?.end ?: current.span.end))
                    }
                    current = TypeAst.Field(current, field.text, SourceSpan(current.span.start, field.span.end))
                    continue
                }
                val levels = mutableListOf<LevelAst>()
                if (!peekIsSymbol("}")) do {
                    val parser = UniverseLevelParser(tokens, index, diagnostics)
                    levels += parser.parse()
                    index = parser.index
                } while (matchSymbol(","))
                val end = expectSymbol("}")
                current = TypeAst.App(current, emptyList(), SourceSpan(current.span.start, end.span.end), levels)
                continue
            }
            if (peekIsSymbol("<") && operatorSyntax.matchingAngleIndex(tokens, index) == null) break
            val open = advance()
            val valueApplication = open.isSymbol("(")
            val close = if (valueApplication) ")" else ">"
            val arguments = ParsedCallArguments<TypeAst>(diagnostics)
            if (peek()?.isSymbol(close) != true) {
                do {
                    val label = if (valueApplication) peek().callArgumentLabel(tokens.getOrNull(index + 1)) else null
                    if (label != null) {
                        advance()
                        advance()
                    }
                    val value = parseType(closeAngle = !valueApplication)
                    arguments.add(value, value.span, label)
                } while (matchSymbol(","))
            }
            val end = expectSymbol(close)
            current = TypeAst.App(current, arguments.values, SourceSpan(current.span.start, end.span.end),
                isValueApplication = valueApplication, argumentNames = arguments.names)
        }
        return current
    }

    private fun parsePrimaryType(closeAngle: Boolean): TypeAst {
        val token = advanceOrNull() ?: run {
            diagnostics.error("expected a type", fallbackSpan)
            return TypeAst.Error(fallbackSpan)
        }
        return when {
            startsCallableType(tokens, index - 1) -> parseCallable(token, closeAngle)
            token.kind == TokenKind.IDENT && token.text == "_" -> TypeAst.Hole(token.span)
            token.kind == TokenKind.INT -> token.readInteger(diagnostics) { TypeAst.Literal(token.text, token.span) }
                ?: TypeAst.Error(token.span)
            token.isKeyword("Prop") -> TypeAst.Sort(SortName.PROP, token.span)
            token.isKeyword("Type") || token.isKeyword("Sort") -> {
                val name = if (token.text == "Type") SortName.TYPE else SortName.SORT
                val level = if (peek()?.kind in setOf(TokenKind.IDENT, TokenKind.INT) || peekIsSymbol("(")) {
                    val parser = UniverseLevelParser(tokens, index, diagnostics)
                    parser.parse().also { index = parser.index }
                } else null
                if (name == SortName.SORT && level == null) diagnostics.error("Sort requires a universe level", token.span)
                TypeAst.Sort(name, SourceSpan(token.span.start, tokens.getOrNull(index - 1)?.span?.end ?: token.span.end), level)
            }
            token.isSymbol("{") -> parseTypeLambda(token.span.start)
            token.isSymbol("(") -> {
                val binder = tokens.getOrNull(index + 1)?.isSymbol(":") == true || peek()?.isKeyword("ghost") == true
                val group = parseCallableGroup(token)
                // A single unlabelled type in parentheses is just grouping. Its arrow,
                // if any, must still participate in the ordinary precedence rules.
                if (!binder && group.params.size == 1) return group.params.single().type
                if (!matchSymbol("->")) {
                    diagnostics.error("expected '->' after function parameter group", peek()?.span ?: token.span)
                    return TypeAst.Error(token.span)
                }
                val result = parseType(operatorSyntax.arrow.rightMinimum, closeAngle)
                totalFunctionType(listOf(group), result, diagnostics)
            }
            token.kind == TokenKind.IDENT || token.kind == TokenKind.KEYWORD -> parseName(token)
            else -> {
                diagnostics.error("expected type name, found '${token.text}'", token.span)
                TypeAst.Error(token.span)
            }
        }
    }

    private fun parseCallableGroup(open: Token): ParameterGroup {
        val parameters = mutableListOf<Param>()
        if (!peekIsSymbol(")")) do {
            val start = peek()?.span?.start ?: fallbackSpan.end
            val isGhost = peek()?.isKeyword("ghost") == true
            if (isGhost) advance()
            val binder = peek()?.takeIf { candidate ->
                (candidate.kind == TokenKind.IDENT || candidate.kind == TokenKind.KEYWORD) &&
                    tokens.getOrNull(index + 1)?.isSymbol(":") == true
            }
            if (binder != null) {
                advance()
                expectSymbol(":")
            }
            val type = parseType()
            parameters += Param(binder?.text ?: "_", type, isGhost, SourceSpan(start, type.span.end))
        } while (matchSymbol(","))
        expectSymbol(")")
        return ParameterGroup(open.span.start, parameters)
    }

    private fun parseCallable(first: Token, closeAngle: Boolean): TypeAst {
        val modifiers = linkedSetOf<FunModifier>()
        val groups = buildList {
            do add(parseCallableGroup(expectSymbol("("))) while (peekIsSymbol("("))
        }
        val parameters = groups.last().params
        expectSymbol(":")
        val result = parseType(closeAngle = closeAngle)
        var nothrow = false
        var throwsSpan: SourceSpan? = null
        val errors = mutableListOf<TypeAst>()
        val access = AccessClauses()
        val requirements = mutableListOf<Requires>()
        val protocol = ContractProtocol(diagnostics)
        val ensures = mutableListOf<Ensures>()
        val noEscape = mutableListOf<NoEscapeClause>()
        var exceptional: ExceptionalEnsures? = null
        while (true) {
            val prefix = peek()?.takeIf { it.isSymbol("#") } ?: break
            val next = tokens.getOrNull(index + 1)?.takeIf { it.isSpecificationName() } ?: break
            if (next.text == "requires" || isNamedSpecification(next, tokens.getOrNull(index + 2))) {
                val (clauses, consumed) = parseCallableClause(tokens.subList(index, tokens.size), parameters, protocol)
                requirements += clauses.filterIsInstance<Requires>()
                ensures += clauses.filterIsInstance<Ensures>()
                index += consumed
                continue
            }
            val guarantee = callableModifier(next)
            if (guarantee == null && next.text !in accessKeywords && next.text !in callableTypeSpecifications) break
            advance()
            val keyword = advance().withSpecificationPrefix(prefix)
            if (guarantee != null) {
                if (!modifiers.add(guarantee)) diagnostics.error("duplicate callable guarantee '${keyword.text}'", keyword.span)
                continue
            }
            if (keyword.text == "nothrow") {
                if (nothrow) diagnostics.error("duplicate nothrow clause", keyword.span)
                nothrow = true
                continue
            }
            if (keyword.text == "throws") {
                if (throwsSpan != null) diagnostics.error("duplicate throws clause", keyword.span)
                else throwsSpan = keyword.span
                if (!keyword.span.permitsLanguageExceptions) diagnostics.error("throws is unavailable in .lymx source", keyword.span)
                if (matchSymbol("{")) {
                    if (peekIsSymbol("}")) diagnostics.error("throws requires at least one error type", checkNotNull(peek()).span)
                    else do { errors += parseType() } while (matchSymbol(","))
                    expectSymbol("}")
                } else errors += parseType(closeAngle = closeAngle)
                continue
            }
            if (keyword.text == "noescape") {
                expectSymbol("(")
                val parameter = advance()
                val span = SourceSpan(keyword.span.start, expectSymbol(")").span.end)
                if (parameter.kind != TokenKind.IDENT) {
                    diagnostics.error("expected a named callback parameter after 'noescape'", parameter.span)
                } else if (noEscape.any { it.parameter == parameter.text }) {
                    diagnostics.error("duplicate noescape clause for '${parameter.text}'", span)
                } else {
                    noEscape += NoEscapeClause(parameter.text, span)
                }
                continue
            }
            if (keyword.text in accessKeywords) {
                index += parseCallableAccess(keyword, tokens.subList(index - 1, tokens.size), access) - 1
            } else {
                val onThrow = peek()?.let { it.kind == TokenKind.IDENT && it.text == "throws" } == true
                if (onThrow) advance()
                val predicate = callablePredicate()
                val span = SourceSpan(keyword.span.start, tokens[index - 1].span.end)
                if (!onThrow) ensures += Ensures(predicate, span)
                else if (exceptional != null) diagnostics.error("duplicate callable ensures throws clause", span)
                else {
                    if (!span.permitsLanguageExceptions) diagnostics.error("ensures throws is unavailable in .lymx source", span)
                    exceptional = ExceptionalEnsures(predicate, span)
                }
                if (peek()?.isKeyword("by") == true) {
                    diagnostics.error("callable types cannot supply postcondition proofs", checkNotNull(peek()).span)
                    break
                }
            }
        }
        if (protocol.total) modifiers += FunModifier.TOTAL
        if (protocol.observesState && (!first.span.permitsLanguageExceptions || FunModifier.TOTAL in modifiers)) {
            diagnostics.error("an observed state protocol needs a program callback", first.span)
        }
        protocol.failure(nothrow)?.let { clause ->
            val additional = exceptional
            exceptional = if (additional == null) clause else clause.copy(
                expr = Expr.Binary(clause.expr, "∧", additional.expr, clause.span))
        }
        if (nothrow || FunModifier.TOTAL in modifiers) {
            throwsSpan?.let { diagnostics.error("nothrow callable cannot declare throws", it) }
            exceptional?.let { diagnostics.error("nothrow callable cannot declare ensures throws", it.span) }
        }
        parameters.firstOrNull { it.name == "result" }?.takeIf { ensures.isNotEmpty() }?.let {
            diagnostics.error("callable ensures reserves 'result' for the return value", it.span)
        }
        parameters.firstOrNull { it.name == "error" }?.takeIf { exceptional != null }?.let {
            diagnostics.error("callable ensures throws reserves 'error' for the escaping exception", it.span)
        }
        val end = tokens.getOrNull(index - 1)?.span?.end ?: result.span.end
        val callable = TypeAst.Callable(modifiers, parameters, result, errors, nothrow, SourceSpan(first.span.start, end),
            effects = access.effects, reads = access.reads, modifies = access.modifies, ensures = ensures, exceptional = exceptional,
            noEscape = noEscape, requirements = requirements)
        return callable.withParameterGroups(groups, diagnostics)
    }

    private fun callablePredicate(): Expr {
        val start = peek()?.span ?: fallbackSpan
        if (!peekIsSymbol("{")) {
            diagnostics.error("expected '{' before callable postcondition", start)
            return Expr.Unsupported("expected callable postcondition", start)
        }
        val first = index
        advance()
        var depth = 1
        while (!isAtEnd() && depth != 0) {
            val token = advance()
            if (token.isSymbol("{")) depth++
            if (token.isSymbol("}")) depth--
        }
        return parseCallablePredicate(tokens.subList(first, index))
    }

    private fun parseTypeLambda(start: SourceLocation): TypeAst {
        val params = if (matchSymbol("(")) {
            parseTypeLambdaParamsUntil(")")
        } else {
            parseTypeLambdaParamsUntil("->")
        }
        if (!peekIsSymbol("->")) {
            expectSymbol(")")
        }
        expectSymbol("->")
        val body = parseType()
        val end = expectSymbol("}").span.end
        return TypeAst.Lambda(params, body, SourceSpan(start, end))
    }

    private fun parseTypeLambdaParamsUntil(close: String): List<Param> {
        val params = mutableListOf<Param>()
        if (!peekIsSymbol(close)) {
            do {
                val param = advance()
                if (param.kind != TokenKind.IDENT && param.kind != TokenKind.KEYWORD) {
                    diagnostics.error("expected type-level predicate parameter name", param.span)
                    return params
                }
                if (!matchSymbol(":")) {
                    diagnostics.error("expected ':' in type-level predicate parameter", peek()?.span ?: fallbackSpan)
                    return params
                }
                val typeTokens = collectTypeTokensUntil(stopSymbols = setOf(",", close))
                if (typeTokens.isEmpty()) {
                    diagnostics.error("expected type-level predicate parameter type", peek()?.span ?: fallbackSpan)
                    return params
                }
                val span = SourceSpan(param.span.start, typeTokens.last().span.end)
                params += Param(
                    name = param.text,
                    type = TypeParser(typeTokens, diagnostics, span, operatorSyntax,
                        parseCallablePredicate, parseCallableClause, parseCallableAccess).parse(),
                    isGhost = false,
                    span = span,
                )
            } while (matchSymbol(","))
        }
        if (close == ")") expectSymbol(")")
        return params
    }

    private fun parseName(first: Token): TypeAst {
        val parts = mutableListOf(first.text)
        var end = first.span.end
        while (peekIsSymbol(".") && tokens.getOrNull(index + 1)?.isSymbol("{") != true) {
            advance()
            val next = advanceOrNull()
            if (next == null || (next.kind != TokenKind.IDENT && next.kind != TokenKind.KEYWORD)) {
                diagnostics.error("expected qualified type name", next?.span ?: fallbackSpan)
                return TypeAst.Error(SourceSpan(first.span.start, next?.span?.end ?: end))
            }
            parts += next.text
            end = next.span.end
        }
        return TypeAst.Name(parts, SourceSpan(first.span.start, end))
    }

    private fun expectSymbol(value: String): Token {
        val token = advanceOrNull()
        if (token == null || !token.isSymbol(value)) {
            diagnostics.error("expected '$value' in type", token?.span ?: fallbackSpan)
            return token ?: Token(TokenKind.EOF, "<eof>", fallbackSpan)
        }
        return token
    }

    private fun matchSymbol(value: String): Boolean {
        if (peek()?.isSymbol(value) == true) {
            index += 1
            return true
        }
        return false
    }

    private fun peekIsSymbol(value: String): Boolean =
        peek()?.isSymbol(value) == true

    private fun collectTypeTokensUntil(stopSymbols: Set<String>): List<Token> {
        val result = mutableListOf<Token>()
        var angle = 0
        var paren = 0
        var brace = 0
        while (!isAtEnd()) {
            val token = peek() ?: break
            if (angle == 0 && paren == 0 && brace == 0 && token.kind == TokenKind.SYMBOL && token.text in stopSymbols) break
            if (token.isSymbol("<") && brace == 0 && paren == 0 &&
                (angle > 0 || operatorSyntax.matchingAngleIndex(tokens, index) != null)) angle += 1
            if (token.isSymbol(">") && brace == 0 && paren == 0 && angle > 0) angle -= 1
            if (token.isSymbol("(")) paren += 1
            if (token.isSymbol(")") && paren > 0) paren -= 1
            if (token.isSymbol("{")) brace += 1
            if (token.isSymbol("}") && brace > 0) brace -= 1
            result += advance()
        }
        return result
    }

    private fun advance(): Token =
        advanceOrNull() ?: Token(TokenKind.EOF, "<eof>", fallbackSpan)

    private fun advanceOrNull(): Token? = tokens.getOrNull(index)?.also { index += 1 }

    private fun peek(): Token? = tokens.getOrNull(index)

    private fun isAtEnd(): Boolean = index >= tokens.size
}

fun parseTypeAstText(text: String, span: SourceSpan): TypeAst = Parser.standaloneType(text, span)
