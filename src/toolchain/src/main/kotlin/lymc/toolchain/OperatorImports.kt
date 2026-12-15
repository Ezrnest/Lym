package lymc.toolchain

import lymc.core.LName
import lymc.elab.LogicSymbol
import lymc.elab.ReceiverMember
import lymc.elab.ReceiverMemberKind
import lymc.frontend.SourceOperatorMetadata
import lymc.frontend.SourceOperators
import lymc.frontend.SourceSpan
import lymc.frontend.Token
import lymc.frontend.TokenKind
import lymc.frontend.ast.ImportDecl
import lymc.frontend.ast.Program
import lymc.frontend.ast.Visibility

/** Discard token streams as soon as the package's syntax has been resolved. */
internal class SourceHeader(
    val program: Program, val operators: List<LogicSymbol>,
    parse: (List<SourceOperatorMetadata>) -> ParsedLogicSource,
) {
    private var pending: ((List<SourceOperatorMetadata>) -> ParsedLogicSource)? = parse
    fun finish(imported: List<SourceOperatorMetadata>): ParsedLogicSource =
        checkNotNull(pending)(imported).also { pending = null }
}

/** Collect only the spelling and visibility of each operator. No expression is parsed in this pass.
 * These provisional symbols are never used as declaration identities, checked bindings or library exports. */
internal fun operatorHeaders(packageName: String?, tokens: List<Token>): List<LogicSymbol> {
    val operators = SourceOperators.declaredOperators(tokens)
    if (operators.isEmpty()) return emptyList()

    fun visibility(index: Int, default: Visibility): Visibility {
        var before = index - 1
        while (tokens.getOrNull(before)?.isKeyword("ghost") == true) before--
        return when (tokens.getOrNull(before)?.takeIf { it.kind == TokenKind.KEYWORD }?.text) {
            "public" -> Visibility.PUBLIC
            "internal" -> Visibility.INTERNAL
            "private" -> Visibility.PRIVATE
            else -> default
        }
    }

    data class Owner(val name: String, val visibility: Visibility)
    var pending: Owner? = null
    val owners = mutableListOf<Owner?>()
    var cursor = 0
    return buildList {
        for ((index, syntax) in operators) {
            while (cursor < index) {
                val token = tokens[cursor]
                when {
                    token.isKeyword("interface") -> pending = Owner(tokens[cursor + 1].text, visibility(cursor, Visibility.INTERNAL))
                    token.isSymbol("{") -> {
                        val universe = tokens.getOrNull(cursor - 1)?.isSymbol(".") == true
                        owners.add(if (universe) null else pending)
                        if (!universe) pending = null
                    }
                    token.isSymbol("}") -> owners.removeLastOrNull()
                    token.isKeyword("fun") || token.isKeyword("object") || token.isKeyword("class") -> pending = null
                }
                cursor++
            }
            val owner = owners.lastOrNull()
            val access = if (owner == null) visibility(index, Visibility.INTERNAL)
                else minOf(owner.visibility, visibility(index, Visibility.PUBLIC))
            if (access == Visibility.PRIVATE) continue
            var keyword = index
            while (keyword < tokens.size && !tokens[keyword].isSymbol(")")) keyword++
            keyword++
            if (tokens.getOrNull(keyword)?.isKeyword("ghost") == true) keyword++
            if (tokens.getOrNull(keyword)?.isKeyword("fun") != true) continue
            val name = tokens.getOrNull(keyword + 1)?.takeIf { it.kind == TokenKind.IDENT }?.text ?: continue
            val receiver = if (owner == null) extensionReceiver(tokens, keyword + 2) else null
            val spelling = listOfNotNull(owner?.name ?: receiver, name).joinToString(".")
            val qualified = LName(listOfNotNull(packageName, spelling).joinToString("."))
            add(LogicSymbol(spelling, qualified, access, operatorName = syntax.canonicalName, customOperator = syntax,
                member = receiver?.let { ReceiverMember(syntax.arity - 1, ReceiverMemberKind.EXTENSION_FUNCTION) }))
        }
    }
}

private fun extensionReceiver(tokens: List<Token>, start: Int): String? {
    var open = start
    while (open < tokens.size && !tokens[open].isSymbol("(")) open++
    if (tokens.getOrNull(open + 1)?.text != "this" || tokens.getOrNull(open + 2)?.isSymbol(":") != true) return null
    var head = open + 3
    while (tokens.getOrNull(head + 1)?.isSymbol(".") == true && tokens.getOrNull(head + 2)?.kind == TokenKind.IDENT) head += 2
    return tokens.getOrNull(head)?.text
}

internal fun parseWithOperatorImports(
    packages: Map<String, List<SourceHeader>>,
    packageFor: (Program, ImportDecl) -> String,
    external: (String, SourceSpan?) -> Map<String, List<Export>>,
): Map<String, List<ParsedLogicSource>> {
    val imports = packages.values.flatten().associateWith { file ->
        file.program.imports.map { it to packageFor(file.program, it) }
    }
    val local = packages.mapValues { (_, files) -> files.flatMap { it.operators } }
    // Resolve each external package once in source order. Keep wildcard expansion proportional
    // to the number of custom operators, even in a package with many ordinary declarations.
    val importedSyntax = linkedMapOf<String, Map<String, List<Export>>>()
    for (specs in imports.values) for ((spec, provider) in specs) {
        if (provider in packages || provider in importedSyntax) continue
        importedSyntax[provider] = external(provider, spec.span).filterValues { choices ->
            choices.any { it.binding.customOperator != null }
        }
    }
    if (local.values.all { it.isEmpty() } && importedSyntax.values.all { it.isEmpty() }) {
        return packages.mapValues { (_, files) -> files.map { it.finish(emptyList()) } }
    }
    val index = ExportIndex(packages.mapValues { (_, files) -> files.flatMap(imports::getValue) },
        local.mapValues { (name, symbols) -> ownExports(name, symbols) },
        { provider, _ -> importedSyntax.getValue(provider) }, syntaxOnly = true)
    return packages.mapValues { (name, files) ->
        val shared = local.getValue(name).mapNotNull { it.customOperator }
        files.map { file ->
            val imported = buildSet {
                addAll(shared)
                for ((spec, provider) in imports.getValue(file)) {
                    for (candidate in index.resolve(spec, provider)) {
                        candidate.export.binding.customOperator?.let(::add)
                    }
                }
            }
            file.finish(imported.sortedWith(compareBy({ it.token }, { it.arity }, { it.fixity }, { it.precedence })))
        }
    }
}
