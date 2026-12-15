package lymc.frontend

import java.security.MessageDigest
import java.util.HexFormat
import lymc.frontend.ast.*

/** A mutual block is checked together, but each family introduces its own name and visibility. */
private inline fun Program.forEachSignatureName(visit: (String, Visibility) -> Unit) {
    for (decl in declarations) {
        if (decl is MutualInductiveDecl) {
            for (family in decl.families) visit(family.name, family.visibility)
        } else {
            val name = decl.sourceDeclarationName() ?: continue
            visit(name, requireNotNull(decl.sourceVisibility()))
        }
    }
}

/**
 * Resolve source names before assigning declaration identities. The parser-only Prelude index uses
 * the same tables as package checking. Full import diagnostics remain with the module resolver.
 */
class CallableSignatureScope(
    programs: List<Program>,
    private val packageFor: ((Program, ImportDecl) -> String)? = null,
    private val externalAliases: Map<String, SourceShape> = emptyMap(),
    private val external: (String) -> Map<String, String> = { emptyMap() },
) {
    private val packages = programs.groupBy { it.packageName.orEmpty() }
    private val shared = mutableMapOf<String, Set<String>>()
    private val providers = mutableMapOf<String, Map<String, String>>()
    private val files = mutableMapOf<Program, Map<String, String>>()
    private val aliases = mutableMapOf<String, Pair<Program, TypeAliasDecl>>()
    private val privateAliases = mutableMapOf<Pair<Program, String>, TypeAliasDecl>()

    init {
        for (file in programs) for (decl in file.declarations) if (decl is TypeAliasDecl) {
            if (decl.visibility == Visibility.PRIVATE) privateAliases[file to decl.name] = decl
            else aliases["${file.packageName.orEmpty()}.${decl.name}"] = file to decl
        }
    }

    private val aliasShapes = mutableMapOf<Pair<Program, String>, SourceShape?>()

    private fun resolveAlias(file: Program, spelling: String): SourceShape? {
        val owner = file.packageName.orEmpty()
        val local = spelling.removePrefix("$owner.")
        privateAliases[file to local]?.let { return aliasShape(file, it) }
        val origin = references(file)[spelling] ?: "$owner.$local"
        val (program, declaration) = aliases[origin] ?: return externalAliases[origin]
        return aliasShape(program, declaration)
    }

    private fun lookup(file: Program, parameters: List<TypeParam>): (String) -> SourceShape? {
        val variables = parameters.mapIndexed { index, parameter ->
            parameter.name to SourceShape.Parameter(index)
        }.toMap()
        return { name ->
            if (name.substringBefore('.') in variables) variables[name] else resolveAlias(file, name)
        }
    }

    internal fun functionShape(file: Program, function: FunDecl): SourceShape.Function =
        function.functionShape(lookup(file, function.typeParams))

    internal fun constructorShape(file: Program, parameters: List<TypeParam>, case: InductiveCaseDecl): SourceShape.Function =
        ShapeReader(lookup(file, parameters)).function(case.fields, case.returnType, program = false)

    internal fun dictionaryShape(file: Program, declaration: FormalInterfaceDecl): SourceShape.Function =
        ShapeReader(lookup(file, declaration.typeParams)).dictionary(declaration)

    internal fun valueShape(file: Program, type: TypeAst): SourceShape? =
        typeShape(type) { resolveAlias(file, it) }

    /** Alias arguments live in the caller, but the alias body belongs to its defining file. */
    internal fun aliasShape(file: Program, alias: TypeAliasDecl): SourceShape? {
        val key = file to alias.name
        if (key in aliasShapes) return aliasShapes[key]
        aliasShapes[key] = null // Break recursive references. Elaboration diagnoses cycles.
        val lookup = lookup(file, alias.typeParams)
        return typeShape(alias.body) { name ->
            if (alias.params.any { it.name == name.substringBefore('.') }) null else lookup(name)
        }.also { aliasShapes[key] = it }
    }

    private fun exports(provider: String): Map<String, String> {
        providers[provider]?.let { return it }
        val sources = packages[provider] ?: return external(provider).also { providers[provider] = it }
        val names = mutableMapOf<String, String>()
        // Publish the package's own names before traversing its public imports, including cycles.
        providers[provider] = names
        for (file in sources) file.forEachSignatureName { name, visibility ->
            if (visibility == Visibility.PUBLIC) names[name] = "$provider.$name"
        }
        for (file in sources) for (spec in file.imports) {
            if (spec.isPublic) collect(file, spec, names, qualified = false)
        }
        return names
    }

    private fun collect(file: Program, spec: ImportDecl, into: MutableMap<String, String>, qualified: Boolean) {
        val path = spec.name.removeSuffix(".*")
        val provider = packageFor?.invoke(file, spec) ?: when {
            path != spec.name || path in packages -> path
            else -> path.substringBeforeLast('.', "")
        }
        val names = exports(provider)
        if (path == provider) {
            for ((key, origin) in names) {
                into[spec.alias?.let { "$it.$key" } ?: key] = origin
                if (qualified) into["$provider.$key"] = origin
            }
        } else {
            val member = path.removePrefix("$provider.")
            val origin = names[member] ?: path
            into[spec.alias ?: member.substringAfterLast('.')] = origin
            if (qualified) into[path] = origin
        }
    }

    internal fun references(program: Program): Map<String, String> = files.getOrPut(program) {
        buildMap {
            for (spec in program.imports) collect(program, spec, this, qualified = true)
            if (isEmpty()) return@buildMap
            val owner = program.packageName.orEmpty()
            val localNames = shared.getOrPut(owner) {
                buildSet {
                    for (file in packages[owner].orEmpty()) file.forEachSignatureName { name, visibility ->
                        if (visibility != Visibility.PRIVATE) add(name)
                    }
                }
            }
            keys.removeAll(localNames)
            program.forEachSignatureName { name, visibility ->
                if (visibility == Visibility.PRIVATE) remove(name)
            }
        }
    }
}

/** A top-level function owns the same identity whether declared alone or in an overload family. */
fun ordinaryCallableSpelling(
    program: Program, function: FunDecl, scope: CallableSignatureScope = CallableSignatureScope(listOf(program)),
): String? {
    if (function.isGhost || function.params.any { it.isInterfaceReceiver } ||
        function.extensionMemberName != null || function.intrinsic != null ||
        FunModifier.OPERATOR in function.modifiers || function.tacticAnnotation != null || function.decisionFor != null
    ) return null
    val signature = sourceCallableSignature(function.typeParams, function.params,
        owner = program.packageName, references = scope.references(program))
    return "${function.name}\$overload$signature"
}

internal fun sourceCallableSignature(
    typeParams: List<TypeParam>, params: List<Param>, property: Boolean = false,
    owner: String? = null, references: Map<String, String> = emptyMap(),
): String {
    val signatureTypes = SignatureTypes(owner, references)
    val names = linkedMapOf<String, String>()
    val bounds = typeParams.mapIndexed { index, parameter ->
        val bound = signatureTypes.encode(parameter.bound, names, index)
        names[parameter.name] = "T$index"
        bound
    }
    val arguments = params.mapIndexed { index, parameter ->
        val type = signatureTypes.encode(parameter.type, names, typeParams.size + index)
        names[parameter.name] = "p$index"
        "${parameter.isGhost}:${parameter.isContext}:$type"
    }
    val signature = (if (property) "val" else "") + bounds.joinToString(";", "<", ">") + arguments.joinToString(";", "(", ")")
    return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(signature.toByteArray(Charsets.UTF_8)))
}

/** Binder depths include shadowed and anonymous parameters. Universe IDs follow their first use. */
private class SignatureTypes(private val owner: String?, private val references: Map<String, String>) {
    private val levels = mutableMapOf<String, Int>()

    private fun level(ast: LevelAst): String = when (ast) {
        is LevelAst.Fixed -> ast.value.toString()
        is LevelAst.Name -> "u${levels.getOrPut(ast.name) { levels.size }}"
        is LevelAst.Succ -> "succ(${level(ast.level)})"
        is LevelAst.Max -> "max(${level(ast.left)},${level(ast.right)})"
        is LevelAst.IMax -> "imax(${level(ast.left)},${level(ast.right)})"
    }

    private fun reference(parts: List<String>, names: Map<String, String>): String {
        val head = parts.first()
        val local = names[head]
        if (local != null) return parts.drop(1).fold(local) { target, field -> "field($target;$field)" }
        val raw = parts.joinToString(".")
        val spelling = references[raw] ?: references[head]?.let { it + raw.removePrefix(head) } ?: raw
        val canonical = defaultScopeSpellings[spelling] ?: when {
            owner == null || !spelling.startsWith("$owner.") -> spelling
            else -> spelling.removePrefix("$owner.")
        }
        return "name:$canonical"
    }

    fun encode(type: TypeAst, names: Map<String, String>, depth: Int): String = when (type) {
        is TypeAst.Name -> reference(type.parts, names)
        is TypeAst.App -> {
            val callee = encode(type.callee, names, depth)
            val levels = type.universeArgs?.joinToString(transform = ::level)
            val arguments = type.args.mapIndexed { index, argument ->
                val label = type.argumentNames.getOrNull(index)?.let { "$it=" }.orEmpty()
                label + encode(argument, names, depth)
            }
            "app:${type.isValueApplication}($callee;$levels;${arguments.joinToString(";")})"
        }
        is TypeAst.Field -> "field(${encode(type.target, names, depth)};${type.name})"
        is TypeAst.Pi -> {
            val local = type.paramName?.let { names + (it to "b$depth") } ?: names
            "pi(${if (type.isGhost) "ghost;" else ""}${encode(type.domain, names, depth)};${encode(type.codomain, local, depth + 1)})"
        }
        is TypeAst.Callable -> {
            val local = names.toMutableMap()
            val domains = type.params.mapIndexed { index, parameter ->
                val domain = encode(parameter.type, local, depth + index)
                if (parameter.name != "_") local[parameter.name] = "b${depth + index}"
                if (parameter.isGhost) "ghost:$domain" else domain
            }
            val errors = type.throwsTypes.map { encode(it, local, depth + type.params.size) }.sorted().distinct()
            fun placeKey(place: Expr): String = when (place) {
                is Expr.Name -> local[place.value] ?: place.value
                is Expr.Field -> "${placeKey(place.target)}.${place.name}"
                is Expr.ListLiteral -> place.elements.joinToString(",", "[", "]", transform = ::placeKey)
                is Expr.Index -> "${placeKey(place.target)}[${placeKey(place.index)}]"
                is Expr.Range -> "${placeKey(place.start)}..<${placeKey(place.end)}"
                is Expr.Call -> placeKey(place.callee) + place.args.joinToString(",", "(", ")", transform = ::placeKey)
                is Expr.TypeApply -> placeKey(place.callee) + place.universeArgs?.joinToString(",", ".{", "}", transform = ::level).orEmpty() +
                    place.args.joinToString(",", "<", ">") { encode(it, local, depth + type.params.size) }
                else -> place.render()
            }
            fun range(clause: FootprintClause?) = clause?.places?.map(::placeKey)
                ?.distinct()?.sorted()?.joinToString(",", "{", "}") ?: "*"
            val access = when {
                type.effects != null -> ";effects=${placeKey(type.effects)}"
                type.hasAccessBound -> ";reads=${range(type.reads)};modifies=${range(type.modifies)}"
                else -> ""
            }
            val publication = if (type.noEscape.isEmpty()) "" else
                type.noEscape.map { local[it.parameter] ?: it.parameter }.sorted().joinToString(",", ";noescape={", "}")
            "callable(${type.isPure};${type.requiresTermination};${type.requiresNoThrow};" +
                "${domains.joinToString(";")};${encode(type.result, local, depth + type.params.size)};${errors.joinToString(";")}$access$publication)"
        }
        is TypeAst.Operator -> if (type.postfix) "postfix(${type.op};${encode(type.right, names, depth)})"
            else "operator(${type.op};${type.left?.let { encode(it, names, depth) }};${encode(type.right, names, depth)})"
        is TypeAst.Equality -> "eq(${encode(type.left, names, depth)};${encode(type.right, names, depth)})"
        is TypeAst.Lambda -> {
            val local = names.toMutableMap()
            val parameters = type.params.mapIndexed { index, parameter ->
                val domain = encode(parameter.type, local, depth + index)
                local[parameter.name] = "l${depth + index}"
                "${parameter.isGhost}:${parameter.isContext}:$domain"
            }
            "lambda(${parameters.joinToString(";")};${encode(type.body, local, depth + type.params.size)})"
        }
        is TypeAst.Sort -> when (type.name) {
            SortName.PROP -> "Prop"
            SortName.TYPE -> type.level?.let(::level)?.takeUnless { it == "0" }?.let { "Type $it" } ?: "Type"
            SortName.SORT -> when (val sort = type.level?.let(::level)) {
                "0" -> "Prop"
                "1" -> "Type"
                else -> "Sort $sort"
            }
        }
        is TypeAst.Literal, is TypeAst.Hole, is TypeAst.Error -> type.render()
    }
}
