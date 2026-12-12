package lymc.frontend

import java.security.MessageDigest
import java.util.HexFormat
import lymc.frontend.ast.*

/**
 * Resolve source names before assigning declaration identities. The parser-only Prelude index uses
 * the same tables as package checking. Full import diagnostics remain with the module resolver.
 */
class CallableSignatureScope(
    programs: List<Program>,
    private val packageFor: ((Program, ImportDecl) -> String)? = null,
    private val externalAliasGroups: Map<String, List<Int>> = emptyMap(),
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

    /** Preserve each written arrow, following only the result of a type in its defining file. */
    internal fun totalGroups(program: Program, type: TypeAst, shadowed: Set<String>): List<Int> = buildList {
        var file = program
        var tail = type
        val bound = shadowed.toMutableSet()
        val seen = mutableSetOf<Pair<Program, String>>()
        while (true) {
            // The outer Pi already records all contiguous arrows. Inner binders still shadow names.
            if (tail is TypeAst.Pi) addAll(tail.parameterGroupSizes)
            while (tail is TypeAst.Pi) {
                tail.paramName?.let(bound::add)
                tail = tail.codomain
            }
            while (tail is TypeAst.App) tail = tail.callee
            val name = tail as? TypeAst.Name ?: break
            if (name.parts.first() in bound) break
            val spelling = name.parts.joinToString(".")
            val owner = file.packageName.orEmpty()
            val local = spelling.removePrefix("$owner.")
            val privateAlias = privateAliases[file to local]
            val alias = if (privateAlias != null) privateAlias else {
                val origin = references(file)[spelling] ?: "$owner.$local"
                val definition = aliases[origin]
                if (definition == null) {
                    externalAliasGroups[origin]?.let(::addAll)
                    break
                }
                file = definition.first
                definition.second
            }
            if (!seen.add(file to alias.name)) break // Cycles are diagnosed during elaboration.
            bound.clear()
            alias.typeParams.mapTo(bound) { it.name }
            alias.params.mapTo(bound) { it.name }
            tail = alias.body
        }
    }

    private fun exports(provider: String): Map<String, String> {
        providers[provider]?.let { return it }
        val sources = packages[provider] ?: return external(provider).also { providers[provider] = it }
        val names = mutableMapOf<String, String>()
        // Publish the package's own names before traversing its public imports, including cycles.
        providers[provider] = names
        for (file in sources) for (decl in file.declarations) {
            if (decl.sourceVisibility() != Visibility.PUBLIC) continue
            val name = decl.sourceDeclarationName() ?: continue
            names[name] = "$provider.$name"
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
                    for (file in packages[owner].orEmpty()) for (decl in file.declarations) {
                        if (decl.sourceVisibility() != Visibility.PRIVATE) decl.sourceDeclarationName()?.let(::add)
                    }
                }
            }
            keys.removeAll(localNames)
            for (decl in program.declarations) {
                if (decl.sourceVisibility() == Visibility.PRIVATE) decl.sourceDeclarationName()?.let(::remove)
            }
        }
    }
}

/** A top-level function owns the same identity whether declared alone or in an overload family. */
fun ordinaryCallableSpelling(
    program: Program, function: FunDecl, scope: CallableSignatureScope = CallableSignatureScope(listOf(program)),
): String? {
    if (function.isGhost || function.extensionMemberName != null || function.intrinsic != null ||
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
                is Expr.Index -> "${placeKey(place.target)}[${placeKey(place.index)}]"
                is Expr.Range -> "${placeKey(place.start)}..<${placeKey(place.end)}"
                else -> place.render()
            }
            fun range(clause: FootprintClause?) = clause?.places?.map(::placeKey)
                ?.distinct()?.sorted()?.joinToString(",", "{", "}") ?: "*"
            val access = if (type.reads?.places == null && type.modifies?.places == null) ""
                else ";reads=${range(type.reads)};modifies=${range(type.modifies)}"
            val publication = if (type.noEscape.isEmpty()) "" else
                type.noEscape.map { local[it.parameter] ?: it.parameter }.sorted().joinToString(",", ";noescape={", "}")
            "callable(${type.isPure};${type.requiresTermination};${type.requiresNoThrow};" +
                "${domains.joinToString(";")};${encode(type.result, local, depth + type.params.size)};${errors.joinToString(";")}$access$publication)"
        }
        is TypeAst.Operator -> "operator(${type.op};${type.left?.let { encode(it, names, depth) }};${encode(type.right, names, depth)})"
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
