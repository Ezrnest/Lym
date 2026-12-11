package lymc.frontend

import lymc.frontend.ast.*

internal fun sourceCallableSignature(typeParams: List<TypeParam>, params: List<Param>, property: Boolean = false): String {
    val names = linkedMapOf<String, String>()
    val bounds = typeParams.mapIndexed { index, parameter ->
        val bound = signatureType(parameter.bound, names)
        names[parameter.name] = "T$index"
        bound
    }
    val arguments = params.mapIndexed { index, parameter ->
        val type = signatureType(parameter.type, names)
        names[parameter.name] = "p$index"
        "${parameter.isGhost}:${parameter.isContext}:$type"
    }
    val signature = (if (property) "val" else "") + bounds.joinToString(";", "<", ">") + arguments.joinToString(";", "(", ")")
    return java.security.MessageDigest.getInstance("SHA-256").digest(signature.toByteArray(Charsets.UTF_8))
        .joinToString("") { "%02x".format(it.toInt() and 255) }
}

private fun signatureType(type: TypeAst, names: Map<String, String>): String = when (type) {
    is TypeAst.Name -> if (type.parts.size == 1) names[type.parts.single()] ?: "name:${type.parts.single()}" else "name:${type.parts.joinToString(".")}"
    is TypeAst.App -> "app:${type.isValueApplication}(${signatureType(type.callee, names)};${type.universeArgs?.joinToString { it.render() }};${type.args.joinToString(";") { signatureType(it, names) }})"
    is TypeAst.Field -> "field(${signatureType(type.target, names)};${type.name})"
    is TypeAst.Pi -> {
        val local = type.paramName?.let { names + (it to "b${names.size}") } ?: names
        "pi(${if (type.isGhost) "ghost;" else ""}${signatureType(type.domain, names)};${signatureType(type.codomain, local)})"
    }
    is TypeAst.Callable -> {
        val local = names.toMutableMap()
        val domains = type.params.mapIndexed { index, parameter ->
            val domain = signatureType(parameter.type, local)
            if (parameter.name != "_") local[parameter.name] = "b${names.size + index}"
            if (parameter.isGhost) "ghost:$domain" else domain
        }
        val errors = type.throwsTypes.map { signatureType(it, local) }.sorted().distinct()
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
            "${domains.joinToString(";")};${signatureType(type.result, local)};${errors.joinToString(";")}$access$publication)"
    }
    is TypeAst.Equality -> "eq(${signatureType(type.left, names)};${signatureType(type.right, names)})"
    is TypeAst.Lambda -> {
        val local = names.toMutableMap()
        val parameters = type.params.mapIndexed { index, parameter ->
            val domain = signatureType(parameter.type, local)
            local[parameter.name] = "l${names.size + index}"
            "${parameter.isGhost}:${parameter.isContext}:$domain"
        }
        "lambda(${parameters.joinToString(";")};${signatureType(type.body, local)})"
    }
    is TypeAst.Sort, is TypeAst.Literal, is TypeAst.Hole, is TypeAst.Error -> type.render()
}
