package lymc.frontend

import lymc.frontend.ast.*

internal class ParameterGroup(val start: SourceLocation, val params: List<Param>) {
    fun returning(result: TypeAst, total: Boolean, diagnostics: DiagnosticBag): TypeAst {
        val span = SourceSpan(start, result.span.end)
        if (!total) return TypeAst.Callable(emptySet(), params, result, emptyList(), noThrow = true, span = span)
        if (params.isEmpty()) {
            diagnostics.error("a returned total function needs at least one parameter", span)
            return TypeAst.Error(span)
        }
        return params.foldRight(result) { parameter, tail ->
            TypeAst.Pi(parameter.name.takeUnless { it == "_" }, parameter.type, tail,
                SourceSpan(parameter.span.start, tail.span.end), parameter.isGhost)
        }
    }
}

/** Only the first group belongs to the declaration. Applying it produces the next function. */
internal fun FunDecl.withParameterGroups(groups: List<ParameterGroup>, diagnostics: DiagnosticBag): FunDecl {
    val names = params.mapTo(hashSetOf()) { it.name }
    for (group in groups) for (parameter in group.params) {
        if (parameter.isContext || parameter.isGhost) {
            diagnostics.error("a returned function needs ordinary value parameters", parameter.span)
        }
        if (parameter.name != "_" && !names.add(parameter.name)) {
            diagnostics.error("duplicate parameter '${parameter.name}' across parameter groups", parameter.span)
        }
    }
    if (proofBody != null && !isTotal || operatorSpec != null || intrinsic != null || decisionFor != null || tacticAnnotation != null) {
        diagnostics.error("parameter groups require an ordinary function declaration", span)
    }
    val unsupported = contracts.firstOrNull { clause ->
        !isTotal || isGhost || clause !is Ensures && !(clause is Requires && clause.isStatic)
    }
    if (unsupported != null || hasDecreaseClause || reads != null || modifies != null ||
        noEscape.isNotEmpty() || noThrowProof != null) {
        diagnostics.error("a grouped function cannot yet attach a contract to the final application",
            unsupported?.span ?: span)
    }
    if (!isTotal && (throwsTypes != null || isPure || requiresTermination)) {
        diagnostics.error("a grouped program function currently needs a nonthrowing callback without extra effects", span)
    }
    var result = returnType
    var expression: Expr? = proofBody?.let { Expr.Check(Expr.TypeOperand(returnType), it, it.span) } ?: body
    for (group in groups.asReversed()) {
        result = group.returning(result, isTotal, diagnostics)
        if (expression != null) expression = Expr.Lambda(group.params, expression,
            SourceSpan(group.start, expression.span.end), isParameterGroup = true)
    }
    return copy(returnType = result, body = expression, proofBody = null, noThrow = noThrow || !isTotal,
        parameterGroupSizes = listOf(params.size) + groups.map { it.params.size })
}

// A plain A -> B -> C retains the original flexible Pi application convention.
// An explicit group anywhere in the chain fixes the widths of its surrounding arrows.
internal fun totalParameterWidths(widths: List<Int>, result: TypeAst, explicit: Boolean): List<Int> {
    if (!explicit && (result as? TypeAst.Pi)?.parameterGroupSizes.isNullOrEmpty()) return emptyList()
    return buildList {
        addAll(widths)
        var tail = result
        while (tail is TypeAst.Pi) {
            if (tail.parameterGroupSizes.isNotEmpty()) {
                addAll(tail.parameterGroupSizes)
                break
            }
            add(1)
            tail = tail.codomain
        }
    }
}

private fun checkGroupNames(groups: List<ParameterGroup>, diagnostics: DiagnosticBag, result: TypeAst? = null) {
    val names = mutableSetOf<String>()
    for (group in groups) for (parameter in group.params) {
        if (parameter.name != "_" && !names.add(parameter.name)) {
            diagnostics.error("duplicate parameter '${parameter.name}' in function type", parameter.span)
        }
    }
    var tail = result
    while (tail is TypeAst.Pi && names.isNotEmpty()) {
        val name = tail.paramName
        if (name != null && name in names) diagnostics.error("duplicate parameter '$name' in function type", tail.span)
        tail = tail.codomain
    }
}

internal fun totalFunctionType(
    groups: List<ParameterGroup>, result: TypeAst, diagnostics: DiagnosticBag, explicit: Boolean,
): TypeAst {
    checkGroupNames(groups, diagnostics, result)
    val type = groups.foldRight(result) { group, tail -> group.returning(tail, true, diagnostics) }
    if (type !is TypeAst.Pi) return type
    val widths = totalParameterWidths(groups.map { it.params.size }, result, explicit)
    return type.copy(parameterGroupSizes = widths)
}

internal fun TypeAst.Callable.withParameterGroups(groups: List<ParameterGroup>, diagnostics: DiagnosticBag): TypeAst {
    val plain = throwsTypes.isEmpty() && reads == null && modifies == null && noEscape.isEmpty() &&
        ensures.isEmpty() && exceptional == null
    if (plain && isTotal) return totalFunctionType(groups, result, diagnostics, explicit = true)
    checkGroupNames(groups, diagnostics)
    if (groups.size == 1) return this
    if (plain && modifiers.isEmpty()) {
        return groups.foldRight(result) { group, tail -> group.returning(tail, false, diagnostics) }
    }
    // Specifications after the result belong to the innermost application.
    return groups.dropLast(1).foldRight<ParameterGroup, TypeAst>(this) { group, tail ->
        group.returning(tail, false, diagnostics)
    }
}
