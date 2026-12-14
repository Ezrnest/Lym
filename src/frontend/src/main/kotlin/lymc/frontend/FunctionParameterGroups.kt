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
        isGhost || when (clause) {
            is Requires -> !clause.isStatic && !clause.span.permitsLanguageExceptions
            is Ensures -> false
            is ExceptionalEnsures -> isTotal || !clause.span.permitsLanguageExceptions
            else -> true
        }
    }
    if (unsupported != null || hasDecreaseClause || isTotal && (reads != null || modifies != null) ||
        noEscape.isNotEmpty() || noThrowProof != null) {
        diagnostics.error("a grouped function cannot yet attach a contract to the final application",
            unsupported?.span ?: span)
    }
    if (!isTotal && isPure) {
        diagnostics.error("a grouped program function cannot yet attach purity to the final application", span)
    }
    if (!isTotal && hasFinalGroupContract && (mutualGroup != null || extensionMemberName != null)) {
        diagnostics.error("a contracted parameter group requires a top-level function without a receiver", span)
    }
    var result = returnType
    var expression: Expr? = proofBody?.let { Expr.Check(Expr.TypeOperand(returnType), it, it.span) } ?: body
    for (group in groups.asReversed()) {
        // Only the final application executes the body. The earlier ones construct closures.
        result = if (!isTotal && group === groups.last()) {
            TypeAst.Callable(emptySet(), group.params, result, throwsTypes.orEmpty(), noThrow,
                SourceSpan(group.start, result.span.end))
        } else group.returning(result, isTotal, diagnostics)
        if (expression != null) expression = Expr.Lambda(group.params, expression,
            SourceSpan(group.start, expression.span.end), isParameterGroup = true)
    }
    return copy(returnType = result, body = expression, proofBody = null, noThrow = noThrow || !isTotal, throwsTypes = null,
        parameterGroupSizes = listOf(params.size) + groups.map { it.params.size })
}

// Each arrow contributes exactly one source group, even when its domain
// consists of several successive Pi binders in the kernel.
internal fun totalParameterWidths(widths: List<Int>, result: TypeAst): List<Int> =
    widths + (result as? TypeAst.Pi)?.parameterGroupSizes.orEmpty()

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
    groups: List<ParameterGroup>, result: TypeAst, diagnostics: DiagnosticBag,
): TypeAst {
    checkGroupNames(groups, diagnostics, result)
    return groupedPi(groups, result, diagnostics)
}

private fun groupedPi(groups: List<ParameterGroup>, result: TypeAst, diagnostics: DiagnosticBag): TypeAst {
    val type = groups.foldRight(result) { group, tail -> group.returning(tail, true, diagnostics) }
    if (type !is TypeAst.Pi) return type
    val widths = totalParameterWidths(groups.map { it.params.size }, result)
    return type.copy(parameterGroupSizes = widths)
}

internal fun TypeAst.Callable.withParameterGroups(groups: List<ParameterGroup>, diagnostics: DiagnosticBag): TypeAst {
    val plain = throwsTypes.isEmpty() && reads == null && modifies == null && noEscape.isEmpty() &&
        requirements.isEmpty() && ensures.isEmpty() && exceptional == null
    if (plain && isTotal) return totalFunctionType(groups, result, diagnostics)
    checkGroupNames(groups, diagnostics)
    if (groups.size == 1) return this
    // Specifications after the result belong to the innermost application.
    if (isTotal) return groupedPi(groups.dropLast(1), this, diagnostics)
    return groups.dropLast(1).foldRight<ParameterGroup, TypeAst>(this) { group, tail ->
        group.returning(tail, false, diagnostics)
    }
}
