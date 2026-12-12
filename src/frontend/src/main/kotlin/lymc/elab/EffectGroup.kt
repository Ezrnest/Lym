package lymc.elab

import lymc.core.LName
import lymc.core.LymTerm
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.TypeAst
import lymc.sir.EffectCallSignature

internal val FunDecl.usesEffectGroupWorker: Boolean
    get() = usesEffectWorker && parameterGroupSizes.isNotEmpty() && contracts.isNotEmpty()

/** The checked worker receives all operands. The source interface also retains the group boundaries. */
internal fun FunDecl.effectGroupWorker(): FunDecl {
    val parameters = params.toMutableList()
    var expression = body
    var result = returnType
    var finalType: TypeAst.Callable? = null
    for (width in parameterGroupSizes.drop(1)) {
        val group = (expression as? Expr.Lambda)?.takeIf { it.isParameterGroup && it.params.size == width }
            ?: throw LogicDiagnostic(span, "a contracted parameter group requires a function body")
        val type = result as? TypeAst.Callable
            ?: throw LogicDiagnostic(span, "a program parameter group requires a function type")
        parameters.addAll(group.params)
        expression = group.body
        result = type.result
        finalType = type
    }
    if (parameters.any { it.isContext || it.isGhost } || mutualGroup != null || extensionMemberName != null) {
        throw LogicDiagnostic(span, "a contracted parameter group needs ordinary top-level parameters")
    }
    val tail = checkNotNull(finalType)
    return copy(params = parameters, body = expression, returnType = result, noThrow = tail.noThrow,
        throwsTypes = tail.throwsTypes, parameterGroupSizes = emptyList())
}

/** A local prefix is not a callable handle. Its checked operands are slots in the enclosing region. */
internal data class EffectGroupPrefix(
    val signature: EffectCallSignature,
    val registration: EffectCallSignature,
    val valueIndices: List<LymTerm>,
    val arguments: List<PureValue>,
    val groups: ApplicationGroups,
    val next: Int,
    val depth: Int,
    val span: SourceSpan,
)

internal data class EffectGroupPlan(
    val target: EffectCallSignature, val groups: ApplicationGroups, val prefix: EffectGroupPrefix?,
    val calls: List<Expr.Call>,
) {
    val start = prefix?.next ?: 0
    val complete = start + calls.size == groups.sizes.size
}

internal fun LogicTerms.effectGroupPlan(
    expression: Expr.Call, scope: LogicScope, peers: Set<LName>, lookup: (LName) -> EffectCallSignature?,
): EffectGroupPlan? {
    val calls = mutableListOf<Expr.Call>()
    var base: Expr = expression
    while (base is Expr.Call) {
        calls.add(base)
        base = base.callee
    }
    val prefix = (base as? Expr.Name)?.let { scope.effectGroup(it.value) }
    val target = prefix?.signature ?: groupedEffectTarget(base, scope, peers, lookup) ?: return null
    val groups = prefix?.groups ?: effectWorkerGroups(target) ?: return null
    if (groups.sizes.sum() != target.parameterTypes.size) {
        throw LogicDiagnostic(expression.span, "parameter groups do not match the checked worker of '${target.name}'")
    }
    val plan = EffectGroupPlan(target, groups, prefix, calls.asReversed())
    if (plan.start + calls.size > groups.sizes.size) return null // Its result may itself be callable.
    for ((offset, call) in plan.calls.withIndex()) {
        val index = plan.start + offset
        checkGroup(target.name.value, groups, call.args.size, call.span, index)
        if (call.gives != null || call.argumentNames.isNotEmpty()) {
            throw LogicDiagnostic(call.span, "a contracted parameter group requires positional arguments")
        }
        if (index != groups.sizes.lastIndex && call.using.isNotEmpty()) {
            throw LogicDiagnostic(call.span, "using evidence belongs to the final parameter group")
        }
    }
    return plan
}
