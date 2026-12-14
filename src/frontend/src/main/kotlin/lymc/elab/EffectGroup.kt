package lymc.elab

import lymc.core.LName
import lymc.core.LymTerm
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Param
import lymc.frontend.ast.TypeAst
import lymc.sir.EffectCallSignature
import lymc.sir.SirValue

internal val FunDecl.usesEffectGroupWorker: Boolean
    get() = usesEffectWorker && parameterGroupSizes.isNotEmpty() && hasFinalGroupContract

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

internal val PureValue.isClosedNatural: Boolean get() = sir is SirValue.Natural && term.maxLooseBVarIndex < 0

/** Forward exactly one public group. Only an authored call can introduce a runtime guard. */
internal fun callbackForwarder(reference: Expr, arity: Int): Expr.Lambda {
    val span = reference.span
    val params = List(arity) { Param("\$arg$it", TypeAst.Hole(span), false, span) }
    val call = Expr.Call(reference, params.map { Expr.Name(it.name, span) }, span, isCallbackRefinement = true)
    return Expr.Lambda(params, call, span)
}

/** A checked literal for one remaining application. Its child scope can use the actual
 * captured slots, but none of the parent's facts about future arguments. */
internal class EffectGroupAdapter(private val prefix: EffectGroupPrefix, private val slots: List<SirValue.Local?>) {
    private val name = "\$partial"
    private val positions = slots.mapNotNull { it?.index }.distinct().sorted().withIndex().associate { it.value to it.index }
    val captures = positions.map { (slot, index) -> "\$capture$index" to slot }

    fun expression(span: SourceSpan): Expr.Lambda =
        callbackForwarder(Expr.Name(name, span), prefix.groups.sizes[prefix.next])

    /** Rebase erased indices through the same capture mapping as the literal's parameter types. */
    fun inLiteral(rebase: (LymTerm, Int) -> LymTerm): (LogicScope, Int) -> LogicScope {
        val indices = prefix.valueIndices.map { rebase(it, prefix.depth) }
        return { parameters, typePrefixDepth -> bind(parameters, typePrefixDepth, indices) }
    }

    private fun bind(parameters: LogicScope, typePrefixDepth: Int, indices: List<LymTerm>): LogicScope {
        // Literal workers inherit exactly the enclosing type parameters. Registration
        // arguments are already independent of the enclosing runtime telescope.
        val depth = parameters.bindings.size
        val signature = prefix.registration.weakenAmbient(depth - typePrefixDepth).atValueIndices(indices)
        val arguments = slots.mapIndexed { index, local ->
            if (local == null) return@mapIndexed prefix.arguments[index].also { check(it.isClosedNatural) }
            val slot = typePrefixDepth + positions.getValue(local.index)
            PureValue(SirValue.Local(slot), parameters.valueAt(slot))
        }
        return parameters.withEffectGroup(name, prefix.copy(signature = signature, valueIndices = indices,
            arguments = arguments, depth = depth))
    }
}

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
    val groups = prefix?.groups ?: effectWorkerGroups(target.name) ?: return null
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
