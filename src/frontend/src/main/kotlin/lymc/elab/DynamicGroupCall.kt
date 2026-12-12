package lymc.elab

import lymc.core.LDeclaration
import lymc.core.LymTerm
import lymc.core.weaken
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Param
import lymc.frontend.ast.Requires
import lymc.frontend.ast.TypeAst
import lymc.signature.CallableSignature
import lymc.sir.SirValue

/**
 * Keep a single checked entry with every authored argument before its proof telescope.
 * A prefix creates a closure. Only a complete call can select the entry's runtime guards.
 */
internal fun FunDecl.dynamicGroupWorker(): FunDecl? {
    if (parameterGroupSizes.isEmpty() || contracts.none { it is Requires && !it.isStatic }) return null
    if (params.any { it.isContext || it.isGhost }) {
        throw LogicDiagnostic(span, "a grouped runtime precondition requires ordinary value parameters")
    }
    val parameters = ArrayList<Param>(params)
    var result = returnType
    var expression = body
    for (width in parameterGroupSizes.drop(1)) {
        val group = (expression as? Expr.Lambda)?.takeIf { it.isParameterGroup && it.params.size == width }
            ?: throw LogicDiagnostic(span, "a grouped runtime precondition requires a function body")
        parameters += group.params
        expression = group.body
        repeat(width) {
            result = (result as? TypeAst.Pi)?.codomain
                ?: throw LogicDiagnostic(span, "a grouped runtime precondition requires a dependent function type")
        }
    }
    return copy(params = parameters, returnType = result, body = expression, parameterGroupSizes = emptyList())
}

/** Checked operands at an effect program point. Captures are slots or evaluated literals. */
internal class DynamicGroupCall(
    val declaration: LDeclaration,
    val signature: CallableSignature,
    val groups: ApplicationGroups,
    val next: Int,
    val checked: ResolvedApplication,
    val inputs: List<SirValue>,
    val depth: Int,
) {
    fun advance(application: PureValue, scope: LogicScope): DynamicGroupCall {
        val operands = (application.sir as SirValue.Apply).arguments
        val added = scope.bindings.size - depth
        var term = application.term
        val tail = List(operands.size) {
            val step = term as LymTerm.App
            term = step.function
            step.argument
        }.asReversed()
        val actuals = checked.arguments.map { it.weaken(added) } + tail
        return DynamicGroupCall(declaration, signature, groups, next + 1,
            checked.copy(arguments = actuals), inputs.map { weakenStaticOperand(it, added) } + operands, scope.bindings.size)
    }
}
