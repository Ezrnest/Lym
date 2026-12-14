package lymc.elab

import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.frontend.ast.Expr
import lymc.signature.NominalFieldName
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.SirAccessBound
import lymc.sir.SirAccessPath
import lymc.sir.SirAccessSelector
import lymc.sir.nominalTypeHead

/** Ordinary declarations and function types resolve exactly the same paths.
 * A callback's prefix includes captured values, renumbered at closure creation. */
internal fun declaredAccessPath(
    place: Expr, keyword: String, sourceParameters: LogicScope, parameters: IntRange, kernel: CoreTypeQueries,
    nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    nominalArraySlot: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand?,
): SirAccessPath {
    fun declaredParameter(receiver: Expr.Name): Pair<Int, LymTerm> {
        fun notParameter(): Nothing =
            throw LogicDiagnostic(receiver.span, "#$keyword receiver '${receiver.value}' is not a function parameter")
        val reference = sourceParameters.local(receiver.value) ?: notParameter()
        val parameter = sourceParameters.localPosition(reference)?.takeIf { it in parameters } ?: notParameter()
        return (parameter - parameters.first) to reference
    }
    fun unsupported(): Nothing =
        throw LogicDiagnostic(place.span, "#$keyword expects a receiver, mutable field path or indexed selection rooted in a function parameter")
    val indexed = place as? Expr.Index
    var root = indexed?.target ?: place
    val segments = mutableListOf<Expr.Field>()
    while (root is Expr.Field) {
        segments += root
        root = root.target
    }
    if (root !is Expr.Name) unsupported()
    val (parameter, reference) = declaredParameter(root)
    val context = sourceParameters.context
    var receiverType = kernel.infer(context, reference)
    var selector: SirAccessSelector? = null
    fun rangeBound(expression: Expr): SirAccessBound {
        if (expression is Expr.IntLiteral && expression.value.signum() >= 0) {
            return SirAccessBound.Constant(expression.value)
        }
        val name = expression as? Expr.Name ?: throw LogicDiagnostic(expression.span,
            "#$keyword range bounds must be nonnegative literals or entry parameters")
        val (position, argument) = declaredParameter(name)
        val type = kernel.whnf(context, kernel.infer(context, argument))
        val head = nominalTypeHead(type)?.name
        if (head != CorePrelude.NAT && head != CorePrelude.SIZE && head != LName("lym.collections.array.Index")) {
            throw LogicDiagnostic(expression.span, "#$keyword range bounds need type Nat, Size or Index")
        }
        return SirAccessBound.Parameter(position)
    }
    fun checkedSelector(selection: Expr, indexType: LymTerm): SirAccessSelector {
        if (selection is Expr.Range) {
            return SirAccessSelector.Range(rangeBound(selection.start), rangeBound(selection.end))
        }
        val name = selection as? Expr.Name ?: unsupported()
        val (position, argument) = declaredParameter(name)
        val offsetType = kernel.whnf(context, kernel.infer(context, argument))
        if (offsetType != LymTerm.Const(CorePrelude.NAT) && offsetType != LymTerm.Const(CorePrelude.SIZE) &&
            !kernel.isTypeDefEq(context, offsetType, indexType)) {
            throw LogicDiagnostic(selection.span, "#$keyword needs a Nat or Size offset or an index of the actual array length")
        }
        return SirAccessSelector.Index(position)
    }
    if (segments.isEmpty()) {
        if (indexed == null) return SirAccessPath(parameter, emptyList())
        val selection = indexed
        val slot = nominalArraySlot(context, null, receiverType)
            ?: throw LogicDiagnostic(selection.span, "#$keyword root slot needs a checked indexed object")
        return SirAccessPath(parameter, emptyList(), checkedSelector(selection.index, slot.indexType))
    }
    val fields = segments.asReversed().map { segment ->
        val member = resolveNominalField(context, kernel.whnf(context, receiverType), segment.name, nominalField)
            ?: throw LogicDiagnostic(segment.span, "no checked mutable field '${segment.name}' for #$keyword")
        if (indexed != null && segment === segments.first()) {
            val slot = nominalArraySlot(context, member.field, receiverType)
                ?: throw LogicDiagnostic(indexed.span, "#$keyword slot needs a checked array field")
            selector = checkedSelector(indexed.index, slot.indexType)
        }
        receiverType = member.type
        member.field
    }
    return SirAccessPath(parameter, fields, selector)
}
