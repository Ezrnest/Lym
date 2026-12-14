package lymc.elab

import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.frontend.ast.Expr
import lymc.signature.NominalFieldName
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.SirAccessBound
import lymc.sir.SirAccessPath
import lymc.sir.SirAccessSelector
import lymc.sir.SirHeapPhase
import lymc.sir.nominalTypeHead

/** Ordinary declarations and function types resolve exactly the same paths.
 * A callback's prefix includes captured values, renumbered at closure creation. */
internal fun declaredAccessPaths(
    place: Expr, keyword: String, sourceParameters: LogicScope, parameters: IntRange, kernel: CoreTypeQueries,
    nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    nominalArraySlot: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand?,
    terms: LogicTerms,
): List<SirAccessPath> {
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
    val address = indexed?.target ?: place
    val selection = (address as? Expr.Call)?.let(HeapObservationSyntax::Expression)
    val argument = selection?.call()?.argument as? HeapObservationSyntax.Expression
    var root = argument?.source ?: address
    val segments = mutableListOf<Expr.Field>()
    while (root is Expr.Field) {
        segments += root
        root = root.target
    }
    if (root !is Expr.Name) unsupported()
    val (parameter, reference) = declaredParameter(root)
    val context = sourceParameters.context
    var receiverType = kernel.infer(context, reference)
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
    fun checkedSelector(selection: Expr, indexType: LymTerm, scope: CoreContext = context): SirAccessSelector {
        if (selection is Expr.Range) {
            return SirAccessSelector.Range(rangeBound(selection.start), rangeBound(selection.end))
        }
        val name = selection as? Expr.Name ?: unsupported()
        val (position, argument) = declaredParameter(name)
        val offsetType = kernel.whnf(context, kernel.infer(context, argument))
        if (offsetType != LymTerm.Const(CorePrelude.NAT) && offsetType != LymTerm.Const(CorePrelude.SIZE) &&
            !kernel.isTypeDefEq(scope, offsetType.weaken(scope.size - context.size), indexType)) {
            throw LogicDiagnostic(selection.span, "#$keyword needs a Nat or Size offset or an index of the actual array length")
        }
        return SirAccessSelector.Index(position)
    }
    // Only immutable projections are stable before the first heap read.
    val projections = mutableListOf<LName>()
    var subject = reference
    while (segments.isNotEmpty()) {
        val member = checkNotNull(HeapObservationSyntax.Expression(segments.last()).member())
        val field = terms.observationProjection(sourceParameters, kernel.whnf(context, receiverType), member) ?: break
        projections.add(field.key)
        subject = field.apply(subject)
        receiverType = kernel.infer(context, subject)
        segments.removeAt(segments.lastIndex)
    }
    fun path(fields: List<NominalFieldName>, selector: SirAccessSelector? = null) =
        SirAccessPath(parameter, fields, selector, projections)
    val fields = mutableListOf<NominalFieldName>()
    fun selectedPlace(scope: LogicScope, input: LymTerm, tail: List<LName> = emptyList()): List<SirAccessPath> {
        val step = selection?.let {
            it.logicalSelection(terms, kernel, scope, SirHeapPhase.ENTRY, argument ?: unsupported(), input)
                ?: throw LogicDiagnostic(address.span, "#$keyword needs a pure selector of the supplied receiver")
        }
        val value = step?.second ?: input
        val selected = if (step == null) tail else tail + step.first
        val selector = indexed?.let {
            val slot = nominalArraySlot(scope.context, null, kernel.infer(scope.context, value))
                ?: throw LogicDiagnostic(it.span, "#$keyword slot needs a checked indexed object")
            checkedSelector(it.index, slot.indexType, scope.context)
        }
        return listOf(if (fields.isEmpty()) SirAccessPath(parameter, fields, selector, projections + selected)
            else SirAccessPath(parameter, fields, selector, projections, selected))
    }
    if (segments.isEmpty()) return selectedPlace(sourceParameters, subject)
    val steps = segments.asReversed()
    for ((index, segment) in steps.withIndex()) {
        val receiver = kernel.whnf(context, receiverType)
        val last = index == steps.lastIndex
        if (fields.isNotEmpty()) {
            val member = checkNotNull(HeapObservationSyntax.Expression(segment).member())
            val first = terms.observationProjection(sourceParameters, receiver, member)
            if (first != null) {
                // A dependent length is scoped over the record read at entry.
                // Rebuild every accessor on that one value, including its indices.
                val entry = sourceParameters.extend(null, receiverType, isGhost = true)
                val captured = entry.context
                val selected = mutableListOf(first.key)
                var value: LymTerm = LymTerm.App(first.accessor.weaken(1), bound(0))
                for (next in steps.drop(index + 1)) {
                    val type = kernel.whnf(captured, kernel.infer(captured, value))
                    val projection = terms.observationProjection(entry, type, checkNotNull(HeapObservationSyntax.Expression(next).member()))
                        ?: throw LogicDiagnostic(next.span, "#$keyword needs a data projection on the frozen record")
                    selected.add(projection.key)
                    value = projection.apply(value)
                }
                return selectedPlace(entry, value, selected)
            }
        }
        // The footprint of a logical observation is its mutable input set.
        // Only a direct projection preserves the identity of an array or of
        // a receiver on which the rest of the path is to be interpreted.
        val observation = terms.nominalObservation(context, receiver, segment.name)
        val indexType = if (observation != null) {
            val inputs = observation.inputs.filter { it.getter == null }
            if (inputs.isEmpty()) throw LogicDiagnostic(segment.span, "logical property '${segment.name}' has no mutable locations")
            if (last && indexed == null && selection == null) {
                val images = observation.snapshots.map { image ->
                    val owner = observation.inputs[image.path.index].field
                    SirAccessPath(parameter, fields + owner, null, projections, image.path.projections)
                }
                return inputs.map { path(fields + it.field) } + images
            }
            val direct = observation.direct
                ?: throw LogicDiagnostic(segment.span, "#$keyword needs a direct mutable projection to select a nested location")
            fields += direct.field
            receiverType = direct.type
            direct.arrayIndexType
        } else {
            val member = resolveNominalField(context, receiver, segment.name, nominalField)
                ?: throw LogicDiagnostic(segment.span, "no checked mutable field '${segment.name}' for #$keyword")
            fields += member.field
            val index = if (last && indexed != null && selection == null) nominalArraySlot(context, member.field, receiverType)?.indexType else null
            receiverType = member.type
            index
        }
        if (last && selection != null) return selectedPlace(sourceParameters.extend(null, receiverType, isGhost = true), bound(0))
        if (last && indexed != null) {
            if (indexType == null) throw LogicDiagnostic(indexed.span, "#$keyword slot needs a checked array field")
            return listOf(path(fields, checkedSelector(indexed.index, indexType)))
        }
    }
    return listOf(path(fields))
}
