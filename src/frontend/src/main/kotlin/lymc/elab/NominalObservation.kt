package lymc.elab

import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.frontend.ast.ClassDecl
import lymc.frontend.ast.ClassFieldInitializer
import lymc.frontend.ast.Visibility
import lymc.signature.NominalFieldName
import lymc.sir.NominalObservation
import lymc.sir.NominalObservationOperand
import lymc.sir.NominalParameter
import lymc.sir.NominalStorage
import lymc.sir.SirHeapPhase

/** The owner elaborates each definition once over typed field values. There
 * is deliberately no expression for a current heap in the resulting Core term. */
internal fun elaborateNominalObservations(
    owner: ClassDecl, parameters: List<NominalParameter>, source: LogicScope, terms: LogicTerms, kernel: LymKernel,
): List<NominalObservation> {
    val properties = owner.members.filterIsInstance<ClassFieldInitializer>()
    if (properties.isEmpty()) return emptyList()
    val fields = parameters.indices.filter { parameters[it].storage != NominalStorage.ARGUMENT }
    val start = source.bindings.size
    val slots = fields.withIndex().associate { (index, field) -> parameters[field].spelling to start + index }
    val definitions = mutableMapOf<String, LymTerm>()
    val observed = LogicalHeapObservationScope(SirHeapPhase.EXIT) { expression, scope, _, _ ->
        val field = expression.member()?.takeIf { it.receiver.name()?.value == "this" }
        field?.let { slots[it.name] }?.let(scope::valueAt)
            ?: field?.let { definitions[it.name] }?.weaken(scope.bindings.size - start - fields.size)
    }
    val scope = fields.foldIndexed(source) { depth, entry, field ->
        val parameter = parameters[field]
        entry.extend(parameter.spelling, parameter.type.weaken(depth), isGhost = true)
    }.copy(heapObservation = observed)
    return properties.map { property ->
        val field = property.field
        if (property.invariant && (parameters.isEmpty() || parameters.any {
                !it.privateToOwner || it.storage != NominalStorage.MUTABLE
            })) {
            throw LogicDiagnostic(field.span, "a class invariant needs closed private mutable storage")
        }
        val visibility = field.visibilityIn(owner)
        if (visibility != Visibility.PRIVATE && visibility != owner.visibility) {
            throw LogicDiagnostic(field.span, "logical property '${field.name}' must be private or have the visibility of its class")
        }
        val type = terms.typeTerm(field.parameter.type, source)
        val expected = type.weaken(fields.size)
        val body = terms.expr(property.value, scope, expected)
        kernel.checkTerm(scope.context, body, expected)
        definitions[field.name] = body
        val (kept, actual) = compactHeapObservations(start, fields, listOf(body))
        NominalObservation(field.name, field.parameter.fieldVisibility == Visibility.PRIVATE,
            kept, type, body.instantiateArguments(actual), invariant = property.invariant)
    }
}

/** Each reference to a property uses the receiver and field inputs at the
 * selected program point. Only the value of a local snapshot is frozen. */
internal fun NominalObservationOperand.at(
    receiver: LymTerm, added: Int, observe: (NominalFieldName) -> LymTerm?,
): LymTerm? {
    val arguments = inputs.map { input ->
        input.getter?.let { LymTerm.App(it.weaken(added), receiver) } ?: observe(input.field) ?: return null
    }
    return body.instantiateArguments(arguments, added)
}
