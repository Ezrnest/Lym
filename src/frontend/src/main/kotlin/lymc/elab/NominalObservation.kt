package lymc.elab

import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.frontend.ast.ClassDecl
import lymc.frontend.ast.ClassFieldInitializer
import lymc.frontend.ast.Visibility
import lymc.signature.NominalFieldName
import lymc.sir.IndexedObjectOperand
import lymc.sir.NominalObservation
import lymc.sir.NominalObservationOperand
import lymc.sir.NominalParameter
import lymc.sir.NominalSnapshotOperand
import lymc.sir.NominalStorage
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapReceiver

/** The owner elaborates each definition once over typed field values. There
 * is deliberately no expression for a current heap in the resulting Core term. */
internal fun elaborateNominalObservations(
    owner: ClassDecl, parameters: List<NominalParameter>, source: LogicScope, terms: LogicTerms, kernel: LymKernel,
    indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand?, pending: Set<LName>,
): List<NominalObservation> {
    val properties = owner.members.filterIsInstance<ClassFieldInitializer>()
    if (properties.isEmpty()) return emptyList()
    val fields = parameters.indices.filter { parameters[it].storage != NominalStorage.ARGUMENT }
    val start = source.bindings.size
    val slots = fields.withIndex().associate { (index, field) -> parameters[field].spelling to start + index }
    // The full telescope is shared while checking definitions so a later
    // property can reuse an earlier one. Each stored body is compacted to
    // just the fields and actual array images on which it depends.
    val definitions = mutableMapOf<String, Pair<LymTerm, Int>>()
    val images = linkedMapOf<SirHeapReceiver.Parameter, Int>()
    val occurrences = java.util.IdentityHashMap<Any, Int>()
    val observed = LogicalHeapObservationScope(SirHeapPhase.EXIT) { expression, scope, _, _ ->
        val field = expression.member()?.takeIf { it.receiver.name()?.value == "this" }
        occurrences[expression.source]?.let(scope::valueAt)
            ?: field?.let { slots[it.name] }?.let(scope::valueAt)
            ?: field?.let { definitions[it.name] }?.let { (body, depth) -> body.weaken(scope.bindings.size - depth) }
    }
    var scope = fields.foldIndexed(source) { depth, entry, field ->
        val parameter = parameters[field]
        entry.extend(parameter.spelling, parameter.type.weaken(depth), isGhost = true)
    }.copy(heapObservation = observed)
    data class Source(val path: SirHeapReceiver.Parameter, val value: LymTerm) {
        fun project(step: LName, selected: LymTerm) =
            Source(SirHeapReceiver.Parameter(path.index, path.projections + step), selected)
    }
    fun receiver(expression: HeapObservationSyntax, shadowed: Set<String>): Source? {
        val member = expression.member()
        val field = if (member == null) expression.name()?.takeIf { it.resolution == null }?.value
            else member.name.takeIf { member.receiver.name()?.value == "this" }
        if (field != null) {
            if (member == null && field in shadowed) return null
            val alias = if (member == null) null else definitions[field]?.let { (term, depth) ->
                (term as? LymTerm.BVar)?.let { depth - it.index - 1 }
            }
            val slot = slots[field] ?: alias ?: return null
            if (slot - start !in fields.indices || parameters[fields[slot - start]].storage != NominalStorage.MUTABLE) return null
            return Source(SirHeapReceiver.Parameter(slot - start), scope.valueAt(slot))
        }
        if (member != null) {
            val origin = receiver(member.receiver, shadowed) ?: return null
            val type = kernel.whnf(scope.context, kernel.infer(scope.context, origin.value))
            val projection = terms.observationProjection(type, member) ?: return null
            return origin.project(projection.field.projection, projection.apply(origin.value))
        }
        val argument = expression.call()?.argument ?: return null
        val origin = receiver(argument, shadowed) ?: return null
        val (step, selected) = expression.logicalSelection(terms, kernel.typeQueries(), scope, SirHeapPhase.EXIT, argument, origin.value)
            ?: return null
        return origin.project(step, selected)
    }
    fun collect(expression: HeapObservationSyntax, shadowed: Set<String>) {
        val call = expression.indexedHeapRead()?.takeIf { it.index == null } ?: return
        val (path, value) = receiver(call.member.receiver, shadowed) ?: return
        val type = kernel.whnf(scope.context, kernel.infer(scope.context, value))
        val array = indexedObject(scope.context, type) ?: return
        if (terms.nominalEffectMember(call.member.name, call.member.span, type, scope.context, pending)?.indexedOperation != call.operation) return
        occurrences[expression.source] = images.getOrPut(path) {
            val slot = scope.bindings.size
            scope = scope.extend(null, array.arrayType, isGhost = true)
            slot
        }
    }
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
        property.value.visitHeapObservationSyntax(visit = ::collect)
        val expected = type.weaken(fields.size + images.size)
        val body = terms.expr(property.value, scope, expected)
        kernel.checkTerm(scope.context, body, expected)
        definitions[field.name] = body to scope.bindings.size
        val selected = images.keys.filterIndexed { index, _ -> body.usesOuterBinder(images.size - 1 - index) }
        if (property.invariant && selected.isNotEmpty()) throw LogicDiagnostic(field.span, "class invariant needs direct field inputs")
        val binders = List(fields.size + images.size) { it }
        val parents = selected.map { bound(binders.lastIndex - it.index) }
        val (kept, actual) = compactHeapObservations(start, binders, parents + body)
        val inputs = kept.takeWhile { it < fields.size }
        val snapshots = selected.map { path -> SirHeapReceiver.Parameter(inputs.indexOf(path.index), path.projections) }
        NominalObservation(field.name, field.parameter.fieldVisibility == Visibility.PRIVATE,
            inputs.map(fields::get), type, body.instantiateArguments(actual), invariant = property.invariant, snapshots = snapshots)
    }
}

/** Each reference to a property uses the receiver and field inputs at the
 * selected program point. Only the value of a local snapshot is frozen. */
internal fun NominalObservationOperand.at(
    receiver: LymTerm, added: Int, snapshot: (NominalSnapshotOperand) -> LymTerm? = { null },
    observe: (NominalFieldName) -> LymTerm?,
): LymTerm? {
    val arguments = inputs.map { input ->
        input.getter?.let { LymTerm.App(it.weaken(added), receiver) } ?: observe(input.field) ?: return null
    }
    return body.instantiateArguments(arguments + snapshots.map { snapshot(it) ?: return null }, added)
}
