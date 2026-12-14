package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.normalize
import lymc.core.outerBinders
import lymc.core.prop
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.frontend.ast.Expr
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.ValStmt
import lymc.signature.NominalFieldName
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.EffectEntryObservation
import lymc.sir.IndexedObjectOperand
import lymc.sir.IndexedOperation
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.NominalObservationOperand
import lymc.sir.NominalSnapshotOperand
import lymc.sir.SirHeapObservation
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapPredicate
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit
import lymc.sir.SirProofHeapInput
import lymc.sir.SirProofHeapObservation
import lymc.sir.SirValue

internal class LogicalHeapObservationScope(
    private val phase: SirHeapPhase,
    private val observation: (HeapObservationSyntax, LogicScope, LymTerm?, SirHeapPhase) -> LymTerm?,
) {
    fun resolve(expression: HeapObservationSyntax, scope: LogicScope, expected: LymTerm?): LymTerm? =
        observation(expression, scope, expected, phase)

    fun at(phase: SirHeapPhase) = LogicalHeapObservationScope(phase, observation)
}

internal fun elaborateHeapPost(
    expression: Expr,
    source: LogicScope,
    parameters: IntRange,
    terms: LogicTerms,
    kernel: LymKernel,
    checkedField: (LogicScope, LymTerm, String) -> NominalFieldOperand?,
    indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand?,
    indexedSlot: (CoreContext, LymTerm) -> NominalArraySlotOperand?,
    declaration: LName,
    declaredOperation: IndexedOperation?,
    pending: Set<LName>,
    exit: SirPostExit,
): SirHeapPost {
    val plan = planDeclarationHeapObservations(listOf(expression), source, parameters, terms, kernel.typeQueries(), checkedField,
        SirHeapPhase.EXIT, exitBinding = source.bindings.lastIndex, observeResult = exit == SirPostExit.RETURNED,
        indexedObject = indexedObject, indexedSlot = indexedSlot, declaration = declaration,
        declaredOperation = declaredOperation, pending = pending)
    val proposition = terms.proposition(expression, plan.scope)
    kernel.checkTerm(plan.scope.context, proposition, prop())
    val closed = plan.close(proposition)
    return SirHeapPost(closed.observations, closed.proposition, exit)
}

/** Prepare the authored scope plus the observation binders before elaborating a contract proposition. */
internal fun planDeclarationHeapObservations(
    expressions: List<Expr>,
    source: LogicScope,
    parameters: IntRange,
    terms: LogicTerms,
    kernel: CoreTypeQueries,
    checkedField: (LogicScope, LymTerm, String) -> NominalFieldOperand?,
    livePhase: SirHeapPhase,
    exitBinding: Int? = null,
    observeResult: Boolean = false,
    indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand? = { _, _ -> null },
    indexedSlot: (CoreContext, LymTerm) -> NominalArraySlotOperand? = { _, _ -> null },
    declaration: LName? = null,
    declaredOperation: IndexedOperation? = null,
    pending: Set<LName> = emptySet(),
): PlannedDeclarationHeapObservations {
    if (expressions.isEmpty()) return PlannedDeclarationHeapObservations(source, source, emptyList())
    val potentials = LinkedHashMap<Pair<SirHeapReceiver, String>, NominalFieldOperand>()
    val properties = LinkedHashMap<Pair<SirHeapReceiver, String>, NominalObservationOperand>()
    val inputs = LinkedHashMap<Pair<SirHeapReceiver, NominalFieldName>, LymTerm>()
    val arrays = LinkedHashMap<SirHeapReceiver, IndexedObjectOperand>()
    val slots = LinkedHashMap<SirHeapObservation, Int>()
    var direct = source
    fun base(receiver: SirHeapReceiver) = if (receiver is SirHeapReceiver.Observed) direct else source
    fun receiverType(reference: LymTerm, scope: LogicScope): LymTerm =
        kernel.whnf(scope.context, kernel.infer(scope.context, reference))

    data class Subject(val key: SirHeapReceiver, val term: LymTerm) {
        fun project(name: LName, value: LymTerm): Subject? {
            val path = when (key) {
                is SirHeapReceiver.Parameter -> key
                is SirHeapReceiver.Observed -> key.path
                SirHeapReceiver.Result -> return null
            }
            val next = SirHeapReceiver.Parameter(path.index, path.projections + name)
            return Subject(if (key is SirHeapReceiver.Observed) SirHeapReceiver.Observed(next) else next, value)
        }
    }
    fun receiver(
        syntax: HeapObservationSyntax, scope: LogicScope, phase: SirHeapPhase, shadowed: Set<String> = emptySet(),
    ): Subject? {
        val entry = if (exitBinding != null && "old" !in shadowed) syntax.oldArgument(terms, scope) else null
        val time = if (entry == null) phase else SirHeapPhase.ENTRY
        val subject = entry ?: syntax
        val member = subject.member()
        if (member != null) {
            if (declaration == null || exitBinding == null) return null
            val origin = receiver(member.receiver, scope, time, shadowed) ?: return null
            val (parent, value) = origin
            val field = terms.observationProjection(receiverType(value, scope), member)
            if (field != null) return origin.project(field.field.projection, field.apply(value))
            if (parent is SirHeapReceiver.Observed) return null
            val key = parent to member.name
            val identity = potentials[key]?.field ?: properties[key]?.direct?.field ?: return null
            val slot = slots[SirHeapObservation(time, parent, SirHeapProjection.Field(identity))] ?: return null
            val path = SirHeapReceiver.Parameter(slot - source.bindings.size)
            return Subject(SirHeapReceiver.Observed(path), scope.valueAt(slot))
        }
        val input = subject.call()?.argument
        if (input != null && declaration != null && exitBinding != null) {
            val origin = receiver(input, scope, time, shadowed) ?: return null
            val (step, selected) = subject.logicalSelection(terms, kernel, scope, time, input, origin.term) ?: return null
            return origin.project(step, selected)
        }
        val name = subject.name() ?: return null
        if (name.resolution != null || name.value in shadowed) return null
        val value = scope.local(name.value) ?: return null
        val position = scope.localPosition(value) ?: return null
        return when {
            position in parameters -> Subject(SirHeapReceiver.Parameter(position - parameters.first), value)
            observeResult && position == exitBinding && entry == null -> Subject(SirHeapReceiver.Result, value)
            else -> null
        }
    }

    // First bind observations on arguments and the normal result. A selected object may then depend
    // on one of those values, including the length of an array inside a record.
    fun collect(candidate: HeapObservationSyntax, shadowed: Set<String>, phase: SirHeapPhase) {
        val member = candidate.member()
        if (member != null) {
            val (receiver, reference) = receiver(member.receiver, direct, phase, shadowed) ?: return
            val key = receiver to member.name
            if (key !in potentials && key !in properties) {
                val property = terms.nominalObservation(direct.context, receiverType(reference, direct), member.name)
                if (property != null) {
                    if (property.snapshots.isNotEmpty() &&
                        (declaration == null || exitBinding == null || receiver is SirHeapReceiver.Observed)) {
                        throw LogicDiagnostic(member.span, "snapshot property '${member.name}' needs a parameter or result in an exit contract")
                    }
                    properties[key] = property
                    for (input in property.inputs) if (input.getter == null) inputs[receiver to input.field] = input.type
                } else checkedField(direct, reference, member.name)?.let {
                    potentials[key] = it
                    inputs[receiver to it.field] = it.type
                }
            }
        } else {
            val call = candidate.indexedHeapRead() ?: return
            val (receiver, reference) = receiver(call.member.receiver, direct, phase, shadowed) ?: return
            if (receiver !in arrays) {
                indexedObject(direct.context, receiverType(reference, direct))?.let { arrays[receiver] = it }
            }
        }
    }
    val phases = if (exitBinding == null) listOf(livePhase) else SirHeapPhase.entries
    var scope = source
    fun observe(receiver: SirHeapReceiver, projection: SirHeapProjection, type: LymTerm) {
        for (phase in phases) {
            if (phase == SirHeapPhase.ENTRY && (receiver == SirHeapReceiver.Result ||
                    receiver is SirHeapReceiver.Observed && slots.keys.elementAt(receiver.path.index).phase != SirHeapPhase.ENTRY)) continue
            val observation = SirHeapObservation(phase, receiver, projection)
            if (slots.putIfAbsent(observation, scope.bindings.size) == null) {
                scope = scope.extend(null, type.weaken(scope.bindings.size - base(receiver).bindings.size), isGhost = true)
            }
        }
    }
    fun selected(
        receiver: SirHeapReceiver, property: NominalObservationOperand, image: NominalSnapshotOperand, phase: SirHeapPhase,
    ): SirHeapReceiver.Observed {
        val root = property.inputs[image.path.index].field
        val slot = slots.getValue(SirHeapObservation(phase, receiver, SirHeapProjection.Field(root)))
        return SirHeapReceiver.Observed(SirHeapReceiver.Parameter(slot - source.bindings.size, image.path.projections))
    }
    fun plan() {
        expressions.forEach { expression ->
            expression.visitHeapObservationSyntax { candidate, shadowed ->
                collect(candidate, shadowed, livePhase)
                if (direct !== source) collect(candidate, shadowed, SirHeapPhase.ENTRY)
            }
        }
        for ((key, type) in inputs) observe(key.first, SirHeapProjection.Field(key.second), type)
        for ((receiver, array) in arrays) observe(receiver, SirHeapProjection.IndexedContents, array.arrayType)
        if (direct !== source) for ((key, property) in properties) {
            for (image in property.snapshots) for (phase in phases) {
                if (key.first == SirHeapReceiver.Result && phase == SirHeapPhase.ENTRY) continue
                val path = selected(key.first, property, image, phase)
                val root = direct.valueAt(source.bindings.size + path.path.index)
                val type = image.type.weaken(direct.bindings.size - source.bindings.size, 1).instantiateArguments(listOf(root))
                observe(path, SirHeapProjection.IndexedContents, type)
            }
        }
    }
    plan()
    if (declaration != null && exitBinding != null && inputs.isNotEmpty()) {
        direct = scope
        plan()
    }
    val observations = LogicalHeapObservationScope(livePhase) { ast, at, expected, phase ->
        fun value(receiver: SirHeapReceiver, projection: SirHeapProjection): LymTerm? =
            slots[SirHeapObservation(phase, receiver, projection)]?.let(at::valueAt)

        if (exitBinding != null) {
            ast.oldArgument(terms, at, recordLookup = true)?.let { old ->
                val entry = at.hideBindings(listOf(exitBinding))
                    .copy(heapObservation = checkNotNull(at.heapObservation).at(SirHeapPhase.ENTRY))
                return@LogicalHeapObservationScope old.elaborate(terms, entry, expected)
            }
        }
        ast.member()?.let { member ->
            return@LogicalHeapObservationScope receiver(member.receiver, at, phase)?.let { (receiver, reference) ->
                properties[receiver to member.name]?.let { property ->
                    property.at(reference, at.bindings.size - base(receiver).bindings.size, snapshot = { image ->
                        value(selected(receiver, property, image, phase), SirHeapProjection.IndexedContents)
                    }) { value(receiver, SirHeapProjection.Field(it)) }
                } ?: potentials[receiver to member.name]?.let { value(receiver, SirHeapProjection.Field(it.field)) }
            }
        }
        val call = ast.indexedHeapRead() ?: return@LogicalHeapObservationScope null
        val (receiver, reference) = receiver(call.member.receiver, at, phase)?.takeIf { it.key in arrays }
            ?: return@LogicalHeapObservationScope null
        val type = receiverType(reference, at)
        val self = declaredOperation?.takeIf { declaration == IndexedObjectOperand.preludeName.child(call.member.name) }
        val operation = self ?: terms.nominalEffectMember(call.member.name, call.member.span, type, at.context, pending)?.indexedOperation
        if (operation != call.operation) return@LogicalHeapObservationScope null
        val contents = value(receiver, SirHeapProjection.IndexedContents) ?: return@LogicalHeapObservationScope null
        call.index?.let { index ->
            val slot = checkNotNull(indexedSlot(at.context, type))
            val offset = index.elaborate(terms, at, slot.indexType)
            LymTerm.App(LymTerm.App(slot.readBacking, contents), offset)
        } ?: contents
    }
    return PlannedDeclarationHeapObservations(source, scope.copy(heapObservation = observations), slots.keys.toList())
}

/** Observation binders follow the source bindings in this order. */
internal class PlannedDeclarationHeapObservations(
    private val source: LogicScope, val scope: LogicScope, val observations: List<SirHeapObservation>,
) {
    private val sourceDepth = source.bindings.size
    data class Closed(val observations: List<SirHeapObservation>, val proposition: LymTerm)
    class EntryRequirements(
        val observations: List<EffectEntryObservation>, val requirements: BoundCallRequirements,
        val compactDecision: (LymTerm, Int) -> LymTerm = { decision, _ -> decision },
    )

    fun domain(observation: SirHeapObservation): LymTerm {
        val offset = observations.indexOf(observation)
        return checkNotNull(scope.bindings[sourceDepth + offset].type.withoutInnerBinders(offset))
    }

    fun close(proposition: LymTerm): Closed {
        // An address is a dependency even if the value read through it has
        // a constant type and the proposition never names that address.
        val parents = observations.mapIndexedNotNull { index, item ->
            val selected = item.receiver as? SirHeapReceiver.Observed ?: return@mapIndexedNotNull null
            if (proposition.usesOuterBinder(observations.lastIndex - index)) bound(observations.lastIndex - selected.path.index) else null
        }
        val (kept, actual) = compactHeapObservations(sourceDepth, observations, parents + proposition)
        val closed = kept.map { item ->
            val path = (item.receiver as? SirHeapReceiver.Observed)?.path ?: return@map item
            val index = kept.lastIndex - (actual[sourceDepth + path.index] as LymTerm.BVar).index
            item.copy(receiver = SirHeapReceiver.Observed(SirHeapReceiver.Parameter(index, path.projections)))
        }
        return Closed(closed, proposition.instantiateArguments(actual))
    }

    /** Retain the logical values referenced by a checked premise or its signed runtime decision. */
    fun closeEntryRequirements(elaborated: BoundCallRequirements, kernel: CoreTypeQueries): EntryRequirements {
        if (observations.isEmpty()) return EntryRequirements(emptyList(), elaborated)
        check(observations.all { it.phase == SirHeapPhase.ENTRY })
        val used = BooleanArray(observations.size)
        fun retain(term: LymTerm, depth: Int) {
            for (binder in term.outerBinders()) {
                val observation = depth - 1 - binder - sourceDepth
                if (observation in observations.indices) used[observation] = true
            }
        }
        for (clause in elaborated.clauses) {
            retain(clause.proposition, clause.precedingBinders)
            val runtime = clause.declaration.runtime ?: continue
            for (argument in runtime.decisionStaticArguments) retain(argument, clause.precedingBinders)
            for (operand in runtime.decisionArguments.filterIsInstance<RuntimeDecisionArgument.Observation>()) {
                used[operand.position] = true
            }
        }
        for (index in observations.indices.reversed()) {
            if (used[index]) retain(scope.bindings[sourceDepth + index].type, sourceDepth + index)
        }

        val positions = IntArray(observations.size) { -1 }
        val retainedBefore = IntArray(observations.size + 1)
        for (index in observations.indices) {
            if (used[index]) positions[index] = retainedBefore[index]
            retainedBefore[index + 1] = retainedBefore[index] + if (used[index]) 1 else 0
        }
        fun compact(term: LymTerm, observed: Int, proofs: Int): LymTerm {
            val retained = retainedBefore[observed]
            if (retained == observed) return term
            return term.instantiateArguments(object : AbstractList<LymTerm>() {
                override val size = sourceDepth + observed + proofs
                override fun get(index: Int): LymTerm = when (index) {
                    in 0 until sourceDepth -> bound(sourceDepth + retained + proofs - 1 - index)
                    in sourceDepth until sourceDepth + observed -> {
                        val position = positions[index - sourceDepth]
                        check(position >= 0) { "a removed heap observation is still referenced" }
                        bound(retained + proofs - 1 - position)
                    }
                    else -> bound(size - 1 - index)
                }
            })
        }

        var closed = source
        val entry = observations.mapIndexedNotNull { index, observation ->
            if (!used[index]) return@mapIndexedNotNull null
            val type = compact(scope.bindings[sourceDepth + index].type, index, proofs = 0)
            val sort = kernel.whnf(closed.context, kernel.infer(closed.context, type)) as LymTerm.Sort
            closed = closed.extend(null, type, isGhost = true)
            val receiver = observation.receiver as SirHeapReceiver.Parameter
            EffectEntryObservation(receiver.index, observation.projection, type, sort.level.normalize())
        }
        val originalFirstProof = sourceDepth + observations.size
        val removedCount = observations.size - entry.size
        fun sourceSlot(position: Int): Int = if (position >= originalFirstProof) position - removedCount else position
        val clauses = elaborated.clauses.mapIndexed { index, clause ->
            val proposition = compact(clause.proposition, observations.size, index)
            val runtime = clause.declaration.runtime?.let { decision ->
                decision.copy(
                    decisionArguments = decision.decisionArguments.map { operand ->
                        when (operand) {
                            is RuntimeDecisionArgument.Parameter -> operand.copy(position = sourceSlot(operand.position))
                            is RuntimeDecisionArgument.Observation -> operand.copy(position = positions[operand.position])
                            is RuntimeDecisionArgument.Literal -> operand
                        }
                    },
                    failure = decision.failure.copy(arguments = decision.failure.arguments.map { operand ->
                        if (operand is RuntimeRequirementArgument.Parameter) operand.copy(position = sourceSlot(operand.position))
                        else operand
                    }),
                    decisionStaticArguments = decision.decisionStaticArguments.map { compact(it, observations.size, index) },
                )
            }
            val requirement = clause.copy(declaration = clause.declaration.copy(runtime = runtime), proposition = proposition,
                precedingBinders = closed.bindings.size)
            closed = closed.extend(requirement.declaration.name, proposition).withFact(bound(0))
            requirement
        }
        return EntryRequirements(entry, BoundCallRequirements(closed, clauses)) { decision, index ->
            compact(decision, observations.size, index)
        }
    }
}

internal class EffectHeapProofElaborator(
    private val terms: LogicTerms,
    private val kernel: LymKernel,
    private val checkedField: (LogicScope, LymTerm, String) -> NominalFieldOperand?,
    private val indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand?,
    private val indexedSlot: (CoreContext, LymTerm) -> NominalArraySlotOperand?,
    private val pending: Set<LName>,
) {
    private data class Projection(
        val observation: SirProofHeapObservation, val type: LymTerm, val receiver: String, val index: HeapObservationSyntax? = null,
    )

    private data class Property(val receiver: String, val slot: SirValue.Local, val operand: NominalObservationOperand) {
        fun field(name: NominalFieldName) =
            SirProofHeapInput.Reached(SirProofHeapObservation(slot, SirHeapProjection.Field(name)))

        fun image(snapshot: NominalSnapshotOperand): SirProofHeapInput.Selected =
            SirProofHeapInput.Selected(field(operand.inputs[snapshot.path.index].field), snapshot.path.projections)
    }

    private fun property(expression: HeapObservationSyntax, scope: LogicScope, shadowed: Set<String>): Property? {
        val member = expression.member() ?: return null
        val receiver = member.receiver.name()?.takeIf { it.resolution == null && it.value !in shadowed }?.value ?: return null
        val actual = scope.local(receiver) ?: return null
        val slot = SirValue.Local(scope.localPosition(actual) ?: return null)
        val type = kernel.whnf(scope.context, kernel.infer(scope.context, actual))
        val property = terms.nominalObservation(scope.context, type, member.name) ?: return null
        return Property(receiver, slot, property)
    }

    private fun projection(expression: HeapObservationSyntax, scope: LogicScope, shadowed: Set<String> = emptySet()): Projection? {
        val call = expression.indexedHeapRead()
        val member = call?.member ?: expression.member() ?: return null
        val receiver = member.receiver.name()?.takeIf { it.resolution == null && it.value !in shadowed }?.value ?: return null
        val actual = scope.local(receiver) ?: return null
        val slot = SirValue.Local(scope.localPosition(actual) ?: return null)
        if (call == null) {
            val field = checkedField(scope, actual, member.name) ?: return null
            return Projection(SirProofHeapObservation(slot, SirHeapProjection.Field(field.field)), field.type, receiver)
        }
        val type = kernel.whnf(scope.context, kernel.infer(scope.context, actual))
        val array = indexedObject(scope.context, type) ?: return null
        if (terms.nominalEffectMember(member.name, member.span, type, scope.context, pending)?.indexedOperation != call.operation) return null
        return Projection(SirProofHeapObservation(slot, SirHeapProjection.IndexedContents), array.arrayType, receiver, call.index)
    }

    fun plan(expressions: List<Expr>, source: LogicScope): PlannedHeapProof = plan(source) { visit ->
        expressions.forEach { it.visitHeapObservationSyntax(visit = visit) }
    }

    fun planBinding(statement: ValStmt, source: LogicScope): PlannedHeapProof = plan(source) { visit ->
        statement.type?.visitHeapObservationSyntax(emptySet(), visit)
        statement.value.visitHeapObservationSyntax(visit = visit)
    }

    private fun plan(
        source: LogicScope, premises: MutableMap<String, LogicScope.ScopedHeapFact>? = null,
        scan: ((HeapObservationSyntax, Set<String>) -> Unit) -> Unit,
    ): PlannedHeapProof {
        val observed = LinkedHashMap<SirProofHeapInput, LymTerm>()
        val direct = java.util.IdentityHashMap<Any, Projection>()
        val properties = java.util.IdentityHashMap<Any, Property>()
        scan { candidate, shadowed ->
            val name = candidate.bindingName()?.takeUnless { it in shadowed }
            if (name != null && premises != null) source.heapFact(name)?.let { premises.putIfAbsent(name, it) }
            val frozen = name?.let(source::heapValue)
            if (frozen != null) {
                for ((input, type) in frozen.types) {
                    observed.putIfAbsent(input, type.weaken(source.bindings.size - frozen.depth))
                }
            } else {
                property(candidate, source, shadowed)?.let { property ->
                    properties[candidate.source] = property
                    for (input in property.operand.inputs) if (input.getter == null) {
                        observed.putIfAbsent(property.field(input.field), input.type)
                    }
                    // Store the family, not a type in this particular ordering of the inputs.
                    // A later reference can merge this snapshot with other frozen observations.
                    for (snapshot in property.operand.snapshots) {
                        val input = property.operand.inputs[snapshot.path.index]
                        observed.putIfAbsent(property.image(snapshot), LymTerm.Lam(input.type, snapshot.type))
                    }
                    return@scan
                }
                val projection = projection(candidate, source, shadowed) ?: return@scan
                direct[candidate.source] = projection
                observed.putIfAbsent(SirProofHeapInput.Reached(projection.observation), projection.type)
            }
        }
        val types = LinkedHashMap<SirProofHeapInput, LymTerm>()
        for (premise in premises?.values.orEmpty()) {
            for ((input, type) in premise.types) types.putIfAbsent(input, type.weaken(source.bindings.size - premise.depth))
        }
        observed.forEach(types::putIfAbsent)
        val inputs = types.keys.toList()
        val slots = inputs.withIndex().associate { it.value to source.bindings.size + it.index }
        val boundScope = types.entries.fold(source) { current, (input, type) ->
            val lifted = type.weaken(current.bindings.size - source.bindings.size)
            val domain = if (input is SirProofHeapInput.Selected) {
                val field = current.valueAt(slots.getValue(input.field))
                (lifted as LymTerm.Lam).body.instantiateArguments(listOf(field))
            } else lifted
            current.extend(null, domain, isGhost = true)
        }
        val observations = LogicalHeapObservationScope(SirHeapPhase.EXIT) { ast, at, _, _ ->
            val frozen = ast.name()?.let { at.heapValue(it.value) }
            if (frozen != null) {
                val lexical = List(frozen.depth) { bound(at.bindings.lastIndex - it) }
                val observed = frozen.types.keys.map { at.valueAt(slots[it] ?: return@LogicalHeapObservationScope null) }
                return@LogicalHeapObservationScope frozen.value.instantiateArguments(lexical + observed)
            }
            properties[ast.source]?.let { property ->
                val receiver = at.local(property.receiver) ?: return@LogicalHeapObservationScope null
                if (at.localPosition(receiver) != property.slot.index) return@LogicalHeapObservationScope null
                return@LogicalHeapObservationScope property.operand.at(receiver, at.bindings.size - source.bindings.size,
                    snapshot = { image -> at.valueAt(slots.getValue(property.image(image))) },
                    observe = { field -> at.valueAt(slots.getValue(property.field(field))) })
            }
            val planned = direct[ast.source] ?: return@LogicalHeapObservationScope null
            val resolved = at.local(planned.receiver)?.let(at::localPosition)
            if (resolved != planned.observation.receiver.index) return@LogicalHeapObservationScope null
            val contents = at.valueAt(slots.getValue(SirProofHeapInput.Reached(planned.observation)))
            planned.index?.let { index ->
                val receiverType = kernel.infer(at.context, at.valueAt(planned.observation.receiver.index))
                val slot = checkNotNull(indexedSlot(at.context, receiverType))
                LymTerm.App(LymTerm.App(slot.readBacking, contents), index.elaborate(terms, at, slot.indexType))
            } ?: contents
        }
        return PlannedHeapProof(source.bindings.size, boundScope.copy(heapObservation = observations), types)
    }

    fun planAssertion(statement: Expr.Check, annotation: TypeAst?, source: LogicScope): Pair<PlannedHeapProof, Map<String, LogicScope.ScopedHeapFact>> {
        val premises = LinkedHashMap<String, LogicScope.ScopedHeapFact>()
        val planned = plan(source, premises) { visit ->
            annotation?.visitHeapObservationSyntax(emptySet(), visit)
            statement.visitHeapObservationSyntax(visit = visit)
        }
        return planned to premises
    }
}

internal class PlannedHeapProof(
    private val lexicalDepth: Int, val scope: LogicScope, private val types: Map<SirProofHeapInput, LymTerm>,
) {
    private val inputs = types.keys.toList()
    val hasHeap get() = inputs.isNotEmpty()
    fun usesHeap(term: LymTerm): Boolean = inputs.indices.any { term.usesOuterBinder(it) }

    internal data class Closed(val predicate: SirHeapPredicate, val proof: LymTerm?, val premises: List<LymTerm>)

    fun domain(premise: LogicScope.ScopedHeapFact): LymTerm {
        val lexical = List(premise.depth) { bound(scope.bindings.lastIndex - it) }
        val observations = premise.predicate.inputs.map { input ->
            scope.valueAt(lexicalDepth + inputs.indexOf(input).also { check(it >= 0) })
        }
        return premise.predicate.proposition.instantiateArguments(lexical + observations)
    }

    fun captureTypes(predicate: SirHeapPredicate): Map<SirProofHeapInput, LymTerm> =
        predicate.inputs.associateWith(types::getValue)

    internal data class ClosedValue(val term: LymTerm, val type: LymTerm, val observations: Map<SirProofHeapInput, LymTerm>)

    private fun compact(terms: List<LymTerm>): Pair<List<SirProofHeapInput>, List<LymTerm>> {
        val fields = inputs.mapIndexedNotNull { index, input ->
            if (input is SirProofHeapInput.Selected && terms.any { it.usesOuterBinder(inputs.lastIndex - index) }) {
                bound(inputs.lastIndex - inputs.indexOf(input.field))
            } else null
        }
        return compactHeapObservations(lexicalDepth, inputs, fields + terms)
    }

    fun closeValue(value: LymTerm, type: LymTerm): ClosedValue {
        if (inputs.isEmpty()) return ClosedValue(value, type, emptyMap())
        // Retain observations used only by the checked type as well as those used by the value.
        val typed = if (usesHeap(type)) LymTerm.Let(type, value, bound(0)) else value
        val (kept, actual) = compact(listOf(typed))
        return ClosedValue(typed.instantiateArguments(actual), type.instantiateArguments(actual), kept.associateWith(types::getValue))
    }

    fun close(proposition: LymTerm, proof: LymTerm? = null, premises: List<LymTerm> = emptyList()): Closed {
        if (inputs.isEmpty()) return Closed(SirHeapPredicate(emptyList(), proposition), proof, premises)
        val (kept, actual) = compact(listOfNotNull(proposition, proof) + premises)
        return Closed(SirHeapPredicate(kept, proposition.instantiateArguments(actual)),
            proof?.instantiateArguments(actual), premises.map { it.instantiateArguments(actual) })
    }
}

internal fun <T> compactHeapObservations(sourceDepth: Int, inputs: List<T>, terms: List<LymTerm>): Pair<List<T>, List<LymTerm>> {
    val indices = inputs.indices.filter { position -> terms.any { it.usesOuterBinder(inputs.lastIndex - position) } }
    val positions = indices.withIndex().associate { it.value to indices.lastIndex - it.index }
    val authored = (sourceDepth - 1 downTo 0).map { bound(it + indices.size) }
    val actual = authored + inputs.indices.map { bound(positions[it] ?: 0) }
    return indices.map(inputs::get) to actual
}

internal data class IndexedHeapRead(val member: HeapObservationSyntax.Member, val index: HeapObservationSyntax?) {
    val operation: IndexedOperation get() = if (index == null) IndexedOperation.SNAPSHOT else IndexedOperation.READ
}

internal fun HeapObservationSyntax.indexedHeapRead(): IndexedHeapRead? {
    val call = call() ?: return null
    val member = call.target.member() ?: return null
    return IndexedHeapRead(member, call.argument)
}
