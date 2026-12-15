package lymc.toolchain

import java.io.IOException
import lymc.artifact.format
import lymc.artifact.readRequiredString
import lymc.artifact.readString
import lymc.artifact.readTag
import lymc.artifact.writeString
import lymc.core.CoreBinding
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.LymTerm
import lymc.signature.NominalFieldName
import lymc.signature.ParameterField
import lymc.sir.EffectMeasure
import lymc.sir.EffectRequirement
import lymc.sir.RecordFieldBinding
import lymc.sir.SirCase
import lymc.sir.SirCleanupTransfers
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectCase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectJoin
import lymc.sir.SirEffectProofDirective
import lymc.sir.RuntimeGuardObservation
import lymc.sir.RuntimeGuardSite
import lymc.sir.RuntimeGuardCallee
import lymc.sir.EffectCallInstance
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirHeapPredicate
import lymc.sir.SirHeapAssertionProof
import lymc.sir.SirLocalStateLayout
import lymc.sir.SirLoopAccessibility
import lymc.sir.SirLoopControl
import lymc.sir.SirLoopCapture
import lymc.sir.SirLoopLayout
import lymc.sir.SirLoopRefinement
import lymc.sir.SirNormalEdge
import lymc.sir.SirPartialLoopSignature
import lymc.sir.SirSourcePoint
import lymc.sir.SirStateProjection
import lymc.sir.SirPreservedLocal
import lymc.sir.SirProofHeapInput
import lymc.sir.SirProofHeapObservation
import lymc.sir.SirValue
import lymc.sir.SirVirtualBinding
import lymc.sir.SirHeapProjection

/** Preserve the existing optional flag encoding for declarations without observed fields. */
internal fun ReplayWriter.writeObservedFields(present: Boolean, fields: List<ParameterField>) {
    writeByte((if (present) 1 else 0) + (if (fields.isEmpty()) 0 else 2))
    if (fields.isNotEmpty()) values(fields) { entryPath(it.parameter, SirHeapProjection.Field(it.field)) }
}

internal fun ReplayReader.readObservedFields(): Pair<Boolean, List<ParameterField>> {
    val flags = readUnsignedByte()
    if (flags > 3) throw java.io.IOException("invalid callable observation flags")
    return (flags and 1 != 0) to if (flags and 2 == 0) emptyList() else values {
        val path = entryPath()
        val projection = path.projection as? SirHeapProjection.Field
            ?: throw java.io.IOException("an ordinary callable observation needs a field")
        ParameterField(path.parameter, projection.field)
    }
}

internal fun ReplayWriter.sirFunction(function: SirFunction) {
    name(function.name)
    values(function.universeParameters, ::writeInt)
    values(function.parameterTypes, ::term)
    term(function.returnType)
    writeInt(function.genericParameterCount)
    writeObservedFields(function.postcondition != null, function.callSignature.observedFields)
    function.postcondition?.let(::term)
    requirements(function.callSignature.requirements)
    values(function.contextParameters, ::writeInt)
    values(function.ghostParameters, ::writeInt)
    sir(function.returned, depth = 0)
}

internal fun ReplayReader.sirFunction(isValue: Boolean = false): SirFunction {
    val name = name()
    val universes = values(::index)
    val parameters = values(::term)
    val returnType = term()
    val generics = index()
    val (hasPostcondition, fields) = readObservedFields()
    val postcondition = if (hasPostcondition) term() else null
    val requirements = requirements()
    val contextParameters = values(::index)
    val ghostParameters = values(::index)
    return SirFunction(name, universes, parameters, returnType, sir(depth = 0), generics, postcondition, requirements,
        contextParameters = contextParameters, ghostParameters = ghostParameters, observedFields = fields, isValue = isValue)
}

internal fun ReplayWriter.nominalField(field: NominalFieldName) {
    name(field.owner)
    writeString(field.spelling)
}

internal fun ReplayReader.nominalField() = NominalFieldName(name(), readRequiredString())

private enum class HeapProofInputTag { FROZEN, REACHED, SELECTED }
private enum class ProofDirectiveTag { FREEZE, ASSERT, STATIC_FACT }
private enum class HeapAssertionProofTag { SEARCH, REFLEXIVITY, EXPLICIT }

private fun ReplayWriter.proofHeapObservation(observation: SirProofHeapObservation) {
    writeInt(observation.receiver.index)
    heapProjection(observation.projection)
}

private fun ReplayReader.proofHeapObservation(): SirProofHeapObservation =
    SirProofHeapObservation(SirValue.Local(index()), heapProjection())

private fun ReplayWriter.directInput(input: SirProofHeapInput.Direct) {
    when (input) {
        is SirProofHeapInput.Frozen -> {
            writeByte(HeapProofInputTag.FROZEN.ordinal)
            writeInt(input.id)
        }
        is SirProofHeapInput.Reached -> {
            writeByte(HeapProofInputTag.REACHED.ordinal)
            proofHeapObservation(input.observation)
        }
    }
}

private fun ReplayReader.directInput(tag: HeapProofInputTag): SirProofHeapInput.Direct = when (tag) {
    HeapProofInputTag.FROZEN -> SirProofHeapInput.Frozen(index())
    HeapProofInputTag.REACHED -> SirProofHeapInput.Reached(proofHeapObservation())
    HeapProofInputTag.SELECTED -> throw IOException("a selected proof input needs a direct field")
}

private fun ReplayWriter.heapPredicate(predicate: SirHeapPredicate) {
    values(predicate.inputs) { input ->
        when (input) {
            is SirProofHeapInput.Direct -> directInput(input)
            is SirProofHeapInput.Selected -> {
                writeByte(HeapProofInputTag.SELECTED.ordinal)
                directInput(input.field)
                values(input.projections, ::name)
            }
        }
    }
    term(predicate.proposition)
}

private fun ReplayReader.heapPredicate(): SirHeapPredicate = SirHeapPredicate(values {
    when (val tag = readTag(HeapProofInputTag.entries)) {
        HeapProofInputTag.SELECTED -> SirProofHeapInput.Selected(directInput(readTag(HeapProofInputTag.entries)), values(::name))
        else -> directInput(tag)
    }
}, term())

private fun ReplayWriter.proofDirective(directive: SirEffectProofDirective) {
    when (directive) {
        is SirEffectProofDirective.Freeze -> {
            writeByte(ProofDirectiveTag.FREEZE.ordinal)
            writeInt(directive.id)
            proofHeapObservation(directive.observation)
            values(directive.images) { values(it, ::name) }
        }
        is SirEffectProofDirective.Assert -> {
            writeByte(ProofDirectiveTag.ASSERT.ordinal)
            heapPredicate(directive.predicate)
            when (val proof = directive.proof) {
                SirHeapAssertionProof.Search -> writeByte(HeapAssertionProofTag.SEARCH.ordinal)
                SirHeapAssertionProof.Reflexivity -> writeByte(HeapAssertionProofTag.REFLEXIVITY.ordinal)
                is SirHeapAssertionProof.Explicit -> {
                    writeByte(HeapAssertionProofTag.EXPLICIT.ordinal)
                    term(proof.term)
                    values(proof.premises, ::term)
                }
            }
        }
        is SirEffectProofDirective.StaticFact -> {
            writeByte(ProofDirectiveTag.STATIC_FACT.ordinal)
            term(directive.proposition)
            term(directive.proof)
        }
    }
}

private fun ReplayReader.proofDirective(): SirEffectProofDirective = when (readTag(ProofDirectiveTag.entries)) {
    ProofDirectiveTag.FREEZE -> SirEffectProofDirective.Freeze(index(), proofHeapObservation(), values { values(::name) })
    ProofDirectiveTag.ASSERT -> {
        val predicate = heapPredicate()
        val proof = when (readTag(HeapAssertionProofTag.entries)) {
            HeapAssertionProofTag.SEARCH -> SirHeapAssertionProof.Search
            HeapAssertionProofTag.REFLEXIVITY -> SirHeapAssertionProof.Reflexivity
            HeapAssertionProofTag.EXPLICIT -> SirHeapAssertionProof.Explicit(term(), values(::term))
        }
        SirEffectProofDirective.Assert(predicate, proof)
    }
    ProofDirectiveTag.STATIC_FACT -> SirEffectProofDirective.StaticFact(term(), term())
}

private enum class EffectTag {
    WRITE_FIELD, READ_FIELD, RETURN, ALLOCATE_OBJECT, BRANCH, WRITE_FIELD_VALUE, INVOKE, RAISE, HANDLE, RETURN_UNIT,
    RETURN_VALUE, EVALUATE, DECIDE, ALLOCATE_INSTANCE, READ_ARRAY_SLOT, WRITE_ARRAY_SLOT,
    MEASURED_LOOP, LOOP_BACK, LOOP_EXIT, TERMINAL_BRANCH, TERMINAL_DECIDE,
    BIND_METHOD, INVOKE_BOUND, TERMINAL_HANDLE, CLEANUP, FUNCTION_RETURN,
    STATE_BRANCH, STATE_DECIDE, STATE_RETURN, STATE_CLEANUP, STATE_FUNCTION_RETURN,
    STATE_RAISE, STATE_INVOKE, STATE_INVOKE_BOUND, STATE_CLEANUP_FAILURE,
    STATE_HANDLE, STATE_TERMINAL_HANDLE,
    STATE_CLEANUP_LOOP_EXIT,
    PENDING_LOOP_BACK, STATE_CLEANUP_LOOP_BACK,
    CLEANUP_RETURN, PARTIAL_LOOP, PARTIAL_LOOP_BACK,
    ZERO_STATE_CLEANUP_LOOP, MATCH_EXCEPTION, MATCH_EXCEPTION_WITH_FALLBACK, UPCAST_EXCEPTION,
    INVOKE_VIRTUAL, BIND_FUNCTION, INVOKE_CALLBACK, MATCH, OBSERVED_MATCH, OBSERVED_EVALUATION,
    REFINED_LOOP, FROZEN_REFINED_LOOP,
    CONCLUDED_LOOP, CERTIFIED_LOOP_EXIT, PRESERVED_CLEANUP,
    ACCESSIBLE_LOOP, CHECKED_LOOP_PROGRESS,
    CLEANUP_LOOP_PROGRESS,
    MEASURED_REFINED_LOOP, ADAPT_CALLBACK,
    READ_INDEXED_SLOT, WRITE_INDEXED_SLOT, SNAPSHOT_INDEXED,
    OBSERVED_READ_FIELD,
    ACCESSIBLE_PACKET_LOOP,
}

private fun ReplayWriter.runtimeGuard(guard: RuntimeGuardSite) {
    name(guard.callee)
    writeInt(guard.requirementIndex)
    // Keep the original absent/present bytes for pure and named calls.
    when (val target = guard.target) {
        is RuntimeGuardCallee.Pure -> writeByte(0)
        is RuntimeGuardCallee.Effect -> {
            writeByte(1)
            values(target.instance.typeArguments, ::term)
            universes(target.instance.universeArguments)
            writeBoolean(target.instance.packsValueIndices)
        }
        is RuntimeGuardCallee.Callback -> {
            writeByte(2)
            writeInt(target.handle.index)
        }
    }
}

private fun ReplayReader.runtimeGuard(): RuntimeGuardSite {
    val callee = name()
    val requirementIndex = index()
    val target = when (readUnsignedByte()) {
        0 -> RuntimeGuardCallee.Pure(callee)
        1 -> RuntimeGuardCallee.Effect(EffectCallInstance(callee, values(::term), universes(), flag()))
        2 -> RuntimeGuardCallee.Callback(SirValue.Local(index())).also {
            format(it.name == callee, "inconsistent callback guard target")
        }
        else -> throw IOException("invalid module replay guard target")
    }
    return RuntimeGuardSite(target, requirementIndex)
}

private fun ReplayWriter.loopRefinement(refinement: SirLoopRefinement, hasFrozenLayout: Boolean) {
    term(refinement.proposition)
    term(refinement.initial.term)
    if (hasFrozenLayout) values(refinement.frozen) { capture ->
        writeInt(capture.local.index)
        term(capture.type)
    }
}

private fun ReplayReader.loopRefinement(hasFrozenLayout: Boolean): SirLoopRefinement {
    val proposition = term()
    val initial = SirValue.Proof(term())
    val frozen = if (hasFrozenLayout) values { SirLoopCapture(SirValue.Local(index()), term()) } else emptyList()
    return SirLoopRefinement(proposition, initial, frozen)
}

internal fun ReplayWriter.sirEffectFunction(function: SirEffectFunction) {
    name(function.name)
    values(function.arguments.typeParameters) { parameter ->
        writeString(parameter.nameHint)
        term(parameter.type)
    }
    values(function.parameterTypes, ::term)
    term(function.returnType)
    effectParameterFlags(function.certifiedResult, function.arguments.callSignature.ghostParameters)
    values(function.arguments.requirements) { effectRequirement ->
        requirement(effectRequirement.callRequirement)
        term(effectRequirement.proposition)
    }
    values(function.arguments.callSignature.contextParameters, ::writeInt)
    values(function.universeParameters, ::writeInt)
    universes(function.arguments.parameterSorts)
    values(function.arguments.entryObservations, ::entryObservation)
    // Tags 0 and 1 retain the wire representation of an optional natural measure.
    when (val measure = function.measure) {
        null -> writeByte(0)
        is EffectMeasure.Natural -> {
            writeByte(1)
            term(measure.term)
        }
        is EffectMeasure.Relational -> {
            writeByte(2)
            writeInt(measure.parameter)
            term(measure.relation)
            term(measure.witness)
        }
    }
    values(function.declaredExceptions, ::name)
    values(function.staticCalls.sorted(), ::name)
    values(function.virtualEntryRequirements) { effectRequirement ->
        requirement(effectRequirement.callRequirement)
        term(effectRequirement.proposition)
    }
    effectBlocks(function.blocks, function.partialLoopSignatures, depth = 0)
}

private fun ReplayWriter.effectBlocks(
    blocks: List<SirEffectBlock>, partialLoopSignatures: Map<Int, SirPartialLoopSignature>, depth: Int,
) {
    format(depth <= maxSirDepth, "effectful SIR exceeds the module replay depth limit")
    fun writeRegion(region: SirEffectRegion) = effectBlocks(region.blocks, partialLoopSignatures, depth + 1)
    values(blocks) { block ->
        optional(block.replyType, ::term)
        values(block.proofDirectives, ::proofDirective)
        when (val end = block.end) {
            is SirEffectTerminator.IndexedRequest -> {
                val tag = when (end) {
                    is SirEffectTerminator.ReadIndexedSlot -> EffectTag.READ_INDEXED_SLOT
                    is SirEffectTerminator.WriteIndexedSlot -> EffectTag.WRITE_INDEXED_SLOT
                    is SirEffectTerminator.SnapshotIndexed -> EffectTag.SNAPSHOT_INDEXED
                }
                writeByte(tag.ordinal)
                writeInt(end.receiver.index)
                writeInt(end.next.target)
                if (end is SirEffectTerminator.IndexedSlotRequest) writeInt(end.index.index)
                if (end is SirEffectTerminator.WriteIndexedSlot) sir(end.value, depth = 0)
            }
            is SirEffectTerminator.ArraySlotRequest -> {
                val value = (end as? SirEffectTerminator.WriteArraySlot)?.value
                writeByte((if (value == null) EffectTag.READ_ARRAY_SLOT else EffectTag.WRITE_ARRAY_SLOT).ordinal)
                nominalField(end.field)
                writeInt(end.receiver.index)
                writeInt(end.index.index)
                writeInt(end.next.target)
                if (value != null) sir(value, depth = 0)
            }
            is SirEffectTerminator.FieldRequest -> {
                val value = (end as? SirEffectTerminator.WriteField)?.value
                val observation = (end as? SirEffectTerminator.ReadField)?.observation
                val tag = when (value) {
                    null -> if (observation == null) EffectTag.READ_FIELD else EffectTag.OBSERVED_READ_FIELD
                    is SirValue.Local -> EffectTag.WRITE_FIELD
                    else -> EffectTag.WRITE_FIELD_VALUE
                }
                writeByte(tag.ordinal)
                nominalField(end.field)
                writeInt(end.receiver.index)
                writeInt(end.next.target)
                when (value) {
                    null -> Unit
                    is SirValue.Local -> writeInt(value.index)
                    else -> sir(value, depth = 0)
                }
                observation?.let {
                    format(it.position >= 0, "invalid runtime guard observation position")
                    runtimeGuard(it.guard)
                    writeInt(it.position)
                }
            }
            is SirEffectTerminator.Return -> {
                val value = end.value
                val cleanupProof = end.cleanupProof
                if (cleanupProof != null) {
                    writeByte(EffectTag.CLEANUP_RETURN.ordinal)
                    sir(value, depth = 0)
                    writeLocalState(end.state)
                    term(cleanupProof.term)
                } else if (end.state.isNotEmpty()) {
                    writeByte(EffectTag.STATE_RETURN.ordinal)
                    sir(value, depth = 0)
                    writeLocalState(end.state)
                } else if (value is SirValue.Local) {
                    writeByte(EffectTag.RETURN.ordinal)
                    writeInt(value.index)
                } else {
                    writeByte(EffectTag.RETURN_VALUE.ordinal)
                    sir(value, depth = 0)
                }
            }
            SirEffectTerminator.ReturnUnit -> writeByte(EffectTag.RETURN_UNIT.ordinal)
            is SirEffectTerminator.FunctionReturn -> {
                val state = end.state
                val tag = if (state.isEmpty()) EffectTag.FUNCTION_RETURN else EffectTag.STATE_FUNCTION_RETURN
                writeByte(tag.ordinal)
                sir(end.value, depth = 0)
                if (state.isNotEmpty()) writeLocalState(state)
            }
            is SirEffectTerminator.AllocateObject -> {
                if (end.nominalType == LymTerm.Const(end.owner)) {
                    writeByte(EffectTag.ALLOCATE_OBJECT.ordinal)
                    name(end.owner)
                } else {
                    writeByte(EffectTag.ALLOCATE_INSTANCE.ordinal)
                    term(end.nominalType)
                }
                values(end.arguments) { sir(it, depth = 0) }
                writeInt(end.next.target)
                values(end.virtualFactories, ::name)
            }
            is SirEffectTerminator.Branch -> {
                val state = end.state
                writeByte((if (state == null) EffectTag.BRANCH else EffectTag.STATE_BRANCH).ordinal)
                sir(end.guard, depth = 0)
                term(end.joinedType)
                writeRegion(end.whenTrue)
                writeRegion(end.whenFalse)
                writeInt(end.next.target)
                state?.let(::writeJoinState)
            }
            is SirEffectTerminator.Decide -> {
                val state = end.state
                writeByte((if (state == null) EffectTag.DECIDE else EffectTag.STATE_DECIDE).ordinal)
                sir(end.decision, depth = 0)
                term(end.proposition)
                term(end.joinedType)
                writeRegion(end.whenTrue)
                writeRegion(end.whenFalse)
                writeInt(end.next.target)
                state?.let(::writeJoinState)
                optional(end.runtimeGuard, ::runtimeGuard)
            }
            is SirEffectTerminator.TerminalBranch -> {
                writeByte(EffectTag.TERMINAL_BRANCH.ordinal)
                sir(end.guard, depth = 0)
                writeRegion(end.whenTrue)
                writeRegion(end.whenFalse)
            }
            is SirEffectTerminator.TerminalDecide -> {
                writeByte(EffectTag.TERMINAL_DECIDE.ordinal)
                sir(end.decision, depth = 0)
                term(end.proposition)
                writeRegion(end.whenTrue)
                writeRegion(end.whenFalse)
            }
            is SirEffectTerminator.Loop -> {
                val control = end.control
                val tag = when (control) {
                    is SirLoopControl.Measured ->
                        if (control.refinement == null) EffectTag.MEASURED_LOOP else EffectTag.MEASURED_REFINED_LOOP
                    is SirLoopControl.Partial -> when (control.refinement?.frozen?.size) {
                        null -> EffectTag.PARTIAL_LOOP
                        0 -> EffectTag.REFINED_LOOP
                        else -> EffectTag.FROZEN_REFINED_LOOP
                    }
                }
                end.conclusion?.let {
                    writeByte(EffectTag.CONCLUDED_LOOP.ordinal)
                    term(it)
                }
                (control as? SirLoopControl.Partial)?.accessibility?.let {
                    val slot = it.carriedSlot
                    writeByte(if (slot == null) EffectTag.ACCESSIBLE_PACKET_LOOP.ordinal else EffectTag.ACCESSIBLE_LOOP.ordinal)
                    if (slot != null) writeInt(slot)
                    term(it.relation)
                    term(it.initial)
                }
                writeByte(tag.ordinal)
                values(end.carriedTypes, ::term)
                values(end.initial) { sir(it, depth = 0) }
                when (control) {
                    is SirLoopControl.Measured -> term(control.measure)
                    is SirLoopControl.Partial -> {
                        // Keep the worker-level signature inline at its loop in the replay format.
                        val signature = partialLoopSignatures.getValue(control.ordinal)
                        writeInt(control.ordinal)
                        values(signature.captures) { sir(it, depth = 0) }
                        values(signature.captureTypes, ::term)
                        term(signature.actionType)
                    }
                }
                control.refinement?.let { loopRefinement(it, hasFrozenLayout = tag != EffectTag.REFINED_LOOP) }
                writeRegion(end.iteration)
                writeInt(end.normal.target)
                optional(end.heapInvariant, ::heapPredicate)
            }
            is SirEffectTerminator.LoopBack -> {
                val progress = end.progress
                val tag = when {
                    progress != null -> EffectTag.CHECKED_LOOP_PROGRESS
                    end.proof != null -> EffectTag.LOOP_BACK
                    else -> EffectTag.PARTIAL_LOOP_BACK
                }
                writeByte(tag.ordinal)
                values(end.values) { sir(it, depth = 0) }
                if (progress != null) {
                    optional(end.proof) { term(it.term) }
                    term(progress.term)
                } else end.proof?.let { term(it.term) }
            }
            is SirEffectTerminator.PendingLoopBack -> {
                writeByte(EffectTag.PENDING_LOOP_BACK.ordinal)
                values(end.values) { sir(it, depth = 0) }
            }
            is SirEffectTerminator.LoopExit -> {
                val proof = end.proof
                writeByte((if (proof == null) EffectTag.LOOP_EXIT else EffectTag.CERTIFIED_LOOP_EXIT).ordinal)
                values(end.values) { sir(it, depth = 0) }
                if (proof != null) term(proof.term)
            }
            is SirEffectTerminator.Invoke -> {
                val state = end.failureState
                writeByte((if (state.isEmpty()) EffectTag.INVOKE else EffectTag.STATE_INVOKE).ordinal)
                name(end.target)
                values(end.arguments) { sir(it, depth = 0) }
                writeInt(end.next.target)
                if (state.isNotEmpty()) writeLocalState(state)
                writeBoolean(end.capturesFailure)
                values(end.typeArguments, ::term)
                universes(end.instance.universeArguments)
                values(end.valueIndices, ::term)
                writeBoolean(end.instance.packsValueIndices)
                optional(end.decrease, ::term)
            }
            is SirEffectTerminator.BindMethod -> {
                writeByte(EffectTag.BIND_METHOD.ordinal)
                name(end.target)
                writeInt(end.receiver.index)
                writeInt(end.next.target)
                optional(end.virtual) { binding ->
                    name(binding.slot)
                    term(binding.receiverType)
                }
            }
            is SirEffectTerminator.BindFunction -> {
                writeByte(EffectTag.BIND_FUNCTION.ordinal)
                name(end.target)
                writeInt(end.next.target)
                values(end.instance.typeArguments, ::term)
                universes(end.instance.universeArguments)
                values(end.captures) { writeInt(it.index) }
            }
            is SirEffectTerminator.AdaptCallback -> {
                writeByte(EffectTag.ADAPT_CALLBACK.ordinal)
                writeInt(end.ordinal)
                writeInt(end.source.index)
                term(end.sourceType)
                term(end.targetType)
                writeInt(end.next.target)
            }
            is SirEffectTerminator.InvokeBound -> {
                val state = end.failureState
                writeByte((if (state.isEmpty()) EffectTag.INVOKE_BOUND else EffectTag.STATE_INVOKE_BOUND).ordinal)
                name(end.target)
                writeInt(end.handle.index)
                values(end.arguments) { sir(it, depth = 0) }
                writeInt(end.next.target)
                if (state.isNotEmpty()) writeLocalState(state)
                writeBoolean(end.capturesFailure)
            }
            is SirEffectTerminator.InvokeCallback -> {
                writeByte(EffectTag.INVOKE_CALLBACK.ordinal)
                writeInt(end.handle.index)
                values(end.arguments) { sir(it, depth = 0) }
                writeInt(end.next.target)
            }
            is SirEffectTerminator.InvokeVirtual -> {
                writeByte(EffectTag.INVOKE_VIRTUAL.ordinal)
                name(end.target)
                name(end.slot)
                writeInt(end.receiver.index)
                values(end.arguments) { sir(it, depth = 0) }
                writeInt(end.next.target)
                term(end.receiverType)
            }
            is SirEffectTerminator.Evaluate -> {
                writeByte((if (end.observesResult) EffectTag.OBSERVED_EVALUATION else EffectTag.EVALUATE).ordinal)
                sir(end.value, depth = 0)
                term(end.result)
                writeInt(end.next.target)
                writeBoolean(end.logicObservation)
            }
            is SirEffectTerminator.Raise -> {
                val state = end.failureState
                writeByte((if (state.isEmpty()) EffectTag.RAISE else EffectTag.STATE_RAISE).ordinal)
                writeInt(end.value.index)
                if (state.isNotEmpty()) writeLocalState(state)
            }
            is SirEffectTerminator.Handle -> {
                val state = end.state
                writeByte((if (state == null) EffectTag.HANDLE else EffectTag.STATE_HANDLE).ordinal)
                term(end.joinedType)
                writeRegion(end.protected)
                writeRegion(end.handler)
                writeInt(end.next.target)
                state?.let(::writeJoinState)
                optional(end.caughtType, ::term)
            }
            is SirEffectTerminator.TerminalHandle -> {
                val state = end.state
                writeByte((if (state == null) EffectTag.TERMINAL_HANDLE else EffectTag.STATE_TERMINAL_HANDLE).ordinal)
                writeRegion(end.protected)
                writeRegion(end.handler)
                state?.let(::writeJoinState)
                optional(end.caughtType, ::term)
            }
            is SirEffectTerminator.MatchException -> {
                val tag = if (end.unmatchedIsHandler) EffectTag.MATCH_EXCEPTION_WITH_FALLBACK else EffectTag.MATCH_EXCEPTION
                writeByte(tag.ordinal)
                writeInt(end.subject.index)
                term(end.sourceType)
                term(end.targetType)
                writeRegion(end.matched)
                writeRegion(end.unmatched)
            }
            is SirEffectTerminator.Match -> {
                writeByte((if (end.observesSubject) EffectTag.OBSERVED_MATCH else EffectTag.MATCH).ordinal)
                writeInt(end.subject.index)
                term(end.subjectType)
                writeBoolean(end.dependentResult)
                values(end.cases) { case ->
                    name(case.constructor)
                    values(case.binders, ::term)
                    writeRegion(case.region)
                }
                optional(end.join) { join ->
                    term(join.joinedType)
                    writeInt(join.next.target)
                    optional(join.state, ::writeJoinState)
                }
            }
            is SirEffectTerminator.UpcastException -> {
                writeByte(EffectTag.UPCAST_EXCEPTION.ordinal)
                writeInt(end.subject.index)
                term(end.sourceType)
                term(end.targetType)
                writeRegion(end.body)
            }
            is SirEffectTerminator.Cleanup -> {
                val state = end.state
                val transfers = end.transfers
                val loopExit = transfers.loopExit
                val loopBack = transfers.loopBack
                if (state == null) {
                    format(transfers.outerReturn.isEmpty() && transfers.failure?.outerState.orEmpty().isEmpty() &&
                        loopExit?.outerState.orEmpty().isEmpty() && loopBack?.outerState.orEmpty().isEmpty(),
                        "cleanup without local state cannot carry a local projection")
                }
                val tag = when {
                    state == null && (loopExit != null || loopBack != null || transfers.failure != null) -> EffectTag.ZERO_STATE_CLEANUP_LOOP
                    state == null -> EffectTag.CLEANUP
                    loopBack != null -> EffectTag.STATE_CLEANUP_LOOP_BACK
                    loopExit != null -> EffectTag.STATE_CLEANUP_LOOP_EXIT
                    transfers.failure == null -> EffectTag.STATE_CLEANUP
                    else -> EffectTag.STATE_CLEANUP_FAILURE
                }
                transfers.loopBackProgress?.let {
                    format(tag == EffectTag.STATE_CLEANUP_LOOP_BACK && transfers.preserved.isNotEmpty(),
                        "cleanup progress needs a preserved back edge")
                    writeByte(EffectTag.CLEANUP_LOOP_PROGRESS.ordinal)
                    term(it.term)
                }
                if (transfers.preserved.isNotEmpty()) {
                    format(state != null, "preserved cleanup values need a local state packet")
                    writeByte(EffectTag.PRESERVED_CLEANUP.ordinal)
                    values(transfers.preserved) { entry ->
                        writeInt(entry.slot)
                        writeInt(entry.value.index)
                    }
                }
                writeByte(tag.ordinal)
                writeRegion(end.protected)
                writeRegion(end.cleanup)
                optional(end.protectedResult, ::term)
                optional(end.cleanupResult, ::term)
                optional(end.next) { writeInt(it.target) }
                if (state != null) {
                    writeJoinState(state)
                    values(transfers.outerReturn, ::writeInt)
                    if (loopExit == null && loopBack == null) {
                        transfers.failure?.let { values(it.outerState, ::writeInt) }
                    } else {
                        optional(transfers.failure) { values(it.outerState, ::writeInt) }
                        if (loopBack == null) {
                            values(checkNotNull(loopExit).outerState, ::writeInt)
                        } else {
                            optional(loopExit) { values(it.outerState, ::writeInt) }
                            values(loopBack.outerState, ::writeInt)
                        }
                    }
                } else if (tag == EffectTag.ZERO_STATE_CLEANUP_LOOP) {
                    writeBoolean(loopExit != null)
                    writeBoolean(loopBack != null)
                    writeBoolean(transfers.failure != null)
                }
            }
        }
    }
}

private fun ReplayWriter.writeJoinState(state: SirLocalStateLayout) {
    format(state.types.isNotEmpty(), "stateful join needs carried types")
    values(state.types, ::term)
}

private fun ReplayReader.readJoinState(): SirLocalStateLayout {
    val types = values(::term)
    format(types.isNotEmpty(), "stateful join needs carried types")
    return SirLocalStateLayout(types)
}

private fun ReplayWriter.writeLocalState(state: List<SirValue.Local>) = values(state) { writeInt(it.index) }

private fun ReplayReader.readLocalState(operation: String): List<SirValue.Local> = values { SirValue.Local(index()) }.also {
    format(it.isNotEmpty(), "stateful $operation needs carried values")
}

internal fun ReplayReader.sirEffectFunction(carrier: LymTerm?, coreCarrier: LymTerm?, pure: Boolean): SirEffectFunction {
    val name = name()
    val typeParameters = values { CoreBinding(readString(), term()) }
    val parameters = values(::term)
    val result = term()
    val (certifiedResult, ghosts) = effectParameterFlags()
    val requirements = values { EffectRequirement(requirement(), term()) }
    val contextParameters = values(::index)
    val universeParameters = values(::index)
    val parameterSorts = universes()
    format(parameterSorts.size == parameters.size, "invalid effect parameter sorts")
    val entryObservations = values(::entryObservation)
    val measure = when (readUnsignedByte()) {
        0 -> null
        1 -> EffectMeasure.Natural(term())
        2 -> EffectMeasure.Relational(index(), term(), term())
        else -> throw IOException("unknown recursive measure")
    }
    val declaredExceptions = values(::name)
    val staticCalls = values(::name).toSet()
    val virtualEntryRequirements = values { EffectRequirement(requirement(), term()) }
    val partialLoopSignatures = mutableMapOf<Int, SirPartialLoopSignature>()
    val blocks = effectBlocks(partialLoopSignatures, depth = 0)
    return SirEffectFunction(name, parameters, result, blocks, carrier, requirements, pure, coreCarrier,
        partialLoopSignatures = partialLoopSignatures, contextParameters = contextParameters, typeParameters = typeParameters,
        universeParameters = universeParameters, parameterSorts = parameterSorts, measure = measure,
        declaredExceptions = declaredExceptions, entryObservations = entryObservations, staticCalls = staticCalls,
        virtualEntryRequirements = virtualEntryRequirements, certifiedResult = certifiedResult, ghostParameters = ghosts)
}

private fun ReplayReader.effectBlocks(
    partialLoopSignatures: MutableMap<Int, SirPartialLoopSignature>, depth: Int,
): List<SirEffectBlock> {
    format(depth <= maxSirDepth, "effectful SIR exceeds the module replay depth limit")
    fun readRegion() = SirEffectRegion(effectBlocks(partialLoopSignatures, depth + 1))
    return values {
        val reply = optional(::term)
        val directives = values(::proofDirective)
        val tag = readTag(EffectTag.entries)
        val end = when (tag) {
            EffectTag.RETURN -> SirEffectTerminator.Return(SirValue.Local(index()))
            EffectTag.RETURN_VALUE -> SirEffectTerminator.Return(sir(depth = 0))
            EffectTag.STATE_RETURN -> SirEffectTerminator.Return(sir(depth = 0), readLocalState("return"))
            EffectTag.CLEANUP_RETURN -> SirEffectTerminator.Return(
                sir(depth = 0), values { SirValue.Local(index()) }, SirValue.Proof(term()),
            )
            EffectTag.RETURN_UNIT -> SirEffectTerminator.ReturnUnit
            EffectTag.FUNCTION_RETURN -> SirEffectTerminator.FunctionReturn(sir(depth = 0))
            EffectTag.STATE_FUNCTION_RETURN -> SirEffectTerminator.FunctionReturn(sir(depth = 0), readLocalState("return"))
            EffectTag.ALLOCATE_OBJECT, EffectTag.ALLOCATE_INSTANCE -> {
                val type = if (tag == EffectTag.ALLOCATE_OBJECT) LymTerm.Const(name()) else term()
                SirEffectTerminator.AllocateObject(
                    type, values { sir(depth = 0) }, SirNormalEdge(index()), virtualFactories = values(::name),
                )
            }
            EffectTag.BRANCH, EffectTag.STATE_BRANCH -> SirEffectTerminator.Branch(
                sir(depth = 0), term(),
                readRegion(), readRegion(),
                SirNormalEdge(index()), if (tag == EffectTag.STATE_BRANCH) readJoinState() else null,
            )
            EffectTag.DECIDE, EffectTag.STATE_DECIDE -> SirEffectTerminator.Decide(
                sir(depth = 0), term(), term(),
                readRegion(), readRegion(),
                SirNormalEdge(index()), if (tag == EffectTag.STATE_DECIDE) readJoinState() else null,
                optional(::runtimeGuard),
            )
            EffectTag.TERMINAL_BRANCH -> SirEffectTerminator.TerminalBranch(
                sir(depth = 0), readRegion(), readRegion(),
            )
            EffectTag.TERMINAL_DECIDE -> SirEffectTerminator.TerminalDecide(
                sir(depth = 0), term(), readRegion(), readRegion(),
            )
            EffectTag.MEASURED_LOOP, EffectTag.PARTIAL_LOOP, EffectTag.REFINED_LOOP, EffectTag.FROZEN_REFINED_LOOP,
            EffectTag.CONCLUDED_LOOP, EffectTag.ACCESSIBLE_LOOP, EffectTag.ACCESSIBLE_PACKET_LOOP,
            EffectTag.MEASURED_REFINED_LOOP -> {
                val conclusion = if (tag == EffectTag.CONCLUDED_LOOP) term() else null
                val loopTag = if (conclusion == null) tag else readTag(EffectTag.entries)
                val accessibility = when (loopTag) {
                    EffectTag.ACCESSIBLE_LOOP -> SirLoopAccessibility(index(), term(), term())
                    EffectTag.ACCESSIBLE_PACKET_LOOP -> SirLoopAccessibility(null, term(), term())
                    else -> null
                }
                val controlTag = if (accessibility == null) loopTag else readTag(EffectTag.entries)
                val measured = controlTag == EffectTag.MEASURED_LOOP || controlTag == EffectTag.MEASURED_REFINED_LOOP
                format(measured || controlTag == EffectTag.PARTIAL_LOOP ||
                    controlTag == EffectTag.REFINED_LOOP || controlTag == EffectTag.FROZEN_REFINED_LOOP, "unsupported loop control")
                format(accessibility == null || !measured, "accessibility needs a registered loop")
                val carried = values(::term)
                val initial = values { sir(depth = 0) }
                val control = if (measured) {
                    val measure = term()
                    val refinement = if (controlTag == EffectTag.MEASURED_REFINED_LOOP) {
                        loopRefinement(hasFrozenLayout = true)
                    } else null
                    SirLoopControl.Measured(measure, refinement)
                } else {
                    val ordinal = index()
                    format(ordinal !in partialLoopSignatures, "duplicate partial loop signature for ordinal $ordinal")
                    partialLoopSignatures[ordinal] = SirPartialLoopSignature(values { sir(depth = 0) }, values(::term), term())
                    val refinement = when (controlTag) {
                        EffectTag.REFINED_LOOP -> loopRefinement(hasFrozenLayout = false)
                        EffectTag.FROZEN_REFINED_LOOP -> loopRefinement(hasFrozenLayout = true)
                        else -> null
                    }
                    SirLoopControl.Partial(ordinal, refinement, accessibility)
                }
                SirEffectTerminator.Loop(carried, initial, control, readRegion(), SirNormalEdge(index()), conclusion,
                    heapInvariant = optional(::heapPredicate))
            }
            EffectTag.LOOP_BACK, EffectTag.PARTIAL_LOOP_BACK -> SirEffectTerminator.LoopBack(
                values { sir(depth = 0) }, if (tag == EffectTag.LOOP_BACK) SirValue.Proof(term()) else null,
            )
            EffectTag.CHECKED_LOOP_PROGRESS -> SirEffectTerminator.LoopBack(
                values { sir(depth = 0) }, optional { SirValue.Proof(term()) }, SirValue.Proof(term()),
            )
            EffectTag.PENDING_LOOP_BACK -> SirEffectTerminator.PendingLoopBack(values { sir(depth = 0) })
            EffectTag.LOOP_EXIT, EffectTag.CERTIFIED_LOOP_EXIT -> SirEffectTerminator.LoopExit(values { sir(depth = 0) },
                if (tag == EffectTag.CERTIFIED_LOOP_EXIT) SirValue.Proof(term()) else null)
            EffectTag.INVOKE, EffectTag.STATE_INVOKE -> SirEffectTerminator.Invoke(
                name(), values { sir(depth = 0) }, SirNormalEdge(index()),
                if (tag == EffectTag.STATE_INVOKE) readLocalState("exceptional edge") else emptyList(),
                flag(),
                values(::term),
                universes(),
                values(::term),
                flag(),
                optional(::term),
            )
            EffectTag.BIND_METHOD -> SirEffectTerminator.BindMethod(
                name(), SirValue.Local(index()), SirNormalEdge(index()), optional { SirVirtualBinding(name(), term()) },
            )
            EffectTag.BIND_FUNCTION -> {
                val target = name()
                val next = SirNormalEdge(index())
                val types = values(::term)
                val levels = universes()
                SirEffectTerminator.BindFunction(EffectCallInstance(target, types, levels), next, values { SirValue.Local(index()) })
            }
            EffectTag.ADAPT_CALLBACK -> SirEffectTerminator.AdaptCallback(
                ordinal = index(), source = SirValue.Local(index()), sourceType = term(), targetType = term(), next = SirNormalEdge(index()),
            )
            EffectTag.INVOKE_BOUND, EffectTag.STATE_INVOKE_BOUND -> SirEffectTerminator.InvokeBound(
                name(), SirValue.Local(index()), values { sir(depth = 0) }, SirNormalEdge(index()),
                if (tag == EffectTag.STATE_INVOKE_BOUND) readLocalState("exceptional edge") else emptyList(),
                flag(),
            )
            EffectTag.INVOKE_CALLBACK -> SirEffectTerminator.InvokeCallback(
                SirValue.Local(index()), values { sir(depth = 0) }, SirNormalEdge(index()),
            )
            EffectTag.INVOKE_VIRTUAL -> SirEffectTerminator.InvokeVirtual(
                name(), name(), SirValue.Local(index()), values { sir(depth = 0) }, SirNormalEdge(index()), term(),
            )
            EffectTag.EVALUATE, EffectTag.OBSERVED_EVALUATION -> SirEffectTerminator.Evaluate(
                sir(depth = 0), term(), SirNormalEdge(index()), observesResult = tag == EffectTag.OBSERVED_EVALUATION,
                logicObservation = flag(),
            )
            EffectTag.RAISE, EffectTag.STATE_RAISE -> SirEffectTerminator.Raise(
                SirValue.Local(index()), if (tag == EffectTag.STATE_RAISE) readLocalState("exceptional edge") else emptyList(),
            )
            EffectTag.HANDLE, EffectTag.STATE_HANDLE -> {
                val joinedType = term()
                SirEffectTerminator.Handle(
                    readRegion(), readRegion(),
                    joinedType, SirNormalEdge(index()),
                    if (tag == EffectTag.STATE_HANDLE) readJoinState() else null,
                    optional(::term),
                )
            }
            EffectTag.TERMINAL_HANDLE, EffectTag.STATE_TERMINAL_HANDLE -> SirEffectTerminator.TerminalHandle(
                readRegion(), readRegion(),
                if (tag == EffectTag.STATE_TERMINAL_HANDLE) readJoinState() else null,
                optional(::term),
            )
            EffectTag.MATCH_EXCEPTION, EffectTag.MATCH_EXCEPTION_WITH_FALLBACK -> SirEffectTerminator.MatchException(
                SirValue.Local(index()), term(), term(), readRegion(), readRegion(),
                unmatchedIsHandler = tag == EffectTag.MATCH_EXCEPTION_WITH_FALLBACK,
            )
            EffectTag.MATCH, EffectTag.OBSERVED_MATCH -> {
                val subject = SirValue.Local(index())
                val type = term()
                val dependent = flag()
                SirEffectTerminator.Match(subject, type, values { SirEffectCase(name(), values(::term), readRegion()) },
                    optional { SirEffectJoin(term(), SirNormalEdge(index()), optional(::readJoinState)) },
                    observesSubject = tag == EffectTag.OBSERVED_MATCH, dependentResult = dependent)
            }
            EffectTag.UPCAST_EXCEPTION -> SirEffectTerminator.UpcastException(
                SirValue.Local(index()), term(), term(), readRegion(),
            )
            EffectTag.CLEANUP, EffectTag.STATE_CLEANUP, EffectTag.STATE_CLEANUP_FAILURE,
            EffectTag.STATE_CLEANUP_LOOP_EXIT, EffectTag.STATE_CLEANUP_LOOP_BACK, EffectTag.ZERO_STATE_CLEANUP_LOOP,
            EffectTag.PRESERVED_CLEANUP, EffectTag.CLEANUP_LOOP_PROGRESS -> {
                val progress = if (tag == EffectTag.CLEANUP_LOOP_PROGRESS) SirValue.Proof(term()) else null
                val outerTag = if (progress != null) readTag(EffectTag.entries) else tag
                val preserved = if (outerTag == EffectTag.PRESERVED_CLEANUP) values { SirPreservedLocal(index(), SirValue.Local(index())) }
                    else emptyList()
                val kind = if (outerTag == EffectTag.PRESERVED_CLEANUP) readTag(EffectTag.entries) else outerTag
                format(progress == null || (outerTag == EffectTag.PRESERVED_CLEANUP && kind == EffectTag.STATE_CLEANUP_LOOP_BACK),
                    "cleanup progress needs a preserved back edge")
                if (outerTag == EffectTag.PRESERVED_CLEANUP) {
                    format(preserved.isNotEmpty() && (kind == EffectTag.STATE_CLEANUP || kind == EffectTag.STATE_CLEANUP_FAILURE ||
                        kind == EffectTag.STATE_CLEANUP_LOOP_EXIT || kind == EffectTag.STATE_CLEANUP_LOOP_BACK),
                        "invalid preserved cleanup packet")
                }
                val protected = readRegion()
                val cleanup = readRegion()
                val protectedResult = optional(::term)
                val cleanupResult = optional(::term)
                val next = optional { SirNormalEdge(index()) }
                when (kind) {
                    EffectTag.CLEANUP -> SirEffectTerminator.Cleanup(protected, cleanup, protectedResult, cleanupResult, next)
                    EffectTag.ZERO_STATE_CLEANUP_LOOP -> {
                        val loopExit = if (flag()) SirStateProjection(emptyList()) else null
                        val loopBack = if (flag()) SirStateProjection(emptyList()) else null
                        val failure = if (flag()) SirStateProjection(emptyList()) else null
                        format(loopExit != null || loopBack != null || failure != null, "cleanup transfer tag needs a destination")
                        val transfers = SirCleanupTransfers(failure = failure, loopExit = loopExit, loopBack = loopBack)
                        SirEffectTerminator.Cleanup(protected, cleanup, protectedResult, cleanupResult, next,
                            transfers = transfers)
                    }
                    else -> {
                        val layout = readJoinState()
                        val outerReturn = values(::index)
                        val failure = when (kind) {
                            EffectTag.STATE_CLEANUP_FAILURE -> SirStateProjection(values(::index))
                            EffectTag.STATE_CLEANUP_LOOP_EXIT, EffectTag.STATE_CLEANUP_LOOP_BACK ->
                                optional { SirStateProjection(values(::index)) }
                            else -> null
                        }
                        val loopExit = when (kind) {
                            EffectTag.STATE_CLEANUP_LOOP_EXIT -> SirStateProjection(values(::index))
                            EffectTag.STATE_CLEANUP_LOOP_BACK -> optional { SirStateProjection(values(::index)) }
                            else -> null
                        }
                        val loopBack = if (kind == EffectTag.STATE_CLEANUP_LOOP_BACK) SirStateProjection(values(::index)) else null
                        SirEffectTerminator.Cleanup(protected, cleanup, protectedResult, cleanupResult, next,
                            layout, SirCleanupTransfers(outerReturn, failure, loopExit, loopBack, preserved, progress))
                    }
                }
            }
            EffectTag.WRITE_FIELD, EffectTag.READ_FIELD, EffectTag.WRITE_FIELD_VALUE, EffectTag.OBSERVED_READ_FIELD -> {
                val field = nominalField()
                val receiver = SirValue.Local(index())
                val next = SirNormalEdge(index())
                when (tag) {
                    EffectTag.WRITE_FIELD -> SirEffectTerminator.WriteField(field, receiver, SirValue.Local(index()), next)
                    EffectTag.WRITE_FIELD_VALUE -> SirEffectTerminator.WriteField(field, receiver, sir(depth = 0), next)
                    EffectTag.OBSERVED_READ_FIELD -> SirEffectTerminator.ReadField(field, receiver, next,
                        RuntimeGuardObservation(runtimeGuard(), index()))
                    else -> SirEffectTerminator.ReadField(field, receiver, next)
                }
            }
            EffectTag.READ_ARRAY_SLOT, EffectTag.WRITE_ARRAY_SLOT -> {
                val field = nominalField()
                val receiver = SirValue.Local(index())
                val slot = SirValue.Local(index())
                val next = SirNormalEdge(index())
                if (tag == EffectTag.READ_ARRAY_SLOT) SirEffectTerminator.ReadArraySlot(field, receiver, slot, next)
                else SirEffectTerminator.WriteArraySlot(field, receiver, slot, sir(depth = 0), next)
            }
            EffectTag.READ_INDEXED_SLOT, EffectTag.WRITE_INDEXED_SLOT, EffectTag.SNAPSHOT_INDEXED -> {
                val receiver = SirValue.Local(index())
                val next = SirNormalEdge(index())
                when (tag) {
                    EffectTag.READ_INDEXED_SLOT -> SirEffectTerminator.ReadIndexedSlot(receiver, SirValue.Local(index()), next)
                    EffectTag.WRITE_INDEXED_SLOT -> SirEffectTerminator.WriteIndexedSlot(receiver, SirValue.Local(index()), sir(depth = 0), next)
                    else -> SirEffectTerminator.SnapshotIndexed(receiver, next)
                }
            }
        }
        SirEffectBlock(reply, end, directives)
    }
}

private enum class SirTag {
    LOCAL, INDEX, MATCHED, RECURSIVE, NATURAL, PROOF, TYPE, GHOST, LET,
    CONSTRUCTOR, PROJECTION, CALL, RECURSOR, LAMBDA, APPLY, MATCH, TEXT, STABLE_FIELD, NOMINAL_UPCAST, SAME_REF,
}

private fun ReplayWriter.sir(value: SirValue, depth: Int) {
    format(depth <= maxSirDepth, "SIR exceeds the module replay depth limit")
    fun child(child: SirValue) = sir(child, depth + 1)
    when (value) {
        is SirValue.Local -> {
            writeByte(SirTag.LOCAL.ordinal)
            writeInt(value.index)
        }
        is SirValue.IndexUse -> {
            writeByte(SirTag.INDEX.ordinal)
            writeInt(value.index)
            writeString(value.spelling)
            optional(value.point) { point ->
                sourcePath(point.path)
                writeInt(point.line)
                writeInt(point.column)
            }
        }
        is SirValue.MatchedValue -> {
            writeByte(SirTag.MATCHED.ordinal)
            writeInt(value.match)
        }
        is SirValue.RecursiveCall -> {
            writeByte(SirTag.RECURSIVE.ordinal)
            writeInt(value.match)
            writeInt(value.field)
            values(value.arguments, ::child)
        }
        is SirValue.Natural -> {
            writeByte(SirTag.NATURAL.ordinal)
            term(LymTerm.Literal(CoreLiteral.NatValue(value.value)))
        }
        is SirValue.Text -> {
            writeByte(SirTag.TEXT.ordinal)
            term(LymTerm.Literal(CoreLiteral.TextValue(value.value)))
        }
        is SirValue.Proof -> {
            writeByte(SirTag.PROOF.ordinal)
            term(value.term)
        }
        is SirValue.TypeValue -> {
            writeByte(SirTag.TYPE.ordinal)
            term(value.term)
        }
        is SirValue.Ghost -> {
            writeByte(SirTag.GHOST.ordinal)
            term(value.term)
        }
        is SirValue.Let -> {
            writeByte(SirTag.LET.ordinal)
            term(value.type)
            child(value.initializer)
            child(value.body)
            optional(value.loop) {
                writeInt(it.carried)
                writeBoolean(it.invariant)
                writeInt(it.guardBindings)
            }
        }
        is SirValue.Constructor -> {
            writeByte(SirTag.CONSTRUCTOR.ordinal)
            name(value.family)
            name(value.name)
            universes(value.universes)
            values(value.genericArguments, ::term)
            values(value.fields, ::child)
        }
        is SirValue.Projection -> {
            writeByte(SirTag.PROJECTION.ordinal)
            name(value.field.family)
            name(value.field.projection)
            name(value.field.accessor)
            writeBoolean(value.field.isGhost)
            universes(value.universes)
            values(value.genericArguments, ::term)
            child(value.receiver)
        }
        is SirValue.StableField -> {
            writeByte(SirTag.STABLE_FIELD.ordinal)
            child(value.receiver)
            nominalField(value.field)
        }
        is SirValue.NominalUpcast -> {
            writeByte(SirTag.NOMINAL_UPCAST.ordinal)
            child(value.receiver)
            term(value.sourceType)
            term(value.targetType)
        }
        is SirValue.SameRef -> {
            writeByte(SirTag.SAME_REF.ordinal)
            child(value.left)
            child(value.right)
        }
        is SirValue.Call -> {
            writeByte(SirTag.CALL.ordinal)
            name(value.name)
            universes(value.universes)
            values(value.genericArguments, ::term)
            values(value.arguments, ::child)
        }
        is SirValue.RecursorCall -> {
            writeByte(SirTag.RECURSOR.ordinal)
            name(value.name)
            universes(value.universes)
            values(value.arguments, ::child)
        }
        is SirValue.Lambda -> {
            writeByte(SirTag.LAMBDA.ordinal)
            values(value.binders, ::term)
            child(value.body)
        }
        is SirValue.Apply -> {
            writeByte(SirTag.APPLY.ordinal)
            child(value.function)
            values(value.arguments, ::child)
        }
        is SirValue.Match -> {
            writeByte(SirTag.MATCH.ordinal)
            name(value.family)
            universes(value.universes)
            values(value.parameters, ::term)
            values(value.indices, ::term)
            term(value.motive)
            child(value.subject)
            values(value.cases) { case ->
                name(case.constructor)
                values(case.binders, ::term)
                child(case.body)
            }
            writeBoolean(value.structuralReturn)
        }
    }
}

private fun ReplayReader.sir(depth: Int): SirValue {
    format(depth <= maxSirDepth, "SIR exceeds the module replay depth limit")
    fun child() = sir(depth + 1)
    return when (readTag(SirTag.entries)) {
        SirTag.LOCAL -> SirValue.Local(index())
        SirTag.INDEX -> SirValue.IndexUse(index(), readRequiredString(), optional { SirSourcePoint(readString(), index(), index()) })
        SirTag.MATCHED -> SirValue.MatchedValue(index())
        SirTag.RECURSIVE -> SirValue.RecursiveCall(index(), index(), values(::child))
        SirTag.NATURAL -> {
            val literal = (term() as? LymTerm.Literal)?.value as? CoreLiteral.NatValue
                ?: throw IOException("expected a SIR natural literal")
            SirValue.Natural(literal.value)
        }
        SirTag.TEXT -> {
            val literal = (term() as? LymTerm.Literal)?.value as? CoreLiteral.TextValue
                ?: throw IOException("expected a SIR text literal")
            SirValue.Text(literal.value)
        }
        SirTag.PROOF -> SirValue.Proof(term())
        SirTag.TYPE -> SirValue.TypeValue(term())
        SirTag.GHOST -> SirValue.Ghost(term())
        SirTag.LET -> SirValue.Let(term(), child(), child(), optional { SirLoopLayout(index(), flag(), index()) })
        SirTag.CONSTRUCTOR -> SirValue.Constructor(name(), name(), universes(), values(::term), values(::child))
        SirTag.PROJECTION -> SirValue.Projection(
            RecordFieldBinding(name(), name(), name(), flag()), universes(), values(::term), child(),
        )
        SirTag.STABLE_FIELD -> SirValue.StableField(child(), nominalField())
        SirTag.NOMINAL_UPCAST -> SirValue.NominalUpcast(child(), term(), term())
        SirTag.SAME_REF -> SirValue.SameRef(child(), child())
        SirTag.CALL -> SirValue.Call(name(), universes(), values(::term), values(::child))
        SirTag.RECURSOR -> SirValue.RecursorCall(name(), universes(), values(::child))
        SirTag.LAMBDA -> SirValue.Lambda(values(::term), child())
        SirTag.APPLY -> SirValue.Apply(child(), values(::child))
        SirTag.MATCH -> SirValue.Match(
            name(), universes(), values(::term), values(::term), term(), child(),
            values { SirCase(name(), values(::term), child()) }, flag(),
        )
    }
}

private fun ReplayWriter.universes(levels: List<CoreLevel>) = values(levels) { term(LymTerm.Sort(it)) }

private fun ReplayReader.universes(): List<CoreLevel> = values {
    (term() as? LymTerm.Sort)?.level ?: throw IOException("expected a SIR universe")
}

private const val maxSirDepth = 256
