package lymc.erasure

import lymc.installation.CheckedEffectArrayIndex
import lymc.installation.CheckedEffectExecutionEntry
import lymc.installation.CheckedEffectTarget
import lymc.installation.CheckedExternalEffectTarget
import lymc.installation.CheckedExecutable
import lymc.installation.RuntimeCall
import lymc.installation.RuntimeCallable
import lymc.installation.RuntimeCallTarget
import lymc.installation.PureRuntimeFunction
import lymc.installation.RuntimeNominalArgumentStorage
import lymc.installation.RuntimeNominalClassTemplate
import lymc.installation.RuntimeNominalType
import lymc.installation.nominalReferences
import lymc.installation.RuntimeValueType
import lymc.mir.CleanupLoopTransfer
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallable
import lymc.mir.MirCleanupCapture
import lymc.mir.MirCleanupResume
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirEffectBinding
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectField
import lymc.mir.MirEffectInstruction
import lymc.mir.MirEffectCase
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirErasedType
import lymc.mir.MirFunction
import lymc.mir.MirFunctionReturnTarget
import lymc.mir.MirNominalArgumentStorage
import lymc.mir.MirNominalClassTemplate
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalTemplateField
import lymc.mir.MirNominalType
import lymc.mir.MirResultType
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.mir.applicationType
import lymc.mir.arrayElementType
import lymc.mir.boundMethodType
import lymc.mir.effectOperandType
import lymc.mir.effectReply
import lymc.mir.hasEffectReply
import lymc.mir.effectUnitType
import lymc.mir.toEffectValue
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectRegionExits
import lymc.sir.isUnitConstructor
import lymc.translation.EffectMirEntryKind
import lymc.translation.applicationEntryProblem
import lymc.translation.effectDecisionTrueConstructor
import lymc.translation.effectParameterType
import lymc.mir.instantiateTypeParameters
import lymc.translation.toMirNominalInstantiations
import lymc.translation.effectResultType
import lymc.translation.hasRuntimeStorage
import lymc.translation.mirIdentity
import lymc.translation.mirParameters
import lymc.translation.toEffectData
import lymc.translation.toEffectDecisionData
import lymc.translation.toEffectResult
import lymc.translation.toMirConstructor
import lymc.translation.toMirResultType
import lymc.translation.toMirStorageType
import lymc.translation.toMirType
import lymc.translation.toMirTypeArguments

private sealed interface SourceSlot {
    data class Retained(val binding: MirEffectBinding) : SourceSlot
    data class Bound(val slot: Int, val site: SirEffectTerminator.BindMethod, val type: MirEffectType.BoundMethod) : SourceSlot
    data class VirtualBound(val binding: MirEffectBinding, val site: SirEffectTerminator.BindMethod) : SourceSlot
    data object UnitValue : SourceSlot
    data object Hidden : SourceSlot
}

/** Each logical reply retains its position even when Unit has no MIR parameter. */
private data class Join(val block: Int, val replies: List<MirEffectBinding?>, val result: MirResultType? = null) {
    val parameters: List<MirEffectBinding> get() = replies.filterNotNull()
    val types: List<MirEffectType?> get() = replies.map { it?.type }
    val state: List<MirEffectType?> get() = replies.drop(1).map { it?.type }
}
private sealed interface LoopBackTarget {
    val destination: Join

    data class Header(override val destination: Join) : LoopBackTarget
    data class Capture(override val destination: Join) : LoopBackTarget
}
private data class LoopTargets(val back: LoopBackTarget?, val exit: Join?)
private class FunctionInput(
    val index: Int, val source: CheckedEffectTarget, val sourceParameters: List<MirEffectType>,
    val result: MirResultType, val exceptionType: MirNominalType?, val publicExceptionType: MirNominalType?,
) {
    val parameters: List<MirEffectType> = sourceParameters.filter { it != MirEffectType.Erased }
}
private sealed interface ScheduledFunction {
    data class Effect(val source: CheckedEffectTarget) : ScheduledFunction
    data class Pure(val source: RuntimeCallTarget) : ScheduledFunction
}

private fun reject(source: CheckedEffectTarget, detail: String): Nothing =
    throw IllegalArgumentException("effect MIR lowering for '${source.name}': $detail")

fun lowerEffectToMir(entry: CheckedEffectExecutionEntry): MirProgram =
    lowerProgramToMir(listOf(entry), emptyList(), EffectMirEntryKind.APPLICATION)

/** A library worker relies on its callers for static evidence and handling escaping exceptions. */
fun lowerEffectLibraryToMir(entry: CheckedEffectExecutionEntry): MirProgram =
    lowerProgramToMir(listOf(entry), emptyList(), EffectMirEntryKind.LIBRARY)

/** Lower the complete closure of the published roots, sharing workers and their layouts. */
fun lowerLibraryToMir(
    entries: List<CheckedExecutable>, publicClasses: List<RuntimeNominalType> = emptyList(),
    nominalTemplates: List<RuntimeNominalClassTemplate> = emptyList(),
): MirProgram =
    lowerProgramToMir(entries.filterIsInstance<CheckedExecutable.Effect>().map { it.entry },
        entries.filterIsInstance<CheckedExecutable.Pure>().map { it.libraryFunction }, EffectMirEntryKind.LIBRARY,
        publicClasses, nominalTemplates = nominalTemplates)

internal fun lowerProgramToMir(
    effectRoots: List<CheckedEffectExecutionEntry>, pureRoots: List<PureRuntimeFunction>, kind: EffectMirEntryKind,
    publicClasses: List<RuntimeNominalType> = emptyList(),
    includeVirtualWorkers: Boolean = true,
    nominalTemplates: List<RuntimeNominalClassTemplate> = emptyList(),
): MirProgram {
    val effectIndices = mutableMapOf<String, Pair<CheckedEffectTarget, Int>>()
    val pureIndices = mutableMapOf<RuntimeCallTarget, Int>()
    val pending = ArrayDeque<ScheduledFunction>()
    val roots = mutableListOf<Int>()
    fun indexOf(source: CheckedEffectTarget): Int {
        val (installed, index) = effectIndices.getOrPut(source.name.value) {
            pending.addLast(ScheduledFunction.Effect(source))
            source to (effectIndices.size + pureIndices.size)
        }
        if (!installed.sameInstalledTarget(source)) reject(source, "conflicting installed call target '${source.name}'")
        return index
    }
    fun pureIndexOf(source: RuntimeCallTarget): Int = pureIndices.getOrPut(source) {
        pending.addLast(ScheduledFunction.Pure(source))
        effectIndices.size + pureIndices.size
    }

    for (entry in effectRoots) {
        if (kind == EffectMirEntryKind.APPLICATION) {
            entry.applicationEntryProblem()?.let { reject(entry, it) }
        }
        if (entry.sir.name.value in effectIndices) reject(entry, "duplicate entry")
        roots += indexOf(entry)
    }
    for (entry in pureRoots) {
        require(entry !in pureIndices) { "duplicate MIR entry '${entry.name}'" }
        roots += pureIndexOf(entry)
    }
    val inputs = linkedMapOf<String, FunctionInput>()
    val layouts = linkedMapOf<MirNominalType, NominalInput>()
    val virtualWorker = if (includeVirtualWorkers) ::indexOf else null

    fun layout(owner: RuntimeNominalType): MirNominalLayout {
        installRuntimeLayout(owner, layouts, virtualWorker)
        return layouts.getValue(owner.mirIdentity()).layout
    }
    publicClasses.forEach { layout(it) }
    val templates = nominalTemplates.map { template ->
        val declaration = template.declaration
        val mutable = declaration.fields.zip(declaration.mutableArguments).map { (field, slot) ->
            MirNominalTemplateField(field.spelling, slot, stable = false,
                guard = declaration.exportsOpaqueReference && slot in declaration.guardSlots.values)
        }
        val stable = declaration.stable?.fields.orEmpty().zip(declaration.stableArguments).map { (field, slot) ->
            MirNominalTemplateField(field.spelling, slot, stable = true)
        }
        val fields = (mutable + stable).sortedBy(MirNominalTemplateField::argumentSlot)
        val arguments = template.constructorStorage.mapIndexed { slot, storage ->
            when (storage) {
                is RuntimeNominalArgumentStorage.Erased -> MirNominalArgumentStorage.Erased(storage.slot)
                is RuntimeNominalArgumentStorage.Fixed -> {
                    val type = storage.type
                    type.nominalReferences().forEach { val _ = layout(it) }
                    MirNominalArgumentStorage.Fixed(requireNotNull(type.toMirStorageType()) {
                        "unsupported storage of '${declaration.name}.${fields[slot].spelling}'"
                    })
                }
            }
        }
        MirNominalClassTemplate(declaration.name.value, arguments, fields, declaration.constructor.open)
    }

    fun prepare(source: CheckedEffectTarget): FunctionInput {
        val input = inputs.getOrPut(source.name.value) {
            val parameters = source.sourceInterface.arguments.parameterTypes.indices.map { index ->
                source.effectParameterType(index) { val _ = layout(it) } ?: reject(source, "unsupported parameter ${index + 1}")
            }
            val result = source.effectResultType { val _ = layout(it) } ?: reject(source, "unsupported result layout")
            val exceptionType = if (source is CheckedEffectExecutionEntry && source.sir.errorType != null) {
                val checked = source.exceptionClass() ?: reject(source, "missing checked exception carrier")
                val carrier = layout(checked)
                if (!carrier.isException) reject(source, "unsupported exception carrier '${checked.name}'")
                carrier.nominal
            } else null
            val publicExceptionType = source.publicExceptionBound?.let { bound ->
                val checked = source.publicExceptionClass()
                if (checked == null && source.mayEscape) reject(source, "missing checked public exception carrier")
                checked?.let(::layout)?.also { carrier ->
                    if (!carrier.isException) reject(source, "unsupported public exception carrier '$bound'")
                }?.nominal
            }
            FunctionInput(indexOf(source), source, parameters, result, exceptionType, publicExceptionType)
        }
        if (!input.source.sameInstalledTarget(source)) reject(source, "conflicting installed function '${source.name}'")
        return input
    }

    val functions = buildList {
        while (pending.isNotEmpty()) {
            add(when (val next = pending.removeFirst()) {
                is ScheduledFunction.Pure -> lowerPureBody(next.source, ::pureIndexOf) { layout(it) }
                is ScheduledFunction.Effect -> {
                    val source = next.source
                    val input = prepare(source)
                    when (source) {
                        is CheckedExternalEffectTarget -> MirFunction(source.name.value, input.parameters, input.result, emptyList(),
                            exceptionType = input.publicExceptionType, mayEscape = source.mayEscape,
                            publicExceptionType = input.publicExceptionType, importedInterface = true,
                            typeBinders = source.executableTypeBinders)
                        is CheckedEffectExecutionEntry -> lowerEffectFunction(source, input, ::layout, ::prepare, ::pureIndexOf)
                    }
                }
            })
        }
    }
    return MirProgram(functions, layouts.values.map { it.layout }, roots, templates)
}

private fun lowerEffectFunction(
    source: CheckedEffectExecutionEntry, input: FunctionInput, layout: (RuntimeNominalType) -> MirNominalLayout,
    calleeOf: (CheckedEffectTarget) -> FunctionInput,
    pureIndexOf: (RuntimeCallTarget) -> Int,
): MirFunction {
    val sir = source.sir
    fun reject(detail: String): Nothing = reject(source, detail)
    val returnType = input.result
    val parameters = input.parameters.mapIndexed(::MirEffectBinding)
    val retained = parameters.iterator()
    val firstValueSlot = sir.firstValueSlot
    val entryScope = List(sir.firstBodySlot) { slot ->
        when (input.sourceParameters.getOrNull(slot - firstValueSlot)) {
            null, MirEffectType.Erased -> SourceSlot.Hidden
            else -> SourceSlot.Retained(retained.next())
        }
    }
    var nextMirSlot = parameters.size
    var nextBlock = 1
    val blocks = mutableListOf<MirEffectBlock>()

    fun newBinding(type: MirEffectType) = MirEffectBinding(nextMirSlot++, type)
    fun localBinding(value: SirValue.Local, slots: List<SourceSlot>): MirEffectBinding =
        (slots.getOrNull(value.index) as? SourceSlot.Retained)?.binding
            ?: reject("slot ${value.index} has no retained runtime value")

    fun local(value: SirValue.Local, slots: List<SourceSlot>) = MirValue.BlockLocal(localBinding(value, slots).slot)

    fun resultOf(type: RuntimeValueType?): MirResultType? = type.toEffectResult { val _ = layout(it) }

    fun operand(site: SirEffectTerminator, value: SirValue, slots: List<SourceSlot>, expected: MirEffectType): MirValue {
        if (expected is MirEffectType.BoundMethod) reject("bound method operand needs an effect invocation")
        if (expected == MirEffectType.Erased) return MirValue.ErasedOperand
        if (value is SirValue.Local) {
            if (expected == MirEffectType.Data(effectUnitType) && slots.getOrNull(value.index) == SourceSlot.UnitValue) {
                return MirValue.Constructor(effectUnitType, MirConstructor(MirBuiltinScalars.unitConstructor))
            }
            return local(value, slots)
        }
        if (value is SirValue.Projection) {
            val receiver = value.receiver as? SirValue.Local ?: reject("record projection needs a retained receiver")
            val evaluation = site as? SirEffectTerminator.Evaluate ?: reject("record projection needs an evaluation site")
            val projection = source.projectionOf(evaluation) ?: reject("no checked record projection '${value.field.projection}'")
            return MirValue.ReadField(projection.receiverType.toMirType(), projection.slot, local(receiver, slots))
        }
        if (expected is MirEffectType.Nominal) reject("nominal operand needs a local reference or checked record projection")
        val data = (expected as? MirEffectType.Data)?.type ?: reject("callable operand needs a local value or record projection")
        return when (value) {
            is SirValue.SameRef -> {
                val left = value.left as? SirValue.Local ?: reject("identity comparison needs an evaluated left operand")
                val right = value.right as? SirValue.Local ?: reject("identity comparison needs an evaluated right operand")
                MirValue.SameRef(local(left, slots), local(right, slots))
            }
            is SirValue.Natural -> MirValue.Natural(MirBuiltinScalars.naturalType, value.value)
            is SirValue.Text -> MirValue.Text(value.value)
            is SirValue.Constructor -> {
                val construction = source.constructionOf(site, value) ?: reject("no checked constructor operand '${value.name}'")
                if (resultOf(construction.type) != data) reject("constructor '${value.name}' differs from its checked data layout")
                val constructor = construction.constructor.toMirConstructor()
                val operands = construction.operands.zip(constructor.fields).map { (field, layout) ->
                    val type = layout.effectOperandType() ?: reject("unsupported constructor field type")
                    operand(site, field, slots, type)
                }
                lowerConstruction(construction.type, constructor, operands, layout = data)
            }
            else -> reject("unsupported runtime operand")
        }
    }

    fun field(site: SirEffectTerminator.FieldRequest): MirEffectField {
        val checked = source.fieldOf(site)
            ?: reject("unknown checked field '${site.field.owner}.${site.field.spelling}'")
        return layout(checked.owner).fields[checked.slot]
    }

    fun arrayOffset(index: SirValue.Local, slots: List<SourceSlot>, checked: CheckedEffectArrayIndex?): MirValue.ReadField {
        val layout = checked ?: reject("missing checked array index layout")
        val type = layout.type.toEffectData() ?: reject("unsupported checked array index layout")
        return MirValue.ReadField(type, layout.valueSlot, local(index, slots))
    }

    fun indexedArray(site: SirEffectTerminator.Request): MirDataType =
        resultOf(source.indexedArrayOf(site)) as? MirDataType ?: reject("missing checked indexed object layout")

    fun indexedContents(site: SirEffectTerminator.Request): MirDataType =
        resultOf(source.indexedContentsOf(site)) as? MirDataType ?: reject("missing checked indexed backing layout")

    fun join(types: List<MirEffectType?>, result: MirResultType? = null): Join =
        Join(nextBlock++, types.map { it?.let(::newBinding) }, result)

    fun join(result: MirResultType, state: List<MirEffectType?> = emptyList()): Join =
        join(listOf(result.effectReply()) + state, result)


    fun stateTypes(site: SirEffectTerminator, size: Int): List<MirEffectType?> = List(size) { slot ->
        val nominal = source.localStateNominalTypeOf(site, slot)
        if (nominal != null) MirEffectType.Nominal(layout(nominal).nominal) else {
            val type = resultOf(source.runtimeLocalStateTypeOf(site, slot))
                ?: reject("unsupported local state type at slot ${slot + 1}")
            type.effectReply()
        }
    }

    fun join(site: SirEffectTerminator.Conditional): Join {
        val result = resultOf(source.runtimeReplyTypeOf(site)) ?: reject("region needs a supported normal reply")
        return join(result, stateTypes(site, site.state?.types.orEmpty().size))
    }

    fun sourceSlots(replies: List<MirEffectBinding?>): List<SourceSlot> =
        // A retained constructor payload (e.g. Result.ok(Unit)) occupies an
        // incoming slot. Once unpacked it has the same unique value as an erased reply.
        replies.map {
            if (it == null || it.type == MirEffectType.Data(effectUnitType)) SourceSlot.UnitValue else SourceSlot.Retained(it)
        }

    fun lowerRegion(
        region: List<SirEffectBlock>, first: Int, initialParameters: List<MirEffectBinding>,
        captures: List<SourceSlot>, exit: Join?, handler: Join?, loop: LoopTargets? = null,
        allowWorkerCompletion: Boolean = true, functionReturn: MirFunctionReturnTarget = MirFunctionReturnTarget.Direct,
    ) {
        val slots = captures.toMutableList()
        var id = first
        var blockParameters = initialParameters
        val instructions = mutableListOf<MirEffectInstruction>()

        fun finish(end: MirEffectTerminator) {
            blocks += MirEffectBlock(id, blockParameters, instructions, end)
            instructions.clear()
        }
        fun resume(merge: Join) {
            id = merge.block
            blockParameters = merge.parameters
            slots += sourceSlots(merge.replies)
        }
        fun resultExit(
            site: SirEffectTerminator, value: SirValue?, target: Int?, resultType: MirResultType,
            state: List<MirValue.BlockLocal> = emptyList(),
        ): MirEffectTerminator {
            val type = resultType.effectReply()
            val result = if (type == null) {
                if (resultType != MirErasedType && value != null && !value.isUnitConstructor() &&
                    (value !is SirValue.Local || slots.getOrNull(value.index) != SourceSlot.UnitValue)) {
                    reject("Unit exit needs an erased Unit value")
                }
                null
            } else {
                operand(site, value ?: reject("normal exit needs a retained result"), slots, type)
            }
            if (target != null) return MirEffectTerminator.Jump(target, listOfNotNull(result) + state)
            return if (result == null) MirEffectTerminator.ReturnUnit else MirEffectTerminator.Return(result)
        }

        fun stateOperands(values: List<SirValue.Local>, types: List<MirEffectType?>): List<MirValue.BlockLocal> {
            if (values.size != types.size) reject("control exit changes the local state arity")
            return values.zip(types).mapNotNull { (value, type) ->
                if (type != null) local(value, slots) else {
                    if (slots.getOrNull(value.index) != SourceSlot.UnitValue) reject("local state needs an erased Unit value")
                    null
                }
            }
        }

        fun exceptionalEdge(carrier: MirNominalType?, state: List<SirValue.Local>): MirEffectEdge? {
            val target = handler?.takeIf { carrier != null }
            val arguments = stateOperands(state, target?.state.orEmpty())
            return target?.let { MirEffectEdge(it.block, arguments) }
        }

        fun evaluate(value: MirValue, result: MirResultType): MirEffectBinding? {
            val target = if (!result.hasEffectReply()) null else {
                newBinding(result.effectReply() ?: reject("unsupported evaluation result type"))
            }
            instructions += if (target == null) MirEffectInstruction.Evaluate(value) else MirEffectInstruction.Bind(target, value)
            return target
        }

        fun lowerPureCall(site: SirEffectTerminator, call: RuntimeCall): MirEffectBinding? {
            val value = call.lowerCall(pureIndexOf, { val _ = layout(it) }) { argument, parameter ->
                val type = parameter.toMirResultType().effectOperandType() ?: reject("unsupported pure call parameter type")
                operand(site, argument, slots, type)
            }
            return evaluate(value, call.resultType.toMirResultType())
        }

        fun lowerApplication(
            site: SirEffectTerminator, function: SirValue.Local, operands: List<SirValue>, callable: RuntimeCallable, steps: Int,
        ): MirEffectBinding? {
            callable.nominalReferences().forEach { val _ = layout(it) }
            val type = callable.toMirType()
            val (parameters, result) = type.applicationType(steps)
            if (operands.size != parameters.size) reject("application arguments differ from the installed signature")
            val arguments = operands.zip(parameters).map { (argument, parameter) ->
                operand(site, argument, slots, parameter.effectOperandType() ?: reject("unsupported application parameter type"))
            }
            return evaluate(MirValue.Invoke(type, steps, local(function, slots), arguments), result)
        }

        fun loopEdge(site: SirEffectTerminator, target: Join, values: List<SirValue>): MirEffectEdge {
            val types = target.types
            if (values.size != types.size) reject("loop transfer changes the carried arity")
            val arguments = values.zip(types).mapNotNull { (value, type) ->
                if (type != null) operand(site, value, slots, type) else {
                    if (!value.isUnitConstructor() &&
                        (value !is SirValue.Local || slots.getOrNull(value.index) != SourceSlot.UnitValue)) {
                        reject("loop transfer needs an erased Unit value")
                    }
                    null
                }
            }
            return MirEffectEdge(target.block, arguments)
        }

        fun lowerSelection(end: SirEffectTerminator.Selection) {
            val guard = if (end.proposition == null) {
                operand(end, end.subject, slots, MirEffectType.Data(MirBuiltinScalars.booleanType))
            } else {
                val type = source.decisionDataTypeOf(end).toEffectDecisionData()
                    ?: reject("unsupported checked decision data layout")
                val decision = when (val value = end.subject) {
                    is SirValue.Local -> local(value, slots)
                    is SirValue.Call -> {
                        val call = source.pureCallOf(end) ?: reject("no checked decision call '${value.name}'")
                        val target = lowerPureCall(end, call) ?: reject("decision call must have a runtime reply")
                        if (target.type != MirEffectType.Data(type)) reject("decision call changes the checked decision layout")
                        MirValue.BlockLocal(target.slot)
                    }
                    else -> reject("unsupported checked decision operand")
                }
                MirValue.IsVariant(type, decision, effectDecisionTrueConstructor)
            }
            val armCaptures = if (end.proposition == null) slots else slots + SourceSlot.Hidden
            val whenTrue = nextBlock++
            val whenFalse = nextBlock++
            val merge = (end as? SirEffectTerminator.Conditional)?.let(::join)
            finish(MirEffectTerminator.Branch(guard, whenTrue, whenFalse, merge?.block))
            lowerRegion(end.whenTrue.blocks, whenTrue, emptyList(), armCaptures, merge ?: exit, handler, loop,
                allowWorkerCompletion, functionReturn)
            lowerRegion(end.whenFalse.blocks, whenFalse, emptyList(), armCaptures, merge ?: exit, handler, loop,
                allowWorkerCompletion, functionReturn)
            if (merge != null) resume(merge)
        }

        for ((index, block) in region.withIndex()) when (val end = block.end) {
            is SirEffectTerminator.AllocateObject -> {
                val target = if (source.indexedArrayOf(end) != null) {
                    val initial = end.arguments.singleOrNull() as? SirValue.Local
                        ?: reject("indexed allocation needs one evaluated backing array")
                    newBinding(MirEffectType.Data(indexedArray(end))).also {
                        instructions += MirEffectInstruction.AllocateIndexed(it, local(initial, slots), indexedContents(end))
                    }
                } else {
                    val allocation = source.allocationOf(end) ?: reject("unknown checked allocation '${end.owner}'")
                    if (!allocation.hasRuntimeStorage()) reject("unsupported checked allocation '${end.owner}'")
                    val layout = layout(allocation)
                    if (end.arguments.size != layout.constructorParameters.size) reject("allocation arguments differ from the checked layout")
                    val arguments = end.arguments.zip(layout.constructorParameters).map { (argument, type) ->
                        operand(end, argument, slots, type)
                    }
                    newBinding(MirEffectType.Nominal(layout.nominal)).also {
                        instructions += MirEffectInstruction.Allocate(it, layout.nominal, arguments)
                    }
                }
                slots += SourceSlot.Hidden // Only the issued source reference is retained.
                slots += SourceSlot.Retained(target)
            }
            is SirEffectTerminator.WriteField -> {
                val field = field(end)
                instructions += MirEffectInstruction.Write(field, local(end.receiver, slots), operand(end, end.value, slots, field.type))
                slots += SourceSlot.UnitValue
            }
            is SirEffectTerminator.ReadField -> {
                val field = field(end)
                val target = newBinding(field.type)
                instructions += MirEffectInstruction.Read(target, field, local(end.receiver, slots))
                slots += SourceSlot.Retained(target)
            }
            is SirEffectTerminator.ArraySlotRequest -> {
                val field = field(end)
                val index = arrayOffset(end.index, slots, source.arrayIndexOf(end))
                val element = field.arrayElementType()
                    ?: reject("unsupported installed array field type")
                val receiver = local(end.receiver, slots)
                when (end) {
                    is SirEffectTerminator.ReadArraySlot -> {
                        val target = newBinding(element)
                        instructions += MirEffectInstruction.ReadArrayField(target, field, receiver, index)
                        slots += SourceSlot.Retained(target)
                    }
                    is SirEffectTerminator.WriteArraySlot -> {
                        val replacement = operand(end, end.value, slots, element)
                        instructions += MirEffectInstruction.UpdateArrayField(field, receiver, index, replacement)
                        slots += SourceSlot.UnitValue
                    }
                }
            }
            is SirEffectTerminator.IndexedSlotRequest -> {
                val array = indexedArray(end)
                val element = array.array?.element?.effectOperandType() ?: reject("unsupported indexed element")
                val receiver = local(end.receiver, slots)
                val offset = arrayOffset(end.index, slots, source.indexedIndexOf(end))
                when (end) {
                    is SirEffectTerminator.ReadIndexedSlot -> {
                        val target = newBinding(element)
                        instructions += MirEffectInstruction.ReadIndexed(target, receiver, offset, array)
                        slots += SourceSlot.Retained(target)
                    }
                    is SirEffectTerminator.WriteIndexedSlot -> {
                        instructions += MirEffectInstruction.WriteIndexed(receiver, offset, operand(end, end.value, slots, element), array)
                        slots += SourceSlot.UnitValue
                    }
                }
            }
            is SirEffectTerminator.SnapshotIndexed -> {
                val target = newBinding(MirEffectType.Data(indexedContents(end)))
                instructions += MirEffectInstruction.SnapshotIndexed(target, local(end.receiver, slots), indexedArray(end))
                slots += SourceSlot.Retained(target)
            }
            is SirEffectTerminator.Invocation -> {
                val virtual = source.virtualInvocationOf(end)
                if (virtual != null) {
                    if (end.capturesFailure || end.failureState.isNotEmpty()) reject("virtual invocation has an exceptional exit")
                    val receiverType = layout(virtual.receiverType).nominal
                    val receiver = when (end) {
                        is SirEffectTerminator.InvokeVirtual -> {
                            if (virtual.binding != null) reject("virtual invocation changes the direct receiver")
                            localBinding(virtual.receiver, slots)
                        }
                        is SirEffectTerminator.InvokeBound -> {
                            val captured = slots.getOrNull(end.handle.index) as? SourceSlot.VirtualBound
                                ?: reject("virtual invocation needs a retained bound receiver")
                            if (captured.site !== virtual.binding) reject("virtual invocation changes the bound instance")
                            captured.binding
                        }
                        is SirEffectTerminator.Invoke -> reject("direct call cannot use a virtual slot")
                    }
                    if (receiver.type != MirEffectType.Nominal(receiverType)) reject("virtual invocation changes the receiver layout")
                    val parameters = virtual.signature.mirParameters({
                        layout(it)
                        Unit
                    }, ::reject)
                    val result = resultOf(virtual.runtimeReturnType()) ?: reject("unsupported virtual result '${end.target}'")
                    if (end.arguments.size != parameters.size) reject("virtual call to '${end.target}' differs from its slot signature")
                    val arguments = end.arguments.zip(parameters).map { (value, type) -> operand(end, value, slots, type) }
                    val target = result.effectReply()?.let(::newBinding)
                    instructions += MirEffectInstruction.InvokeVirtual(target, virtual.slot.value, receiverType,
                        MirValue.BlockLocal(receiver.slot), arguments)
                    slots += target?.let { SourceSlot.Retained(it) } ?: SourceSlot.UnitValue
                    continue
                }
                if (end is SirEffectTerminator.InvokeVirtual) reject("no installed virtual invocation '${end.target}'")
                val boundSite = end as? SirEffectTerminator.InvokeBound
                val invocation = source.invocationOf(end) ?: reject("no installed invocation '${end.target}'")
                val callee = calleeOf(invocation.target)
                val handle = boundSite?.let { site ->
                    val bound = slots.getOrNull(site.handle.index) as? SourceSlot.Bound
                        ?: reject("invocation needs a retained bound method")
                    if (bound.site !== invocation.binding || bound.type.function != callee.index) {
                        reject("invocation changes the bound instance")
                    }
                    bound
                }
                val typeArguments = invocation.typeArguments.toMirTypeArguments { layout(it) }
                val instances = invocation.nominalInstantiations.toMirNominalInstantiations { layout(it) }
                val parameters = callee.sourceParameters.drop(invocation.receiverOffset)
                if (end.arguments.size != parameters.size) reject("call to '${end.target}' differs from the installed signature")
                val arguments = end.arguments.zip(parameters).mapNotNull { (value, parameter) ->
                    if (parameter == MirEffectType.Erased) return@mapNotNull null
                    val type = parameter.instantiateTypeParameters(typeArguments, instances)
                        ?: reject("unsupported instantiated parameter of '${end.target}'")
                    operand(end, value, slots, type)
                }
                val result = callee.result.instantiateTypeParameters(typeArguments, instances)
                val target = result.effectReply()?.let(::newBinding)
                val declared = invocation.exception?.let { layout(it).nominal }
                val actual = (if (callee.source is CheckedExternalEffectTarget) callee.publicExceptionType else callee.exceptionType)
                    .takeIf { callee.source.mayEscape }
                val publicException = declared.takeUnless { it == actual }
                val exceptional = declared?.let { exceptionalEdge(it, end.failureState) }
                instructions += if (handle == null) MirEffectInstruction.Call(target, callee.index, arguments, exceptional, publicException,
                    typeArguments, instances)
                else MirEffectInstruction.InvokeBound(target, handle.type, MirValue.BlockLocal(handle.slot), arguments,
                    exceptional, publicException)
                slots += target?.let { SourceSlot.Retained(it) } ?: SourceSlot.UnitValue
            }
            is SirEffectTerminator.BindFunction -> {
                val checked = source.callbackBindingOf(end) ?: reject("no installed callback binding '${end.target}'")
                val callee = calleeOf(checked.target)
                checked.type.nominalReferences().forEach { val _ = layout(it) }
                val type = checked.type.toMirType().toEffectValue() ?: reject("unsupported callback signature '${end.target}'")
                val target = newBinding(type)
                val typeArguments = checked.typeArguments.toMirTypeArguments { val _ = layout(it) }
                instructions += MirEffectInstruction.BindCallable(target, callee.index, typeArguments,
                    checked.retainedCaptures.map { local(end.captures[it], slots) })
                slots += SourceSlot.Retained(target)
            }
            is SirEffectTerminator.AdaptCallback -> {
                val type = resultOf(source.runtimeReplyTypeOf(end)) as? MirCallable
                    ?: reject("no checked callback adaptation")
                val actual = localBinding(end.source, slots)
                if (actual.type != MirEffectType.Callable(type)) reject("callback adaptation changes its runtime type")
                slots += SourceSlot.Retained(actual)
            }
            is SirEffectTerminator.InvokeCallback -> {
                val checked = source.callbackInvocationOf(end) ?: reject("no checked callback invocation")
                val reply = lowerApplication(end, end.handle, checked.arguments, checked.callable, checked.steps)
                slots += reply?.let { SourceSlot.Retained(it) } ?: SourceSlot.UnitValue
            }
            is SirEffectTerminator.BindMethod -> {
                if (end.virtual != null) {
                    val virtual = source.virtualBindingOf(end) ?: reject("no installed virtual binding '${end.target}'")
                    val receiver = localBinding(virtual.receiver, slots)
                    val type = MirEffectType.Nominal(layout(virtual.receiverType).nominal)
                    if (receiver.type != type) reject("virtual binding changes the receiver layout")
                    val target = newBinding(type)
                    instructions += MirEffectInstruction.Bind(target, MirValue.BlockLocal(receiver.slot))
                    slots += SourceSlot.VirtualBound(target, end)
                    continue
                }
                val bound = source.boundMethodOf(end) ?: reject("no installed method binding '${end.target}'")
                if (bound.site !== end) reject("changed installed bound method site")
                val callee = calleeOf(bound.target)
                val type = boundMethodType(callee.index, callee.parameters.firstOrNull())
                    ?: reject("bound method '${end.target}' needs a nominal receiver")
                val target = newBinding(type)
                instructions += MirEffectInstruction.BindMethod(target, callee.index, local(end.receiver, slots))
                slots += SourceSlot.Bound(target.slot, bound.site, type)
            }
            is SirEffectTerminator.Evaluate -> {
                if (!source.retainsEvaluation(end)) {
                    slots += SourceSlot.Hidden
                    if (end.observesResult) slots += SourceSlot.Hidden
                    continue
                }
                slots += when (val value = end.value) {
                    is SirValue.Call -> {
                        val call = source.pureCallOf(end) ?: reject("no checked pure call '${value.name}'")
                        lowerPureCall(end, call)?.let { SourceSlot.Retained(it) } ?: SourceSlot.UnitValue
                    }
                    is SirValue.Lambda -> {
                        val factory = source.lambdaOf(end) ?: reject("no checked lambda evaluation")
                        val closure = checkNotNull(lowerPureCall(end, factory)) { "lambda must have a runtime reply" }
                        SourceSlot.Retained(closure)
                    }
                    is SirValue.Apply -> {
                        val application = source.applicationOf(end) ?: reject("no checked callable application")
                        val handle = value.function as? SirValue.Local ?: reject("application needs a local callable")
                        lowerApplication(end, handle, application.arguments, application.callable, application.steps)
                            ?.let { SourceSlot.Retained(it) } ?: SourceSlot.UnitValue
                    }
                    is SirValue.StableField -> {
                        val read = source.stableFieldOf(end) ?: reject("no checked stable field read '${value.field.spelling}'")
                        val _ = layout(read.owner)
                        val owner = layout(read.storageOwner)
                        val field = owner.stableFieldType(read.storageSlot)
                            ?: reject("unsupported stable field slot '${value.field.spelling}'")
                        val receiver = value.receiver as? SirValue.Local ?: reject("stable field needs a retained receiver")
                        val target = newBinding(field)
                        instructions += MirEffectInstruction.Bind(target,
                            MirValue.ReadStableField(owner.nominal, read.storageSlot, local(receiver, slots)))
                        SourceSlot.Retained(target)
                    }
                    is SirValue.NominalUpcast -> {
                        val checked = source.nominalUpcastOf(end) ?: reject("no checked nominal upcast")
                        val from = layout(checked.source).nominal
                        val to = checked.target.mirIdentity()
                        val receiver = checked.receiver as? SirValue.Local ?: reject("nominal upcast needs a retained receiver")
                        val binding = newBinding(MirEffectType.Nominal(to))
                        instructions += MirEffectInstruction.Bind(binding, MirValue.NominalUpcast(from, to, local(receiver, slots)))
                        SourceSlot.Retained(binding)
                    }
                    else -> {
                        val result = resultOf(source.runtimeReplyTypeOf(end))
                            ?: reject("evaluation at block $index has no runtime layout for ${when (value) {
                                is SirValue.Constructor -> "constructor '${value.name}'"
                                is SirValue.Projection -> "projection '${value.field.projection}'"
                                is SirValue.Local -> "local ${value.index}"
                                else -> value::class.simpleName
                            }}")
                        val type = result.effectReply()
                        if (type == null) SourceSlot.UnitValue else {
                            val target = newBinding(type)
                            instructions += MirEffectInstruction.Bind(target, operand(end, value, slots, type))
                            SourceSlot.Retained(target)
                        }
                    }
                }
                if (end.observesResult) slots += SourceSlot.Hidden
            }
            is SirEffectTerminator.Selection -> {
                lowerSelection(end)
                if (end !is SirEffectTerminator.Conditional) {
                    if (index != region.lastIndex) reject("terminal selection has unreachable operations")
                    return
                }
            }
            is SirEffectTerminator.Match -> {
                val checked = source.matchOf(end) ?: reject("no installed constructor match")
                val type = resultOf(checked.type) as? MirDataType ?: reject("unsupported constructor match layout")
                val entries = checked.cases.map { case ->
                    join(case.fields.map { field ->
                        field.type.toMirResultType().effectOperandType() ?: reject("unsupported constructor match field")
                    })
                }
                val merge = end.join?.let {
                    val result = resultOf(source.runtimeReplyTypeOf(end)) ?: reject("match needs a supported normal reply")
                    join(result, stateTypes(end, it.state?.types.orEmpty().size))
                }
                val cases = checked.cases.zip(entries).map { (case, entry) -> MirEffectCase(case.name.value, entry.block) }
                finish(MirEffectTerminator.Match(type, local(end.subject, slots), cases, merge?.block, checked.excluded.map { it.value }))
                for ((index, case) in end.cases.withIndex()) {
                    val entry = entries[index]
                    val retained = checked.cases[index].fields.map { it.sourceIndex }.zip(sourceSlots(entry.replies)).toMap()
                    val fields = case.binders.indices.map { retained[it] ?: SourceSlot.Hidden }
                    val caseSlots = slots + if (end.observesSubject) fields + SourceSlot.Hidden else fields
                    lowerRegion(case.region.blocks, entry.block, entry.parameters, caseSlots,
                        merge ?: exit, handler, loop, allowWorkerCompletion, functionReturn)
                }
                if (merge == null) {
                    if (index != region.lastIndex) reject("terminal match has unreachable operations")
                    return
                }
                resume(merge)
            }
            is SirEffectTerminator.Loop -> {
                val carried = end.carriedTypes.indices.map { slot ->
                    val nominal = source.localStateNominalTypeOf(end, slot)
                    if (nominal != null) MirEffectType.Nominal(layout(nominal).nominal)
                    else resultOf(source.runtimeLocalStateTypeOf(end, slot))?.effectOperandType()
                        ?: reject("unsupported loop state type at slot ${slot + 1}")
                }
                val header = join(carried)
                val after = join(carried)
                finish(MirEffectTerminator.Loop(loopEdge(end, header, end.initial), after.block))
                val iteration = slots + sourceSlots(header.replies)
                val refined = end.control.refinement != null
                lowerRegion(end.iteration.blocks, header.block, header.parameters, if (refined) iteration + SourceSlot.Hidden else iteration,
                    null, handler, LoopTargets(LoopBackTarget.Header(header), after), allowWorkerCompletion, functionReturn)
                resume(after)
                if (end.conclusion != null) slots += SourceSlot.Hidden
            }
            is SirEffectTerminator.LoopBack, is SirEffectTerminator.PendingLoopBack, is SirEffectTerminator.LoopExit -> {
                if (index != region.lastIndex) reject("loop transfer has unreachable operations")
                val targets = loop ?: reject("loop transfer outside an iteration")
                val edge = when (end) {
                    is SirEffectTerminator.LoopBack -> {
                        val target = targets.back as? LoopBackTarget.Header ?: reject("checked loop back needs its actual loop header")
                        loopEdge(end, target.destination, end.values)
                    }
                    is SirEffectTerminator.PendingLoopBack -> {
                        val target = targets.back as? LoopBackTarget.Capture ?: reject("pending loop back needs its cleanup capture")
                        loopEdge(end, target.destination, end.values)
                    }
                    is SirEffectTerminator.LoopExit -> loopEdge(end, targets.exit ?: reject("missing loop exit edge target"), end.values)
                }
                finish(MirEffectTerminator.Jump(edge))
                return
            }
            is SirEffectTerminator.Handling -> {
                val exceptionType = end.caughtType?.let { type ->
                    val checked = source.exceptionClass(type) ?: reject("missing checked handler carrier")
                    layout(checked).nominal
                } ?: input.exceptionType ?: reject("handler needs a concrete exception carrier")
                val state = stateTypes(end, end.state?.types.orEmpty().size)
                val protected = nextBlock++
                val recovery = nextBlock++
                val merge = (end as? SirEffectTerminator.Handle)?.let {
                    val result = resultOf(source.runtimeReplyTypeOf(it)) ?: reject("handler needs a supported normal reply")
                    join(result, state)
                }
                val caught = Join(recovery, listOf(newBinding(MirEffectType.Nominal(exceptionType))) + state.map { it?.let(::newBinding) })
                finish(MirEffectTerminator.Handle(protected, recovery, merge?.block, exceptionType))
                val normalExit = merge ?: exit
                lowerRegion(end.protected.blocks, protected, emptyList(), slots, normalExit, caught, loop,
                    allowWorkerCompletion, functionReturn)
                lowerRegion(end.handler.blocks, recovery, caught.parameters, slots + sourceSlots(caught.replies),
                    normalExit, handler, loop, allowWorkerCompletion, functionReturn)
                if (merge == null) {
                    if (index != region.lastIndex) reject("terminal handler has unreachable operations")
                    return
                }
                resume(merge)
            }
            is SirEffectTerminator.MatchException -> {
                if (index != region.lastIndex) reject("terminal exception match has unreachable operations")
                val sourceType = source.exceptionClass(end.sourceType)?.let { layout(it).nominal }
                    ?: reject("missing checked exception match carrier")
                val targetType = source.exceptionClass(end.targetType)?.let { layout(it).nominal }
                    ?: reject("missing checked exception match subtype")
                val matched = nextBlock++
                val unmatched = nextBlock++
                val payload = newBinding(MirEffectType.Nominal(targetType))
                finish(MirEffectTerminator.MatchException(local(end.subject, slots), sourceType, targetType, matched, unmatched))
                lowerRegion(end.matched.blocks, matched, listOf(payload), slots + SourceSlot.Retained(payload), exit,
                    handler, loop, allowWorkerCompletion, functionReturn)
                lowerRegion(end.unmatched.blocks, unmatched, emptyList(), slots, exit, handler, loop,
                    allowWorkerCompletion, functionReturn)
                return
            }
            is SirEffectTerminator.UpcastException -> {
                if (index != region.lastIndex) reject("terminal exception upcast has unreachable operations")
                val sourceType = source.exceptionClass(end.sourceType)?.let { layout(it).nominal }
                    ?: reject("missing checked exception upcast carrier")
                val targetType = source.exceptionClass(end.targetType)?.let { layout(it).nominal }
                    ?: reject("missing checked exception upcast ancestor")
                val body = nextBlock++
                val payload = newBinding(MirEffectType.Nominal(targetType))
                finish(MirEffectTerminator.UpcastException(local(end.subject, slots), sourceType, targetType, body))
                lowerRegion(end.body.blocks, body, listOf(payload), slots + SourceSlot.Retained(payload), exit,
                    handler, loop, allowWorkerCompletion, functionReturn)
                return
            }
            is SirEffectTerminator.Cleanup -> {
                val protected = nextBlock++
                val localState = end.state
                val transfers = end.transfers
                val state = stateTypes(end, localState?.types.orEmpty().size)
                val cleanup = join(state)
                val protectedResult = end.protectedResult?.let {
                    resultOf(source.protectedResultTypeOf(end)) ?: reject("unsupported protected result")
                }
                val cleanupResult = end.cleanupResult?.let {
                    resultOf(source.cleanupReplyTypeOf(end)) ?: reject("unsupported cleanup result")
                }
                val returned = protectedResult?.let { join(it, state) }
                val returning = if (effectRegionExits(end.protected.blocks).returns) join(returnType, state) else null
                val loopBack = transfers.loopBack
                val continuing = loopBack?.let { join(state) }
                val loopExit = transfers.loopExit
                val leaving = loopExit?.let { join(state) }
                val failure = transfers.failure
                val carrier = handler?.let {
                    it.replies.firstOrNull()?.type as? MirEffectType.Nominal
                        ?: reject("cleanup's enclosing exceptional target needs a nominal carrier")
                } ?: input.exceptionType?.let { MirEffectType.Nominal(it) }
                if (failure != null && carrier == null) reject("cleanup failure needs a concrete exception carrier")
                val caught = carrier?.takeIf { localState == null || failure != null }?.let { join(listOf(it) + state) }
                val cleaned = cleanupResult?.let { join(it, state) }
                val merged = if (protectedResult != null && cleanupResult != null) join(protectedResult, state) else null
                val next = end.next
                if ((next != null) != (merged != null) || (index == region.lastIndex) != (merged == null) ||
                    (next != null && next.target != index + 1)) {
                    reject("invalid cleanup successor")
                }
                fun resumeState(projection: List<Int>, target: List<MirEffectType?>, role: String): List<Int> {
                    if (cleaned == null) return emptyList()
                    if (projection.distinct().size != projection.size || projection.any { it !in state.indices } ||
                        projection.map(state::get) != target) {
                        reject("cleanup $role changes the outer local state layout")
                    }
                    val parameters = cleaned.parameters
                    return projection.mapNotNull { slot -> cleaned.replies[slot + 1]?.let(parameters::indexOf) }
                }
                fun loopCapture(
                    port: Join, target: Join?, projection: List<Int>, direction: CleanupLoopTransfer,
                ): MirCleanupCapture {
                    val role = "loop ${direction.name.lowercase()}"
                    val destination = target ?: reject("cleanup $role needs its lexical destination")
                    val stateSlots = resumeState(projection, destination.types, role)
                    return MirCleanupCapture(port.block, MirCleanupResume.Loop(direction, destination.block, stateSlots))
                }
                val captures = buildList {
                    if (returned != null) add(MirCleanupCapture(returned.block, MirCleanupResume.Next(merged?.block)))
                    if (returning != null) {
                        val stateSlots = resumeState(transfers.outerReturn, functionReturn.state, "return")
                        add(MirCleanupCapture(returning.block, MirCleanupResume.Return(functionReturn.port, stateSlots)))
                    }
                    if (continuing != null) {
                        add(loopCapture(continuing, loop?.back?.destination, checkNotNull(loopBack).outerState,
                            CleanupLoopTransfer.BACK))
                    }
                    if (leaving != null) {
                        add(loopCapture(leaving, loop?.exit, checkNotNull(loopExit).outerState, CleanupLoopTransfer.EXIT))
                    }
                    if (caught != null) {
                        val stateSlots = resumeState(failure?.outerState.orEmpty(), handler?.state.orEmpty(), "failure")
                        add(MirCleanupCapture(caught.block, MirCleanupResume.Raise(handler?.block, stateSlots)))
                    }
                }
                finish(MirEffectTerminator.Cleanup(protected, cleanup.block, captures, cleaned?.block, stateful = localState != null))
                for (port in listOfNotNull(returned, returning, continuing, leaving, caught, cleaned)) {
                    blocks += MirEffectBlock(port.block, port.parameters, emptyList(), MirEffectTerminator.CleanupExit(id))
                }
                val protectedReturn = returning?.let { MirFunctionReturnTarget.Capture(it.block, state) }
                    ?: MirFunctionReturnTarget.Unreachable
                val protectedLoop = if (continuing != null || leaving != null) {
                    LoopTargets(continuing?.let { LoopBackTarget.Capture(it) }, leaving)
                } else null
                lowerRegion(end.protected.blocks, protected, emptyList(), slots, returned, caught,
                    loop = protectedLoop, allowWorkerCompletion = false,
                    functionReturn = protectedReturn)
                lowerRegion(end.cleanup.blocks, cleanup.block, cleanup.parameters, slots + sourceSlots(cleanup.replies), cleaned, handler,
                    loop, allowWorkerCompletion = false, functionReturn = functionReturn)
                if (merged == null) return
                resume(merged)
            }
            is SirEffectTerminator.Raise -> {
                if (index != region.lastIndex) reject("effect region has unreachable operations")
                val payload = localBinding(end.value, slots)
                val carrier = (payload.type as? MirEffectType.Nominal)?.nominal ?: reject("throw needs a nominal exception value")
                finish(MirEffectTerminator.Raise(MirValue.BlockLocal(payload.slot), exceptionalEdge(carrier, end.failureState)))
                return
            }
            is SirEffectTerminator.FunctionReturn -> {
                if (index != region.lastIndex) reject("function return has unreachable operations")
                if (functionReturn == MirFunctionReturnTarget.Unreachable) reject("missing function return capture")
                val state = stateOperands(end.state, functionReturn.state)
                finish(resultExit(end, end.value, functionReturn.port, returnType, state))
                return
            }
            is SirEffectTerminator.Return, SirEffectTerminator.ReturnUnit -> {
                if (index != region.lastIndex) reject("effect region has unreachable operations")
                if (exit == null && !allowWorkerCompletion) reject("terminal cleanup region has a normal exit")
                val returned = end as? SirEffectTerminator.Return
                val state = stateOperands(returned?.state.orEmpty(), exit?.state.orEmpty())
                val type = if (exit == null) returnType else checkNotNull(exit.result)
                finish(resultExit(end, returned?.value, exit?.block, type, state))
                return
            }
        }
        reject("missing effect return")
    }

    lowerRegion(sir.blocks, 0, parameters, entryScope, null, null)
    return MirFunction(sir.name.value, input.parameters, returnType, blocks, input.exceptionType, mayEscape = source.mayEscape,
        publicExceptionType = input.publicExceptionType, typeBinders = source.executableTypeBinders)
}
