package lymc.backend.jvm.lowering

import lymc.backend.jvm.ir.JvmCleanupCapture
import lymc.backend.jvm.ir.JvmCleanupFailureMode
import lymc.backend.jvm.ir.JvmCleanupResume
import lymc.backend.jvm.ir.JvmCleanupSuccessLayout
import lymc.backend.jvm.ir.JvmCleanupTag
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmEffectBinding
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectCase
import lymc.backend.jvm.ir.JvmEffectEdge
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmNominalArgumentStorage
import lymc.backend.jvm.ir.JvmNominalClassTemplate
import lymc.backend.jvm.ir.JvmFieldSlot
import lymc.backend.jvm.ir.JvmMatchBinding
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.applicationStages
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.effectMethodSignature
import lymc.backend.jvm.ir.effectType
import lymc.backend.jvm.ir.entryParameterOrdinals
import lymc.backend.jvm.ir.erasedArrayFieldLayout
import lymc.backend.jvm.ir.expressionBlock
import lymc.backend.jvm.ir.expressionRegionMethod
import lymc.backend.jvm.ir.linkage
import lymc.backend.jvm.ir.matchCaseLayouts
import lymc.backend.jvm.ir.ordinaryJvmSignature
import lymc.mir.MirCallConvention
import lymc.mir.MirCleanupResume
import lymc.mir.MirDataType
import lymc.mir.MirEffectBinding
import lymc.mir.MirEffectField
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectInstruction
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirFunction
import lymc.mir.MirNominalArgumentStorage
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.mir.MirValueType
import lymc.mir.controlFlow
import lymc.mir.forwardingCall
import lymc.mir.nominalLocalTypes
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import lymc.translation.validation.CheckedPureBodies

fun lowerJvmReturn(input: CheckedMir, config: JvmTargetConfig, roots: List<Int> = input.roots): JvmProgram {
    require((roots.isNotEmpty() || input.roots.isEmpty()) && input.roots.containsAll(roots)) {
        "JVM lowering needs verified function roots"
    }
    return lowerJvmProgram(input.program, config, roots, emptyMap(), input.bodies)
}

internal fun lowerJvmEffect(
    input: CheckedEffectMir, config: JvmTargetConfig, externals: Map<String, JvmPhysicalMethodSignature> = emptyMap(),
): JvmProgram = lowerJvmProgram(input.program, config, input.roots, externals, input.pureBodies)

internal fun lowerJvmProgram(
    program: MirProgram, config: JvmTargetConfig, roots: List<Int>, externals: Map<String, JvmPhysicalMethodSignature>,
    pureBodies: CheckedPureBodies? = null,
): JvmProgram {
    // Reserve all class slots before resolving reference fields, including self references.
    val classSlots = program.layouts.withIndex().associate { it.value.nominal to it.index }
    val layouts = config.lowerNominalLayouts(program.layouts, classSlots)
    val nominalTemplates = program.nominalTemplates.map { template ->
        JvmNominalClassTemplate(template.owner, template.constructorStorage.map { storage ->
            when (storage) {
                is MirNominalArgumentStorage.Fixed -> JvmNominalArgumentStorage.Fixed(config.effectType(storage.type, classSlots))
                is MirNominalArgumentStorage.Erased -> JvmNominalArgumentStorage.Erased(storage.slot)
            }
        }, template.fields.map { JvmNominalClassTemplate.Field(it.spelling, it.argumentSlot, it.stable, it.guard) }, template.open)
    }
    val plan = config.linkage(program, roots, externals)
    fun fieldSlot(field: MirEffectField): JvmFieldSlot {
        val layout = classSlots.getValue(field.nominal)
        val slot = program.layouts[layout].fields.indexOf(field)
        require(slot >= 0) { "no JVM slot for '${field.nominal.owner}.${field.spelling}'" }
        return JvmFieldSlot(layout, slot)
    }
    fun lowerControlFlow(
        function: MirFunction, signature: JvmPhysicalMethodSignature, layoutOf: (MirValueType) -> JvmDataLayout,
    ): JvmFunction {
        val nominalLocals by lazy(LazyThreadSafetyMode.NONE, function::nominalLocalTypes)
        val values = JvmValueLowering(layoutOf, plan::method, function.entryParameterOrdinals(),
            classSlots, program.functions::get, { nominalLocals[it] }) { loop ->
            val region = loop.controlFlow(function.typeBinders)
            lowerControlFlow(region, region.ordinaryJvmSignature(expressionRegionMethod, classSlots, layoutOf), layoutOf)
        }
        val value = values::lower
        val sourceBlocks = function.blocks.associateBy { it.id }
        val targetParameters = sourceBlocks.mapValues { (_, block) ->
            block.parameters.map { parameter -> JvmEffectBinding(parameter.slot, config.effectType(parameter.type, classSlots, layoutOf)) }
        }
        fun edge(transfer: MirEffectEdge): JvmEffectEdge = JvmEffectEdge(transfer.target, transfer.arguments.map(value))
        fun copyArray(target: MirEffectBinding, source: MirValue.BlockLocal, sourceType: MirDataType): JvmEffectInstruction.Bind =
            JvmEffectInstruction.Bind(target.slot, JvmValue.CopyArray(value(source),
                layoutOf(sourceType) as JvmDataLayout.ArrayLayout,
                layoutOf((target.type as MirEffectType.Data).type) as JvmDataLayout.ArrayLayout))
        val blocks = function.blocks.map { block ->
            val parameters = targetParameters.getValue(block.id)
            val instructions = block.instructions.map { instruction ->
                when (instruction) {
                    is MirEffectInstruction.Bind -> JvmEffectInstruction.Bind(instruction.target.slot, value(instruction.value))
                    is MirEffectInstruction.Evaluate -> JvmEffectInstruction.Evaluate(value(instruction.value))
                    is MirEffectInstruction.BindCallable -> {
                        val type = (instruction.target.type as MirEffectType.Callable).type
                        val carrier = layoutOf(type).type as JvmValueType.Callable
                        val signatures = carrier.applicationStages(type.effectApplications)
                        val call = value(instruction.forwardingCall(program.functions[instruction.function]))
                        val closure = signatures.foldRight(call) { signature, body -> JvmValue.Lambda(signature, body) }
                        val bound = if (instruction.captures.isEmpty()) closure else
                            JvmValue.CapturedClosure(instruction.captures.map(value), closure as JvmValue.Lambda)
                        JvmEffectInstruction.Bind(instruction.target.slot, bound)
                    }
                    // A local bound handle retains the receiver. Its worker is already fixed by checked MIR.
                    is MirEffectInstruction.BindMethod ->
                        JvmEffectInstruction.Bind(instruction.target.slot, value(instruction.receiver))
                    is MirEffectInstruction.InvokeBound -> JvmEffectInstruction.Call(
                        instruction.target?.slot, plan.method(instruction.type.function),
                        listOf(value(instruction.handle)) + instruction.arguments.map(value), instruction.exceptional?.let(::edge),
                    )
                    is MirEffectInstruction.Allocate -> JvmEffectInstruction.Allocate(
                        instruction.target.slot, classSlots.getValue(instruction.nominal), instruction.arguments.map(value),
                    )
                    is MirEffectInstruction.Read -> JvmEffectInstruction.Read(
                        instruction.target.slot, fieldSlot(instruction.field), value(instruction.receiver),
                    )
                    is MirEffectInstruction.Write -> JvmEffectInstruction.Write(
                        fieldSlot(instruction.field), value(instruction.receiver), value(instruction.value),
                    )
                    is MirEffectInstruction.ReadArrayField -> JvmEffectInstruction.ReadArrayField(
                        instruction.target.slot, fieldSlot(instruction.field), value(instruction.receiver), value(instruction.index),
                        config.erasedArrayFieldLayout(instruction.field, classSlots),
                    )
                    is MirEffectInstruction.UpdateArrayField -> JvmEffectInstruction.UpdateArrayField(
                        fieldSlot(instruction.field), value(instruction.receiver), value(instruction.index), value(instruction.replacement),
                        config.erasedArrayFieldLayout(instruction.field, classSlots),
                    )
                    is MirEffectInstruction.AllocateIndexed -> copyArray(instruction.target, instruction.initial, instruction.sourceType)
                    is MirEffectInstruction.SnapshotIndexed -> copyArray(instruction.target, instruction.receiver, instruction.sourceType)
                    is MirEffectInstruction.ReadIndexed -> JvmEffectInstruction.Bind(instruction.target.slot,
                        JvmValue.ReadArray(value(instruction.receiver), value(instruction.index),
                            layoutOf(instruction.arrayType) as? JvmDataLayout.ErasedArray))
                    is MirEffectInstruction.WriteIndexed -> JvmEffectInstruction.WriteIndexed(
                        value(instruction.receiver), value(instruction.index), value(instruction.value),
                        layoutOf(instruction.arrayType) as JvmDataLayout.ErasedArray,
                    )
                    is MirEffectInstruction.Call -> JvmEffectInstruction.Call(
                        instruction.target?.slot, plan.method(instruction.function),
                        values.callArguments(instruction.function, instruction.arguments, instruction.typeArguments,
                            instruction.nominalInstantiations),
                        instruction.exceptional?.let(::edge),
                        instruction.target?.let {
                            values.callResultAdapter(instruction.function, instruction.typeArguments,
                                nominalInstantiations = instruction.nominalInstantiations)
                        },
                    )
                    is MirEffectInstruction.InvokeVirtual -> JvmEffectInstruction.InvokeVirtual(
                        instruction.target?.slot, value(instruction.receiver), classSlots.getValue(instruction.receiverType),
                        instruction.slot, instruction.arguments.map(value),
                    )
                }
            }
            val end = when (val terminator = block.terminator) {
                is MirEffectTerminator.Return -> JvmEffectTerminator.Return(value(terminator.value))
                MirEffectTerminator.ReturnUnit -> JvmEffectTerminator.ReturnUnit
                is MirEffectTerminator.Branch -> JvmEffectTerminator.Branch(
                    value(terminator.guard), terminator.whenTrue, terminator.whenFalse, terminator.join,
                )
                is MirEffectTerminator.Match -> {
                    val layout = layoutOf(terminator.subjectType)
                    val caseLayouts = layout.matchCaseLayouts(terminator.subjectType.record?.constructor?.name)
                    val cases = terminator.cases.map { case ->
                        val physical = caseLayouts.getValue(case.constructor)
                        val bindings = sourceBlocks.getValue(case.target).parameters.zip(physical.fields) { parameter, field ->
                            JvmMatchBinding(parameter.slot, field.projection)
                        }
                        JvmEffectCase(case.constructor, case.target, physical.selector, bindings)
                    }
                    JvmEffectTerminator.Match(layout, value(terminator.subject), cases, terminator.join, terminator.excluded)
                }
                is MirEffectTerminator.Jump -> JvmEffectTerminator.Jump(edge(terminator.edge))
                is MirEffectTerminator.Loop -> JvmEffectTerminator.Loop(edge(terminator.enter), terminator.exit)
                is MirEffectTerminator.Handle -> JvmEffectTerminator.Handle(
                    terminator.protected, terminator.handler, terminator.join, classSlots.getValue(terminator.exceptionType),
                )
                is MirEffectTerminator.MatchException -> JvmEffectTerminator.MatchException(
                    value(terminator.subject), classSlots.getValue(terminator.sourceType), classSlots.getValue(terminator.targetType),
                    terminator.matched, terminator.unmatched,
                )
                is MirEffectTerminator.UpcastException -> JvmEffectTerminator.UpcastException(
                    value(terminator.subject), classSlots.getValue(terminator.sourceType), classSlots.getValue(terminator.targetType),
                    terminator.body,
                )
                is MirEffectTerminator.Cleanup -> {
                    val stateCount = sourceBlocks.getValue(terminator.cleanup).parameters.size
                    val completed = terminator.completed?.let(sourceBlocks::getValue)
                    val completedState = completed?.parameters?.indices?.toList()?.takeLast(stateCount).orEmpty()
                    val successLayout = when (terminator.captures.count { it.resume !is MirCleanupResume.Raise }) {
                        0 -> JvmCleanupSuccessLayout.NONE
                        1 -> JvmCleanupSuccessLayout.DIRECT
                        else -> JvmCleanupSuccessLayout.TAGGED
                    }
                    val failure = terminator.captures.firstNotNullOfOrNull { it.resume as? MirCleanupResume.Raise }
                    val failureMode = when {
                        failure == null -> JvmCleanupFailureMode.NONE
                        failure.stateSlots.isEmpty() -> JvmCleanupFailureMode.RETHROW
                        else -> JvmCleanupFailureMode.RESTORE_STATE_AND_RETHROW
                    }
                    val captures = terminator.captures.map { capture ->
                        val parameters = targetParameters.getValue(capture.port)
                        val firstState = parameters.size - stateCount
                        val payload = parameters.firstOrNull().takeIf { firstState == 1 }
                        val resume = when (val destination = capture.resume) {
                            is MirCleanupResume.Next -> JvmCleanupResume.Next(destination.join,
                                destination.join?.let { sourceBlocks.getValue(it).parameters.size == stateCount + 1 } == true,
                                completedState)
                            is MirCleanupResume.Return -> JvmCleanupResume.Return(destination.target, destination.stateSlots)
                            is MirCleanupResume.Raise -> JvmCleanupResume.Raise(destination.target, destination.stateSlots)
                            is MirCleanupResume.Loop -> JvmCleanupResume.Loop(
                                destination.direction, destination.target, destination.stateSlots,
                            )
                        }
                        val tag = if (successLayout != JvmCleanupSuccessLayout.TAGGED) null else when (resume) {
                            is JvmCleanupResume.Next -> JvmCleanupTag.Next
                            is JvmCleanupResume.Return -> JvmCleanupTag.Return
                            is JvmCleanupResume.Loop -> if (resume.isBackEdge) JvmCleanupTag.Back else JvmCleanupTag.Exit
                            is JvmCleanupResume.Raise -> null
                        }
                        JvmCleanupCapture(capture.port, resume, payload, firstState until parameters.size, tag)
                    }
                    JvmEffectTerminator.Cleanup(terminator.protected, terminator.cleanup, captures, terminator.completed,
                        successLayout, failureMode, terminator.stateful)
                }
                is MirEffectTerminator.CleanupExit -> JvmEffectTerminator.CleanupExit(terminator.owner)
                is MirEffectTerminator.Raise -> JvmEffectTerminator.Raise(value(terminator.value), terminator.exceptional?.let(::edge))
            }
            JvmEffectBlock(block.id, parameters, instructions, end)
        }
        return JvmFunction(function.name, signature.method, signature.parameters, signature.result, blocks, signature.exceptionLayout)
    }
    val ordinaryLayout: (MirValueType) -> JvmDataLayout = { config.layoutOf(it, classSlots) }
    return plan.program(layouts, nominalTemplates) { index ->
        val function = program.functions[index]
        when (function.convention) {
            MirCallConvention.EFFECTFUL -> lowerControlFlow(
                function, config.effectMethodSignature(function, classSlots, plan.method(index)),
            ) { config.canonicalValueLayout(it, classSlots) }
            MirCallConvention.ORDINARY -> {
                val signature = function.ordinaryJvmSignature(plan.method(index), classSlots, ordinaryLayout)
                val bridge = config.nativeBridges[index]
                val controlFlow = if (bridge == null) pureBodies?.controlFlowAt(index) else null
                if (controlFlow != null) {
                    lowerControlFlow(controlFlow, signature, ordinaryLayout)
                } else {
                    val blocks = if (bridge == null) {
                        val expressions = JvmValueLowering(ordinaryLayout, plan::method,
                            classSlots = classSlots, functionAt = program.functions::get) { loop ->
                            val region = loop.controlFlow(function.typeBinders)
                            lowerControlFlow(region,
                                region.ordinaryJvmSignature(expressionRegionMethod, classSlots, ordinaryLayout), ordinaryLayout)
                        }
                        expressionBlock(expressions.lower(checkNotNull(function.returnExpression)))
                    } else emptyList()
                    JvmFunction(function.name, signature.method, signature.parameters, signature.result, blocks, nativeBridge = bridge)
                }
            }
        }
    }
}
