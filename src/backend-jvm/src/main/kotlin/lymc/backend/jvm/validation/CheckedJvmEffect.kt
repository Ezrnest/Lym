package lymc.backend.jvm.validation

import lymc.backend.jvm.ir.JvmCleanupFailureMode
import lymc.backend.jvm.ir.JvmCleanupResume
import lymc.backend.jvm.ir.JvmCleanupSuccessLayout
import lymc.backend.jvm.ir.JvmCleanupTag
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmEffectBinding
import lymc.backend.jvm.ir.JvmEffectEdge
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmPhysicalMethodSignature
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmFieldSlot
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmResultType
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.ir.canonicalValueLayout
import lymc.backend.jvm.ir.effectMethodSignature
import lymc.backend.jvm.ir.effectType
import lymc.backend.jvm.ir.entryParameterOrdinals
import lymc.backend.jvm.ir.expressionRegionMethod
import lymc.backend.jvm.ir.ordinaryJvmSignature
import lymc.backend.jvm.ir.erasedArrayFieldLayout
import lymc.backend.jvm.ir.linkage
import lymc.backend.jvm.ir.matchCaseLayouts
import lymc.backend.jvm.ir.parameterType
import lymc.mir.CleanupLoopTransfer
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallConvention
import lymc.mir.MirCleanupResume
import lymc.mir.MirDataType
import lymc.mir.MirEffectBinding
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectField
import lymc.mir.MirEffectInstruction
import lymc.mir.MirProgram
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirFunction
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirResultType
import lymc.mir.MirValue
import lymc.mir.MirValueType
import lymc.mir.controlFlow
import lymc.mir.forwardingCall
import lymc.mir.nominalLocalTypes
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedPureBodies

/** Match the native class layout, control and calls to the checked MIR. */
internal class CheckedJvmEffect private constructor(
    override val input: CheckedEffectMir,
    override val target: JvmProgram,
    val applicationSignature: JvmCommandLineSignature?,
) : CheckedJvmExecutable {
    val entry: JvmFunction get() = target.entry

    companion object {
        fun verify(
            input: CheckedEffectMir,
            target: JvmProgram,
            config: JvmTargetConfig,
            externals: Map<String, JvmPhysicalMethodSignature> = emptyMap(),
        ): CheckedJvmEffect {
            input.requireApplicationEntry()
            require(target.superExports.isEmpty()) { "an application cannot export parent implementations" }
            verifyProgram(input.program, input.pureBodies, target, config, externals)
            checkSharedNominalFields(input.program, config, target.importIndices())
            val entry = input.entry
            val parameters = entry.parameterTypes.map { (it as? MirEffectType.Data)?.type }
            val result = requireNotNull(entry.returnType as? MirValueType) { "JVM application result cannot be a nominal reference" }
            val signature = JvmCommandLineSignature(entry.name, parameters, result, config)
            return CheckedJvmEffect(input, target, signature)
        }

        fun verifyLibrary(
            input: CheckedEffectMir, target: JvmProgram, config: JvmTargetConfig,
            externals: Map<String, JvmPhysicalMethodSignature> = emptyMap(),
        ): CheckedJvmEffect {
            input.requireLibraryEntry()
            require(input.superImplementations.keys.containsAll(target.superExports)) {
                "direct virtual exports require checked public superclass methods"
            }
            verifyProgram(input.program, input.pureBodies, target, config, externals)
            checkSharedNominalFields(input.program, config, target.importIndices() + target.roots + target.superExports, input.publicClasses)
            return CheckedJvmEffect(input, target, applicationSignature = null)
        }

        internal fun verifyProgram(
            program: MirProgram, pureBodies: CheckedPureBodies?, target: JvmProgram, config: JvmTargetConfig,
            externals: Map<String, JvmPhysicalMethodSignature>,
        ) {
            val classSlots = program.layouts.withIndex().associate { it.value.nominal to it.index }
            checkJvmNominalLayouts(program, target, config, classSlots)

            val effects = program.functions.filter { it.convention == MirCallConvention.EFFECTFUL }.associateBy { it.name }
            require(program.roots.none { program.functions[it].name in externals } && effects.keys.containsAll(externals.keys)) {
                "JVM effect bindings must target checked non-entry workers"
            }
            for ((name, signature) in externals) {
                require(signature.method.className != config.method.className &&
                    signature == config.effectMethodSignature(effects.getValue(name), classSlots, signature.method)) {
                    "external JVM method changes the physical signature or owner of '$name'"
                }
            }
            val linkage = config.linkage(program, program.roots, externals)
            checkJvmLinkage(target, linkage, pureBodies)
            require(target.superExports == linkage.superExports) { "changed JVM parent implementation exports" }
            val pureIndices = mutableListOf<Int>()
            val pureCallTargets = mutableSetOf<Int>()
            for (index in linkage.locals) {
                val emitted = target.localAt(index)
                val source = program.functions[index]
                when (source.convention) {
                    MirCallConvention.ORDINARY -> pureIndices.add(index)
                    MirCallConvention.EFFECTFUL -> {
                        require(emitted.nativeBridge == null) { "JVM native bridges require ordinary workers" }
                        val expected = config.effectMethodSignature(source, classSlots, linkage.method(index))
                        require(emitted.sourceName == source.name && emitted.method == expected.method) {
                            "JVM lowering changes the method binding for '${source.name}'"
                        }
                        require(emitted.parameters == expected.parameters && emitted.result == expected.result) {
                            "JVM lowering changes the effect signature for '${source.name}'"
                        }
                        require(emitted.exceptionLayout == expected.exceptionLayout) {
                            "JVM lowering changes the escaping exception carrier for '${source.name}'"
                        }
                        checkControlFlow(source, emitted, config, program.layouts, classSlots, linkage::method, program.functions::get,
                            { config.canonicalValueLayout(it, classSlots) }, { pureCallTargets.add(it) })
                    }
                }
            }
            // A pure method used by a CFG must agree with the CFG's physical layouts.
            for (index in pureCallTargets) {
                val worker = program.functions[index]
                for (type in (worker.ordinaryParameterTypes + worker.ordinaryReturnType).filterIsInstance<MirValueType>()) {
                    config.canonicalValueLayout(type, classSlots)
                }
            }
            if (pureIndices.isNotEmpty() || linkage.pureImports.isNotEmpty()) {
                CheckedJvmReturn.verifyReturnExpressions(checkNotNull(pureBodies), target, pureIndices, config,
                    linkage::method, linkage.pureImports, program.layouts, classSlots)
            }
        }

        internal fun checkLoopRegion(
            loop: MirValue.While,
            body: JvmFunction,
            typeBinders: Set<Int>,
            config: JvmTargetConfig,
            nominalLayouts: List<MirNominalLayout>,
            classSlots: Map<MirNominalType, Int>,
            methodAt: (Int) -> JvmStaticMethod,
            functionAt: (Int) -> MirFunction,
            checkLayout: (MirValueType) -> JvmDataLayout,
            recordPureCall: (Int) -> Unit = {},
        ) {
            val source = loop.controlFlow(typeBinders)
            require(body.physicalSignature() == source.ordinaryJvmSignature(expressionRegionMethod, classSlots, checkLayout) &&
                body.nativeBridge == null) { "JVM lowering changes the loop expression region signature" }
            checkControlFlow(source, body, config, nominalLayouts, classSlots, methodAt, functionAt, checkLayout, recordPureCall)
        }

        internal fun checkControlFlow(
            function: MirFunction,
            target: JvmFunction,
            config: JvmTargetConfig,
            nominalLayouts: List<MirNominalLayout>,
            classSlots: Map<MirNominalType, Int>,
            methodAt: (Int) -> JvmStaticMethod,
            functionAt: (Int) -> MirFunction,
            checkLayout: (MirValueType) -> JvmDataLayout,
            recordPureCall: (Int) -> Unit = {},
        ) {
            val nominalLocals by lazy(LazyThreadSafetyMode.NONE, function::nominalLocalTypes)
            val values = JvmValueVerification(checkLayout, { index ->
                recordPureCall(index)
                methodAt(index)
            }, function.entryParameterOrdinals(), classSlots, functionAt, { nominalLocals[it] }) { loop, body ->
                checkLoopRegion(loop, body, function.typeBinders, config, nominalLayouts, classSlots,
                    methodAt, functionAt, checkLayout, recordPureCall)
            }
            val checkValue = values::check

            fun checkArguments(source: List<MirValue>, target: List<JvmValue>, operation: String) {
                require(source.size == target.size) { "JVM lowering changes the arity of $operation" }
                for ((argument, operand) in source.zip(target)) checkValue(argument, operand, "JVM lowering changes an operand of $operation")
            }

            fun checkEdge(source: MirEffectEdge, target: JvmEffectEdge, transfer: String) {
                require(source.target == target.target) { "JVM lowering changes the destination of $transfer" }
                checkArguments(source.arguments, target.arguments, transfer)
            }

            fun checkExceptionalEdge(source: MirEffectEdge?, target: JvmEffectEdge?, transfer: String) {
                require(source?.target == target?.target) { "JVM lowering changes the $transfer" }
                if (source != null) checkArguments(source.arguments, checkNotNull(target).arguments, transfer)
            }

            fun checkCall(
                emitted: JvmEffectInstruction, functionIndex: Int, resultSlot: Int?, arguments: List<MirValue>,
                exceptional: MirEffectEdge?, operation: String, handle: MirValue.BlockLocal? = null,
                typeArguments: Map<Int, MirResultType> = emptyMap(),
                nominalInstantiations: Map<MirNominalType, MirNominalType>? = null,
            ) {
                require(emitted is JvmEffectInstruction.Call && emitted.method == methodAt(functionIndex) &&
                    emitted.target == resultSlot) {
                    "JVM lowering changes the method or normal result slot of $operation"
                }
                checkExceptionalEdge(exceptional, emitted.exceptional, "exceptional edge of $operation")
                val resultAdapter = resultSlot?.let { values.callResultAdapter(functionIndex, typeArguments, nominalInstantiations = nominalInstantiations) }
                require(emitted.resultAdapter == resultAdapter) { "JVM lowering changes the normal result adapter of $operation" }
                val positionalArguments = if (handle == null) emitted.arguments else {
                    require(emitted.arguments.isNotEmpty()) { "JVM lowering removes the bound handle of $operation" }
                    checkValue(handle, emitted.arguments.first(), "JVM lowering changes the bound handle of $operation")
                    emitted.arguments.subList(1, emitted.arguments.size)
                }
                values.checkCallArguments(functionIndex, arguments, positionalArguments, typeArguments,
                    "JVM lowering changes an operand of $operation", nominalInstantiations)
            }

            fun checkField(field: MirEffectField, receiver: MirValue.BlockLocal, emitted: JvmFieldSlot, actualReceiver: JvmValue) {
                val layout = classSlots.getValue(field.nominal)
                val slot = nominalLayouts[layout].fields.indexOf(field)
                require(slot >= 0 && emitted == JvmFieldSlot(layout, slot)) {
                    "JVM lowering changes the field '${field.nominal.owner}.${field.spelling}'"
                }
                checkValue(receiver, actualReceiver, "JVM lowering changes the receiver for '${field.nominal.owner}.${field.spelling}'")
            }

            fun checkArrayCopy(
                source: MirValue.BlockLocal, sourceType: MirDataType, destination: MirEffectBinding,
                emitted: JvmEffectInstruction, operation: String,
            ) {
                val layout = checkLayout(sourceType)
                val resultLayout = checkLayout((destination.type as MirEffectType.Data).type)
                val copy = (emitted as? JvmEffectInstruction.Bind)?.value as? JvmValue.CopyArray
                require(emitted is JvmEffectInstruction.Bind && emitted.target == destination.slot &&
                    layout is JvmDataLayout.ArrayLayout && resultLayout is JvmDataLayout.ArrayLayout &&
                    layout.element == resultLayout.element && copy != null && copy.source == layout && copy.result == resultLayout) {
                    "JVM lowering changes the fresh carrier of $operation"
                }
                checkValue(source, copy.receiver, "JVM lowering changes the source array of $operation")
            }

            fun checkInstruction(source: MirEffectInstruction, emitted: JvmEffectInstruction, position: String) {
                when (source) {
                    is MirEffectInstruction.Bind -> {
                        require(emitted is JvmEffectInstruction.Bind && emitted.target == source.target.slot) {
                            "JVM lowering changes value binding $position"
                        }
                        checkValue(source.value, emitted.value, "JVM lowering changes the operand of value binding $position")
                    }
                    is MirEffectInstruction.Evaluate -> {
                        require(emitted is JvmEffectInstruction.Evaluate) { "JVM lowering drops or binds a Unit evaluation $position" }
                        checkValue(source.value, emitted.value, "JVM lowering changes the operand of Unit evaluation $position")
                    }
                    is MirEffectInstruction.BindCallable -> {
                        require(emitted is JvmEffectInstruction.Bind && emitted.target == source.target.slot) {
                            "JVM lowering changes the callback binding at $position"
                        }
                        val type = (source.target.type as MirEffectType.Callable).type
                        var signature: JvmResultType = checkLayout(type).type
                        var body = if (source.captures.isEmpty()) emitted.value else {
                            val closure = emitted.value as? JvmValue.CapturedClosure
                            require(closure != null && closure.captures.size == source.captures.size) {
                                "JVM lowering changes the capture environment at $position"
                            }
                            for ((actual, capture) in source.captures.zip(closure.captures)) {
                                checkValue(actual, capture, "JVM lowering changes a callback capture at $position")
                            }
                            closure.body
                        }
                        repeat(type.effectApplications) {
                            val lambda = body as? JvmValue.Lambda
                            require(lambda != null && lambda.type == signature) {
                                "JVM lowering changes the callback signature at $position"
                            }
                            signature = lambda.type.result
                            body = lambda.body
                        }
                        values.checkCall(source.forwardingCall(functionAt(source.function)), body, methodAt(source.function),
                            "JVM lowering changes the callback at $position")
                    }
                    is MirEffectInstruction.BindMethod -> {
                        require(emitted is JvmEffectInstruction.Bind && emitted.target == source.target.slot) {
                            "JVM lowering changes the bound effect method capture at $position"
                        }
                        checkValue(source.receiver, emitted.value, "JVM lowering changes the captured receiver at $position")
                    }
                    is MirEffectInstruction.InvokeBound -> checkCall(emitted, source.type.function, source.target?.slot,
                        source.arguments, source.exceptional, "bound effect call $position", source.handle)
                    is MirEffectInstruction.InvokeVirtual -> {
                        require(emitted is JvmEffectInstruction.InvokeVirtual && emitted.target == source.target?.slot &&
                            emitted.slot == source.slot && emitted.layout == classSlots.getValue(source.receiverType)) {
                            "JVM lowering changes the static receiver layout, virtual slot or normal result of call $position"
                        }
                        checkValue(source.receiver, emitted.receiver, "JVM lowering changes the virtual receiver of call $position")
                        checkArguments(source.arguments, emitted.arguments, "virtual call $position")
                    }
                    is MirEffectInstruction.Allocate -> {
                        val layout = classSlots.getValue(source.nominal)
                        require(emitted is JvmEffectInstruction.Allocate && emitted.target == source.target.slot && emitted.layout == layout) {
                            "JVM lowering changes allocation $position"
                        }
                        checkArguments(source.arguments, emitted.arguments, "allocation $position")
                    }
                    is MirEffectInstruction.Read -> {
                        require(emitted is JvmEffectInstruction.Read && emitted.target == source.target.slot) {
                            "JVM lowering changes read $position"
                        }
                        checkField(source.field, source.receiver, emitted.field, emitted.receiver)
                    }
                    is MirEffectInstruction.Write -> {
                        require(emitted is JvmEffectInstruction.Write) { "JVM lowering changes write $position" }
                        checkField(source.field, source.receiver, emitted.field, emitted.receiver)
                        checkValue(source.value, emitted.value, "JVM lowering changes the value of write $position")
                    }
                    is MirEffectInstruction.ReadArrayField -> {
                        require(emitted is JvmEffectInstruction.ReadArrayField && emitted.target == source.target.slot &&
                            emitted.erasedLayout == config.erasedArrayFieldLayout(source.field, classSlots)) {
                            "JVM lowering changes the array slot read $position"
                        }
                        checkField(source.field, source.receiver, emitted.field, emitted.receiver)
                        checkValue(source.index, emitted.index, "JVM lowering changes the index of array slot read $position")
                    }
                    is MirEffectInstruction.UpdateArrayField -> {
                        require(emitted is JvmEffectInstruction.UpdateArrayField &&
                            emitted.erasedLayout == config.erasedArrayFieldLayout(source.field, classSlots)) {
                            "JVM lowering changes the persistent array slot update $position"
                        }
                        checkField(source.field, source.receiver, emitted.field, emitted.receiver)
                        checkValue(source.index, emitted.index, "JVM lowering changes the index of array slot update $position")
                        checkValue(source.replacement, emitted.replacement, "JVM lowering changes the replacement of array slot update $position")
                    }
                    is MirEffectInstruction.AllocateIndexed ->
                        checkArrayCopy(source.initial, source.sourceType, source.target, emitted, "indexed allocation $position")
                    is MirEffectInstruction.SnapshotIndexed ->
                        checkArrayCopy(source.receiver, source.sourceType, source.target, emitted, "indexed snapshot $position")
                    is MirEffectInstruction.ReadIndexed -> {
                        val layout = checkLayout(source.arrayType)
                        val read = (emitted as? JvmEffectInstruction.Bind)?.value as? JvmValue.ReadArray
                        require(emitted is JvmEffectInstruction.Bind && emitted.target == source.target.slot &&
                            layout is JvmDataLayout.ArrayLayout && read != null &&
                            read.erasedLayout == (layout as? JvmDataLayout.ErasedArray)) {
                            "JVM lowering changes the indexed read at $position"
                        }
                        checkValue(source.receiver, read.receiver, "JVM lowering changes the receiver of indexed read $position")
                        checkValue(source.index, read.index, "JVM lowering changes the index of indexed read $position")
                    }
                    is MirEffectInstruction.WriteIndexed -> {
                        val layout = checkLayout(source.arrayType)
                        require(emitted is JvmEffectInstruction.WriteIndexed && emitted.layout == layout) {
                            "JVM lowering changes the indexed write at $position"
                        }
                        checkValue(source.receiver, emitted.receiver, "JVM lowering changes the receiver of indexed write $position")
                        checkValue(source.index, emitted.index, "JVM lowering changes the index of indexed write $position")
                        checkValue(source.value, emitted.value, "JVM lowering changes the value of indexed write $position")
                    }
                    is MirEffectInstruction.Call -> checkCall(emitted, source.function, source.target?.slot,
                        source.arguments, source.exceptional, "call $position", typeArguments = source.typeArguments,
                        nominalInstantiations = source.nominalInstantiations)
                }
            }

            val blocksById = target.blocks.associateBy { it.id }
            val sourceBlocksById = function.blocks.associateBy { it.id }
            require(blocksById.size == target.blocks.size && blocksById.keys == function.blocks.map { it.id }.toSet()) {
                "JVM lowering changes the set of blocks in '${function.name}'"
            }
            for (block in function.blocks) {
                val emitted = blocksById.getValue(block.id)
                val parameters = block.parameters.map { parameter ->
                    JvmEffectBinding(parameter.slot, config.effectType(parameter.type, classSlots, checkLayout))
                }
                require(emitted.parameters == parameters) { "JVM lowering changes parameters of block ${block.id}" }
                require(emitted.instructions.size == block.instructions.size) {
                    "JVM lowering changes the operation count of effect block ${block.id}"
                }
                for ((index, instruction) in block.instructions.withIndex()) {
                    checkInstruction(instruction, emitted.instructions[index], "${index + 1} of block ${block.id}")
                }
                val terminator = emitted.terminator
                when (val end = block.terminator) {
                    is MirEffectTerminator.Return -> {
                        require(terminator is JvmEffectTerminator.Return) { "JVM lowering changes the return in block ${block.id}" }
                        checkValue(end.value, terminator.value, "JVM lowering changes the return operand in block ${block.id}")
                    }
                    MirEffectTerminator.ReturnUnit -> {
                        require(terminator == JvmEffectTerminator.ReturnUnit) {
                            "JVM lowering changes the Unit return in block ${block.id}"
                        }
                    }
                    is MirEffectTerminator.Branch -> {
                        require(terminator is JvmEffectTerminator.Branch && terminator.whenTrue == end.whenTrue &&
                            terminator.whenFalse == end.whenFalse && terminator.join == end.join) {
                            "JVM lowering changes the conditional edges in block ${block.id}"
                        }
                        checkValue(end.guard, terminator.guard, "JVM lowering changes the conditional guard in block ${block.id}")
                    }
                    is MirEffectTerminator.Match -> {
                        val layout = checkLayout(end.subjectType)
                        require(terminator is JvmEffectTerminator.Match && terminator.layout == layout &&
                            terminator.excluded == end.excluded &&
                            terminator.join == end.join && terminator.cases.size == end.cases.size) {
                            "JVM lowering changes the match layout, cases or join in block ${block.id}"
                        }
                        checkValue(end.subject, terminator.subject, "JVM lowering changes the match subject in block ${block.id}")
                        val layouts = layout.matchCaseLayouts(end.subjectType.record?.constructor?.name)
                        val coverage = end.cases.map { it.constructor } + end.excluded
                        require((end.excluded.isEmpty() || layout is JvmDataLayout.Variant) &&
                            coverage.size == layouts.size && coverage.toSet() == layouts.keys) {
                            "JVM match requires the constructors of '${end.subjectType.classifier}'"
                        }
                        for ((case, actual) in end.cases.zip(terminator.cases)) {
                            val physical = layouts.getValue(case.constructor)
                            require(actual.constructor == case.constructor && actual.target == case.target && actual.selector == physical.selector) {
                                "JVM lowering changes a constructor tag or destination in block ${block.id}"
                            }
                            val parameters = blocksById.getValue(actual.target).parameters
                            require(parameters.map { it.type } == physical.fields.map { it.type.parameterType() } &&
                                actual.bindings.map { it.slot } == parameters.map { it.slot } &&
                                actual.bindings.map { it.projection } == physical.fields.map { it.projection }) {
                                "JVM lowering changes the retained constructor fields in block ${actual.target}"
                            }
                        }
                    }
                    is MirEffectTerminator.Handle -> {
                        val exceptionLayout = classSlots.getValue(end.exceptionType)
                        require(terminator is JvmEffectTerminator.Handle && terminator.protected == end.protected &&
                            terminator.handler == end.handler && terminator.join == end.join && terminator.exceptionLayout == exceptionLayout) {
                            "JVM lowering changes the protected region, handler, normal join or carrier in block ${block.id}"
                        }
                        val caught = blocksById.getValue(terminator.handler).parameters.firstOrNull()
                        require(caught?.type == JvmEffectType.Nominal(exceptionLayout)) {
                            "JVM lowering changes the caught exception binder in block ${terminator.handler}"
                        }
                    }
                    is MirEffectTerminator.MatchException -> {
                        require(terminator is JvmEffectTerminator.MatchException &&
                            terminator.sourceLayout == classSlots.getValue(end.sourceType) &&
                            terminator.targetLayout == classSlots.getValue(end.targetType) &&
                            terminator.matched == end.matched && terminator.unmatched == end.unmatched) {
                            "JVM lowering changes the exception types or match edges in block ${block.id}"
                        }
                        checkValue(end.subject, terminator.subject, "JVM lowering changes the exception match subject in block ${block.id}")
                    }
                    is MirEffectTerminator.UpcastException -> {
                        require(terminator is JvmEffectTerminator.UpcastException &&
                            terminator.sourceLayout == classSlots.getValue(end.sourceType) &&
                            terminator.targetLayout == classSlots.getValue(end.targetType) && terminator.body == end.body) {
                            "JVM lowering changes the exception upcast types or destination in block ${block.id}"
                        }
                        checkValue(end.subject, terminator.subject, "JVM lowering changes the exception upcast subject in block ${block.id}")
                    }
                    is MirEffectTerminator.Cleanup -> {
                        require(terminator is JvmEffectTerminator.Cleanup && terminator.protected == end.protected &&
                            terminator.cleanup == end.cleanup && terminator.completed == end.completed &&
                            terminator.stateful == end.stateful && terminator.captures.size == end.captures.size) {
                            "JVM lowering changes the cleanup regions or exits in block ${block.id}"
                        }
                        val stateCount = sourceBlocksById.getValue(end.cleanup).parameters.size
                        val completed = end.completed?.let { sourceBlocksById.getValue(it).parameters.indices.toList() }.orEmpty()
                        val failure = end.captures.mapNotNull { it.resume as? MirCleanupResume.Raise }.singleOrNull()
                        val successCount = end.captures.size - if (failure == null) 0 else 1
                        val expectedLayout = when (successCount) {
                            0 -> JvmCleanupSuccessLayout.NONE
                            1 -> JvmCleanupSuccessLayout.DIRECT
                            else -> JvmCleanupSuccessLayout.TAGGED
                        }
                        require(terminator.successLayout == expectedLayout) {
                            "JVM lowering changes the saved cleanup success layout in block ${block.id}"
                        }
                        val failureMode = when {
                            failure == null -> JvmCleanupFailureMode.NONE
                            failure.stateSlots.isNotEmpty() -> JvmCleanupFailureMode.RESTORE_STATE_AND_RETHROW
                            else -> JvmCleanupFailureMode.RETHROW
                        }
                        require(terminator.failureMode == failureMode) {
                            "JVM lowering changes how cleanup restores the failed exit in block ${block.id}"
                        }
                        for ((capture, emittedCapture) in end.captures.zip(terminator.captures)) {
                            val actual = emittedCapture.resume
                            val sameDestination = when (val destination = capture.resume) {
                                is MirCleanupResume.Next -> actual is JvmCleanupResume.Next && actual.join == destination.join &&
                                    actual.stateSlots == completed.takeLast(stateCount) &&
                                    actual.takesSavedValue == (destination.join?.let { sourceBlocksById.getValue(it).parameters.size == stateCount + 1 } == true)
                                is MirCleanupResume.Return -> actual is JvmCleanupResume.Return &&
                                    actual.target == destination.target && actual.stateSlots == destination.stateSlots
                                is MirCleanupResume.Raise -> actual is JvmCleanupResume.Raise &&
                                    actual.target == destination.target && actual.stateSlots == destination.stateSlots
                                is MirCleanupResume.Loop -> actual is JvmCleanupResume.Loop &&
                                    actual.direction == destination.direction && actual.target == destination.target &&
                                    actual.stateSlots == destination.stateSlots
                            }
                            require(capture.port == emittedCapture.port && sameDestination) {
                                "JVM lowering changes a cleanup capture or resume destination in block ${block.id}"
                            }
                            val parameters = sourceBlocksById.getValue(capture.port).parameters
                            val firstState = parameters.size - stateCount
                            // Control-flow validation also checks this port's physical binding against MIR.
                            val payload = if (firstState == 1) blocksById.getValue(capture.port).parameters.firstOrNull() else null
                            require(firstState in 0..1 && emittedCapture.payload == payload &&
                                emittedCapture.stateIndices == (firstState until parameters.size)) {
                                "JVM lowering changes saved cleanup operands in block ${block.id}"
                            }
                            val tag = if (successCount < 2) null else when (val resume = capture.resume) {
                                is MirCleanupResume.Next -> JvmCleanupTag.Next
                                is MirCleanupResume.Return -> JvmCleanupTag.Return
                                is MirCleanupResume.Raise -> null
                                is MirCleanupResume.Loop -> when (resume.direction) {
                                    CleanupLoopTransfer.BACK -> JvmCleanupTag.Back
                                    CleanupLoopTransfer.EXIT -> JvmCleanupTag.Exit
                                }
                            }
                            require(emittedCapture.tag == tag) {
                                "JVM lowering changes a saved cleanup tag in block ${block.id}"
                            }
                        }
                    }
                    is MirEffectTerminator.CleanupExit -> {
                        require(terminator is JvmEffectTerminator.CleanupExit && terminator.owner == end.owner) {
                            "JVM lowering changes the owner of the cleanup exit in block ${block.id}"
                        }
                    }
                    is MirEffectTerminator.Raise -> {
                        require(terminator is JvmEffectTerminator.Raise) {
                            "JVM lowering changes the exceptional edge in block ${block.id}"
                        }
                        checkExceptionalEdge(end.exceptional, terminator.exceptional, "exceptional edge in block ${block.id}")
                        checkValue(end.value, terminator.value, "JVM lowering changes the thrown receiver in block ${block.id}")
                    }
                    is MirEffectTerminator.Jump -> {
                        require(terminator is JvmEffectTerminator.Jump) {
                            "JVM lowering changes the jump in block ${block.id}"
                        }
                        checkEdge(end.edge, terminator.edge, "jump in block ${block.id}")
                    }
                    is MirEffectTerminator.Loop -> {
                        require(terminator is JvmEffectTerminator.Loop && terminator.exit == end.exit) {
                            "JVM lowering changes the loop exit in block ${block.id}"
                        }
                        checkEdge(end.enter, terminator.enter, "loop entry in block ${block.id}")
                    }
                }
            }
        }
    }
}
