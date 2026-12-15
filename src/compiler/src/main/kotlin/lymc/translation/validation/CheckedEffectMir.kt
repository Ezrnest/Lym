package lymc.translation.validation

import java.util.IdentityHashMap
import lymc.installation.CheckedEffectArrayIndex
import lymc.installation.CheckedEffectExecutionEntry
import lymc.installation.CheckedEffectTarget
import lymc.installation.CheckedExternalEffectTarget
import lymc.installation.CheckedRuntimeVirtualInvocation
import lymc.installation.PureRuntimeFunction
import lymc.installation.RuntimeCall
import lymc.installation.RuntimeCallable
import lymc.installation.RuntimeCallTarget
import lymc.installation.RuntimeNominalClassTemplate
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeValueType
import lymc.installation.nominalReferences
import lymc.mir.CleanupLoopTransfer
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallConvention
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
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirErasedType
import lymc.mir.MirFunction
import lymc.mir.MirFunctionReturnTarget
import lymc.mir.MirNominalLayout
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
import lymc.mir.nominalLocalTypes
import lymc.mir.projectEffectState
import lymc.mir.valueType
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
import lymc.translation.toMirType
import lymc.translation.toMirTypeArguments

/** A checked relation between installed workers and the actual candidate program. */
class CheckedEffectMir private constructor(
    override val program: MirProgram,
    val pureBodies: CheckedPureBodies?,
    private val entryKind: EffectMirEntryKind,
    publicClasses: Set<MirNominalType> = emptySet(),
    superImplementations: Map<Int, String> = emptyMap(),
) : CheckedExecutableMir {
    override val roots: List<Int> get() = program.roots
    override val publicClasses: Set<MirNominalType> = java.util.Set.copyOf(publicClasses)
    /** Direct parent calls use the public declaration, even when the implementing worker is private.
     * These are verified virtual bodies, never application roots or additional source declarations. */
    val superImplementations: Map<Int, String> = java.util.Map.copyOf(superImplementations)
    val entry: MirFunction get() = program.functions[checkNotNull(roots.firstOrNull()) { "checked MIR has no callable entry" }]

    fun requireApplicationEntry() = require(entryKind == EffectMirEntryKind.APPLICATION) {
        "effect MIR has no checked application entry"
    }

    fun requireLibraryEntry() = require(entryKind == EffectMirEntryKind.LIBRARY) {
        "effect MIR has no checked library entry"
    }

    companion object {
        private data class LoopDestination(val block: Int, val types: List<MirEffectType?>)
        private sealed interface LoopBackTarget {
            val destination: LoopDestination

            data class Header(override val destination: LoopDestination) : LoopBackTarget
            data class Capture(override val destination: LoopDestination) : LoopBackTarget
        }
        private data class LoopEdges(val back: LoopBackTarget?, val exit: LoopDestination?)
        private data class ExceptionTarget(val block: Int, val carrier: MirNominalType, val state: List<MirEffectType?>)

        fun verifyErasure(source: CheckedEffectExecutionEntry, candidate: MirProgram): CheckedEffectMir =
            verifyErasure(listOf(source), emptyList(), candidate, EffectMirEntryKind.APPLICATION)

        fun verifyLibraryErasure(source: CheckedEffectExecutionEntry, candidate: MirProgram): CheckedEffectMir =
            verifyErasure(listOf(source), emptyList(), candidate, EffectMirEntryKind.LIBRARY)

        internal fun verifyLibraryErasure(
            effects: List<CheckedEffectExecutionEntry>, pure: List<PureRuntimeFunction>, candidate: MirProgram,
            publicClasses: List<RuntimeNominalType> = emptyList(),
            nominalTemplates: List<RuntimeNominalClassTemplate> = emptyList(),
        ): CheckedEffectMir = verifyErasure(effects, pure, candidate, EffectMirEntryKind.LIBRARY, publicClasses, nominalTemplates)

        private fun verifyErasure(
            effectRoots: List<CheckedEffectExecutionEntry>, declaredPureRoots: List<PureRuntimeFunction>,
            candidate: MirProgram, kind: EffectMirEntryKind,
            publicClasses: List<RuntimeNominalType> = emptyList(),
            nominalTemplates: List<RuntimeNominalClassTemplate> = emptyList(),
        ): CheckedEffectMir {
            val names = effectRoots.map { it.sir.name.value } + declaredPureRoots.map { it.name.value }
            fun reject(detail: String): Nothing =
                throw IllegalArgumentException("MIR correspondence for '${names.joinToString()}': $detail")
            val targets = candidate.roots.map(candidate.functions::get)
            if (names != targets.map { it.name } || names.distinct().size != names.size ||
                targets.take(effectRoots.size).any { it.convention != MirCallConvention.EFFECTFUL } ||
                targets.drop(effectRoots.size).any { it.convention != MirCallConvention.ORDINARY }) {
                reject("changed entry identity")
            }
            if (kind == EffectMirEntryKind.APPLICATION) {
                effectRoots.single().applicationEntryProblem()?.let(::reject)
            }
            val functions = candidate.functions.filter { it.convention == MirCallConvention.EFFECTFUL }.associateBy { it.name }
            val pureFunctions = candidate.functions.withIndex().filter { it.value.convention == MirCallConvention.ORDINARY }
                .associate { it.index to it.value }
            val layouts = candidate.layouts.associateBy { it.nominal }
            val usedFunctions = mutableMapOf<String, CheckedEffectTarget>()
            val pending = ArrayDeque<CheckedEffectTarget>(effectRoots)
            val usedLayouts = mutableMapOf<MirNominalType, RuntimeNominalType>()
            val publicOwners = publicClasses.mapTo(linkedSetOf(), RuntimeNominalType::mirIdentity)
            val superImplementations = linkedMapOf<Int, String>()
            fun checkLayout(type: RuntimeNominalType, rejectLayout: (String) -> Nothing) {
                checkNominalLayout(type, layouts, usedLayouts, followVirtual = { index, worker, member ->
                    if (candidate.functions.getOrNull(index)?.name != worker.sir.name.value) {
                        rejectLayout("changed worker for virtual slot of '${type.name}'")
                    }
                    val owner = member.owner.mirIdentity()
                    if (owner in publicOwners && layouts.getValue(owner).open) {
                        superImplementations[index] = member.method.value
                    }
                    pending.addLast(worker)
                }, reject = rejectLayout)
            }
            for (type in publicClasses) checkLayout(type, ::reject)
            checkNominalTemplates(nominalTemplates, candidate.nominalTemplates, { checkLayout(it, ::reject) }, ::reject)
            fun drainEffects(followPure: (Int, RuntimeCallTarget) -> Unit) {
                while (pending.isNotEmpty()) {
                    val worker = pending.removeFirst()
                    val target = worker.name.value
                    val previous = usedFunctions.putIfAbsent(target, worker)
                    if (previous != null) {
                        if (!previous.sameInstalledTarget(worker)) reject("conflicting installed call target '$target'")
                        continue
                    }
                    val function = functions[target] ?: reject("missing checked call target '$target'")
                    verifyFunction(worker, function, candidate.functions, layouts, ::checkLayout, pending::addLast, followPure)
                }
            }
            val pureRoots = candidate.roots.drop(effectRoots.size).zip(declaredPureRoots).toMap()
            val pure = CheckedPureBodies.verifyErasure(pureRoots, pureFunctions, layouts, usedLayouts, ::checkLayout, ::drainEffects)
            if (functions.keys != usedFunctions.keys) {
                reject("changed the set of checked functions")
            }
            if (layouts.keys != usedLayouts.keys) reject("added unused nominal layouts")
            return CheckedEffectMir(candidate.projectEffectState(), pure.takeIf { pureFunctions.isNotEmpty() }, kind,
                publicOwners, superImplementations)
        }

        private fun verifyFunction(
            target: CheckedEffectTarget,
            function: MirFunction,
            functions: List<MirFunction>,
            layouts: Map<MirNominalType, MirNominalLayout>,
            checkLayout: (RuntimeNominalType, (String) -> Nothing) -> Unit,
            followCall: (CheckedEffectTarget) -> Unit,
            followPure: (Int, RuntimeCallTarget) -> Unit,
        ) {
            fun reject(detail: String): Nothing =
                throw IllegalArgumentException("effect MIR correspondence for '${target.name}': $detail")
            fun verifyLayout(installed: RuntimeNominalType) =
                checkLayout(installed, ::reject)

            if (function.importedInterface != (target is CheckedExternalEffectTarget)) reject("changed imported interface status")
            if (function.typeBinders != target.executableTypeBinders) reject("changed authored type binders")
            val publicException = target.publicExceptionClass()
            if (target.publicExceptionBound != null && publicException == null && target.mayEscape) {
                reject("missing installed public exception carrier")
            }
            val exceptionClass = when (target) {
                is CheckedExternalEffectTarget -> publicException
                is CheckedEffectExecutionEntry -> if (target.sir.errorType != null) {
                    target.exceptionClass() ?: reject("missing installed exception carrier")
                } else null
            }
            val exceptionType = exceptionClass?.mirIdentity()
            if (function.exceptionType != exceptionType) reject("changed function exception carrier")
            if (function.mayEscape != target.mayEscape) reject("changed function exception escape")
            if (function.publicExceptionType != publicException?.mirIdentity()) reject("changed public exception carrier")
            val result = target.effectResultType(::verifyLayout) ?: reject("unsupported result layout")
            val sourceParameters = target.sourceInterface.arguments.parameterTypes.indices.map { index ->
                target.effectParameterType(index, ::verifyLayout) ?: reject("unsupported parameter ${index + 1}")
            }
            val parameters = sourceParameters.filter { it != MirEffectType.Erased }
            if (function.parameterTypes != parameters || function.returnType != result) reject("changed retained signature")
            exceptionClass?.let(::verifyLayout)
            publicException?.let(::verifyLayout)
            if (target is CheckedExternalEffectTarget) {
                if (function.blocks.isNotEmpty()) reject("an imported interface cannot supply a worker body")
                return
            }
            val source = target as CheckedEffectExecutionEntry
            val sir = source.sir
            val boundMethods = IdentityHashMap<SirEffectTerminator.BindMethod, MirEffectBinding>()
            val nominalLocals by lazy(LazyThreadSafetyMode.NONE, function::nominalLocalTypes)
            val blocks = function.blocks.associateBy { it.id }
            val usedBlocks = mutableSetOf<Int>()

            fun effectFunctionAt(index: Int): MirFunction? = functions.getOrNull(index)?.takeIf { it.convention == MirCallConvention.EFFECTFUL }

            fun enter(id: Int): MirEffectBlock {
                val block = blocks[id] ?: reject("missing MIR block $id")
                if (!usedBlocks.add(id)) reject("reused MIR block $id across source regions")
                return block
            }

            fun resultOf(type: RuntimeValueType?): MirResultType? = type.toEffectResult(::verifyLayout)

            fun checkField(expected: SirEffectTerminator.FieldRequest, actual: MirEffectField, index: Int) {
                val resolved = source.fieldOf(expected) ?: reject("missing installed field at block $index")
                verifyLayout(resolved.owner)
                val identity = resolved.owner.mirIdentity()
                if (actual != layouts[identity]?.fields?.getOrNull(resolved.slot)) {
                    reject("changed nominal field at block $index")
                }
            }

            val entryBlock = blocks[0] ?: reject("missing entry block")

            fun normalJoin(type: MirResultType, target: Int?, index: Int, state: List<MirEffectType?> = emptyList()): MirEffectBlock {
                val join = target?.let(blocks::get) ?: reject("missing normal join at block $index")
                val parameters = listOfNotNull(type.effectReply()) + state.filterNotNull()
                if (join.parameters.map { it.type } != parameters) reject("changed normal join parameters at block $index")
                return join
            }

            fun normalJoin(
                site: SirEffectTerminator, target: Int?, index: Int, state: List<MirEffectType?> = emptyList(),
            ): Pair<MirEffectBlock, MirResultType> {
                val type = resultOf(source.runtimeReplyTypeOf(site)) ?: reject("unsupported normal join type at block $index")
                return normalJoin(type, target, index, state) to type
            }

            fun localStateTypes(site: SirEffectTerminator, size: Int): List<MirEffectType?> = List(size) { slot ->
                val nominal = source.localStateNominalTypeOf(site, slot)
                if (nominal != null) {
                    verifyLayout(nominal)
                    MirEffectType.Nominal(nominal.mirIdentity())
                } else {
                    val type = resultOf(source.runtimeLocalStateTypeOf(site, slot))
                        ?: reject("unsupported local state type at slot ${slot + 1}")
                    type.effectReply()
                }
            }

            fun verifyRegion(
                sourceBlocks: List<SirEffectBlock>,
                first: Int,
                captures: Map<Int, Int?>,
                firstSourceSlot: Int,
                resultType: MirResultType,
                enclosingJoin: MirEffectBlock? = null,
                exceptionTarget: ExceptionTarget? = null,
                handlerPayload: MirEffectType.Nominal? = null,
                loop: LoopEdges? = null,
                entryParameterTypes: List<MirEffectType> = listOfNotNull(handlerPayload),
                allowWorkerCompletion: Boolean = true,
                functionReturn: MirFunctionReturnTarget = MirFunctionReturnTarget.Direct,
                stateOnExit: List<MirEffectType?> = emptyList(),
                stateOnEntry: List<MirEffectType?> = emptyList(),
            ) {
                var block = enter(first)
                if (block.parameters.map { it.type } != entryParameterTypes + stateOnEntry.filterNotNull()) {
                    reject("changed region entry parameters at block $first")
                }
                var instructions = block.instructions.iterator()
                // A null binding marks an erased Unit; raw allocation replies have no source binding here.
                val sourceLocals = captures.toMutableMap()
                var sourceSlot = firstSourceSlot
                if (handlerPayload != null) sourceLocals[sourceSlot++] = block.parameters.first().slot
                fun bindReplies(types: List<MirEffectType?>, start: Int = 0) {
                    val bindings = block.parameters.listIterator(start)
                    for (type in types) {
                        // Consume every physical parameter before erasing a singleton field.
                        val binding = if (type == null) null else bindings.next()
                        sourceLocals[sourceSlot++] = binding?.takeUnless { it.type == MirEffectType.Data(effectUnitType) }?.slot
                    }
                }
                bindReplies(stateOnEntry, entryParameterTypes.size)

                fun sameValue(
                    site: SirEffectTerminator, expected: SirValue, actual: MirValue, type: MirResultType? = null,
                ): Boolean {
                    if (type == MirErasedType) return actual == MirValue.ErasedOperand
                    return when (expected) {
                        is SirValue.Local -> {
                            if (type == effectUnitType && sourceLocals.containsKey(expected.index) && sourceLocals[expected.index] == null) {
                                matchingConstructionOperands(effectUnitType, MirConstructor(MirBuiltinScalars.unitConstructor),
                                    array = null, actual = actual)?.isEmpty() == true
                            } else actual is MirValue.BlockLocal && actual.slot == sourceLocals[expected.index]
                        }
                        is SirValue.Natural -> actual is MirValue.Natural && actual.value == expected.value &&
                            actual.type == MirBuiltinScalars.naturalType && (type == null || type == actual.type)
                        is SirValue.Text -> actual == MirValue.Text(expected.value) &&
                            (type == null || type == MirBuiltinScalars.textType)
                        is SirValue.SameRef -> actual is MirValue.SameRef && (type == null || type == MirBuiltinScalars.booleanType) &&
                            sameValue(site, expected.left, actual.left) && sameValue(site, expected.right, actual.right)
                        is SirValue.Projection -> {
                            val evaluation = site as? SirEffectTerminator.Evaluate ?: return false
                            val projection = source.projectionOf(evaluation) ?: return false
                            actual is MirValue.ReadField && actual.receiverType == projection.receiverType.toMirType() &&
                                actual.slot == projection.slot && sameValue(site, expected.receiver, actual.receiver)
                        }
                        is SirValue.Constructor -> {
                            val construction = source.constructionOf(site, expected) ?: return false
                            val dataType = resultOf(construction.type) as? MirDataType ?: return false
                            if (type != null && type != dataType) return false
                            val constructor = construction.constructor.toMirConstructor()
                            val fields = matchingConstructionOperands(dataType, constructor, construction.type.array, actual)
                                ?: return false
                            fields.size == construction.operands.size && fields.indices.all { index ->
                                sameValue(site, construction.operands[index], fields[index], constructor.fields[index])
                            }
                        }
                        else -> false
                    }
                }

                fun returnsUnit(value: SirValue?): Boolean = value == null || value.isUnitConstructor() || (value is SirValue.Local &&
                    sourceLocals.containsKey(value.index) && sourceLocals[value.index] == null)

                fun checkStateOperands(
                    site: SirEffectTerminator, state: List<SirValue.Local>, types: List<MirEffectType?>,
                    arguments: Iterator<MirValue>, role: String,
                ) {
                    if (state.size != types.size) reject("changed $role state arity")
                    for ((slot, type) in types.withIndex()) {
                        val local = state[slot]
                        val same = if (type == null) returnsUnit(local) else
                            arguments.hasNext() && sameValue(site, local, arguments.next())
                        if (!same) reject("changed $role state operand ${slot + 1}")
                    }
                }

                fun checkExit(
                    site: SirEffectTerminator, value: SirValue?, target: Int?, type: MirResultType,
                    state: List<SirValue.Local> = emptyList(), stateTypes: List<MirEffectType?> = emptyList(),
                ) {
                    if (target == null) {
                        if (state.isNotEmpty() || stateTypes.isNotEmpty()) reject("changed control exit state arity")
                        if (!type.hasEffectReply()) {
                            if (block.terminator != MirEffectTerminator.ReturnUnit || (type == effectUnitType && !returnsUnit(value))) {
                                reject("changed erased return")
                            }
                            return
                        }
                        val returned = block.terminator as? MirEffectTerminator.Return ?: reject("changed normal exit")
                        if (value == null || !sameValue(site, value, returned.value, type)) reject("changed return operand")
                        return
                    }
                    val jump = block.terminator as? MirEffectTerminator.Jump ?: reject("arm exit needs a join jump")
                    if (jump.target != target) reject("changed arm exit target")
                    val arguments = jump.arguments.iterator()
                    fun argument(): MirValue {
                        if (!arguments.hasNext()) reject("changed arm exit arity")
                        return arguments.next()
                    }
                    if (type == effectUnitType) {
                        if (!returnsUnit(value)) reject("changed erased Unit arm exit")
                    } else if (type != MirErasedType) {
                        if (value == null || !sameValue(site, value, argument(), type)) reject("changed arm exit operand")
                    }
                    checkStateOperands(site, state, stateTypes, arguments, "control exit")
                    if (arguments.hasNext()) reject("changed arm exit arity")
                }

                fun checkRequest(end: SirEffectTerminator.Request, index: Int) {
                    if (end.next.target != index + 1 || !instructions.hasNext()) {
                        reject("changed operation sequence at block $index")
                    }
                    val instruction = instructions.next()
                    fun checkArrayOffset(
                        site: SirEffectTerminator.Request, actual: MirValue, offset: SirValue.Local, checked: CheckedEffectArrayIndex?,
                        operation: String,
                    ) {
                        val layout = checked ?: reject("missing installed array index at block $index")
                        val type = layout.type.toEffectData() ?: reject("unsupported array index layout at block $index")
                        if (actual !is MirValue.ReadField || actual.receiverType != type ||
                            actual.slot != layout.valueSlot || !sameValue(site, offset, actual.receiver)) {
                            reject("changed $operation index at block $index")
                        }
                    }
                    fun checkArraySlot(
                        site: SirEffectTerminator.ArraySlotRequest, field: MirEffectField, receiver: MirValue.BlockLocal,
                        offset: MirValue,
                    ): MirEffectType {
                        checkField(site, field, index)
                        if (!sameValue(site, site.receiver, receiver)) reject("changed array field receiver at block $index")
                        checkArrayOffset(site, offset, site.index, source.arrayIndexOf(site), "array field")
                        return field.arrayElementType()
                            ?: reject("unsupported array field at block $index")
                    }
                    fun indexedArray(site: SirEffectTerminator.Request): MirDataType =
                        resultOf(source.indexedArrayOf(site)) as? MirDataType ?: reject("missing indexed layout at block $index")

                    fun indexedContents(site: SirEffectTerminator.Request): MirDataType =
                        resultOf(source.indexedContentsOf(site)) as? MirDataType ?: reject("missing indexed backing at block $index")

                    fun checkIndexedSlot(
                        site: SirEffectTerminator.IndexedSlotRequest, array: MirDataType, receiver: MirValue.BlockLocal, offset: MirValue,
                    ): MirEffectType {
                        if (array != indexedArray(site) || !sameValue(site, site.receiver, receiver)) {
                            reject("changed indexed receiver at block $index")
                        }
                        checkArrayOffset(site, offset, site.index, source.indexedIndexOf(site), "indexed object")
                        return array.array?.element?.effectOperandType() ?: reject("unsupported indexed element at block $index")
                    }
                    when (end) {
                        is SirEffectTerminator.AllocateObject -> {
                            val target = if (source.indexedArrayOf(end) != null) {
                                val actual = instruction as? MirEffectInstruction.AllocateIndexed
                                    ?: reject("changed indexed allocation at block $index")
                                val initial = end.arguments.singleOrNull() as? SirValue.Local
                                    ?: reject("missing evaluated indexed initializer at block $index")
                                if (actual.target.type != MirEffectType.Data(indexedArray(end)) ||
                                    actual.sourceType != indexedContents(end) || !sameValue(end, initial, actual.initial)) {
                                    reject("changed indexed allocation initializer or layout at block $index")
                                }
                                actual.target
                            } else {
                                val actual = instruction as? MirEffectInstruction.Allocate ?: reject("changed allocation at block $index")
                                val installed = source.allocationOf(end) ?: reject("missing installed allocation '${end.owner}'")
                                if (!installed.hasRuntimeStorage()) reject("unsupported installed allocation '${end.owner}'")
                                val identity = installed.mirIdentity()
                                if (actual.nominal != identity || actual.target.type != MirEffectType.Nominal(identity)) {
                                    reject("changed allocation identity at block $index")
                                }
                                verifyLayout(installed)
                                if (actual.arguments.size != end.arguments.size ||
                                    end.arguments.zip(actual.arguments).any { (expected, supplied) -> !sameValue(end, expected, supplied) }) {
                                    reject("changed constructor operands at block $index")
                                }
                                actual.target
                            }
                            sourceSlot++ // Erase the raw address witness, then bind the reference from this allocation.
                            sourceLocals[sourceSlot++] = target.slot
                        }
                        is SirEffectTerminator.ReadField -> {
                            val actual = instruction as? MirEffectInstruction.Read ?: reject("changed read at block $index")
                            checkField(end, actual.field, index)
                            if (!sameValue(end, end.receiver, actual.receiver)) reject("changed receiver at block $index")
                            if (actual.target.type != actual.field.type) reject("changed field reply type at block $index")
                            sourceLocals[sourceSlot++] = actual.target.slot
                        }
                        is SirEffectTerminator.WriteField -> {
                            val actual = instruction as? MirEffectInstruction.Write ?: reject("changed write at block $index")
                            checkField(end, actual.field, index)
                            if (!sameValue(end, end.receiver, actual.receiver)) reject("changed receiver at block $index")
                            if (!sameValue(end, end.value, actual.value)) reject("changed written value at block $index")
                            sourceLocals[sourceSlot++] = null // The write executes; its Unit reply has no runtime slot.
                        }
                        is SirEffectTerminator.ReadArraySlot -> {
                            val actual = instruction as? MirEffectInstruction.ReadArrayField ?: reject("changed slot read at block $index")
                            val element = checkArraySlot(end, actual.field, actual.receiver, actual.index)
                            if (actual.target.type != element) reject("changed slot reply type at block $index")
                            sourceLocals[sourceSlot++] = actual.target.slot
                        }
                        is SirEffectTerminator.WriteArraySlot -> {
                            val actual = instruction as? MirEffectInstruction.UpdateArrayField ?: reject("changed slot write at block $index")
                            val element = checkArraySlot(end, actual.field, actual.receiver, actual.index)
                            if (!sameValue(end, end.value, actual.replacement, element.valueType())) {
                                reject("changed slot replacement at block $index")
                            }
                            sourceLocals[sourceSlot++] = null
                        }
                        is SirEffectTerminator.ReadIndexedSlot -> {
                            val actual = instruction as? MirEffectInstruction.ReadIndexed ?: reject("changed indexed read at block $index")
                            val element = checkIndexedSlot(end, actual.arrayType, actual.receiver, actual.index)
                            if (actual.target.type != element) reject("changed indexed read reply at block $index")
                            sourceLocals[sourceSlot++] = actual.target.slot
                        }
                        is SirEffectTerminator.WriteIndexedSlot -> {
                            val actual = instruction as? MirEffectInstruction.WriteIndexed ?: reject("changed indexed write at block $index")
                            val element = checkIndexedSlot(end, actual.arrayType, actual.receiver, actual.index)
                            if (!sameValue(end, end.value, actual.value, element.valueType())) reject("changed indexed value at block $index")
                            sourceLocals[sourceSlot++] = null
                        }
                        is SirEffectTerminator.SnapshotIndexed -> {
                            val actual = instruction as? MirEffectInstruction.SnapshotIndexed ?: reject("changed indexed snapshot at block $index")
                            if (actual.sourceType != indexedArray(end) || actual.target.type != MirEffectType.Data(indexedContents(end)) ||
                                !sameValue(end, end.receiver, actual.receiver)) {
                                reject("changed indexed snapshot receiver or layout at block $index")
                            }
                            sourceLocals[sourceSlot++] = actual.target.slot
                        }
                    }
                }

                fun checkExceptional(
                    site: SirEffectTerminator, edge: MirEffectEdge?, target: ExceptionTarget?, state: List<SirValue.Local>,
                    operation: String, index: Int,
                ) {
                    if (edge?.target != target?.block) reject("changed $operation exceptional edge at block $index")
                    val arguments = edge?.arguments.orEmpty().iterator()
                    checkStateOperands(site, state, target?.state.orEmpty(), arguments, "$operation exceptional")
                    if (arguments.hasNext()) reject("changed $operation exceptional edge at block $index")
                }

                fun checkInvocation(end: SirEffectTerminator.Invocation, index: Int) {
                    val boundSite = end as? SirEffectTerminator.InvokeBound
                    val role = if (boundSite != null) "bound call" else "direct call"
                    if (end.next.target != index + 1 || index == sourceBlocks.lastIndex || !instructions.hasNext()) {
                        reject("changed operation sequence at $role block $index")
                    }
                    val invocation = source.invocationOf(end) ?: reject("no installed $role at block $index")
                    val callee = invocation.target
                    val receiverOffset = invocation.receiverOffset
                    val typeArguments = invocation.typeArguments.toMirTypeArguments(::verifyLayout)
                    val instances = invocation.nominalInstantiations.toMirNominalInstantiations(::verifyLayout)

                    fun checkOperands(
                        function: Int, arguments: List<MirValue>, exceptional: MirEffectEdge?, reply: MirEffectBinding?,
                        publicException: MirNominalType?,
                    ) {
                        val target = effectFunctionAt(function)
                        if (target?.name != callee.name.value) {
                            reject("changed $role target at block $index")
                        }
                        val declared = invocation.exception?.let { installed ->
                            verifyLayout(installed)
                            installed.mirIdentity()
                        }
                        val actual = if (!callee.mayEscape) null else when (callee) {
                            is CheckedExternalEffectTarget -> callee.publicExceptionClass()?.mirIdentity()
                            is CheckedEffectExecutionEntry -> callee.exceptionClass()?.mirIdentity()
                        }
                        if (publicException != declared.takeUnless { it == actual }) {
                            reject("changed $role public exception carrier at block $index")
                        }
                        checkExceptional(end, exceptional, exceptionTarget.takeIf { declared != null },
                            end.failureState.takeIf { declared != null }.orEmpty(), role, index)
                        if (end.arguments.size != callee.sourceInterface.arguments.parameterTypes.size - receiverOffset) {
                            reject("changed $role argument count at block $index")
                        }
                        val actualArguments = arguments.iterator()
                        for ((position, operand) in end.arguments.withIndex()) {
                            val parameter = callee.effectParameterType(position + receiverOffset, ::verifyLayout)
                                ?: reject("unsupported parameter of '${end.target}'")
                            if (parameter == MirEffectType.Erased) continue
                            val type = parameter.instantiateTypeParameters(typeArguments, instances)
                                ?: reject("unsupported parameter of '${end.target}'")
                            if (!actualArguments.hasNext()) reject("changed $role argument count at block $index")
                            val actual = actualArguments.next()
                            if (!sameValue(end, operand, actual, (type as? MirEffectType.Value)?.type) ||
                                (type is MirEffectType.Nominal && (actual !is MirValue.BlockLocal || nominalLocals[actual.slot] != type.nominal))) {
                                reject("changed $role argument ${position + 1} at block $index")
                            }
                        }
                        if (actualArguments.hasNext()) reject("changed $role argument count at block $index")
                        val result = callee.effectResultType(::verifyLayout)?.instantiateTypeParameters(typeArguments, instances)
                            ?: reject("unsupported result of '${end.target}'")
                        if (reply?.type != result.effectReply()) reject("changed $role reply type at block $index")
                        sourceLocals[sourceSlot++] = reply?.slot
                    }

                    val instruction = instructions.next()
                    if (boundSite == null) {
                        val call = instruction as? MirEffectInstruction.Call ?: reject("changed call at block $index")
                        if (call.typeArguments != typeArguments || call.nominalInstantiations != instances) {
                            reject("changed checked type arguments at block $index")
                        }
                        checkOperands(call.function, call.arguments, call.exceptional, call.target, call.publicException)
                        followCall(callee)
                    } else {
                        val call = instruction as? MirEffectInstruction.InvokeBound ?: reject("changed bound call at block $index")
                        val capture = invocation.binding?.let(boundMethods::get)
                            ?: reject("bound call lacks its checked method binding at block $index")
                        if (call.type != capture.type || call.handle.slot != capture.slot || !sameValue(end, boundSite.handle, call.handle)) {
                            reject("changed bound method handle at block $index")
                        }
                        checkOperands(call.type.function, call.arguments, call.exceptional, call.target, call.publicException)
                    }
                }

                fun checkVirtualInvocation(
                    end: SirEffectTerminator.Invocation, invocation: CheckedRuntimeVirtualInvocation, index: Int,
                ) {
                    if (end.next.target != index + 1 || index == sourceBlocks.lastIndex || !instructions.hasNext()) {
                        reject("changed operation sequence at virtual call block $index")
                    }
                    if (end.target != invocation.target || end.capturesFailure || end.failureState.isNotEmpty()) {
                        reject("changed source method or exceptional exit at virtual call block $index")
                    }
                    val call = instructions.next() as? MirEffectInstruction.InvokeVirtual ?: reject("changed virtual call at block $index")
                    val receiver = invocation.receiverType
                    verifyLayout(receiver)
                    val receiverType = receiver.mirIdentity()
                    val receiverSlot = when (end) {
                        is SirEffectTerminator.InvokeVirtual -> {
                            if (invocation.binding != null || end.receiver != invocation.receiver) {
                                reject("changed direct receiver at virtual call block $index")
                            }
                            sourceLocals[end.receiver.index]
                        }
                        is SirEffectTerminator.InvokeBound -> {
                            val capture = invocation.binding?.let(boundMethods::get)
                                ?: reject("virtual call lacks its checked method binding at block $index")
                            if (capture.type != MirEffectType.Nominal(receiverType) || sourceLocals[end.handle.index] != capture.slot) {
                                reject("changed bound virtual receiver at block $index")
                            }
                            capture.slot
                        }
                        is SirEffectTerminator.Invoke -> reject("direct call uses a virtual slot at block $index")
                    }
                    if (call.receiverType != receiverType || call.slot != invocation.slot.value || call.receiver.slot != receiverSlot) {
                        reject("changed virtual slot or receiver at block $index")
                    }
                    val parameters = invocation.signature.mirParameters(::verifyLayout, ::reject)
                    if (call.arguments.size != end.arguments.size || call.arguments.size != parameters.size) {
                        reject("changed virtual argument count at block $index")
                    }
                    for ((position, operand) in end.arguments.withIndex()) {
                        if (!sameValue(end, operand, call.arguments[position], (parameters[position] as? MirEffectType.Value)?.type)) {
                            reject("changed virtual argument ${position + 1} at block $index")
                        }
                    }
                    val result = resultOf(invocation.runtimeReturnType()) ?: reject("unsupported virtual result at block $index")
                    if (call.target?.type != result.effectReply()) reject("changed virtual reply at block $index")
                    sourceLocals[sourceSlot++] = call.target?.slot
                }

                fun checkMethodBinding(end: SirEffectTerminator.BindMethod, index: Int) {
                    if (end.next.target != index + 1 || index == sourceBlocks.lastIndex || !instructions.hasNext()) {
                        reject("changed operation sequence at bound method block $index")
                    }
                    val instruction = instructions.next()
                    val virtual = end.virtual
                    val target = if (virtual == null) {
                        val binding = instruction as? MirEffectInstruction.BindMethod
                            ?: reject("changed method binding at block $index")
                        val installed = source.boundMethodOf(end) ?: reject("no installed method binding at block $index")
                        val callee = installed.target
                        val target = effectFunctionAt(binding.function)
                        if (installed.site !== end || callee.name != end.target || target?.name != callee.name.value) {
                            reject("changed bound method target at block $index")
                        }
                        val receiver = callee.effectParameterType(0)
                        val type = boundMethodType(binding.function, receiver) ?: reject("unsupported bound receiver at block $index")
                        if (binding.target.type != type) reject("changed bound method signature at block $index")
                        if (!sameValue(end, end.receiver, binding.receiver)) reject("changed captured receiver at block $index")
                        followCall(callee)
                        binding.target
                    } else {
                        val binding = instruction as? MirEffectInstruction.Bind
                            ?: reject("changed virtual method binding at block $index")
                        val installed = source.virtualBindingOf(end) ?: reject("no installed virtual binding at block $index")
                        verifyLayout(installed.receiverType)
                        if (installed.target != end.target || installed.slot != virtual.slot || installed.receiver != end.receiver ||
                            binding.target.type != MirEffectType.Nominal(installed.receiverType.mirIdentity()) ||
                            !sameValue(end, end.receiver, binding.value)) {
                            reject("changed captured virtual receiver or slot at block $index")
                        }
                        binding.target
                    }
                    if (boundMethods.put(end, target) != null) reject("reused bound method creation at block $index")
                    sourceLocals[sourceSlot++] = target.slot
                }

                fun checkedEvaluation(result: MirResultType, role: String, index: Int): Pair<MirValue, MirEffectBinding?> {
                    if (!instructions.hasNext()) reject("missing $role at block $index")
                    val (value, binding) = when (val instruction = instructions.next()) {
                        is MirEffectInstruction.Bind -> instruction.value to instruction.target
                        is MirEffectInstruction.Evaluate -> instruction.value to null
                        else -> reject("changed $role at block $index")
                    }
                    val reply = if (!result.hasEffectReply()) null else {
                        result.effectReply() ?: reject("unsupported pure evaluation result at block $index")
                    }
                    if (binding?.type != reply) reject("changed $role reply type at block $index")
                    return value to binding
                }

                fun checkPureCall(site: SirEffectTerminator, call: RuntimeCall, index: Int): MirEffectBinding? {
                    val (expression, binding) = checkedEvaluation(call.resultType.toMirResultType(), "pure call", index)
                    fun follow(target: Int, source: RuntimeCallTarget) {
                        if (functions.getOrNull(target)?.convention != MirCallConvention.ORDINARY) {
                            reject("changed pure call target at block $index")
                        }
                        followPure(target, source)
                    }
                    checkedCallOperands(call, expression, ::follow, ::verifyLayout, { reject("$it at block $index") }) { position, operand, actual ->
                        if (!sameValue(site, operand, actual, call.parameterTypes[position].toMirResultType())) {
                            reject("changed pure call argument ${position + 1} at block $index")
                        }
                    }
                    return binding
                }

                fun checkApplication(
                    site: SirEffectTerminator, function: SirValue.Local, operands: List<SirValue>,
                    callable: RuntimeCallable, steps: Int, index: Int,
                ): MirEffectBinding? {
                    callable.nominalReferences().forEach(::verifyLayout)
                    val type = callable.toMirType()
                    val (parameters, result) = type.applicationType(steps)
                    val (actual, binding) = checkedEvaluation(result, "callable application", index)
                    if (actual !is MirValue.Invoke) reject("changed callable application at block $index")
                    if (actual.type != type || actual.steps != steps) reject("changed callable signature or steps at block $index")
                    if (!sameValue(site, function, actual.function)) {
                        reject("changed callable operand at block $index")
                    }
                    if (actual.arguments.size != operands.size || operands.size != parameters.size) {
                        reject("changed callable argument count at block $index")
                    }
                    for ((position, operand) in operands.withIndex()) {
                        if (!sameValue(site, operand, actual.arguments[position], parameters[position])) {
                            reject("changed callable argument ${position + 1} at block $index")
                        }
                    }
                    return binding
                }

                fun checkLoopOperands(
                    site: SirEffectTerminator, expected: List<SirValue>, edge: MirEffectEdge, types: List<MirEffectType?>, label: String,
                ) {
                    if (expected.size != types.size || edge.arguments.size != types.count { it != null }) {
                        reject("changed $label operands")
                    }
                    val retained = edge.arguments.iterator()
                    for ((slot, type) in types.withIndex()) {
                        val value = expected[slot]
                        val same = when (type) {
                            null -> returnsUnit(value)
                            is MirEffectType.Value -> sameValue(site, value, retained.next(), type.type)
                            is MirEffectType.Nominal -> value is SirValue.Local && sameValue(site, value, retained.next())
                            is MirEffectType.BoundMethod -> false
                        }
                        if (!same) reject("changed $label operands")
                    }
                }

                for ((index, sourceBlock) in sourceBlocks.withIndex()) when (val end = sourceBlock.end) {
                    is SirEffectTerminator.FunctionReturn -> {
                        if (index != sourceBlocks.lastIndex || instructions.hasNext()) {
                            reject("changed operation count before function return")
                        }
                        if (functionReturn == MirFunctionReturnTarget.Unreachable) reject("missing function return capture")
                        checkExit(end, end.value, functionReturn.port, result, end.state, functionReturn.state)
                        return
                    }
                    is SirEffectTerminator.Return, SirEffectTerminator.ReturnUnit -> {
                        if (index != sourceBlocks.lastIndex || instructions.hasNext()) {
                            reject("changed operation count before return")
                        }
                        if (enclosingJoin == null && !allowWorkerCompletion) reject("terminal cleanup region has a normal exit")
                        val returned = end as? SirEffectTerminator.Return
                        checkExit(end, returned?.value, enclosingJoin?.id, resultType, returned?.state.orEmpty(), stateOnExit)
                        return
                    }
                    is SirEffectTerminator.Selection -> {
                        val branch = block.terminator as? MirEffectTerminator.Branch ?: reject("changed branch at block $index")
                        val firstArmSlot = if (end.proposition == null) {
                            if (!sameValue(end, end.subject, branch.guard, MirBuiltinScalars.booleanType)) {
                                reject("changed branch guard at block $index")
                            }
                            sourceSlot
                        } else {
                            val guard = branch.guard as? MirValue.IsVariant ?: reject("changed decision tag test at block $index")
                            val type = source.decisionDataTypeOf(end).toEffectDecisionData()
                                ?: reject("unsupported installed decision type at block $index")
                            if (guard.type != type || guard.constructor != effectDecisionTrueConstructor) {
                                reject("changed decision tag at block $index")
                            }
                            val sameDecision = when (val decision = end.subject) {
                                is SirValue.Local -> sameValue(end, decision, guard.value, type)
                                is SirValue.Call -> {
                                    val call = source.pureCallOf(end) ?: reject("no installed decision call '${decision.name}'")
                                    val reply = checkPureCall(end, call, index)
                                        ?: reject("decision call must have a runtime reply at block $index")
                                    reply.type == MirEffectType.Data(type) && guard.value == MirValue.BlockLocal(reply.slot)
                                }
                                else -> false
                            }
                            if (!sameDecision) reject("changed decision operand at block $index")
                            sourceSlot + 1 // The arm's proof has no corresponding runtime slot.
                        }
                        if (instructions.hasNext()) reject("changed operation sequence at branch $index")
                        if (end !is SirEffectTerminator.Conditional) {
                            if (branch.join != null || index != sourceBlocks.lastIndex) reject("changed terminal branch at block $index")
                            verifyRegion(end.whenTrue.blocks, branch.whenTrue, sourceLocals, firstArmSlot,
                                resultType, enclosingJoin, exceptionTarget, loop = loop,
                                allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn, stateOnExit = stateOnExit)
                            verifyRegion(end.whenFalse.blocks, branch.whenFalse, sourceLocals, firstArmSlot,
                                resultType, enclosingJoin, exceptionTarget, loop = loop,
                                allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn, stateOnExit = stateOnExit)
                            return
                        }
                        if (end.next.target != index + 1 || index == sourceBlocks.lastIndex) {
                            reject("changed operation sequence at branch $index")
                        }
                        val state = localStateTypes(end, end.state?.types.orEmpty().size)
                        val (join, joinedType) = normalJoin(end, branch.join, index, state)
                        verifyRegion(end.whenTrue.blocks, branch.whenTrue, sourceLocals, firstArmSlot, joinedType, join,
                            exceptionTarget, loop = loop, allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn,
                            stateOnExit = state)
                        verifyRegion(end.whenFalse.blocks, branch.whenFalse, sourceLocals, firstArmSlot, joinedType, join,
                            exceptionTarget, loop = loop, allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn,
                            stateOnExit = state)
                        block = enter(join.id)
                        instructions = block.instructions.iterator()
                        bindReplies(listOf(joinedType.effectReply()) + state)
                    }
                    is SirEffectTerminator.Match -> {
                        val match = block.terminator as? MirEffectTerminator.Match ?: reject("changed match at block $index")
                        val installed = source.matchOf(end) ?: reject("no installed match at block $index")
                        val type = resultOf(installed.type) as? MirDataType ?: reject("unsupported installed match at block $index")
                        if (match.subjectType != type || !sameValue(end, end.subject, match.subject) ||
                            match.excluded != installed.excluded.map { it.value } ||
                            match.cases.map { it.constructor } != installed.cases.map { it.name.value } || instructions.hasNext()) {
                            reject("changed constructor match operand, cases or operation sequence at block $index")
                        }
                        val join = end.join
                        val state = if (join == null) stateOnExit else localStateTypes(end, join.state?.types.orEmpty().size)
                        val joined = if (join == null) {
                            if (match.join != null || index != sourceBlocks.lastIndex) reject("changed terminal match at block $index")
                            null
                        } else {
                            if (join.next.target != index + 1 || index == sourceBlocks.lastIndex) reject("changed match join at block $index")
                            normalJoin(end, match.join, index, state)
                        }
                        for ((caseIndex, case) in end.cases.withIndex()) {
                            val retained = installed.cases[caseIndex].fields.associate { field ->
                                field.sourceIndex to (field.type.toMirResultType().effectOperandType()
                                    ?: reject("unsupported installed match field at block $index"))
                            }
                            val fields = case.binders.indices.map(retained::get)
                            verifyRegion(case.region.blocks, match.cases[caseIndex].target, sourceLocals, sourceSlot,
                                joined?.second ?: resultType, joined?.first ?: enclosingJoin, exceptionTarget, loop = loop,
                                allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn,
                                stateOnExit = state, stateOnEntry = if (end.observesSubject) fields + null else fields)
                        }
                        if (joined == null) return
                        block = enter(joined.first.id)
                        instructions = block.instructions.iterator()
                        bindReplies(listOf(joined.second.effectReply()) + state)
                    }
                    is SirEffectTerminator.Handling -> {
                        if (instructions.hasNext()) reject("changed operation sequence at handler block $index")
                        val handle = block.terminator as? MirEffectTerminator.Handle ?: reject("changed handler at block $index")
                        val caught = end.caughtType?.let { type ->
                            source.exceptionClass(type) ?: reject("missing installed handler exception carrier")
                        } ?: exceptionClass ?: reject("missing installed handler exception carrier")
                        verifyLayout(caught)
                        val caughtType = caught.mirIdentity()
                        if (handle.exceptionType != caughtType) {
                            reject("changed handler exception carrier at block $index")
                        }
                        val state = localStateTypes(end, end.state?.types.orEmpty().size)
                        val joined = if (end is SirEffectTerminator.Handle) {
                            if (end.next.target != index + 1 || index == sourceBlocks.lastIndex) {
                                reject("changed operation sequence at handler block $index")
                            }
                            normalJoin(end, handle.join, index, state)
                        } else {
                            if (handle.join != null || index != sourceBlocks.lastIndex) reject("changed terminal handler at block $index")
                            null
                        }
                        val normalExit = joined?.first ?: enclosingJoin
                        val armType = joined?.second ?: resultType
                        val armState = if (joined != null) state else stateOnExit
                        verifyRegion(end.protected.blocks, handle.protected, sourceLocals, sourceSlot, armType, normalExit,
                            exceptionTarget = ExceptionTarget(handle.handler, caughtType, state), loop = loop,
                            allowWorkerCompletion = allowWorkerCompletion,
                            functionReturn = functionReturn, stateOnExit = armState)
                        verifyRegion(end.handler.blocks, handle.handler, sourceLocals, sourceSlot, armType, normalExit,
                            exceptionTarget = exceptionTarget, handlerPayload = MirEffectType.Nominal(caughtType), loop = loop,
                            allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn, stateOnExit = armState,
                            stateOnEntry = state)
                        if (joined == null) return
                        block = enter(joined.first.id)
                        instructions = block.instructions.iterator()
                        bindReplies(listOf(joined.second.effectReply()) + state)
                    }
                    is SirEffectTerminator.MatchException -> {
                        val match = block.terminator as? MirEffectTerminator.MatchException
                            ?: reject("changed exception match at block $index")
                        if (instructions.hasNext() || index != sourceBlocks.lastIndex) {
                            reject("changed operation sequence at exception match block $index")
                        }
                        val carrier = source.exceptionClass(end.sourceType) ?: reject("missing installed exception match carrier")
                        val subtype = source.exceptionClass(end.targetType) ?: reject("missing installed exception match subtype")
                        verifyLayout(carrier)
                        verifyLayout(subtype)
                        if (match.sourceType != carrier.mirIdentity() || match.targetType != subtype.mirIdentity() ||
                            !sameValue(end, end.subject, match.subject)) {
                            reject("changed exception match carrier, subtype or operand at block $index")
                        }
                        verifyRegion(end.matched.blocks, match.matched, sourceLocals, sourceSlot, resultType, enclosingJoin,
                            exceptionTarget, handlerPayload = MirEffectType.Nominal(match.targetType), loop = loop,
                            allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn, stateOnExit = stateOnExit)
                        verifyRegion(end.unmatched.blocks, match.unmatched, sourceLocals, sourceSlot, resultType, enclosingJoin,
                            exceptionTarget, loop = loop, allowWorkerCompletion = allowWorkerCompletion,
                            functionReturn = functionReturn, stateOnExit = stateOnExit)
                        return
                    }
                    is SirEffectTerminator.UpcastException -> {
                        val upcast = block.terminator as? MirEffectTerminator.UpcastException
                            ?: reject("changed exception upcast at block $index")
                        if (instructions.hasNext() || index != sourceBlocks.lastIndex) {
                            reject("changed operation sequence at exception upcast block $index")
                        }
                        val carrier = source.exceptionClass(end.sourceType) ?: reject("missing installed exception upcast carrier")
                        val ancestor = source.exceptionClass(end.targetType) ?: reject("missing installed exception upcast ancestor")
                        verifyLayout(carrier)
                        verifyLayout(ancestor)
                        if (upcast.sourceType != carrier.mirIdentity() || upcast.targetType != ancestor.mirIdentity() ||
                            !sameValue(end, end.subject, upcast.subject)) {
                            reject("changed exception upcast carrier, ancestor or operand at block $index")
                        }
                        verifyRegion(end.body.blocks, upcast.body, sourceLocals, sourceSlot, resultType, enclosingJoin,
                            exceptionTarget, handlerPayload = MirEffectType.Nominal(upcast.targetType), loop = loop,
                            allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn, stateOnExit = stateOnExit)
                        return
                    }
                    is SirEffectTerminator.Cleanup -> {
                        if (instructions.hasNext()) reject("changed operation sequence at cleanup block $index")
                        val actual = block.terminator as? MirEffectTerminator.Cleanup ?: reject("changed cleanup at block $index")
                        val localState = end.state
                        val transfers = end.transfers
                        if (actual.stateful != (localState != null)) reject("changed cleanup state at block $index")
                        val state = localStateTypes(end, localState?.types.orEmpty().size)
                        val retainedState = state.filterNotNull()
                        val protectedType = end.protectedResult?.let {
                            resultOf(source.protectedResultTypeOf(end)) ?: reject("unsupported protected result at block $index")
                        }
                        val cleanupType = end.cleanupResult?.let {
                            resultOf(source.cleanupReplyTypeOf(end)) ?: reject("unsupported cleanup result at block $index")
                        }
                        fun resumeState(projection: List<Int>, target: List<MirEffectType?>, role: String): List<Int> {
                            if (cleanupType == null) return emptyList()
                            if (projection.distinct().size != projection.size || projection.any { it !in state.indices } ||
                                projection.map(state::get) != target) {
                                reject("invalid outer cleanup $role state layout at block $index")
                            }
                            var parameter = if (cleanupType == effectUnitType) 0 else 1
                            val retainedSlots = state.map { if (it == null) null else parameter++ }
                            return projection.mapNotNull(retainedSlots::get)
                        }
                        val next = end.next
                        val resumes = protectedType != null && cleanupType != null
                        if ((next != null) != resumes || (index == sourceBlocks.lastIndex) == resumes ||
                            (next != null && next.target != index + 1)) {
                            reject("changed cleanup successor at block $index")
                        }
                        val captures = actual.captures.iterator()
                        fun capture(role: String): MirCleanupCapture {
                            if (!captures.hasNext()) reject("missing cleanup $role capture at block $index")
                            return captures.next()
                        }
                        val returnedCapture = protectedType?.let { capture("normal") }
                        val resume = returnedCapture?.let { captured ->
                            captured.resume as? MirCleanupResume.Next ?: reject("changed cleanup normal capture at block $index")
                        }
                        val returningCapture = if (effectRegionExits(end.protected.blocks).returns) {
                            capture("function return").also { captured ->
                                val destination = captured.resume as? MirCleanupResume.Return
                                    ?: reject("changed cleanup function return capture at block $index")
                                if (destination.target != functionReturn.port ||
                                    (cleanupType != null && functionReturn == MirFunctionReturnTarget.Unreachable)) {
                                    reject("changed cleanup function return successor at block $index")
                                }
                                val stateSlots = resumeState(transfers.outerReturn, functionReturn.state, "return")
                                if (destination.stateSlots != stateSlots) reject("changed cleanup return state projection at block $index")
                            }
                        } else null
                        fun loopCapture(
                            projection: List<Int>?, target: LoopDestination?, direction: CleanupLoopTransfer,
                        ): MirCleanupCapture? {
                            if (projection == null) return null
                            val role = "loop ${direction.name.lowercase()}"
                            val expected = target ?: reject("cleanup $role has no lexical destination at block $index")
                            return capture(role).also { captured ->
                                val destination = captured.resume as? MirCleanupResume.Loop
                                    ?: reject("changed cleanup $role capture at block $index")
                                if (destination.direction != direction || destination.target != expected.block) {
                                    reject("changed cleanup $role successor at block $index")
                                }
                                val stateSlots = resumeState(projection, expected.types, role)
                                if (destination.stateSlots != stateSlots) reject("changed cleanup $role state projection at block $index")
                            }
                        }
                        val continuingCapture = loopCapture(transfers.loopBack?.outerState, loop?.back?.destination,
                            CleanupLoopTransfer.BACK)
                        val leavingCapture = loopCapture(transfers.loopExit?.outerState, loop?.exit, CleanupLoopTransfer.EXIT)
                        val failure = transfers.failure
                        val carrier = exceptionTarget?.carrier ?: exceptionType
                        if (failure != null && carrier == null) reject("cleanup failure needs an exception carrier at block $index")
                        val caughtType = carrier?.takeIf { localState == null || failure != null }
                        val caughtCapture = caughtType?.let {
                            capture("exceptional").also { caught ->
                                val propagation = caught.resume as? MirCleanupResume.Raise
                                    ?: reject("changed cleanup exceptional capture at block $index")
                                if (propagation.target != exceptionTarget?.block) {
                                    reject("changed cleanup exceptional successor at block $index")
                                }
                                val stateSlots = resumeState(failure?.outerState.orEmpty(), exceptionTarget?.state.orEmpty(), "failure")
                                if (propagation.stateSlots != stateSlots) reject("changed cleanup failure state projection at block $index")
                            }
                        }
                        if (captures.hasNext()) reject("added cleanup captures at block $index")
                        val join = if (resumes) normalJoin(checkNotNull(protectedType), resume?.join, index, state) else {
                            if (resume?.join != null) reject("added normal join to terminal cleanup at block $index")
                            null
                        }
                        val owner = block.id
                        fun port(id: Int?, types: List<MirEffectType>?, role: String): MirEffectBlock? {
                            if ((id == null) != (types == null)) reject("changed cleanup $role port at block $index")
                            if (id == null) return null
                            val port = enter(id)
                            if (port.terminator != MirEffectTerminator.CleanupExit(owner) || port.instructions.isNotEmpty() ||
                                port.parameters.map { it.type } != types) {
                                reject("changed cleanup $role port at block $index")
                            }
                            return port
                        }
                        fun parameters(result: MirResultType): List<MirEffectType> = listOfNotNull(result.effectReply()) + retainedState
                        val returned = port(returnedCapture?.port, protectedType?.let(::parameters), "return")
                        val returning = returningCapture?.let { port(it.port, parameters(result), "function return") }
                        val continuing = continuingCapture?.let { port(it.port, retainedState, "loop back") }
                        val leaving = leavingCapture?.let { port(it.port, retainedState, "loop exit") }
                        val caught = port(caughtCapture?.port, caughtType?.let { listOf(MirEffectType.Nominal(it)) + retainedState }, "catch")
                        val cleaned = port(actual.completed, cleanupType?.let(::parameters), "completion")
                        val protectedReturn = returning?.let { MirFunctionReturnTarget.Capture(it.id, state) }
                            ?: MirFunctionReturnTarget.Unreachable
                        val protectedLoop = if (continuing != null || leaving != null) {
                            LoopEdges(continuing?.let { LoopBackTarget.Capture(LoopDestination(it.id, state)) },
                                leaving?.let { LoopDestination(it.id, state) })
                        } else null
                        verifyRegion(end.protected.blocks, actual.protected, sourceLocals, sourceSlot, protectedType ?: effectUnitType,
                            returned, exceptionTarget = caught?.let { ExceptionTarget(it.id, checkNotNull(caughtType), state) },
                            loop = protectedLoop,
                            allowWorkerCompletion = false, functionReturn = protectedReturn,
                            stateOnExit = state)
                        verifyRegion(end.cleanup.blocks, actual.cleanup, sourceLocals, sourceSlot, cleanupType ?: effectUnitType,
                            cleaned, exceptionTarget = exceptionTarget, loop = loop, allowWorkerCompletion = false, functionReturn = functionReturn,
                            stateOnExit = state, stateOnEntry = state)
                        if (join == null) return
                        block = enter(join.id)
                        instructions = block.instructions.iterator()
                        bindReplies(listOf(checkNotNull(protectedType).effectReply()) + state)
                    }
                    is SirEffectTerminator.Loop -> {
                        if (end.normal.target != index + 1 || index == sourceBlocks.lastIndex || instructions.hasNext()) {
                            reject("changed operation sequence at loop $index")
                        }
                        val actual = block.terminator as? MirEffectTerminator.Loop ?: reject("changed loop at block $index")
                        val header = blocks[actual.enter.target] ?: reject("missing loop header")
                        val after = blocks[actual.exit] ?: reject("missing loop exit")
                        val carried = end.carriedTypes.indices.map { slot ->
                            val nominal = source.localStateNominalTypeOf(end, slot)
                            if (nominal == null) {
                                resultOf(source.runtimeLocalStateTypeOf(end, slot))?.effectOperandType()
                                    ?: reject("unsupported loop state type at slot ${slot + 1}")
                            } else {
                                verifyLayout(nominal)
                                MirEffectType.Nominal(nominal.mirIdentity())
                            }
                        }
                        if (header.parameters.map { it.type } != carried || after.parameters.map { it.type } != carried) {
                            reject("changed loop block parameter types")
                        }
                        checkLoopOperands(end, end.initial, actual.enter, carried, "loop entry")
                        val iteration = sourceLocals + header.parameters.mapIndexed { offset, parameter ->
                            sourceSlot + offset to parameter.slot
                        }
                        val loopEdges = LoopEdges(LoopBackTarget.Header(LoopDestination(header.id, carried)), LoopDestination(after.id, carried))
                        val ghostSlots = if (end.control.refinement == null) 0 else 1
                        verifyRegion(end.iteration.blocks, header.id, iteration, sourceSlot + carried.size + ghostSlots, resultType,
                            exceptionTarget = exceptionTarget, loop = loopEdges,
                            entryParameterTypes = carried, allowWorkerCompletion = allowWorkerCompletion, functionReturn = functionReturn)
                        block = enter(after.id)
                        instructions = block.instructions.iterator()
                        after.parameters.forEach { sourceLocals[sourceSlot++] = it.slot }
                        if (end.conclusion != null) sourceSlot++
                    }
                    is SirEffectTerminator.LoopBack, is SirEffectTerminator.PendingLoopBack, is SirEffectTerminator.LoopExit -> {
                        if (index != sourceBlocks.lastIndex || instructions.hasNext()) {
                            reject("changed operation sequence at loop transfer $index")
                        }
                        val targets = loop ?: reject("loop transfer outside an iteration")
                        val jump = block.terminator as? MirEffectTerminator.Jump ?: reject("changed loop transfer")
                        fun checkTransfer(target: LoopDestination?, values: List<SirValue>, role: String) {
                            if (target == null || jump.target != target.block) reject("changed $role target")
                            checkLoopOperands(end, values, jump.edge, target.types, role)
                        }
                        when (end) {
                            is SirEffectTerminator.LoopBack ->
                                checkTransfer((targets.back as? LoopBackTarget.Header)?.destination, end.values, "loop back edge")
                            is SirEffectTerminator.PendingLoopBack ->
                                checkTransfer((targets.back as? LoopBackTarget.Capture)?.destination, end.values, "pending loop back edge")
                            is SirEffectTerminator.LoopExit -> checkTransfer(targets.exit, end.values, "loop exit edge")
                        }
                        return
                    }
                    is SirEffectTerminator.Raise -> {
                        if (index != sourceBlocks.lastIndex || instructions.hasNext()) {
                            reject("changed operation sequence before raise at block $index")
                        }
                        val raise = block.terminator as? MirEffectTerminator.Raise ?: reject("changed raise at block $index")
                        checkExceptional(end, raise.exceptional, exceptionTarget, end.failureState, "raise", index)
                        if (!sameValue(end, end.value, raise.value)) reject("changed raised payload at block $index")
                        return
                    }
                    is SirEffectTerminator.Request -> checkRequest(end, index)
                    is SirEffectTerminator.Invocation -> {
                        val virtual = source.virtualInvocationOf(end)
                        if (virtual != null) checkVirtualInvocation(end, virtual, index) else {
                            if (end is SirEffectTerminator.InvokeVirtual) reject("no installed virtual call at block $index")
                            checkInvocation(end, index)
                        }
                    }
                    is SirEffectTerminator.BindFunction -> {
                        if (end.next.target != index + 1 || index == sourceBlocks.lastIndex || !instructions.hasNext()) {
                            reject("changed operation sequence at callback binding block $index")
                        }
                        val binding = instructions.next() as? MirEffectInstruction.BindCallable
                            ?: reject("changed callback binding at block $index")
                        val checked = source.callbackBindingOf(end) ?: reject("no installed callback binding at block $index")
                        val callee = checked.target
                        if (callee.name != end.target || effectFunctionAt(binding.function)?.name != callee.name.value) {
                            reject("changed callback target at block $index")
                        }
                        if (binding.target.type != MirEffectType.Callable(checked.type.toMirType())) {
                            reject("changed callback signature at block $index")
                        }
                        if (binding.typeArguments != checked.typeArguments.toMirTypeArguments(::verifyLayout)) {
                            reject("changed checked callback type arguments at block $index")
                        }
                        val expected = checked.retainedCaptures.map { sourceLocals[end.captures[it].index] }
                        if (binding.captures.map { it.slot } != expected) {
                            reject("changed callback captures at block $index")
                        }
                        checked.type.nominalReferences().forEach(::verifyLayout)
                        followCall(callee)
                        sourceLocals[sourceSlot++] = binding.target.slot
                    }
                    is SirEffectTerminator.AdaptCallback -> {
                        if (end.next.target != index + 1 || index == sourceBlocks.lastIndex) {
                            reject("changed operation sequence at callback adaptation block $index")
                        }
                        if (resultOf(source.runtimeReplyTypeOf(end)) !is MirCallable) {
                            reject("no checked callback adaptation at block $index")
                        }
                        sourceLocals[sourceSlot++] = sourceLocals[end.source.index]
                            ?: reject("callback adaptation changes the actual callable at block $index")
                    }
                    is SirEffectTerminator.InvokeCallback -> {
                        if (end.next.target != index + 1 || index == sourceBlocks.lastIndex) {
                            reject("changed operation sequence at callback invocation block $index")
                        }
                        val checked = source.callbackInvocationOf(end) ?: reject("no installed callback invocation at block $index")
                        sourceLocals[sourceSlot++] = checkApplication(end, end.handle, checked.arguments,
                            checked.callable, checked.steps, index)?.slot
                    }
                    is SirEffectTerminator.BindMethod -> checkMethodBinding(end, index)
                    is SirEffectTerminator.Evaluate -> {
                        if (end.next.target != index + 1 || index == sourceBlocks.lastIndex) {
                            reject("changed operation sequence at evaluation block $index")
                        }
                        if (!source.retainsEvaluation(end)) {
                            sourceSlot += if (end.observesResult) 2 else 1
                            continue
                        }
                        sourceLocals[sourceSlot++] = when (val value = end.value) {
                            is SirValue.Call -> {
                                val call = source.pureCallOf(end) ?: reject("no installed pure call '${value.name}'")
                                checkPureCall(end, call, index)?.slot
                            }
                            is SirValue.Lambda -> {
                                val factory = source.lambdaOf(end) ?: reject("no installed lambda evaluation at block $index")
                                val closure = checkPureCall(end, factory, index) ?: reject("missing lambda reply at block $index")
                                closure.slot
                            }
                            is SirValue.Apply -> {
                                val checked = source.applicationOf(end) ?: reject("no installed callable application at block $index")
                                val function = value.function as? SirValue.Local ?: reject("changed callable operand at block $index")
                                checkApplication(end, function, checked.arguments, checked.callable, checked.steps, index)?.slot
                            }
                            is SirValue.StableField -> {
                                val read = source.stableFieldOf(end) ?: reject("missing installed stable field at block $index")
                                verifyLayout(read.owner)
                                val owner = read.storageOwner.mirIdentity()
                                val field = layouts.getValue(owner).stableFieldType(read.storageSlot)
                                    ?: reject("missing stable field layout at block $index")
                                val binding = if (instructions.hasNext()) instructions.next() as? MirEffectInstruction.Bind else null
                                val projection = binding?.value as? MirValue.ReadStableField
                                if (binding == null || binding.target.type != field || projection == null ||
                                    projection.owner != owner || projection.slot != read.storageSlot ||
                                    !sameValue(end, value.receiver, projection.receiver)) {
                                    reject("changed stable field read or receiver at block $index")
                                }
                                binding.target.slot
                            }
                            is SirValue.NominalUpcast -> {
                                val checked = source.nominalUpcastOf(end) ?: reject("missing installed nominal upcast at block $index")
                                verifyLayout(checked.source)
                                val from = checked.source.mirIdentity()
                                val to = checked.target.mirIdentity()
                                val (upcast, binding) = checkedEvaluation(to, "nominal upcast", index)
                                if (upcast !is MirValue.NominalUpcast || upcast.source != from || upcast.target != to ||
                                    !sameValue(end, checked.receiver, upcast.receiver)) {
                                    reject("changed nominal upcast or receiver at block $index")
                                }
                                checkNotNull(binding).slot
                            }
                            else -> {
                                val result = resultOf(source.runtimeReplyTypeOf(end))
                                    ?: reject("unsupported evaluation result at block $index")
                                val type = result.effectReply()
                                if (type == null) null else {
                                    if (!instructions.hasNext()) reject("missing value binding at block $index")
                                    val binding = instructions.next() as? MirEffectInstruction.Bind
                                        ?: reject("missing value binding at block $index")
                                    if (binding.target.type != type || !sameValue(end, value, binding.value, result)) {
                                        reject("changed checked value binding at block $index")
                                    }
                                    binding.target.slot
                                }
                            }
                        }
                        if (end.observesResult) sourceLocals[sourceSlot++] = null
                    }
                }
                reject("missing effect return")
            }

            val firstParameter = sir.firstValueSlot
            val retained = entryBlock.parameters.iterator()
            val entryLocals = sourceParameters.mapIndexedNotNull { index, type ->
                if (type == MirEffectType.Erased) null
                else {
                    if (!retained.hasNext()) reject("missing retained parameter at MIR entry")
                    index + firstParameter to retained.next().slot
                }
            }.toMap()
            verifyRegion(sir.blocks, 0, entryLocals, sir.firstBodySlot, result,
                entryParameterTypes = parameters)
            if (usedBlocks.size != function.blocks.size) reject("added MIR blocks outside the source graph")
        }
    }
}
