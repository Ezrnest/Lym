package lymc.erasure

import lymc.installation.ImportedPureRuntimeFunction
import lymc.installation.CheckedEffectExecutionEntry
import lymc.installation.CheckedNominalStableField
import lymc.installation.PureExecutionEntry
import lymc.installation.PureRuntimeFunction
import lymc.installation.RuntimeArrayLength
import lymc.installation.RuntimeCall
import lymc.installation.RuntimeCallTarget
import lymc.installation.RuntimeCallable
import lymc.installation.RuntimeConstant
import lymc.installation.RuntimeDataType
import lymc.installation.RuntimeErasedType
import lymc.installation.RuntimeIndex
import lymc.installation.RuntimeIndexedRecursor
import lymc.installation.RuntimeMatch
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeQuotientCall
import lymc.installation.RuntimePureLoop
import lymc.installation.RuntimeValueType
import lymc.installation.nominalReferences
import lymc.installation.RuntimeParentArgument
import lymc.installation.RuntimeValueScope
import lymc.mir.MirCase
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirFunction
import lymc.mir.MirLoopCapture
import lymc.mir.MirLoopCase
import lymc.mir.MirLoopRegion
import lymc.mir.MirLoopStep
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirParentConstructor
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.mir.MirVirtualMember
import lymc.mir.effectReply
import lymc.sir.SirValue
import lymc.translation.toMirConstructor
import lymc.translation.hasRuntimeStorage
import lymc.translation.mirConstructorTypes
import lymc.translation.mirExceptionMessage
import lymc.translation.mirIdentity
import lymc.translation.mirOrigin
import lymc.translation.mirPrimaryFields
import lymc.translation.mirStableFields
import lymc.translation.mirTypeArguments
import lymc.translation.mirParameters
import lymc.translation.mirVirtualKind
import lymc.translation.referencedNominalTypes
import lymc.translation.toEffectResult
import lymc.translation.toMirNominalInstantiations
import lymc.translation.toMirResultType
import lymc.translation.toMirType
import lymc.translation.toMirTypeArguments

/** Lower the entry and the exact callee specializations needed at runtime. */
fun lowerToMir(entry: PureExecutionEntry): MirProgram = lowerPureToMir(listOf(entry.function))

/** A checked direct call may select a value operation instead of an executable function slot. */
internal fun RuntimeCall.lowerCall(
    indexOf: (RuntimeCallTarget) -> Int, registerLayout: (RuntimeNominalType) -> Unit,
    operand: (SirValue, RuntimeValueType) -> MirValue,
): MirValue {
    val operands = arguments.zip(parameterTypes).map { (value, type) ->
        if (type == RuntimeErasedType) MirValue.ErasedOperand else operand(value, type)
    }
    target.lowerIntrinsic { operands }?.let { return it }
    return MirValue.Call(indexOf(target), operands, typeArguments.toMirTypeArguments(registerLayout),
        nominalInstantiations.toMirNominalInstantiations(registerLayout))
}

private inline fun RuntimeCallTarget.lowerIntrinsic(arguments: () -> List<MirValue>): MirValue.Intrinsic? {
    val operation = intrinsic ?: return null
    val result = checkNotNull(resultType as? RuntimeDataType) { "intrinsic '${operation.id}' needs a data result" }
    return MirValue.Intrinsic(operation, result.toMirType(), arguments())
}

/** Lower several entry points into one graph of exact runtime specializations. */
internal fun lowerPureToMir(roots: List<PureRuntimeFunction>): MirProgram {
    return lowerProgramToMir(emptyList(), roots, lymc.translation.EffectMirEntryKind.APPLICATION,
        includeVirtualWorkers = false)
}

internal class NominalInput(val source: RuntimeNominalType, val layout: MirNominalLayout)

/** Lower the class layouts reached by values and their fields into the common graph. */
internal fun installRuntimeLayout(
    owner: RuntimeNominalType, layouts: MutableMap<MirNominalType, NominalInput>,
    virtualWorker: ((CheckedEffectExecutionEntry) -> Int)?,
) {
    val pending = ArrayDeque(listOf(owner))
    while (pending.isNotEmpty()) {
        val source = pending.removeFirst()
        val identity = source.mirIdentity()
        val existing = layouts[identity]
        if (existing != null) {
            require(existing.source == source) { "conflicting installed layout for '${source.name}'" }
            continue
        }
        require(virtualWorker != null || !source.hasVirtualSlots) { "runtime layout for '${source.name}' needs checked virtual dispatch" }
        require(source.referenceOnly || source.hasRuntimeStorage()) { "unsupported primary storage for '${source.name}'" }
        val fields = requireNotNull(source.mirPrimaryFields()) { "unsupported primary field layout for '${source.name}'" }
        val stable = requireNotNull(source.mirStableFields()) { "unsupported stable field layout for '${source.name}'" }
        val declaration = source.declaration
        val constructor = requireNotNull(source.mirConstructorTypes()) { "unsupported constructor signature for '${source.name}'" }
        val exceptionMessage = source.mirExceptionMessage()
        val parentConstructor = when {
            source.parent == null || exceptionMessage != null -> null
            source.importedConstructor -> MirParentConstructor.Imported
            else -> {
                val arguments = requireNotNull(source.parentConstructor) {
                    "unsupported parent constructor of '${source.name}'"
                }.map { argument ->
                    when (argument) {
                        is RuntimeParentArgument.Parameter -> MirValue.Parameter(argument.slot)
                        is RuntimeParentArgument.Constant -> lowerRuntimeConstant(argument.value)
                    }
                }
                MirParentConstructor.Local(arguments)
            }
        }
        val virtualMembers = source.virtualMembers.filter { it.owner.mirIdentity() == identity }.map { member ->
            val parameters = member.signature.mirParameters(pending::addLast) { throw IllegalArgumentException(it) }
            val result = requireNotNull(member.runtimeReturnType().toEffectResult(pending::addLast)) {
                "unsupported virtual slot result for '${member.method}'"
            }
            MirVirtualMember(member.slot.value, member.mirVirtualKind(), member.implementation?.let(checkNotNull(virtualWorker)),
                parameters, result.effectReply())
        }
        layouts[identity] = NominalInput(source, MirNominalLayout(identity, fields, exceptionMessage,
            source.erasedStorage,
            source.parent?.mirIdentity(), declaration.constructor.open, stable, parentConstructor, constructor,
            declaration.mutableArguments, virtualMembers, importedGenericClass = source.importedGenericClass,
            origin = source.mirOrigin(), isException = source.isException, virtualDeclaration = source.genericVirtualDeclaration?.mirIdentity(),
            referenceProtocol = declaration.referenceProtocol != null,
            callableStorage = source.callableStorage.mapValues { it.value.toMirType() }))
        pending.addAll(source.referencedNominalTypes())
    }
}

private fun lowerRuntimeConstant(value: RuntimeConstant): MirValue = when (value) {
    is RuntimeConstant.Natural -> MirValue.Natural(value.type.toMirType(), value.value)
    is RuntimeConstant.Text -> MirValue.Text(value.value)
    is RuntimeConstant.Float64 -> MirValue.Float64(value.bits)
    is RuntimeConstant.Constructed -> lowerConstruction(value.type,
        MirConstructor(value.constructor.value, value.fields.map { it.type.toMirType() }), value.fields.map(::lowerRuntimeConstant))
}

/** Lower a checked ordinary body, scheduling any checked callees into the shared function table. */
internal fun lowerPureBody(
    source: RuntimeCallTarget, indexOf: (RuntimeCallTarget) -> Int, registerLayout: (RuntimeNominalType) -> Unit,
): MirFunction {
    fun <T : RuntimeValueType> retain(type: T): T = type.also { it.nominalReferences().forEach(registerLayout) }

    fun lower(function: PureRuntimeFunction, value: SirValue, scope: RuntimeValueScope = function.valueScope): MirValue {
        fun operand(value: SirValue): MirValue = lower(function, value, scope)

        fun lowerLoop(loop: RuntimePureLoop, outside: RuntimeValueScope): MirLoopRegion {
            fun step(value: SirValue, at: RuntimeValueScope): MirLoopStep = when {
                value === loop.next -> MirLoopStep.Repeat(loop.nextValues.map { lower(function, it, at) })
                value === loop.exit -> MirLoopStep.Exit
                value is SirValue.Let -> {
                    val nested = function.loop(value, at)
                    if (nested != null) {
                        MirLoopStep.While(lowerLoop(nested, at), step(nested.continuation, nested.after))
                    } else {
                        val (type, body) = function.bind(value, at)
                        if (type == null) step(value.body, body)
                        else MirLoopStep.Let(retain(type).toMirResultType(), lower(function, value.initializer, at),
                            step(value.body, body))
                    }
                }
                value === loop.guard -> {
                    val match = function.loopGuard(loop, at)
                    MirLoopStep.Match(retain(match.subjectType).toMirType(), lower(function, match.subject, at),
                        match.cases.map { branch ->
                            val body = branch.forwarded.foldRight(step(branch.body, branch.scope)) { argument, body ->
                                MirLoopStep.Let(retain(argument.type).toMirResultType(), lower(function, argument.operand, at), body)
                            }
                            MirLoopCase(branch.constructor.toMirConstructor(), body)
                        })
                }
                else -> error("checked pure loop has a path without a backedge or exit")
            }

            return MirLoopRegion(loop.carried.map { retain(it).toMirResultType() },
                loop.initial.map { lower(function, it, outside) }, step(loop.step, loop.header))
        }

        fun stableField(field: CheckedNominalStableField, receiver: SirValue): MirValue {
            registerLayout(field.owner)
            return MirValue.ReadStableField(field.storageOwner.mirIdentity(), field.storageSlot, operand(receiver))
        }

        fun length(value: RuntimeArrayLength): MirValue {
            val receiver = value.projection?.let { stableField(it, value.receiver) } ?: operand(value.receiver)
            return MirValue.ArrayLength(retain(value.receiverType).toMirType(), receiver, value.type.toMirType())
        }

        fun call(call: RuntimeCall): MirValue = call.lowerCall(indexOf, registerLayout) { value, _ -> operand(value) }

        fun closure(layers: List<RuntimeCallable>, body: MirValue): MirValue =
            layers.foldRight(body) { callable, result -> MirValue.Lambda(retain(callable).toMirType(), result) }

        fun match(match: RuntimeMatch): MirValue =
            MirValue.Match(retain(match.subjectType).toMirType(), operand(match.subject), retain(match.result).toMirResultType(), match.cases.map {
                val body = it.forwarded.foldRight(lower(function, it.body, it.scope)) { argument, next ->
                    MirValue.Let(retain(argument.type).toMirResultType(), operand(argument.operand), next)
                }
                MirCase(it.constructor.toMirConstructor(), body)
            })

        if (value === function.returned && scope === function.valueScope) {
            function.structuralMatch?.let { return match(it) }
        }
        return when (value) {
            is SirValue.Local -> {
                val slot = scope.localSlot(value.index)
                if (slot != null) MirValue.Local(slot) else MirValue.Parameter(checkNotNull(function.runtimeSlot(value.index, scope)))
            }
            is SirValue.IndexUse -> when (val index = function.runtimeIndex(value)) {
                is RuntimeIndex.Parameter -> MirValue.Parameter(index.slot)
                is RuntimeIndex.Constant -> lowerRuntimeConstant(index.value.also { retain(it.type) })
                is RuntimeArrayLength -> length(index)
            }
            is SirValue.Natural -> MirValue.Natural(MirDataType(value.family.value), value.value)
            is SirValue.Text -> MirValue.Text(value.value)
            is SirValue.Constructor -> {
                val construction = function.construction(value, scope)
                val constructor = construction.constructor
                lowerConstruction(retain(construction.type), constructor.toMirConstructor(), construction.operands.map(::operand))
            }
            is SirValue.Proof -> throw IllegalArgumentException("erasure for '${function.name}' needs proof operand erasure")
            is SirValue.TypeValue -> error("erasure received a type operand in a runtime position")
            is SirValue.Ghost -> error("erasure received a ghost operand in a runtime position")
            is SirValue.Let -> {
                function.loop(value, scope)?.let { loop ->
                    val captures = function.runtimeParameters.mapIndexed { slot, parameter ->
                        MirLoopCapture(retain(parameter.type).toMirResultType(), MirValue.Parameter(slot))
                    } + scope.runtimeLocals.mapIndexed { slot, type ->
                        MirLoopCapture(retain(type).toMirResultType(), MirValue.Local(slot))
                    }
                    return MirValue.While(captures, function.runtimeParameters.size, lowerLoop(loop, scope),
                        lower(function, loop.continuation, loop.after),
                        retain(function.typeOf(loop.continuation, loop.after)).toMirResultType())
                }
                val (type, bodyScope) = function.bind(value, scope)
                if (type == null) lower(function, value.body, bodyScope) else {
                    MirValue.Let(retain(type).toMirResultType(), operand(value.initializer), lower(function, value.body, bodyScope))
                }
            }
            is SirValue.Projection -> {
                val projection = function.projectionOf(value, scope)
                MirValue.ReadField(projection.receiverType.toMirType(), projection.slot, operand(value.receiver))
            }
            is SirValue.StableField -> stableField(function.stableFieldOf(value, scope), value.receiver)
            is SirValue.SameRef -> MirValue.SameRef(operand(value.left), operand(value.right))
            is SirValue.NominalUpcast -> {
                val checked = function.nominalUpcastOf(value, scope)
                registerLayout(checked.source)
                MirValue.NominalUpcast(checked.source.mirIdentity(), checked.target.mirIdentity(), operand(checked.receiver))
            }
            is SirValue.Call -> {
                function.forwardedOperand(value, scope)?.let { return operand(it) }
                function.arrayLength(value, scope)?.let { return length(it) }
                function.arrayTabulation(value, scope)?.let {
                    return MirValue.Tabulate(it.type.toMirType(), it.lengthType.toMirType(), operand(it.length),
                        retain(it.callable).toMirType(), operand(it.callback))
                }
                call(function.runtimeCall(value, scope))
            }
            is SirValue.Match, is SirValue.RecursorCall -> {
                if (value is SirValue.RecursorCall) function.indexedRecursionOf(value, scope)?.let { recursion ->
                    val worker = recursion.worker
                    val branch = worker.branchType
                    val body = lower(function, recursion.branch.body, recursion.branchScope)
                    val branchValue = closure(listOf(branch, branch.result as RuntimeCallable), body)
                    return MirValue.Call(indexOf(worker), listOf(operand(recursion.index), branchValue), worker.mirTypeArguments())
                }
                val emptyResult = function.emptyEliminationType(value, scope)
                if (emptyResult != null) MirValue.Unreachable(emptyResult.toMirType())
                else {
                    check(value is SirValue.Match) { "erasure received an unadmitted eliminator call" }
                    match(function.match(value, scope))
                }
            }
            is SirValue.MatchedValue -> MirValue.Local(checkNotNull(scope.matchedSlot(value.match)))
            is SirValue.RecursiveCall -> call(function.recursiveCall(value, scope))
            is SirValue.Lambda -> {
                val (layers, inner) = function.bindLambda(value, scope)
                closure(layers, lower(function, value.body, inner))
            }
            is SirValue.Apply -> {
                function.matchApplication(value, scope)?.let { return match(it) }
                function.arrayUpdate(value, scope)?.let { update ->
                    return MirValue.UpdateArray(retain(update.type).toMirType(), operand(update.receiver),
                        update.indexType.toMirType(), operand(update.index), operand(update.replacement))
                }
                function.arrayRead(value, scope)?.let { read ->
                    return MirValue.ReadArray(retain(read.receiverType).toMirType(), operand(read.receiver),
                        read.indexType.toMirType(), operand(read.index))
                }
                val applied = function.application(value, scope)
                MirValue.Invoke(retain(applied.callable).toMirType(), applied.steps, operand(value.function), applied.arguments.map(::operand))
            }
        }
    }

    val name = source.name.value
    val parameters = source.runtimeParameters.map { retain(it.type).toMirResultType() }
    val result = retain(source.resultType).toMirResultType()
    return when (source) {
        is PureRuntimeFunction -> {
            val body = source.lowerIntrinsic { parameters.indices.map { MirValue.Parameter(it) } }
                ?: lower(source, source.returned)
            MirFunction(name, parameters, result, body, source.typeBinders)
        }
        is ImportedPureRuntimeFunction -> MirFunction.importedPure(name, parameters, result, source.typeBinders)
        is RuntimeQuotientCall -> MirFunction(name, parameters, result, lowerQuotientWorker(source), source.typeBinders)
        is RuntimeIndexedRecursor ->
            MirFunction(name, parameters, result, lowerIndexedRecursor(source, indexOf(source)), source.typeBinders)
    }
}

private fun lowerIndexedRecursor(source: RuntimeIndexedRecursor, target: Int): MirValue {
    val callback = source.callbackType.toMirType()
    // Applying the index creates a closure. Only applying its erased proof enters the next round.
    val proof = (source.callbackType.result as RuntimeCallable).toMirType()
    val next = MirValue.Call(target, listOf(MirValue.Local(0), MirValue.Parameter(1)), source.mirTypeArguments())
    return MirValue.Invoke(source.branchType.toMirType(), 2, MirValue.Parameter(1),
        listOf(MirValue.Parameter(0), MirValue.Lambda(callback, MirValue.Lambda(proof, next))))
}

private fun lowerQuotientWorker(source: RuntimeQuotientCall): MirValue = when (source) {
    is RuntimeQuotientCall.Make -> {
        val type = source.quotientType.toMirType()
        val constructor = checkNotNull(type.variantConstructors()).single()
        MirValue.Constructor(type, constructor, listOf(MirValue.Parameter(0)))
    }
    is RuntimeQuotientCall.Lift -> {
        val arguments = source.quotientType?.let { quotient ->
            val type = quotient.toMirType()
            val constructor = checkNotNull(type.variantConstructors()).single()
            listOf(MirValue.Match(type, MirValue.Parameter(1), constructor.fields.single(),
                listOf(MirCase(constructor, MirValue.Local(1)))))
        }.orEmpty()
        MirValue.Invoke(source.callbackType.toMirType(), 1, MirValue.Parameter(0), arguments)
    }
}
