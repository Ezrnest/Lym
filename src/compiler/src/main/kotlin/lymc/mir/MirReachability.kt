package lymc.mir

/** External call targets are retained, and their individually published bodies are supplied elsewhere. */
fun MirProgram.reachableFrom(roots: List<Int>, external: Set<Int> = emptySet()): List<Int> =
    reachableFunctions(roots + virtualWorkers.sorted(), external) { index, visit -> functions[index].visitCalls(visit) }

/** Immediate callees of bodies placed in a different target owner. */
fun MirProgram.directCalleesOf(workers: Iterable<Int>): Set<Int> = buildSet {
    for (worker in workers) functions[worker].visitCalls { add(it) }
}

private fun MirFunction.visitCalls(visit: (Int) -> Unit) {
    for (block in blocks) {
        for (instruction in block.instructions) {
            when (instruction) {
                is MirEffectInstruction.Bind -> instruction.value.visitCalls(visit)
                is MirEffectInstruction.Evaluate -> instruction.value.visitCalls(visit)
                is MirEffectInstruction.Call -> visit(instruction.function)
                is MirEffectInstruction.BindCallable -> visit(instruction.function)
                is MirEffectInstruction.BindMethod -> visit(instruction.function)
                else -> Unit
            }
        }
        (block.terminator as? MirEffectTerminator.Return)?.value?.visitCalls(visit)
    }
}

private fun reachableFunctions(
    roots: List<Int>, external: Set<Int>, visitCalls: (Int, (Int) -> Unit) -> Unit,
): List<Int> {
    val reached = roots.toCollection(linkedSetOf())
    val pending = ArrayDeque(reached)
    while (pending.isNotEmpty()) {
        val index = pending.removeFirst()
        if (index in external) continue
        visitCalls(index) { called ->
            if (reached.add(called)) pending.addLast(called)
        }
    }
    return reached.toList()
}

/** The same bodies with a selected entry and contiguous indices for its actual call closure. */
internal fun rootedPureProgram(
    root: Int, functionAt: (Int) -> MirFunction, layouts: Map<MirNominalType, MirNominalLayout>,
): MirProgram {
    val order = reachableFunctions(listOf(root), emptySet()) { index, visit ->
        functionAt(index).visitCalls(visit)
    }
    val positions = order.withIndex().associate { it.value to it.index }
    val functions = order.map { previous ->
        val function = functionAt(previous)
        if (function.importedInterface) return@map function
        val returned = checkNotNull(function.returnExpression).reindexCalls(positions)
        MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType, returned, function.typeBinders)
    }
    val needed = linkedSetOf<MirNominalType>()
    fun note(type: MirResultType) { needed.addAll(type.nominalReferences()) }
    for (function in functions) {
        function.ordinaryParameterTypes.forEach(::note)
        note(function.ordinaryReturnType)
        function.returnExpression?.visitValues { value ->
            when (value) {
                is MirValue.Call -> {
                    value.typeArguments.values.forEach(::note)
                    value.nominalInstantiations.values.forEach(::note)
                }
                is MirValue.Let -> note(value.type)
                is MirValue.While -> {
                    note(value.result)
                    value.captures.forEach { note(it.type) }
                    value.loop.visitRegionTypes(::note)
                }
                is MirValue.Match -> {
                    note(value.subjectType)
                    note(value.result)
                }
                is MirValue.Constructor -> note(value.type)
                is MirValue.ConstructRecord -> note(value.type)
                is MirValue.ReadField -> note(value.receiverType)
                is MirValue.EmptyArray -> note(value.type)
                is MirValue.PrependArray -> note(value.type)
                is MirValue.ReadArray -> note(value.receiverType)
                is MirValue.UpdateArray -> note(value.type)
                is MirValue.ArrayLength -> note(value.receiverType)
                is MirValue.Lambda -> note(value.type)
                is MirValue.Invoke -> note(value.type)
                is MirValue.Tabulate -> note(value.callable)
                is MirValue.ReadStableField -> note(value.owner)
                is MirValue.NominalUpcast -> {
                    note(value.source)
                    note(value.target)
                }
                else -> Unit
            }
        }
    }
    val pending = ArrayDeque(needed)
    while (pending.isNotEmpty()) {
        val layout = layouts.getValue(pending.removeFirst())
        val references = layout.constructorParameters.asSequence().flatMap { it.valueType()?.nominalReferences().orEmpty() }
        for (reference in references + listOfNotNull(layout.parent, layout.virtualDeclaration)) {
            if (needed.add(reference)) pending.addLast(reference)
        }
    }
    return MirProgram(functions, layouts.values.filter { it.nominal in needed })
}

private fun MirValue.visitCalls(visit: (Int) -> Unit) = visitValues { value ->
    if (value is MirValue.Call) visit(value.target)
}

internal fun MirValue.visitValues(visit: (MirValue) -> Unit) {
    val pending = ArrayDeque(listOf(this))
    while (pending.isNotEmpty()) {
        val value = pending.removeLast()
        visit(value)
        val children = when (value) {
            is MirValue.Let -> listOf(value.initializer, value.body)
            is MirValue.While -> value.captures.map { it.operand } + value.loop.regionOperands() + value.continuation
            is MirValue.Lambda -> listOf(value.body)
            is MirValue.Invoke -> listOf(value.function) + value.arguments
            is MirValue.Intrinsic -> value.operands
            is MirValue.Match -> listOf(value.subject) + value.cases.map { it.body }
            is MirValue.Constructor -> value.fields
            is MirValue.ConstructRecord -> value.fields
            is MirValue.IsVariant -> listOf(value.value)
            is MirValue.SameRef -> listOf(value.left, value.right)
            is MirValue.ReadField -> listOf(value.receiver)
            is MirValue.ReadStableField -> listOf(value.receiver)
            is MirValue.NominalUpcast -> listOf(value.receiver)
            is MirValue.PrependArray -> listOf(value.head, value.tail)
            is MirValue.ReadArray -> listOf(value.receiver, value.index)
            is MirValue.UpdateArray -> listOf(value.receiver, value.index, value.replacement)
            is MirValue.ArrayLength -> listOf(value.receiver)
            is MirValue.Tabulate -> listOf(value.length, value.callback)
            is MirValue.Call -> value.arguments
            MirValue.ErasedOperand, is MirValue.Parameter, is MirValue.Local, is MirValue.BlockLocal, is MirValue.Natural, is MirValue.Text,
            is MirValue.Float64, is MirValue.EmptyArray, is MirValue.Unreachable -> emptyList()
        }
        for (index in children.lastIndex downTo 0) pending.addLast(children[index])
    }
}

private fun MirValue.reindexCalls(positions: Map<Int, Int>): MirValue = rewriteValues { value ->
    if (value is MirValue.Call) {
        MirValue.Call(positions.getValue(value.target), value.arguments, value.typeArguments, value.nominalInstantiations)
    } else value
}

internal fun MirValue.rewriteValues(
    includeLoopBodies: Boolean = true, rewrite: (MirValue) -> MirValue,
): MirValue {
    fun transform(value: MirValue): MirValue = value.rewriteValues(includeLoopBodies, rewrite)
    return rewrite(when (this) {
        is MirValue.Let -> copy(initializer = transform(initializer), body = transform(body))
        is MirValue.While -> MirValue.While(captures.map { it.copy(operand = transform(it.operand)) }, parameterCount,
            if (includeLoopBodies) loop.rewriteRegion(::transform) else loop,
            if (includeLoopBodies) transform(continuation) else continuation, result)
        is MirValue.Lambda -> copy(body = transform(body))
        is MirValue.Invoke -> MirValue.Invoke(type, steps, transform(function), arguments.map(::transform))
        is MirValue.Intrinsic -> MirValue.Intrinsic(operation, type, operands.map(::transform))
        is MirValue.Match -> MirValue.Match(subjectType, transform(subject), result,
            cases.map { MirCase(it.constructor, transform(it.body)) })
        is MirValue.Constructor -> MirValue.Constructor(type, constructor, fields.map(::transform))
        is MirValue.ConstructRecord -> MirValue.ConstructRecord(type, fields.map(::transform))
        is MirValue.IsVariant -> copy(value = transform(value))
        is MirValue.SameRef -> copy(left = transform(left), right = transform(right))
        is MirValue.ReadField -> copy(receiver = transform(receiver))
        is MirValue.ReadStableField -> copy(receiver = transform(receiver))
        is MirValue.NominalUpcast -> copy(receiver = transform(receiver))
        is MirValue.PrependArray -> copy(head = transform(head), tail = transform(tail))
        is MirValue.ReadArray -> copy(receiver = transform(receiver), index = transform(index))
        is MirValue.UpdateArray -> copy(receiver = transform(receiver), index = transform(index), replacement = transform(replacement))
        is MirValue.ArrayLength -> copy(receiver = transform(receiver))
        is MirValue.Tabulate -> copy(length = transform(length), callback = transform(callback))
        is MirValue.Call -> MirValue.Call(target, arguments.map(::transform), typeArguments, nominalInstantiations)
        MirValue.ErasedOperand, is MirValue.Parameter, is MirValue.Local, is MirValue.BlockLocal, is MirValue.Natural, is MirValue.Text,
        is MirValue.Float64, is MirValue.EmptyArray, is MirValue.Unreachable -> this
    })
}
