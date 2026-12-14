package lymc.mir

/** Project checked transfers onto the slots that can reach an actual runtime consumer. */
internal fun MirProgram.projectEffectState(): MirProgram {
    val projected = functions.map { function ->
        if (function.convention != MirCallConvention.EFFECTFUL || function.blocks.isEmpty()) function
        else EffectStateProjection(function).apply()
    }
    if (functions.indices.all { functions[it] === projected[it] }) return this
    // Validate the new graph's dominance, types and transfer/cleanup shapes before exposing it.
    return MirProgram(projected, layouts, roots, nominalTemplates)
}

/**
 * An edge or a disposable binding forwards demand from its destination. Guards, public returns,
 * actual calls, heap operations and potentially failing operands seed demand directly.
 */
private class EffectStateProjection(private val function: MirFunction) {
    private val transfers = MirStateTransfers(function)
    private val retained = transfers.fixedSlots.toMutableSet()
    private val dependencies = mutableMapOf<Int, MutableSet<Int>>()

    private fun use(value: MirValue, into: MutableSet<Int>) {
        value.visitValues { if (it is MirValue.BlockLocal) into.add(it.slot) }
    }

    private fun observe(value: MirValue) = use(value, retained)

    private fun requireInputs(slot: Int, value: MirValue) {
        use(value, dependencies.getOrPut(slot, ::mutableSetOf))
    }

    private fun requireSlot(slot: Int, input: Int) {
        dependencies.getOrPut(slot, ::mutableSetOf).add(input)
    }

    private fun followEdge(edge: MirEffectEdge?, exceptional: Boolean = false) {
        if (edge == null) return
        for ((target, operand) in transfers.arguments(edge, exceptional)) {
            if (!operand.canDiscard()) retained.add(target.slot)
            requireInputs(target.slot, operand)
        }
    }

    private fun followInstruction(instruction: MirEffectInstruction) {
        when (instruction) {
            is MirEffectInstruction.Bind -> if (instruction.value.canDiscard()) {
                requireInputs(instruction.target.slot, instruction.value)
            } else observe(instruction.value)
            is MirEffectInstruction.Evaluate -> observe(instruction.value)
            is MirEffectInstruction.BindCallable -> instruction.captures.forEach(::observe)
            is MirEffectInstruction.BindMethod -> observe(instruction.receiver)
            is MirEffectInstruction.InvokeBound -> {
                observe(instruction.handle)
                instruction.arguments.forEach(::observe)
                followEdge(instruction.exceptional, exceptional = true)
            }
            is MirEffectInstruction.InvokeVirtual -> {
                observe(instruction.receiver)
                instruction.arguments.forEach(::observe)
            }
            is MirEffectInstruction.Allocate -> instruction.arguments.forEach(::observe)
            is MirEffectInstruction.AllocateIndexed -> observe(instruction.initial)
            is MirEffectInstruction.SnapshotIndexed -> observe(instruction.receiver)
            is MirEffectInstruction.ReadIndexed -> {
                observe(instruction.receiver)
                observe(instruction.index)
            }
            is MirEffectInstruction.WriteIndexed -> {
                observe(instruction.receiver)
                observe(instruction.index)
                observe(instruction.value)
            }
            is MirEffectInstruction.Write -> {
                observe(instruction.receiver)
                observe(instruction.value)
            }
            is MirEffectInstruction.Read -> observe(instruction.receiver)
            is MirEffectInstruction.ReadArrayField -> {
                observe(instruction.receiver)
                observe(instruction.index)
            }
            is MirEffectInstruction.UpdateArrayField -> {
                observe(instruction.receiver)
                observe(instruction.index)
                observe(instruction.replacement)
            }
            is MirEffectInstruction.Call -> {
                instruction.arguments.forEach(::observe)
                followEdge(instruction.exceptional, exceptional = true)
            }
        }
    }

    private fun followTerminator(end: MirEffectTerminator) {
        when (end) {
            is MirEffectTerminator.Return -> observe(end.value)
            is MirEffectTerminator.Branch -> observe(end.guard)
            is MirEffectTerminator.Match -> observe(end.subject)
            is MirEffectTerminator.MatchException -> observe(end.subject)
            is MirEffectTerminator.UpcastException -> observe(end.subject)
            is MirEffectTerminator.Jump -> followEdge(end.edge)
            is MirEffectTerminator.Loop -> followEdge(end.enter)
            is MirEffectTerminator.Raise -> {
                observe(end.value)
                followEdge(end.exceptional, exceptional = true)
            }
            is MirEffectTerminator.Cleanup -> {
                val cleanup = transfers.cleanups.getValue(end)
                for (column in cleanup.alignedSlots) {
                    val first = column.first().slot
                    for (binding in column.drop(1)) {
                        requireSlot(first, binding.slot)
                        requireSlot(binding.slot, first)
                    }
                }
                for (route in cleanup.resumes.values) {
                    for (slot in route) requireSlot(slot.destination.slot, slot.source.slot)
                }
            }
            MirEffectTerminator.ReturnUnit, is MirEffectTerminator.Handle, is MirEffectTerminator.CleanupExit -> Unit
        }
    }

    fun apply(): MirFunction {
        for (block in function.blocks) {
            block.instructions.forEach(::followInstruction)
            followTerminator(block.terminator)
        }
        val pending = ArrayDeque(retained)
        while (pending.isNotEmpty()) {
            for (input in dependencies[pending.removeFirst()].orEmpty()) {
                if (retained.add(input)) pending.addLast(input)
            }
        }

        fun retain(binding: MirEffectBinding) = binding.slot in retained
        fun discard(instruction: MirEffectInstruction): Boolean =
            instruction is MirEffectInstruction.Bind && !retain(instruction.target) && instruction.value.canDiscard()

        if (function.blocks.none { block ->
                block.parameters.any { !retain(it) } || block.instructions.any(::discard)
            }) return function

        val blocks = function.blocks.map { block ->
            MirEffectBlock(block.id, block.parameters.filter(::retain),
                block.instructions.filterNot(::discard).map(::projectInstruction), projectTerminator(block.terminator))
        }
        return MirFunction(function.name, function.parameterTypes, function.returnType, blocks,
            function.exceptionType, function.convention, function.mayEscape, function.publicExceptionType,
            function.importedInterface, function.typeBinders)
    }

    private fun projectEdge(edge: MirEffectEdge, exceptional: Boolean = false): MirEffectEdge {
        val arguments = transfers.arguments(edge, exceptional).mapNotNull { (target, operand) ->
            operand.takeIf { target.slot in retained }
        }
        return if (arguments.size == edge.arguments.size) edge else MirEffectEdge(edge.target, arguments)
    }

    private fun projectInstruction(instruction: MirEffectInstruction): MirEffectInstruction = when (instruction) {
        is MirEffectInstruction.Call -> {
            val exceptional = instruction.exceptional?.let { projectEdge(it, exceptional = true) }
            if (exceptional === instruction.exceptional) instruction
            else MirEffectInstruction.Call(instruction.target, instruction.function, instruction.arguments, exceptional,
                instruction.publicException, instruction.typeArguments, instruction.nominalInstantiations)
        }
        is MirEffectInstruction.InvokeBound -> {
            val exceptional = instruction.exceptional?.let { projectEdge(it, exceptional = true) }
            if (exceptional === instruction.exceptional) instruction
            else MirEffectInstruction.InvokeBound(instruction.target, instruction.type, instruction.handle, instruction.arguments,
                exceptional, instruction.publicException)
        }
        else -> instruction
    }

    private fun projectTerminator(end: MirEffectTerminator): MirEffectTerminator = when (end) {
        is MirEffectTerminator.Jump -> MirEffectTerminator.Jump(projectEdge(end.edge))
        is MirEffectTerminator.Loop -> end.copy(enter = projectEdge(end.enter))
        is MirEffectTerminator.Raise -> end.copy(exceptional = end.exceptional?.let { projectEdge(it, exceptional = true) })
        is MirEffectTerminator.Cleanup -> projectCleanup(end)
        else -> end
    }

    private fun projectCleanup(end: MirEffectTerminator.Cleanup): MirEffectTerminator.Cleanup {
        val completed = end.completed ?: return end
        val positions = transfers.parameters(completed).mapIndexedNotNull { index, binding ->
            index.takeIf { binding.slot in retained }
        }.withIndex().associate { it.value to it.index }
        val state = transfers.cleanups.getValue(end)
        val captures = end.captures.map { capture ->
            val selected = state.resumes.getValue(capture.port).mapNotNull { transfer ->
                if (transfer.destination.slot in retained) positions.getValue(transfer.sourcePosition) else null
            }
            val resume = when (val route = capture.resume) {
                is MirCleanupResume.Next -> route
                is MirCleanupResume.Return -> MirCleanupResume.Return(route.target, selected)
                is MirCleanupResume.Raise -> MirCleanupResume.Raise(route.target, selected)
                is MirCleanupResume.Loop -> MirCleanupResume.Loop(route.direction, route.target, selected)
            }
            capture.copy(resume = resume)
        }
        return MirEffectTerminator.Cleanup(end.protected, end.cleanup, captures, completed, end.stateful)
    }
}

/** Only values whose intrinsic evaluation cannot observe state or fail in the language. */
private fun MirValue.canDiscard(): Boolean = when (this) {
    MirValue.ErasedOperand, is MirValue.Parameter, is MirValue.Local, is MirValue.BlockLocal,
    is MirValue.Natural, is MirValue.Text, is MirValue.Float64 -> true
    is MirValue.Constructor -> fields.all(MirValue::canDiscard)
    else -> false
}
