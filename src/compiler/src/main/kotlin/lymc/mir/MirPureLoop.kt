package lymc.mir

/** Source values used inside an ordinary region when it occurs in an operand expression. */
data class MirLoopCapture(val type: MirResultType, val operand: MirValue)

/** The ordered runtime state of a checked loop, without the logical state packet or termination bound. */
class MirLoopRegion(carried: List<MirResultType>, initial: List<MirValue>, val step: MirLoopStep) {
    val carried: List<MirResultType> = java.util.List.copyOf(carried)
    val initial: List<MirValue> = java.util.List.copyOf(initial)
}

class MirLoopCase(val constructor: MirConstructor, val body: MirLoopStep)

/** Each path of one ordinary iteration transfers to its header or exit. */
sealed interface MirLoopStep {
    data class Let(val type: MirResultType, val initializer: MirValue, val body: MirLoopStep) : MirLoopStep

    class Match(val subjectType: MirDataType, val subject: MirValue, cases: List<MirLoopCase>) : MirLoopStep {
        val cases: List<MirLoopCase> = java.util.List.copyOf(cases)
    }

    data class While(val loop: MirLoopRegion, val continuation: MirLoopStep) : MirLoopStep

    class Repeat(arguments: List<MirValue>) : MirLoopStep {
        val arguments: List<MirValue> = java.util.List.copyOf(arguments)
    }

    data object Exit : MirLoopStep
}

internal fun MirLoopRegion.checkTypes(
    outer: List<MirResultType>, typeOf: (MirValue, List<MirResultType>) -> MirResultType,
) {
    require(initial.map { typeOf(it, outer) } == carried) { "MIR loop has ill-typed initial values" }

    fun check(step: MirLoopStep, locals: List<MirResultType>) {
        when (step) {
            is MirLoopStep.Let -> {
                require(typeOf(step.initializer, locals) == step.type) { "MIR loop local initializer has the wrong type" }
                check(step.body, locals + step.type)
            }
            is MirLoopStep.Match -> {
                require(typeOf(step.subject, locals) == step.subjectType) { "MIR loop match has the wrong subject type" }
                step.subjectType.variantConstructors()?.let { constructors ->
                    require(step.cases.map { it.constructor } == constructors) { "MIR loop match changes the variant cases" }
                }
                for (branch in step.cases) check(branch.body, locals + step.subjectType + branch.constructor.fields)
            }
            is MirLoopStep.While -> {
                step.loop.checkTypes(locals, typeOf)
                check(step.continuation, locals + step.loop.carried)
            }
            is MirLoopStep.Repeat ->
                require(step.arguments.map { typeOf(it, locals) } == carried) { "MIR loop has ill-typed backedge values" }
            MirLoopStep.Exit -> Unit
        }
    }

    check(step, outer + carried)
}

internal fun MirLoopRegion.regionOperands(): List<MirValue> = buildList {
    fun walk(step: MirLoopStep) {
        when (step) {
            is MirLoopStep.Let -> {
                add(step.initializer)
                walk(step.body)
            }
            is MirLoopStep.Match -> {
                add(step.subject)
                for (branch in step.cases) walk(branch.body)
            }
            is MirLoopStep.While -> {
                addAll(step.loop.regionOperands())
                walk(step.continuation)
            }
            is MirLoopStep.Repeat -> addAll(step.arguments)
            MirLoopStep.Exit -> Unit
        }
    }

    addAll(initial)
    walk(step)
}

internal fun MirLoopRegion.visitRegionTypes(visit: (MirResultType) -> Unit) {
    fun walk(step: MirLoopStep) {
        when (step) {
            is MirLoopStep.Let -> {
                visit(step.type)
                walk(step.body)
            }
            is MirLoopStep.Match -> {
                visit(step.subjectType)
                for (branch in step.cases) {
                    branch.constructor.fields.forEach(visit)
                    walk(branch.body)
                }
            }
            is MirLoopStep.While -> {
                step.loop.visitRegionTypes(visit)
                walk(step.continuation)
            }
            is MirLoopStep.Repeat, MirLoopStep.Exit -> Unit
        }
    }

    carried.forEach(visit)
    walk(step)
}

internal fun MirLoopRegion.rewriteRegion(transform: (MirValue) -> MirValue): MirLoopRegion {
    fun walk(step: MirLoopStep): MirLoopStep = when (step) {
        is MirLoopStep.Let -> step.copy(initializer = transform(step.initializer), body = walk(step.body))
        is MirLoopStep.Match -> MirLoopStep.Match(step.subjectType, transform(step.subject),
            step.cases.map { MirLoopCase(it.constructor, walk(it.body)) })
        is MirLoopStep.While -> MirLoopStep.While(step.loop.rewriteRegion(transform), walk(step.continuation))
        is MirLoopStep.Repeat -> MirLoopStep.Repeat(step.arguments.map(transform))
        MirLoopStep.Exit -> step
    }

    return MirLoopRegion(carried, initial.map(transform), walk(step))
}

/** Project an embedded region to the shared block graph over its actual capture slots. */
fun MirValue.While.controlFlow(typeBinders: Set<Int>): MirFunction {
    val parameters = captures.map { MirFunction.ordinaryParameter(it.type) }
    val builder = PureLoopBlocks(parameters, parameterCount, this)
    builder.build(this, builder.entry.drop(parameterCount))
    return MirFunction("\$loop", parameters, result, builder.blocks(), convention = MirCallConvention.ORDINARY,
        typeBinders = typeBinders)
}

internal fun MirFunction.pureLoopAt(): MirFunction? {
    val returned = returnExpression ?: return null
    if (!returned.hasLoopInTail()) return null
    val builder = PureLoopBlocks(parameterTypes, parameterTypes.size, returned)
    builder.build(returned, emptyList())
    return MirFunction(name, parameterTypes, returnType, builder.blocks(), convention = convention, typeBinders = typeBinders)
}

private fun MirValue.hasLoopInTail(): Boolean = when (this) {
    is MirValue.While -> true
    is MirValue.Let -> body.hasLoopInTail()
    is MirValue.Match -> cases.any { it.body.hasLoopInTail() }
    else -> false
}

private class PureLoopBlocks(parameters: List<MirEffectType>, private val parameterCount: Int, returned: MirValue) {
    val entry = parameters.mapIndexed(::MirEffectBinding)
    private val blocks = mutableListOf<MirEffectBlock>()
    private var nextBlock = 1
    private var nextSlot = parameters.size

    init {
        // Keep block slots disjoint from lexical binders in nested operand expressions.
        returned.visitValues { value ->
            when (value) {
                is MirValue.Let, is MirValue.Lambda -> nextSlot++
                is MirValue.Match -> nextSlot += 1 + value.cases.maxOf { it.constructor.fields.size }
                is MirValue.While -> value.loop.visitRegionTypes { nextSlot++ }
                else -> Unit
            }
        }
    }

    fun blocks(): List<MirEffectBlock> = blocks.sortedBy { it.id }

    private fun binding(type: MirResultType): MirEffectBinding =
        MirEffectBinding(nextSlot++, MirFunction.ordinaryParameter(type))

    private fun MirEffectBinding.operand() = MirValue.BlockLocal(slot)

    private fun rewrite(value: MirValue, locals: List<MirEffectBinding>): MirValue =
        value.rewriteValues(includeLoopBodies = false) {
            when (it) {
                is MirValue.Parameter -> {
                    check(it.slot in 0 until parameterCount)
                    entry[it.slot].operand()
                }
                is MirValue.Local -> locals.getOrNull(it.slot)?.operand() ?: MirValue.Local(it.slot - locals.size)
                else -> it
            }
        }

    private class Block(
        val id: Int,
        val parameters: List<MirEffectBinding> = emptyList(),
        val instructions: MutableList<MirEffectInstruction> = mutableListOf(),
    )

    private fun Block.finish(terminator: MirEffectTerminator) {
        blocks.add(MirEffectBlock(id, parameters, instructions, terminator))
    }

    fun build(value: MirValue, locals: List<MirEffectBinding>) {
        buildResult(Block(0, entry), value, locals)
    }

    private fun buildResult(block: Block, value: MirValue, outer: List<MirEffectBinding>) {
        var result = value
        var locals = outer
        while (result is MirValue.Let) {
            val local = binding(result.type)
            block.instructions.add(MirEffectInstruction.Bind(local, rewrite(result.initializer, locals)))
            locals = locals + local
            result = result.body
        }
        when {
            result is MirValue.While -> {
                val exit = buildLoop(block, result.loop, locals)
                buildResult(exit, result.continuation, locals + exit.parameters)
            }
            result is MirValue.Match && result.hasLoopInTail() -> {
                val subject = bindSubject(block, result.subjectType, result.subject, locals)
                val cases = result.cases.map { branch ->
                    val target = Block(nextBlock++, branch.constructor.fields.map(::binding))
                    buildResult(target, branch.body, locals + subject + target.parameters)
                    MirEffectCase(branch.constructor.name, target.id)
                }
                block.finish(MirEffectTerminator.Match(result.subjectType, subject.operand(), cases, join = null))
            }
            else -> block.finish(MirEffectTerminator.Return(rewrite(result, locals)))
        }
    }

    private class Loop(val header: Int, val exit: Int, val current: List<MirEffectBinding>)

    private fun buildLoop(block: Block, loop: MirLoopRegion, locals: List<MirEffectBinding>): Block {
        val header = Block(nextBlock++, loop.carried.map(::binding))
        val exit = Block(nextBlock++, loop.carried.map(::binding))
        block.finish(MirEffectTerminator.Loop(MirEffectEdge(header.id, loop.initial.map { rewrite(it, locals) }), exit.id))
        // A runtime closure may capture a carried value from this iteration.
        val current = loop.carried.map(::binding)
        for ((saved, parameter) in current.zip(header.parameters)) {
            header.instructions.add(MirEffectInstruction.Bind(saved, parameter.operand()))
        }
        buildStep(header, loop.step, locals + current, Loop(header.id, exit.id, current))
        return exit
    }

    private fun bindSubject(
        block: Block, type: MirDataType, operand: MirValue, locals: List<MirEffectBinding>,
    ): MirEffectBinding = binding(type).also { subject ->
        block.instructions.add(MirEffectInstruction.Bind(subject, rewrite(operand, locals)))
    }

    private fun buildStep(block: Block, body: MirLoopStep, outer: List<MirEffectBinding>, loop: Loop) {
        var step = body
        var locals = outer
        while (step is MirLoopStep.Let) {
            val local = binding(step.type)
            block.instructions.add(MirEffectInstruction.Bind(local, rewrite(step.initializer, locals)))
            locals = locals + local
            step = step.body
        }
        when (step) {
            is MirLoopStep.While -> {
                val exit = buildLoop(block, step.loop, locals)
                buildStep(exit, step.continuation, locals + exit.parameters, loop)
            }
            is MirLoopStep.Match -> {
                val subject = bindSubject(block, step.subjectType, step.subject, locals)
                val cases = step.cases.map { branch ->
                    val target = Block(nextBlock++, branch.constructor.fields.map(::binding))
                    buildStep(target, branch.body, locals + subject + target.parameters, loop)
                    MirEffectCase(branch.constructor.name, target.id)
                }
                block.finish(MirEffectTerminator.Match(step.subjectType, subject.operand(), cases, join = null))
            }
            is MirLoopStep.Repeat ->
                block.finish(MirEffectTerminator.Jump(loop.header, step.arguments.map { rewrite(it, locals) }))
            MirLoopStep.Exit ->
                block.finish(MirEffectTerminator.Jump(loop.exit, loop.current.map { it.operand() }))
            is MirLoopStep.Let -> error("loop local bindings must be consumed before its transfer")
        }
    }
}
