package lymc.mir

import java.util.IdentityHashMap

/** Reinterpret a checked ordinary return as a loop when every self-call is a direct tail transfer. */
internal fun MirFunction.tailLoopAt(index: Int): MirFunction? {
    val returned = returnExpression ?: return null
    val typeArguments = retainedTypeBinders.associateWith(::MirTypeParameter)
    val loopPaths = IdentityHashMap<MirValue, Boolean>()
    val calls = mutableListOf<MirValue.Call>()

    fun inspectTail(value: MirValue): Boolean {
        val loops = when (value) {
            is MirValue.Let -> inspectTail(value.body)
            is MirValue.Match -> value.cases.map { inspectTail(it.body) }.any { it }
            is MirValue.Call -> (value.target == index && value.typeArguments == typeArguments &&
                value.nominalInstantiations.all { (from, to) -> from == to }).also { if (it) calls.add(value) }
            else -> false
        }
        loopPaths[value] = loops
        return loops
    }

    if (!inspectTail(returned)) return null
    var selfCalls = 0
    // Reserve room for every lexical binder that might remain inside an operand expression.
    var nextSlot = parameterTypes.size
    returned.visitValues { value ->
        when (value) {
            is MirValue.Call -> if (value.target == index) selfCalls++
            is MirValue.Lambda, is MirValue.Let -> nextSlot++
            is MirValue.Match -> nextSlot += 1 + value.cases.maxOf { it.constructor.fields.size }
            else -> Unit
        }
    }
    if (selfCalls != calls.size) return null
    val carried = parameterTypes.indices.filter { slot -> calls.any { it.arguments[slot] != MirValue.Parameter(slot) } }
    fun binding(type: MirEffectType) = MirEffectBinding(nextSlot++, type)
    fun valueBinding(type: MirResultType) = binding(MirFunction.ordinaryParameter(type))
    fun MirEffectBinding.operand() = MirValue.BlockLocal(slot)

    val entry = parameterTypes.mapIndexed(::MirEffectBinding)
    val heading = carried.associateWith { binding(parameterTypes[it]) }
    val operands = entry.toMutableList()
    // The target mutates heading slots on a jump. Closures capture each iteration's immutable snapshots.
    val snapshots = heading.map { (slot, parameter) ->
        val captured = binding(parameter.type)
        operands[slot] = captured
        MirEffectInstruction.Bind(captured, parameter.operand())
    }
    val result = valueBinding(returnType)
    val blocks = mutableListOf<MirEffectBlock>()
    val header = 1
    val exit = 2
    var nextBlock = 3

    fun rewrite(value: MirValue, locals: List<MirEffectBinding>): MirValue = value.rewriteValues(includeLoopBodies = false) {
        when (it) {
            is MirValue.Parameter -> operands[it.slot].operand()
            is MirValue.Local -> locals.getOrNull(it.slot)?.operand() ?: MirValue.Local(it.slot - locals.size)
            else -> it
        }
    }

    fun build(id: Int, parameters: List<MirEffectBinding>, initial: List<MirEffectInstruction>,
              value: MirValue, lexical: List<MirEffectBinding>) {
        val instructions = initial.toMutableList()
        var tail = value
        var locals = lexical
        while (tail is MirValue.Let && loopPaths[tail] == true) {
            val local = valueBinding(tail.type)
            instructions.add(MirEffectInstruction.Bind(local, rewrite(tail.initializer, locals)))
            locals = locals + local
            tail = tail.body
        }
        val end = when {
            loopPaths[tail] != true -> MirEffectTerminator.Jump(exit, listOf(rewrite(tail, locals)))
            tail is MirValue.Call -> MirEffectTerminator.Jump(header, carried.map { rewrite(tail.arguments[it], locals) })
            tail is MirValue.Match -> {
                val subject = valueBinding(tail.subjectType)
                instructions.add(MirEffectInstruction.Bind(subject, rewrite(tail.subject, locals)))
                val cases = tail.cases.map { arm ->
                    val target = nextBlock++
                    val fields = arm.constructor.fields.map(::valueBinding)
                    build(target, fields, emptyList(), arm.body, locals + subject + fields)
                    MirEffectCase(arm.constructor.name, target)
                }
                MirEffectTerminator.Match(tail.subjectType, subject.operand(), cases, join = null)
            }
            else -> error("checked MIR tail must select a return or self-call")
        }
        blocks.add(MirEffectBlock(id, parameters, instructions, end))
    }

    blocks.add(MirEffectBlock(0, entry, emptyList(),
        MirEffectTerminator.Loop(MirEffectEdge(header, carried.map { entry[it].operand() }), exit)))
    build(header, heading.values.toList(), snapshots, returned, emptyList())
    blocks.add(MirEffectBlock(exit, listOf(result), emptyList(), MirEffectTerminator.Return(result.operand())))
    return MirFunction(name, parameterTypes, returnType, blocks.sortedBy { it.id }, convention = convention, typeBinders = typeBinders)
}
