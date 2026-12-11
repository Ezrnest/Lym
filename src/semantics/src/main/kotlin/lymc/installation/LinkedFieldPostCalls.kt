package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallInstance
import lymc.sir.SirFieldPostKind

/** Clause indices come from installed metadata, in declaration order. */
internal class LinkedFieldPostRequirements(
    val direct: Map<EffectCallInstance, List<Int>>, factories: List<LName>, normal: Set<EffectCallInstance>,
    factoryNormals: Set<LName>,
    val bound: Map<LName, List<Int>>,
) {
    val normal: Set<EffectCallInstance> = java.util.Set.copyOf(normal)
    val worker = LinkedWorkerRequirements(direct.keys.toList(), factories, factoryNormals = factoryNormals,
        factoryPosts = bound)
}

/** The same clause telescope is used for the abstract caller premise and its deployed evidence. */
internal class RegisteredFieldPostLaw(
    reference: LinkedCallReference, post: CheckedFieldPostcondition, universeParameters: List<Int>, accessor: (LName) -> LName,
) {
    private val argument = reference.argumentType
    private val decoded = reference.weaken(1).arguments.decode(bound(0), accessor)
    private val field = post.at(decoded.values, decoded.generics, universeParameters.zip(reference.instance.universeArguments).toMap())
    private val oldType = field.type.takeIf { post.claim.kind == SirFieldPostKind.OLD }
    val depth = if (oldType == null) 1 else 2
    val call = reference.weaken(depth)
    val packed = bound(depth - 1)
    val arguments = decoded.map { it.weaken(depth - 1) }
    val old = if (oldType == null) null else bound(0)
    val result = LymTerm.App(call.resultFamily, packed)
    val parameters = listOf(call.system, call.error, result, call.table, call.base)
    val authored = if (call.outcomeCarrier == null) result else call.authoredResult(arguments.workerOperands)
    val terms = nominalFieldPostConditions(call.system, call.error, authored, field.map { it.weaken(depth - 1) }, old,
        call.outcomeCarrier, call.universe)

    val type: LymTerm get() {
        val law = linkedFieldPostLaw(parameters, call.invoke(packed), terms)
        return LymTerm.Pi("packed", argument, oldType?.let { LymTerm.Pi("old", it, law) } ?: law)
    }

    fun close(proof: LymTerm): LymTerm = LymTerm.Lam("packed", argument, oldType?.let { LymTerm.Lam("old", it, proof) } ?: proof)
}

internal fun linkedFactoryWorkerFieldPostType(
    method: EffectBoundMethod, system: LymTerm, error: LymTerm, table: LymTerm, base: LymTerm, worker: LymTerm,
    post: CheckedFieldPostcondition, universeParameters: List<Int>, accessor: (LName) -> LName,
): LymTerm = linkedFactoryWorkerType(method, accessor) { receiver, packet ->
    val arguments = method.sourceArguments(receiver, packet, accessor).take(method.signature.parameterTypes.size)
    val types = method.signature.arguments.appliedTypeArguments.map { it.weaken(2) }
    val levels = universeParameters.zip(method.signature.instance.universeArguments).toMap()
    val field = post.at(arguments, types, levels)
    val oldType = field.type.takeIf { post.claim.kind == SirFieldPostKind.OLD }
    val added = if (oldType == null) 0 else 1
    val actualReceiver = receiver.weaken(added)
    val argument = packet.weaken(added)
    val result = LymTerm.App(method.resultFamily(actualReceiver, accessor), argument)
    val depth = added + 2
    val world = system.weaken(depth)
    val failure = error.weaken(depth)
    val parameters = listOf(world, failure, result, table.weaken(depth), base.weaken(depth))
    val program = LymTerm.App(LymTerm.App(worker.weaken(depth), actualReceiver), argument)
    val outcomeCarrier = method.outcomeCarrier
    val data = if (outcomeCarrier == null) result else method.returnType.weaken(depth)
    val terms = nominalFieldPostConditions(world, failure, data, field.map { it.weaken(added) }, oldType?.let { bound(0) }, outcomeCarrier)
    val law = linkedFieldPostLaw(parameters, program, terms)
    oldType?.let { LymTerm.Pi("old", it, law) } ?: law
}

internal fun registeredFieldPostBundle(
    reference: LinkedCallReference, program: EffectCallBinding, requirements: LinkedFieldPostRequirements,
    accessor: (LName) -> LName,
): FieldPostBundle {
    val clauses = requirements.direct.getValue(reference.instance)
    val laws = clauses.map {
        RegisteredFieldPostLaw(reference, program.fieldPostconditions[it], program.sourceInterface.universeParameters, accessor)
    }
    val normal = if (reference.instance in requirements.normal) {
        if (reference.outcomeCarrier == null && !program.sourceInterface.noThrow) {
            throw CoreKernelException("call to '${program.name}' needs a checked #nothrow proof")
        }
        linkedInvocationNormalType(reference, accessor)
    } else null
    return FieldPostBundle(clauses, laws, normal)
}

/** Field clauses follow declaration order, then the optional normal-exit law of this invocation. */
internal class FieldPostBundle(
    val clauses: List<Int>, val laws: List<RegisteredFieldPostLaw>, normal: LymTerm?,
) {
    val hasNormal: Boolean = normal != null
    private val proofs = OrderedProofBundle(laws.map(RegisteredFieldPostLaw::type) + listOfNotNull(normal))

    val type: LymTerm get() = proofs.type

    fun introduce(fieldProofs: List<LymTerm>, normalProof: LymTerm?): LymTerm {
        require(fieldProofs.size == laws.size && (normalProof != null) == hasNormal)
        return proofs.introduce(fieldProofs + listOfNotNull(normalProof))
    }

    fun field(proof: LymTerm, clause: Int): LymTerm = proofs.member(proof, clauses.indexOf(clause))

    fun normal(proof: LymTerm): LymTerm? = if (hasNormal) proofs.member(proof, laws.size) else null
}

/** Common proof packing for ordered clauses of the same installed call. */
internal class OrderedProofBundle(val types: List<LymTerm>) {
    private val suffix = if (types.isEmpty()) emptyList() else types.dropLast(1).asReversed()
        .runningFold(types.last()) { tail, member -> conjunction(and, member, tail) }.asReversed()

    val type: LymTerm get() = suffix.firstOrNull() ?: LymTerm.Const(truth)

    fun introduce(proofs: List<LymTerm>): LymTerm {
        require(proofs.size == types.size)
        if (proofs.isEmpty()) return LymTerm.Const(truth.child("intro"))
        return (proofs.lastIndex - 1 downTo 0).fold(proofs.last()) { rest, index ->
            conjunction(and.child("intro"), types[index], suffix[index + 1], proofs[index], rest)
        }
    }

    fun member(proof: LymTerm, index: Int, addedBinders: Int = 0): LymTerm {
        require(index in types.indices)
        val remainder = (0 until index).fold(proof) { rest, prior ->
            conjunction(and.child("right"), types[prior].weaken(addedBinders), suffix[prior + 1].weaken(addedBinders), rest)
        }
        return if (index == types.lastIndex) remainder else conjunction(and.child("left"),
            types[index].weaken(addedBinders), suffix[index + 1].weaken(addedBinders), remainder)
    }
}

private val and = LName("lym.logic.And")
private val truth = LName("lym.core.True")
private fun conjunction(name: LName, vararg arguments: LymTerm): LymTerm = applyConstant(name, emptyList(), arguments.asList())
