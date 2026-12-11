package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.type
import lymc.core.weaken
import lymc.sir.SirValuePost

/** Compare an implementation with its predecessor on the same invocation and normal reply. */
internal fun checkVirtualContractRefinement(
    kernel: LymKernel, member: LName,
    implementation: CheckedEffectInterface, implementationAccess: CheckedAccessPolicy?,
    predecessor: CheckedEffectInterface, predecessorAccess: CheckedAccessPolicy?,
    predecessorOwner: CheckedNominalInstance,
    compareRequirements: Boolean,
    receiverView: (CoreContext, LymTerm, LymTerm) -> CheckedNominalUpcast,
) {
    val arguments = implementation.arguments
    val erased = arguments.typeParameters.fold(CoreContext.empty.extend("world", type(0))) { context, binder ->
        context.extend(binder.nameHint, binder.type)
    }
    val scope = arguments.parameterTypes.fold(erased) { context, domain ->
        context.extend(null, domain)
    }
    val supplied = (arguments.parameterTypes.lastIndex downTo 0).map(::bound)
    val childType = arguments.parameterTypes.first().weaken(supplied.size)
    val parentType = predecessorOwner.type.weaken(supplied.size)
    val inherited = listOf(receiverView(scope, childType, parentType).apply(supplied.first())) + supplied.drop(1)
    val predecessorTypes = predecessorOwner.arguments.map { it.weaken(supplied.size) }
    val implementationTypes = (scope.size - 2 downTo supplied.size).map(::bound)
    if (predecessorAccess != null) {
        val world = bound(scope.size - 1)
        val address = applyConstant(LName("lym.program.computation.PlaceAddress"), emptyList(), listOf(world))
        val unrestricted = anyValue(address)
        fun ranges(
            policy: CheckedAccessPolicy?, values: List<LymTerm>, types: List<LymTerm>, levels: Map<Int, CoreLevel>,
        ): Pair<LymTerm, LymTerm> {
            if (policy == null) return unrestricted to unrestricted
            if (policy.prefixes.isNotEmpty()) {
                throw CoreKernelException("override '$member' needs entry observations to compare nested access ranges")
            }
            val boundary = policy.boundary.at(level(0), world, values, emptyList(), types, levels)
            return boundary.reads to boundary.writes
        }
        val (childReads, childWrites) = ranges(implementationAccess, supplied, implementationTypes, emptyMap())
        val (parentReads, parentWrites) = ranges(predecessorAccess, inherited, predecessorTypes, predecessorOwner.levels)
        fun includes(child: LymTerm, parent: LymTerm, clause: String) {
            val proof = proveFrozenInclusion(kernel, scope, world, child, parent)
                ?: throw CoreKernelException("override '$member' cannot widen the declared $clause range")
            val statement = LymTerm.Pi(address, LymTerm.Pi(LymTerm.App(child.weaken(1), bound(0)),
                LymTerm.App(parent.weaken(2), bound(1))))
            kernel.checkTerm(scope, proof, statement)
        }
        includes(childReads, parentReads, "reads")
        includes(childWrites, parentWrites, "modifies")
    }

    val publicPosts = predecessor.postconditions.filterIsInstance<SirValuePost>()
    if (!compareRequirements && publicPosts.isEmpty()) return
    val observations = arguments.entryObservations
    var entry = observations.fold(scope) { context, observation -> context.extend(null, observation.type) }
    val parentInputs = predecessorTypes + inherited
    val childInputs = implementationTypes + supplied
    fun extended(values: List<LymTerm>, extra: Int): List<LymTerm> =
        values.map { it.weaken(extra) } + (extra - 1 downTo 0).map(::bound)
    for ((index, premise) in predecessor.arguments.requirements.withIndex()) {
        val actual = extended(parentInputs, observations.size + index)
        val proposition = premise.proposition.instantiateLevels(predecessorOwner.levels).instantiateArguments(actual)
        entry = entry.extend(premise.name, proposition)
    }
    val parentCount = predecessor.arguments.requirements.size
    val extra = observations.size + parentCount
    val parentFacts = (parentCount - 1 downTo 0).map(::bound)
    val ownValues = extended(childInputs, extra).dropLast(parentCount)
    val childProofs = if (!compareRequirements) parentFacts else buildList {
        for (requirement in arguments.requirements) {
            val goal = requirement.proposition.instantiateArguments(ownValues + this)
            try {
                val proof = solveExitObservation(kernel, entry, goal, parentFacts + this)
                kernel.checkTerm(entry, proof, goal)
                add(proof)
            } catch (failure: CoreKernelException) {
                throw CoreKernelException("override '$member' implementation requires a premise unavailable from the public slot: ${failure.message}")
                    .also { it.initCause(failure) }
            }
        }
    }
    if (publicPosts.isEmpty()) return
    val reply = entry.extend("result", implementation.returnType.weaken(extra))
    val parentArguments = extended(parentInputs, extra + 1)
    val childArguments = (ownValues + childProofs).map { it.weaken(1) } + bound(0)
    val ownPosts = implementation.postconditions.filterIsInstance<SirValuePost>()
    val postScope = ownPosts.foldIndexed(reply) { index, context, post ->
        context.extend(null, post.proposition.instantiateArguments(childArguments).weaken(index))
    }
    val premiseStart = ownPosts.size + 1
    val facts = (premiseStart + parentCount - 1 downTo premiseStart).map(::bound) +
        (ownPosts.lastIndex downTo 0).map(::bound)
    for (postcondition in publicPosts) {
        val goal = postcondition.proposition.instantiateLevels(predecessorOwner.levels)
            .instantiateArguments(parentArguments).weaken(ownPosts.size)
        try {
            val proof = solveExitObservation(kernel, postScope, goal, facts)
            kernel.checkTerm(postScope, proof, goal)
        } catch (failure: CoreKernelException) {
            throw CoreKernelException("override '$member' cannot prove virtual result satisfies the public ensures: ${failure.message}")
                .also { it.initCause(failure) }
        }
    }
}
