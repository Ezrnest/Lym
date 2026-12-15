package lymc.installation

import java.util.Collections
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.firstUniverseParameterOutside
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.signature.ParameterField
import lymc.sir.EffectValueRefinement
import lymc.sir.SirDeclaredAccess
import lymc.sir.EffectArgumentTelescope
import lymc.sir.CallableContract
import lymc.sir.CallableGuarantees
import lymc.sir.EffectCallbackType
import lymc.sir.EffectEntryObservation
import lymc.sir.EffectEntryPath
import lymc.sir.EffectRequirement
import lymc.sir.NominalMemberKind
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectPost
import lymc.sir.SirValuePost
import lymc.sir.VirtualSlotSignature
import lymc.sir.effectCallableStaticDomainSort
import lymc.sir.isEffectTypeParameter
import lymc.sir.nominalTypeHead
import lymc.sir.withoutVirtualReceiver

/** An installed effect declaration's authored interface, projected from its verified worker. */
class CheckedEffectInterface private constructor(
    val arguments: EffectArgumentTelescope, result: LymTerm, val contract: CallableContract,
    universeParameters: List<Int>,
    /** Common view for transporting the nominal alternatives in the public contract. */
    val errorBound: LName?,
    kernel: LymKernel,
) {
    internal constructor(kernel: LymKernel, sir: SirEffectFunction, worker: CheckedEffectBody, noThrow: Boolean,
                         access: SirDeclaredAccess?, postconditions: List<SirEffectPost>, terminating: Boolean,
                         exceptions: List<LName>, errorBound: LName?) : this(
        kernel, sir, worker, if (sir.virtualEntryRequirements.isEmpty()) worker.arguments
            else worker.arguments.withRequirements(sir.virtualEntryRequirements),
        noThrow, access, postconditions, terminating, exceptions, errorBound,
    )

    private constructor(kernel: LymKernel, sir: SirEffectFunction, worker: CheckedEffectBody, authored: EffectArgumentTelescope, noThrow: Boolean,
                        access: SirDeclaredAccess?, postconditions: List<SirEffectPost>, terminating: Boolean,
                        exceptions: List<LName>, errorBound: LName?) : this(
        authored, sir.returnType,
        CallableContract.effect(authoredEffectType(sir, worker, authored), authored.callSignature,
            CallableGuarantees(sir.pure, noThrow, terminating, sir.certifiedResult), access, postconditions.map { post ->
                if (post is SirValuePost) SirValuePost(post.proposition.weaken(sir.virtualEntryRequirements.size, under = 1)) else post
            }, exceptions, entryObservations = authored.entryObservations.map { EffectEntryPath(it.parameter, it.projection) }),
        sir.universeParameters, errorBound, kernel,
    )
    /** A transparent callable alias describes the same dependent packet for local and imported callers. */
    val returnType: LymTerm = if (nominalTypeHead(result)?.name == EffectCallbackType.handle) result else {
        val types = arguments.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
        val values = arguments.parameterTypes.fold(types) { scope, domain -> scope.extend(null, domain) }
        val normalized = kernel.whnf(values, result)
        if (nominalTypeHead(normalized)?.name == EffectCallbackType.handle) normalized else result
    }
    init {
        if (contract.guarantees.certifiedResult &&
            (!contract.guarantees.noThrow || EffectValueRefinement.read(returnType) == null)) {
            throw CoreKernelException("a certified normal result requires a nonthrowing worker returning the refined value")
        }
    }

    val type get() = contract.type
    val pure get() = contract.guarantees.pure
    val noThrow get() = contract.guarantees.noThrow
    val terminating get() = contract.guarantees.terminating
    val access get() = contract.access
    val postconditions get() = contract.postconditions
    val universeParameters: List<Int> = java.util.List.copyOf(universeParameters)
    val callSignature get() = contract.signature
    internal fun virtualArgumentsAt(owner: CheckedNominalInstance): EffectArgumentTelescope? {
        if (arguments.typeParameters.size != owner.arguments.size || !owner.levels.keys.containsAll(universeParameters)) return null
        val source = if (owner.levels.isEmpty()) arguments else arguments.atUniverses(owner.levels)
        return source.atTypes(owner.arguments)
    }

    internal fun virtualSignatureAt(owner: CheckedNominalInstance): VirtualSlotSignature? {
        val applied = virtualArgumentsAt(owner) ?: return null
        val entry = applied.requiresVirtualReceiver()
        if (entry && (applied.entryObservations.isNotEmpty() || applied.requirements.any { it.runtime != null })) return null
        val packet = (if (entry) applied.withRequirements(emptyList()) else applied).virtualArguments() ?: return null
        val result = returnType.instantiateLevels(owner.levels).instantiateArgumentsUnder(owner.arguments, arguments.parameterTypes.size)
            .withoutVirtualReceiver(applied.parameterTypes.lastIndex) ?: return null
        return VirtualSlotSignature(contract, applied, packet, result, checksEntryRequirements = entry)
    }
    val parameterNames: List<String?> = Collections.unmodifiableList(buildList {
        var remaining = type
        repeat(callSignature.explicitParameterCount) {
            val binder = remaining as LymTerm.Pi
            add(binder.nameHint)
            remaining = binder.codomain
        }
    })

    internal companion object {
        fun imported(
            signature: PublishedEffectSignature, kernel: LymKernel, errorBound: LName?, observationLayouts: HeapObservationLayouts? = null,
        ): CheckedEffectInterface {
            val contract = signature.contract
            val convention = contract.signature
            val universes = signature.universeParameters
            if (universes.toSet().size != universes.size || signature.type.firstUniverseParameterOutside(universes) != null) {
                throw CoreKernelException("invalid universe parameters in public effect signature '${signature.name}'")
            }
            var result = signature.type
            fun takeBinder(): LymTerm.Pi {
                val binder = result as? LymTerm.Pi ?: throw CoreKernelException(
                    "public effect signature '${signature.name}' has an incomplete telescope")
                result = binder.codomain
                return binder
            }
            var prefix = CoreContext.empty
            val valueIndexSorts = mutableListOf<CoreLevel>()
            val typeParameters = List(convention.genericParameterCount) {
                val binder = takeBinder()
                val sort = kernel.effectCallableStaticDomainSort(prefix, binder.domain)
                    ?: throw CoreKernelException("invalid erased parameter in public effect signature '${signature.name}'")
                if (!isEffectTypeParameter(binder.domain)) valueIndexSorts.add(sort)
                prefix = prefix.extend(binder.nameHint, binder.domain)
                CoreBinding(binder.nameHint, binder.domain)
            }
            val parameters = List(convention.explicitParameterCount - convention.genericParameterCount) { takeBinder() }
            val callbacks = linkedMapOf<Int, EffectCallbackType.Shape>()
            val parameterSorts = parameters.mapIndexed { position, binder ->
                if (typeParameters.size + position !in convention.ghostParameters) {
                    checkedCallbackShape(kernel, prefix, binder.domain)?.let { shape ->
                        shape.checkEntryProjections(kernel, prefix, observationLayouts)
                        callbacks[position] = shape
                    }
                }
                val sort = kernel.whnf(prefix, kernel.infer(prefix, binder.domain)) as? LymTerm.Sort
                    ?: throw CoreKernelException("invalid parameter type in public effect signature '${signature.name}'")
                prefix = prefix.extend(binder.nameHint, binder.domain)
                sort.level
            }
            val parameterScope = prefix
            val paths = contract.entryObservations
            if (paths.distinct().size != paths.size) {
                throw CoreKernelException("public effect signature '${signature.name}' repeats an entry observation")
            }
            val observations = paths.map { observation ->
                fun invalid(): Nothing = throw CoreKernelException("invalid entry observation in public effect signature '${signature.name}'")
                if (observation.parameter !in parameters.indices) invalid()
                val binder = takeBinder()
                val receiver = bound(prefix.size - 1 - typeParameters.size - observation.parameter)
                val receiverType = kernel.infer(prefix, receiver)
                val type = (observationLayouts ?: invalid()).type(prefix, observation.projection, receiverType)
                val sort = kernel.whnf(prefix, kernel.infer(prefix, binder.domain)) as? LymTerm.Sort ?: invalid()
                if (!kernel.isTypeDefEq(prefix, binder.domain, type)) invalid()
                prefix = prefix.extend(binder.nameHint, binder.domain)
                EffectEntryObservation(observation.parameter, observation.projection, binder.domain, sort.level)
            }
            val (scopedRequirements, resultWithRequirements) = convention.openRequirements(result, signature.name, observations.size)
            val requirements = scopedRequirements.map { requirement ->
                if (!kernel.isProposition(prefix, requirement.proposition)) {
                    throw CoreKernelException("precondition parameter ${requirement.precedingBinders + 1} of '${signature.name}' must be a proposition")
                }
                prefix = prefix.extend(requirement.declaration.name, requirement.proposition)
                EffectRequirement(requirement.declaration, requirement.proposition)
            }
            val valuePosts = contract.postconditions.filterIsInstance<SirValuePost>()
            if (valuePosts.isNotEmpty()) {
                val postScope = prefix.extend("result", resultWithRequirements)
                for (claim in valuePosts) {
                    if (!kernel.isProposition(postScope, claim.proposition)) {
                        throw CoreKernelException("invalid normal postcondition in public effect signature '${signature.name}'")
                    }
                }
            }
            val arguments = try {
                EffectArgumentTelescope(parameters.map { it.domain }, requirements, convention.contextParameters, typeParameters,
                    parameterSorts = parameterSorts, entryObservations = observations, ghostParameters = convention.ghostParameters)
                    .withValueIndexSorts(valueIndexSorts).withCallbackParameters(callbacks)
            } catch (failure: IllegalArgumentException) {
                throw CoreKernelException("invalid public effect signature '${signature.name}': ${failure.message}")
            }
            val authoredResult = resultWithRequirements.withoutInnerBinders(observations.size + requirements.size)
                ?: throw CoreKernelException("public effect result '${signature.name}' depends on an entry observation or precondition proof")
            val depth = signature.returnedClosureDepth
            if (depth < 0 || depth > 0 && (!contract.guarantees.noThrow ||
                    checkedCallbackShape(kernel, parameterScope, authoredResult, depth) == null)) {
                throw CoreKernelException("invalid returned callback guarantee in public effect signature '${signature.name}'")
            }
            if (signature.returnsContractedClosure && (depth != 1 ||
                    checkedCallbackShape(kernel, parameterScope, authoredResult)?.hasRunContract != true)) {
                throw CoreKernelException("invalid returned callback contract in public effect signature '${signature.name}'")
            }
            if (signature.forwardsValueClosure && (depth == 0 || signature.returnsContractedClosure ||
                    checkedCallbackShape(kernel, parameterScope, authoredResult, depth)?.hasTerminalValue(depth) != true)) {
                throw CoreKernelException("invalid forwarded callback value contract in public effect signature '${signature.name}'")
            }
            return CheckedEffectInterface(arguments, authoredResult, contract, universes, errorBound, kernel)
        }
    }
}

/** A callback need not be invoked by the declaration that exports it. Independently
 * check its hidden packet cells even when no invocation supplies a concrete read. */
internal fun EffectCallbackType.Shape.checkEntryProjections(
    kernel: LymKernel, scope: CoreContext, layouts: HeapObservationLayouts?,
) {
    if (entryObservations.isEmpty()) return
    var context = parameterTypes.fold(scope) { current, type -> current.extend(null, type) }
    for (input in entryObservations) {
        val receiver = bound(context.size - scope.size - 1 - input.parameter)
        val type = layouts?.type(context, input.projection, kernel.infer(context, receiver))
            ?: throw CoreKernelException("callback entry observation requires a checked receiver layout")
        val sort = kernel.whnf(context, kernel.infer(context, type)) as? LymTerm.Sort
        if (sort?.level?.equivalentTo(input.sort) != true || !kernel.isTypeDefEq(context, type, input.type)) {
            throw CoreKernelException("callback entry observation changes the type or sort of the checked projection")
        }
        context = context.extend(null, input.type)
    }
}

/** Record the obligations in the authored telescope, before caller type arguments can change its shape. */
internal fun checkedCallbackArguments(kernel: LymKernel, arguments: EffectArgumentTelescope): EffectArgumentTelescope {
    var scope = arguments.typeParameters.fold(CoreContext.empty) { prefix, binder -> prefix.extend(binder.nameHint, binder.type) }
    val callbacks = buildMap {
        for ((position, type) in arguments.parameterTypes.withIndex()) {
            if (!arguments.isGhostArgument(position)) checkedCallbackShape(kernel, scope, type)?.let { put(position, it) }
            scope = scope.extend(null, type)
        }
    }
    return arguments.withCallbackParameters(callbacks)
}

/** Expose only the handles required by the evidence, each under its own argument packet. */
internal fun checkedCallbackShape(
    kernel: LymKernel, scope: CoreContext, type: LymTerm, depth: Int = 1,
): EffectCallbackType.Shape? {
    fun read(context: CoreContext, result: LymTerm) =
        EffectCallbackType.shape(kernel.whnf(context, result))?.takeIf { it.hasSupportedBound }
    var shape = read(scope, type) ?: return null
    if (depth <= 1) return shape
    var context = scope
    val parents = ArrayList<EffectCallbackType.Shape>()
    repeat(depth - 1) {
        parents.add(shape)
        val family = shape.resultFamily
        context = context.extend(family.nameHint, family.domain)
        shape = read(context, family.body) ?: return null
    }
    for (parent in parents.asReversed()) shape = parent.withResult(shape.handleType()) ?: return null
    return shape
}

/** Project only the authored binders, retaining the names from the independently checked worker. */
private fun authoredEffectType(sir: SirEffectFunction, worker: CheckedEffectBody, arguments: EffectArgumentTelescope): LymTerm {
    val domains = arguments.typeParameters.map(CoreBinding::type) + arguments.workerDomains
    val authoredSlots = worker.typeSlots + (worker.context.size - worker.arguments.workerDomains.size until worker.context.size)
    val names = authoredSlots.map { slot -> checkNotNull(worker.context.lookup(worker.context.size - 1 - slot)).nameHint } +
        sir.virtualEntryRequirements.map(EffectRequirement::name)
    return domains.zip(names).foldRight(arguments.resultInWorkerScope(sir.returnType)) { (domain, name), tail ->
        LymTerm.Pi(name, domain, tail)
    }
}

/** Authored signature and guarantees. There are no worker or certificate terms in a dependency interface. */
data class PublishedEffectSignature(
    val name: LName, val contract: CallableContract,
    val nominalOwner: LName?, val axioms: Set<LName>,
    val virtualMethod: PublishedVirtualMethod? = null,
    val universeParameters: List<Int> = emptyList(),
    /** Number of consecutive, checked factory replies. A callable result type alone contributes none. */
    val returnedClosureDepth: Int = 0,
    val callbackFieldAdmissions: List<ParameterField> = emptyList(),
    val virtualAccessAdmissions: List<PublishedVirtualAccessAdmission> = emptyList(),
    /** The factory completes without changing the heap and issues a checked worker contract. */
    val returnsContractedClosure: Boolean = false,
    /** A chain with a terminal value guarantee, without a creation completion claim. */
    val forwardsValueClosure: Boolean = false,
) {
    val type get() = contract.type
    val returnsNormalClosure get() = returnedClosureDepth > 0
}

data class PublishedVirtualAccessAdmission(val parameter: Int, val slot: LName)

/** The stable slot and its immediate predecessor in the checked class hierarchy. */
data class PublishedVirtualMethod(val kind: NominalMemberKind, val slot: LName, val predecessor: LName?)
