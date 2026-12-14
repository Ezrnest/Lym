package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCallbackType
import lymc.sir.SirAccessPath
import lymc.sir.SirHeapPost
import lymc.sir.SirValuePost

/** Reopen the installed worker's laws at this exact specialization and capture.
 * A handle's public index is a request, never evidence for its own statements. */
internal fun checkCallbackContract(
    kernel: LymKernel, scope: CoreContext, view: EffectCallbackType.Shape, worker: EffectCallSignature,
    instance: EffectCallInstance, added: Int, captures: List<LymTerm>,
) {
    val inputs = worker.arguments.entryObservations
    if (view.entryObservations.size != inputs.size || view.entryObservations.indices.any { index ->
            val declared = view.entryObservations[index]
            val actual = inputs[index]
            actual.parameter != captures.size + declared.parameter || actual.projection != declared.projection
        }) {
        throw CoreKernelException("callback binding of '${worker.name}' changes the entry observation path")
    }
    view.bounds?.let { bounds ->
        if (bounds.terminating && worker.contract?.guarantees?.terminating != true) {
            throw CoreKernelException("callback binding of '${worker.name}' lacks the requested #terminating guarantee")
        }
        val requested = bounds.access(captures)
        val actual = worker.contract?.access
        fun checkRange(keyword: String, allowed: List<SirAccessPath>?, effects: List<SirAccessPath>?) {
            if (allowed != null && (effects == null || !allowed.containsAll(effects))) {
                throw CoreKernelException("callback binding of '${worker.name}' lacks the requested #$keyword for the actual capture")
            }
        }
        if (!actual?.noEscape.orEmpty().containsAll(requested?.noEscape.orEmpty())) {
            throw CoreKernelException("callback binding of '${worker.name}' lacks #noescape for the actual capture or argument")
        }
        checkRange("reads", requested?.reads, actual?.reads)
        checkRange("modifies", requested?.modifies, actual?.modifies)
    }
    if (!EffectCallbackType.hasPosts(view.errorType)) return
    val levels = worker.universeParameters.zip(instance.universeArguments).toMap()
    val fixed = instance.typeArguments.map { it.weaken(added) } + captures
    val evidence = view.entryObservations.size + view.requirements.size
    val n = view.parameterTypes.size + evidence + 1
    val posts = worker.contract?.postconditions.orEmpty()
    val installed = posts.filterIsInstance<SirValuePost>().map { post ->
        post.proposition.instantiateLevels(levels).instantiateArgumentsUnder(fixed, n)
    }
    var inner = scope
    for (domain in view.parameterTypes) inner = inner.extend(null, domain)
    for (path in view.entryObservations) inner = inner.extend(null, path.type)
    for (requirement in view.requirements) inner = inner.extend(null, requirement.proposition)
    val actuals = view.parameterTypes.indices.reversed().map { lymc.core.bound(it + evidence) }
    inner = inner.extend("result", view.weaken(n - 1).resultFor(actuals))
    for (clause in view.contractPosts(captures).filterIsInstance<SirHeapPost>()) {
        val depth = n + clause.observations.size
        val matched = posts.filterIsInstance<SirHeapPost>().any { post ->
            post.exit == clause.exit && post.observations == clause.observations &&
                post.proposition.instantiateLevels(levels).instantiateArgumentsUnder(fixed, depth) == clause.proposition
        }
        if (!matched) throw CoreKernelException("callback binding of '${worker.name}' lacks the requested heap #ensures for the actual capture")
    }
    for (clause in view.valuePosts()) {
        kernel.checkTerm(inner, clause.proposition, lymc.core.prop())
        if (installed.none { kernel.isTypeDefEq(inner, it, clause.proposition) }) {
            throw CoreKernelException("callback binding of '${worker.name}' lacks the requested #ensures for the actual capture")
        }
    }
}
