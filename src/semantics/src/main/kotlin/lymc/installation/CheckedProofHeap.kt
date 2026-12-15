package lymc.installation

import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.sir.SirHeapAssertionProof
import lymc.sir.SirHeapProjection

/** Open available lambda binders without unfolding any declaration in the result. */
internal fun LymTerm.applyKnownLambdas(arguments: List<LymTerm>): LymTerm {
    var body = this
    var bound = 0
    while (body is LymTerm.Lam && bound < arguments.size) {
        body = body.body
        bound++
    }
    if (bound == arguments.size) return body.instantiateArguments(arguments)
    var application = body.instantiateArguments(arguments.subList(0, bound))
    for (index in bound until arguments.size) {
        application = LymTerm.App(application, arguments[index])
    }
    return application
}

/** Contract just the application of the visible lambda telescope. All other heads stay opaque. */
internal fun LymTerm.openLambdaApplication(): LymTerm {
    var head = this
    while (head is LymTerm.App) head = head.function
    if (head !is LymTerm.Lam || this !is LymTerm.App) return this
    val arguments = ArrayDeque<LymTerm>()
    var application: LymTerm = this
    while (application is LymTerm.App) {
        arguments.addFirst(application.argument)
        application = application.function
    }
    return head.applyKnownLambdas(arguments)
}

internal data class CheckedProofHeapObservation(val receiver: LymTerm, val projection: SirHeapProjection) {
    fun map(transform: (LymTerm) -> LymTerm) = copy(receiver = transform(receiver))
}

internal sealed interface CheckedProofHeapInput {
    data class Frozen(val id: Int) : CheckedProofHeapInput
    data class Reached(val observation: CheckedProofHeapObservation) : CheckedProofHeapInput
    data class Selected(val source: Int, val projections: List<LName>) : CheckedProofHeapInput

    fun map(transform: (LymTerm) -> LymTerm): CheckedProofHeapInput = when (this) {
        is Frozen, is Selected -> this
        is Reached -> copy(observation = observation.map(transform))
    }
}

/** Proposition with a checked lambda for each observation, outside the operational packet. */
internal data class CheckedProofHeapPredicate(val inputs: List<CheckedProofHeapInput>, val predicate: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm) = copy(inputs = inputs.map { it.map(transform) }, predicate = transform(predicate))

    fun at(packet: LymTerm): CheckedProofHeapPredicate {
        val arguments = listOf(packet)
        return map { it.applyKnownLambdas(arguments) }
    }
}

internal data class CheckedEffectStaticFact(val proposition: LymTerm, val proof: LymTerm) {
    fun ascribed(): LymTerm = LymTerm.Let(proposition, proof, bound(0))

    fun map(transform: (LymTerm) -> LymTerm): CheckedEffectStaticFact =
        CheckedEffectStaticFact(transform(proposition), transform(proof))
}

internal fun List<CheckedEffectStaticFact>.underBinders(count: Int): List<CheckedEffectStaticFact> =
    if (count == 0 || isEmpty()) this else map { fact -> fact.map { it.weaken(count) } }

internal sealed interface CheckedEffectProofDirective {
    data class Freeze(val id: Int, val observation: CheckedProofHeapObservation, val images: List<List<LName>>) : CheckedEffectProofDirective
    data class Assert(
        val predicate: CheckedProofHeapPredicate, val proof: SirHeapAssertionProof, val invariant: ProtectedInvariant? = null,
    ) : CheckedEffectProofDirective

    fun map(transform: (LymTerm) -> LymTerm): CheckedEffectProofDirective = when (this) {
        is Freeze -> copy(observation = observation.map(transform))
        is Assert -> copy(predicate = predicate.map(transform), proof = when (val evidence = proof) {
            is SirHeapAssertionProof.Explicit -> SirHeapAssertionProof.Explicit(transform(evidence.term), evidence.premises.map(transform))
            else -> evidence
        })
    }
}
