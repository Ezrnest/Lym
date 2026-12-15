package lymc.elab

import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.elab.proof.Equality
import lymc.elab.proof.LogicalEquivalence
import lymc.elab.proof.hasLogicalHelper
import lymc.signature.preludeName
import lymc.sir.SirValue

internal val boolTrueProof = preludeName("lym.logic.decidable.boolTrueProof")
internal val boolFalseRefutation = preludeName("lym.logic.decidable.boolFalseRefutation")

internal val boolNot = preludeName("lym.logic.bool.boolNot")
internal val reflectNegation = preludeName("lym.logic.bool.reflectNegation")
internal val decisionOfBool = preludeName("lym.logic.decidable.decisionOfBool")
internal val decidableOfNotNot = preludeName("lym.logic.decidable.decidableOfNotNot")

private fun reflection(type: LymTerm): LogicalEquivalence? {
    // Certificates bind the result by let. Expose that binding without unfolding the relation.
    var exposed = type
    while (exposed is LymTerm.Let) exposed = exposed.body.instantiateArguments(listOf(exposed.value))
    return LogicalEquivalence.read(exposed)
}

internal fun reflectionRelation(type: LymTerm): LymTerm? = reflection(type)?.right

private fun LogicScope.reflectedProposition(kernel: CoreTypeQueries, flag: LymTerm, proof: LymTerm): LymTerm? {
    val same = reflection(kernel.infer(context, proof)) ?: return null
    val accepted = Equality.read(same.left) ?: return null
    if (accepted.carrier != CorePrelude.boolType() || accepted.right != LymTerm.Const(trueConstructor)) return null
    if (kernel.hasSameStructure(flag, accepted.left)) return same.right
    // A previous comparison may share the same visible operator while its
    // arguments compute something quite different. Conversion is a search
    // here. Missing an optional fact must not spend an unbounded reduction
    // on that earlier call, or hide a later exact match.
    val attempt = kernel.normalizationBudget(maxTransformNodes = 4096, maxSteps = 4096)
    val applies = try {
        attempt.run { kernel.isDefEq(context, accepted.carrier, flag, accepted.left) }
    } catch (failure: CoreKernelException) {
        if (!attempt.exhausted) throw failure
        false
    }
    return same.right.takeIf { applies }
}

/** Preserve the certificate when storing the result of a negated comparison. */
internal fun PureValue.negatedComparison(scope: LogicScope, kernel: CoreTypeQueries): PureValue? {
    if (kernel.environment.lookup(reflectNegation) == null || kernel.environment.lookup(boolNot) == null) return null
    val candidates = if (postconditionProof != null) sequenceOf(postconditionProof) else scope.localFacts()
    val (proof, proposition) = candidates.firstNotNullOfOrNull { candidate ->
        scope.reflectedProposition(kernel, term, candidate)?.let { candidate to it }
    } ?: return null
    val reflected = LymTerm.App(LymTerm.App(LymTerm.App(LymTerm.Const(reflectNegation), term), proposition), proof)
    kernel.infer(scope.context, reflected)
    return PureValue(SirValue.Call(boolNot, emptyList(), emptyList(), listOf(sir)),
        LymTerm.App(LymTerm.Const(boolNot), term), reflected)
}

/**
 * Transport a checked Iff<flag == true, P> along the equation for this branch.
 * Neither a Boolean result alone nor the spelling of an operator supplies evidence.
 */
internal fun LogicScope.withBooleanConsequences(kernel: CoreTypeQueries, equation: LymTerm): LogicScope {
    val path = Equality.read(kernel.infer(context, equation)) ?: return this
    val helper = when (path.right) {
        LymTerm.Const(trueConstructor) -> boolTrueProof
        LymTerm.Const(falseConstructor) -> boolFalseRefutation
        else -> return this
    }
    if (!kernel.hasLogicalHelper(helper)) return this
    return withDerivedFacts { booleanConsequences(kernel, equation, path, helper) }
}

private fun LogicScope.booleanConsequences(
    kernel: CoreTypeQueries, equation: LymTerm, path: Equality, helper: LName,
): List<LymTerm> = buildList {
    for (proof in localFacts()) {
        val proposition = reflectedProposition(kernel, path.left, proof) ?: continue
        val bool = CorePrelude.boolType()
        val test = CorePrelude.eqType(bool, bound(0), LymTerm.Const(trueConstructor))
        val iff = LymTerm.App(LymTerm.App(LymTerm.Const(LName("lym.logic.Iff")), test), proposition.weaken(1))
        val transport = path.transport(equation, LymTerm.Lam(null, bool, iff))
        val evidence = LymTerm.App(LymTerm.App(LymTerm.Const(helper), proposition), LymTerm.App(transport, proof))
        val conclusion = if (helper == boolTrueProof) proposition
            else LymTerm.Pi(proposition, CorePrelude.falseType())
        kernel.checkTerm(context, evidence, conclusion)
        add(evidence)
        // The false branch of != proves double negation. Eliminate it only with
        // the original checked decision, never by assuming excluded middle.
        if (helper == boolFalseRefutation) {
            val (head, inputs) = familyApplication(proof)
            if (head?.name == reflectNegation && inputs.size == 3) {
                val (flag, original, certificate) = inputs
                val decision = LymTerm.App(LymTerm.App(LymTerm.App(LymTerm.Const(decisionOfBool), original), flag), certificate)
                eliminateDoubleNegation(kernel, original, decision, evidence)?.let(::add)
            }
        }
    }
}

/** A separately supplied Decidable<Not<P>> need not carry a decision for P. */
internal fun LogicScope.withRefutedDecision(kernel: CoreTypeQueries, subject: LymTerm, evidence: LymTerm): LogicScope {
    val (head, arguments) = familyApplication(subject)
    if (head?.name != decisionNegation || arguments.size != 2) return this
    return eliminateDoubleNegation(kernel, arguments[0], arguments[1], evidence)?.let { withFact(it) } ?: this
}

private fun LogicScope.eliminateDoubleNegation(
    kernel: CoreTypeQueries, proposition: LymTerm, decision: LymTerm, evidence: LymTerm,
): LymTerm? {
    if (kernel.environment.lookup(decidableOfNotNot) == null) return null
    val positive = LymTerm.App(LymTerm.App(LymTerm.App(LymTerm.Const(decidableOfNotNot), proposition), decision), evidence)
    kernel.checkTerm(context, positive, proposition)
    return positive
}
