package lymc.elab

import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.elab.proof.Equality
import lymc.elab.proof.LogicalEquivalence
import lymc.signature.preludeName
import lymc.sir.SirValue

internal val boolTrueProof = preludeName("lym.logic.decidable.boolTrueProof")
internal val boolFalseRefutation = preludeName("lym.logic.decidable.boolFalseRefutation")

internal val boolNot = preludeName("lym.logic.bool.boolNot")
internal val reflectNegation = preludeName("lym.logic.bool.reflectNegation")
internal val decisionOfBool = preludeName("lym.logic.decidable.decisionOfBool")
internal val decidableOfNotNot = preludeName("lym.logic.decidable.decidableOfNotNot")

internal fun reflectionRelation(type: LymTerm): LymTerm? {
    var exposed = type
    while (exposed is LymTerm.Let) exposed = exposed.body.instantiateArguments(listOf(exposed.value))
    return LogicalEquivalence.read(exposed)?.right
}

/** Preserve the certificate when storing the result of a negated comparison. */
internal fun PureValue.negatedComparison(scope: LogicScope, kernel: CoreTypeQueries): PureValue? {
    val proof = postconditionProof ?: return null
    if (kernel.environment.lookup(reflectNegation) == null || kernel.environment.lookup(boolNot) == null) return null
    val proposition = reflectionRelation(kernel.infer(scope.context, proof)) ?: return null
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
    val declaration = kernel.environment.lookup(helper) ?: return this
    if (declaration.kind != LDeclarationKind.CHECKED_DEFINITION && declaration.kind != LDeclarationKind.CHECKED_THEOREM) return this
    var scope = this
    for (proof in localFacts()) {
        var type = kernel.infer(context, proof)
        // Certificates bind the result by let. Expose that binding without unfolding the relation.
        while (type is LymTerm.Let) type = type.body.instantiateArguments(listOf(type.value))
        val same = LogicalEquivalence.read(type) ?: continue
        val accepted = Equality.read(same.left) ?: continue
        if (accepted.carrier != CorePrelude.boolType() || accepted.right != LymTerm.Const(trueConstructor)) continue
        if (!kernel.isDefEq(context, accepted.carrier, path.left, accepted.left)) continue

        val test = CorePrelude.eqType(accepted.carrier, bound(0), accepted.right)
        val iff = LymTerm.App(LymTerm.App(LymTerm.Const(LName("lym.logic.Iff")), test), same.right.weaken(1))
        val transport = path.transport(equation, LymTerm.Lam(null, accepted.carrier, iff))
        val evidence = LymTerm.App(LymTerm.App(LymTerm.Const(helper), same.right), LymTerm.App(transport, proof))
        val conclusion = if (helper == boolTrueProof) same.right
            else LymTerm.Pi(same.right, CorePrelude.falseType())
        kernel.checkTerm(context, evidence, conclusion)
        scope = scope.withFact(evidence)
        // The false branch of != proves double negation. Eliminate it only with
        // the original checked decision, never by assuming excluded middle.
        if (helper == boolFalseRefutation) {
            val (head, inputs) = familyApplication(proof)
            if (head?.name == reflectNegation && inputs.size == 3) {
                val (flag, proposition, certificate) = inputs
                val decision = LymTerm.App(LymTerm.App(LymTerm.App(LymTerm.Const(decisionOfBool), proposition), flag), certificate)
                val positive = LymTerm.App(LymTerm.App(LymTerm.App(LymTerm.Const(decidableOfNotNot), proposition), decision), evidence)
                kernel.checkTerm(context, positive, proposition)
                scope = scope.withFact(positive)
            }
        }
    }
    return scope
}
