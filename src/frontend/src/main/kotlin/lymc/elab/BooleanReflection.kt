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

internal val boolTrueProof = preludeName("lym.logic.decidable.boolTrueProof")
internal val boolFalseRefutation = preludeName("lym.logic.decidable.boolFalseRefutation")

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
    }
    return scope
}
