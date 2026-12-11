package lymc.installation

import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.sir.SirFunction

internal val decisionFamily = LName("lym.logic.Decidable")

class DecisionBindingException internal constructor(message: String) : RuntimeException(message)

/** A checked program together with the declarations that authorize its use as a default. */
class CheckedDecision internal constructor(
    val program: LName,
    val proposition: LName,
    authorities: Set<LName>,
    parameterPositions: List<Int>,
) {
    val authorities: Set<LName> = java.util.Set.copyOf(authorities)
    /** Proposition argument positions in the full checked callable telescope order. */
    val parameterPositions: List<Int> = java.util.List.copyOf(parameterPositions)

    /** A default authorizes its actual application through the visible proposition or a direct type argument. */
    internal fun authorizes(proposition: LymTerm, arguments: List<LymTerm>, visibleAuthority: (LName) -> Boolean): Boolean {
        val (head, operands) = proposition.constantApplication() ?: return false
        return head.name == this.proposition && arguments.size == parameterPositions.size &&
            parameterPositions.map { operands.getOrNull(it) } == arguments &&
            authorities.any { authority -> visibleAuthority(authority) &&
                (head.name == authority || operands.any { it.constantApplication()?.first?.name == authority }) }
    }
}

internal fun checkDecisionBinding(
    kernel: LymKernel,
    signature: SirFunction,
    proposition: LName,
    owns: (LName) -> Boolean,
): CheckedDecision {
    if (signature.callSignature.requirements.isNotEmpty()) {
        throw DecisionBindingException("@decisionFor requires a function without preconditions")
    }
    if (signature.ghostParameters.isNotEmpty()) {
        throw DecisionBindingException("@decisionFor requires ordinary value parameters")
    }
    val context = signature.parameterTypes.fold(CoreContext.empty) { scope, type -> scope.extend(null, type) }
    val (family, arguments) = kernel.whnf(context, signature.returnType).constantApplication()
        ?: throw DecisionBindingException("@decisionFor must return Decidable<${proposition}(...)>")
    val target = arguments.singleOrNull()?.constantApplication()
    if (family.name != decisionFamily || target?.first?.name != proposition) {
        throw DecisionBindingException("@decisionFor must return Decidable<${proposition}(...)> for its parameters in order")
    }
    val parameterPositions = target.second.indices.filter { target.second[it] is LymTerm.BVar }
    if (parameterPositions.map { (target.second[it] as LymTerm.BVar).index } != signature.parameterTypes.indices.reversed().toList()) {
        throw DecisionBindingException("@decisionFor must return Decidable<${proposition}(...)> for its parameters in order")
    }

    val authorities = buildSet {
        if (owns(proposition)) add(proposition)
        for (argument in target.second) {
            val name = argument.constantApplication()?.first?.name ?: continue
            if (owns(name) && kernel.environment.lookupInductive(name) != null) add(name)
        }
    }
    if (authorities.isEmpty()) {
        throw DecisionBindingException(
            "@decisionFor requires authority from the package defining '${proposition}' or a direct nominal type argument",
        )
    }
    return CheckedDecision(signature.name, proposition, authorities, parameterPositions)
}
