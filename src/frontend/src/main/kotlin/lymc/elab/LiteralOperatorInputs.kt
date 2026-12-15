package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LDeclaration
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.core.universeParameterIds
import lymc.core.withoutInnerBinders
import lymc.signature.CallableSignature

/**
 * Use a fixed domain directly, even when both operands are literals. If the
 * other operand has a type, we can also use a dictionary. For example, for
 * Mul<S, V, out R>, learn S from a bound Mul<_, V, _>. Neither the result nor
 * the availability of any particular numeric interpretation participates.
 */
internal fun operatorLiteralInput(
    kernel: CoreTypeQueries, scope: LogicScope, declaration: LDeclaration, signature: CallableSignature,
    outputs: Map<LName, Set<Int>>, arity: Int, digit: Int, peer: LymTerm?,
    search: (ContextGoal.Inputs) -> LexicalContextResolution,
): LymTerm? {
    val first = signature.genericParameterCount
    val slots = first until signature.authoredParameterCount
    val operands = if (slots.count() == arity) slots.toList() else slots.filterNot { it in signature.contextParameters }
    if (operands.size != arity) return null
    var rest = declaration.type
    val domains = List(signature.authoredParameterCount) {
        val binder = rest as LymTerm.Pi
        rest = binder.codomain
        binder.domain
    }
    val unknown = operands[digit]
    fun constant(term: LymTerm, depth: Int) =
        term.withoutInnerBinders(depth)?.takeIf { it.universeParameterIds().isEmpty() }
    if (peer == null || arity == 1) return constant(domains[unknown], unknown)
    val known = operands[1 - digit]
    val peerDomain = constant(domains[known], known)
    if (peerDomain != null && !kernel.isTypeDefEq(scope.context, peerDomain, peer)) return null
    constant(domains[unknown], unknown)?.let { return it }
    // Compare binder positions, not de Bruijn indices at different telescope depths.
    fun parameter(value: LymTerm, depth: Int): Int? =
        (value as? LymTerm.BVar)?.let { depth - it.index - 1 }?.takeIf { it in 0 until first }
    val left = parameter(domains[known], known) ?: return null
    val right = parameter(domains[unknown], unknown) ?: return null
    if (left == right) return peer
    val dictionary = signature.contextParameters.singleOrNull()?.takeUnless { it in operands } ?: return null
    val (head, args) = familyApplication(domains[dictionary])
    val family = head?.let { kernel.environment.lookupInductive(it.name) as? LRecordClass } ?: return null
    val hidden = outputs[family.name].orEmpty()
    val params = args.map { parameter(it, dictionary) }
    val index = params.indices.firstOrNull { it !in hidden && params[it] == right } ?: return null
    if (params.indices.none { it !in hidden && params[it] == left }) return null
    val inputs = args.indices.map {
        when {
            it in hidden || params[it] == right -> null
            params[it] == left -> peer
            else -> constant(args[it], dictionary) ?: return null
        }
    }
    val goal = ContextGoal.Inputs(family, List(head.levels.size) { null }, inputs)
    val match = when (val result = search(goal)) {
        is LexicalContextResolution.Missing -> return null
        is LexicalContextResolution.Selected -> result
        // At this point all matching types coincide. The ordinary full lookup
        // still has to resolve the actual dictionary, including any ambiguity.
        is LexicalContextResolution.Ambiguous -> result.representative
    }
    val type = kernel.whnf(scope.context, kernel.infer(scope.context, match.evidence.term))
    return familyApplication(type).second[index]
}
