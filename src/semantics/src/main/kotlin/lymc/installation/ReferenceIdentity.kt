package lymc.installation

import lymc.core.CoreContext
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.sir.ReferenceIdentity
import lymc.sir.ReferenceIdentityResolver
import lymc.sir.SirValue

/** A protocol view carries the same allocation address independently of its concrete implementation. */
internal fun CheckedNominalClass.sharesIdentityDomain(other: CheckedNominalClass): Boolean =
    referenceProtocol != null || other.referenceProtocol != null ||
        generateSequence(this) { it.parent }.any { it === other } || generateSequence(other) { it.parent }.any { it === this }

internal fun referenceIdentityOperands(term: LymTerm): Pair<LymTerm.App, LymTerm.App>? {
    val right = term as? LymTerm.App ?: return null
    val left = right.function as? LymTerm.App ?: return null
    if (left.function != LymTerm.Const(ReferenceIdentity.comparison)) return null
    return (left.argument as? LymTerm.App ?: return null) to (right.argument as? LymTerm.App ?: return null)
}

internal fun checkReferenceIdentity(
    value: SirValue.SameRef, term: LymTerm, context: CoreContext, kernel: LymKernel,
    resolve: ReferenceIdentityResolver, reject: (String) -> Nothing, checkOperand: (SirValue, LymTerm) -> Unit,
) {
    val (leftProjection, rightProjection) = referenceIdentityOperands(term)
        ?: reject("identity comparison needs the checked address comparison")
    val left = leftProjection.argument
    val right = rightProjection.argument
    val plan = resolve(context, kernel.infer(context, left), kernel.infer(context, right))
        ?: reject("identity comparison needs compatible object references")
    if (plan.compare(left, right) != term) reject("identity comparison changes a checked reference address")
    checkOperand(value.left, left)
    checkOperand(value.right, right)
}
