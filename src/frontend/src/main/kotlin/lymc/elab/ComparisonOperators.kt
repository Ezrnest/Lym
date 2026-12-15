package lymc.elab

import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.usesOuterBinder
import lymc.elab.proof.Equality
import lymc.elab.proof.LogicalEquivalence
import lymc.frontend.ast.FunDecl

internal val orderOperators = setOf("<", "<=", "≤", ">", ">=", "≥")

internal val FunDecl.comparisonToken: String?
    get() = operatorSpec?.token?.takeIf { it == "==" || it in orderOperators }

/** A comparison certificate must describe the actual result and the two formal operands. */
internal fun checkComparisonContract(
    declaration: FunDecl, scope: LogicScope, postcondition: LymTerm?, kernel: CoreTypeQueries,
) {
    val token = declaration.comparisonToken ?: return
    fun invalid(expected: String): Nothing =
        throw LogicDiagnostic(declaration.span, "comparison operator '$token' requires a checked #ensures { Iff<result == true, $expected> }")
    val expected = if (token == "==") "left == right" else "relation(left, right)"
    val same = postcondition?.let(LogicalEquivalence::read) ?: invalid(expected)
    val accepted = Equality.read(same.left) ?: invalid(expected)
    if (accepted.carrier != CorePrelude.boolType() || accepted.left != bound(0) ||
        accepted.right != LymTerm.Const(trueConstructor) || same.right.usesOuterBinder(0)) invalid(expected)

    // Implicit dictionaries may precede, separate or follow the operands.
    val (leftSlot, rightSlot) = declaration.operatorOperandPositions()
    val left = scope.bindings.lastIndex - leftSlot
    val right = scope.bindings.lastIndex - rightSlot
    if (token == "==") {
        val equality = Equality.read(kernel.whnf(scope.context, same.right)) ?: invalid(expected)
        if (!kernel.isDefEq(scope.context, equality.carrier, equality.left, bound(left)) ||
            !kernel.isDefEq(scope.context, equality.carrier, equality.right, bound(right))) invalid(expected)
    } else if (!same.right.usesOuterBinder(left) || !same.right.usesOuterBinder(right)) invalid(expected)
}
