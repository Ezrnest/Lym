package lymc.installation

import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

internal val includeFrozenReceiver = LName("lym.program.semantics.includeFrozenReceiver")
internal val extendFrozenReceiver = LName("lym.program.semantics.extendFrozenReceiver")
private val insideFrozenReceiver = LName("lym.program.semantics.InsideFrozenReceiver")
private val placeAddress = LName("lym.program.computation.PlaceAddress")

internal val frozenReceiverAccessReferences = setOf(includeFrozenReceiver, extendFrozenReceiver, insideFrozenReceiver,
    insideFrozenReceiver.child("whole"), insideFrozenReceiver.child("field"), insideFrozenReceiver.child("slot"))

internal fun insideFrozenReceiverType(system: LymTerm, receiver: LymTerm, address: LymTerm): LymTerm =
    applyConstant(insideFrozenReceiver, emptyList(), listOf(system, receiver, address))

/** The two inner binders of a whole-object inclusion are an arbitrary
 * address and its membership in the receiver's frozen footprint. */
internal fun CoreContext.frozenReceiverMember(): List<LymTerm>? {
    val (head, terms) = lookup(0)?.type?.constantApplication() ?: return null
    if (head.name != insideFrozenReceiver || terms.size != 3 || terms.last() != bound(0)) return null
    return terms.map { it.weaken(1) }
}

/** Prove that the requested projection belongs to this allocation's address. */
internal fun proveInsideFrozenReceiver(kernel: LymKernel, scope: CoreContext, condition: LymTerm): LymTerm? {
    val (head, arguments) = condition.constantApplication() ?: return null
    if (head.name != insideFrozenReceiver || arguments.size != 3) return null
    val (system, receiver, request) = arguments
    val natural = LymTerm.Const(CorePrelude.NAT)
    // A slot parent exposed by reduction can still contain the recursor
    // of resolvePlace. Rebuild each certified path from the same receiver,
    // fields and indices so the proof uses only the public address syntax.
    class Member(val address: LymTerm, val proof: LymTerm)
    fun belongs(address: LymTerm): Member? {
        val (kind, operands) = kernel.whnf(scope, address).constantApplication() ?: return null
        val prefix = listOf(system, receiver)
        if (kind.name == placeAddress.child("slot")) {
            val parent = belongs(operands[1]) ?: return null
            val path = listOf(parent.address, operands[2])
            return Member(applyConstant(kind.name, emptyList(), listOf(system) + path),
                applyConstant(insideFrozenReceiver.child("slot"), emptyList(), prefix + path + parent.proof))
        }
        val (rule, arguments) = when (kind.name) {
            placeAddress.child("whole") -> "whole" to prefix
            placeAddress.child("field") -> "field" to (prefix + operands.drop(2).map { kernel.whnf(scope, it) })
            else -> return null
        }
        if (!kernel.isDefEq(scope, natural, receiver, operands[1])) return null
        return Member(applyConstant(kind.name, emptyList(), arguments),
            applyConstant(insideFrozenReceiver.child(rule), emptyList(), arguments))
    }
    belongs(request)?.let { return it.proof }
    // Inclusion quantifies over an arbitrary address and supplies its receiver membership as a premise.
    for (index in 0 until scope.size) {
        val type = checkNotNull(scope.lookup(index)).type
        if (type.constantApplication()?.first?.name == insideFrozenReceiver &&
            kernel.isTypeDefEq(scope, type.weaken(index + 1), condition)) return bound(index)
    }
    return null
}
