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
    fun belongs(address: LymTerm): LymTerm? {
        val (kind, operands) = kernel.whnf(scope, address).constantApplication() ?: return null
        val prefix = listOf(system, receiver)
        return when (kind.name) {
            placeAddress.child("whole") -> if (kernel.isDefEq(scope, natural, receiver, operands[1]))
                applyConstant(insideFrozenReceiver.child("whole"), emptyList(), prefix) else null
            placeAddress.child("field") -> {
                if (!kernel.isDefEq(scope, natural, receiver, operands[1])) return null
                val field = operands.drop(2).map { kernel.whnf(scope, it) }
                applyConstant(insideFrozenReceiver.child("field"), emptyList(), prefix + field)
            }
            placeAddress.child("slot") -> belongs(operands[1])?.let { parent ->
                applyConstant(insideFrozenReceiver.child("slot"), emptyList(), prefix + operands.drop(1) + parent)
            }
            else -> null
        }
    }
    belongs(request)?.let { return it }
    // Inclusion quantifies over an arbitrary address and supplies its receiver membership as a premise.
    for (index in 0 until scope.size) {
        val type = checkNotNull(scope.lookup(index)).type
        if (type.constantApplication()?.first?.name == insideFrozenReceiver &&
            kernel.isTypeDefEq(scope, type.weaken(index + 1), condition)) return bound(index)
    }
    return null
}
