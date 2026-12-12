package lymc.installation

import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.weaken
import lymc.signature.preludeName

internal val includeFrozenSlots = LName("lym.program.semantics.array.includeFrozenSlots")
internal val extendFrozenSlots = LName("lym.program.semantics.array.extendFrozenSlots")
private val insideFrozenSlots = LName("lym.program.semantics.array.InsideFrozenSlots")
private val placeAddress = LName("lym.program.computation.PlaceAddress")
private val index = LName("lym.collections.array.Index")
private val indexValid = index.child("valid").child("\$accessor")
private val sizeToNat = CorePrelude.SIZE.child("toNat").child("\$accessor")
private val natLe = preludeName("lym.math.nat.order.natLe")
private val natLt = LName("lym.math.nat.order.Lt")
private val reflexive = LName("lym.math.nat.order.natLeReflexive")
private val ofSucc = LName("lym.math.nat.order.natLeOfSucc")
private val transitive = LName("lym.math.nat.order.natLeTransitive")
private val natural = LymTerm.Const(CorePrelude.NAT)
private val size = LymTerm.Const(CorePrelude.SIZE)
private val successor = CorePrelude.NAT.child("Succ")
private val truth = LName("lym.core.True")
private val and = LName("lym.logic.And")
private val subtype = LName("lym.core.Subtype")
private val subtypeProof = subtype.child("property").child("\$accessor")
private val transport = preludeName("lym.core.transport")
private val equalitySymmetry = preludeName("lym.core.eqSym")

internal val frozenSlotAccessReferences = setOf(
    includeFrozenSlots, extendFrozenSlots, insideFrozenSlots, insideFrozenSlots.child("at"),
    indexValid, sizeToNat, natLe, reflexive, ofSucc, transitive, successor,
    and.child("left"), and.child("right"), subtypeProof, transport, equalitySymmetry,
)

internal fun slotIndexLength(type: LymTerm): LymTerm? {
    val (head, arguments) = type.constantApplication() ?: return null
    return arguments.singleOrNull()?.takeIf { head.name == index && head.levels.isEmpty() }
}

internal fun sizeMagnitude(size: LymTerm): LymTerm = LymTerm.App(LymTerm.Const(sizeToNat), size)

internal fun isSlotBoundType(type: LymTerm): Boolean = type == natural || type == size || slotIndexLength(type) != null

internal fun slotBoundMagnitude(type: LymTerm, value: LymTerm): LymTerm = when (type) {
    natural -> value
    size -> sizeMagnitude(value)
    else -> nominalArraySlotOffset(type, value)
}

internal fun orderBound(lower: LymTerm, upper: LymTerm): LymTerm = applyConstant(natLe, emptyList(), listOf(lower, upper))

internal fun nextSlot(index: LymTerm): LymTerm = LymTerm.App(LymTerm.Const(successor), index)

private data class SlotOrderEdge(val lower: LymTerm, val upper: LymTerm, val proof: LymTerm)

/** Use checked lexical hypotheses and static assertions at this program point. */
internal fun proveSlotOrder(
    kernel: LymKernel, scope: CoreContext, lower: LymTerm, upper: LymTerm, facts: List<CheckedEffectStaticFact> = emptyList(),
): LymTerm? {
    fun immediate(first: LymTerm, last: LymTerm): LymTerm? {
        return when {
            kernel.whnf(scope, orderBound(first, last)) == LymTerm.Const(truth) -> LymTerm.Const(truth.child("intro"))
            kernel.isDefEq(scope, natural, first, last) -> LymTerm.App(LymTerm.Const(reflexive), first)
            else -> null
        }
    }

    immediate(lower, upper)?.let { return it }
    val goal = orderBound(lower, upper)
    val stronger = orderBound(nextSlot(lower), upper)
    val edges = mutableListOf<SlotOrderEdge>()
    fun equalityEdge(first: LymTerm, last: LymTerm, proof: LymTerm) {
        val family = LymTerm.Lam(natural, orderBound(first.weaken(1), bound(0)))
        val initial = LymTerm.App(LymTerm.Const(reflexive), first)
        val weak = applyConstant(transport, listOf(level(1), level(0)), listOf(natural, family, first, last, proof, initial))
        edges += SlotOrderEdge(first, last, weak)
    }
    fun use(evidence: LymTerm, proposition: LymTerm): LymTerm? {
        val pending = ArrayDeque<Pair<LymTerm, LymTerm>>()
        pending.add(evidence to proposition)
        while (pending.isNotEmpty()) {
            val (proof, original) = pending.removeFirst()
            val exposed = if (original is LymTerm.App && original.function is LymTerm.Lam) {
                original.function.applyKnownLambdas(listOf(original.argument))
            } else original
            val application = exposed.constantApplication()
            if (application?.first?.name == and && application.second.size == 2) {
                val operands = application.second
                val arguments = operands + proof
                pending.addFirst(applyConstant(and.child("right"), emptyList(), arguments) to operands[1])
                pending.addFirst(applyConstant(and.child("left"), emptyList(), arguments) to operands[0])
                continue
            }
            if (kernel.isTypeDefEq(scope, exposed, goal)) return proof
            if (kernel.isTypeDefEq(scope, exposed, stronger)) {
                return applyConstant(ofSucc, emptyList(), listOf(lower, upper, proof))
            }
            val (head, operands) = application ?: continue
            if (head.name == CorePrelude.EQ && head.levels == listOf(level(1)) && operands.size == 3 && operands[0] == natural) {
                val (_, first, last) = operands
                equalityEdge(first, last, proof)
                equalityEdge(last, first, applyConstant(equalitySymmetry, head.levels, operands + proof))
                continue
            }
            if (head.name != natLe && head.name != natLt || operands.size != 2) continue
            val (from, to) = operands
            val start = if (head.name == natLt) nextSlot(from) else from
            edges += SlotOrderEdge(start, to, proof)
            // A strict bound also supplies the corresponding weak bound.
            val predecessor = start.constantApplication()?.takeIf { it.first.name == successor }?.second?.singleOrNull()
            if (predecessor != null) {
                edges += SlotOrderEdge(predecessor, to, applyConstant(ofSucc, emptyList(), listOf(predecessor, to, proof)))
            }
        }
        return null
    }
    for ((proposition, proof) in facts.asReversed()) use(proof, proposition)?.let { return it }
    for (position in 0 until scope.size) {
        val local = bound(position)
        val type = kernel.infer(scope, local)
        val exposed = kernel.whnf(scope, type)
        val length = slotIndexLength(exposed)
        val application = exposed.constantApplication()
        val evidence = when {
            length != null -> applyConstant(indexValid, emptyList(), listOf(length, local))
            application?.first?.name == subtype && application.second.size == 2 ->
                applyConstant(subtypeProof, application.first.levels, application.second + local)
            else -> {
                if (!kernel.isProposition(scope, type)) continue
                use(local, type)?.let { return it }
                continue
            }
        }
        use(evidence, kernel.infer(scope, evidence))?.let { return it }
    }

    fun chain(first: SlotOrderEdge, last: SlotOrderEdge): SlotOrderEdge = SlotOrderEdge(
        first.lower, last.upper, applyConstant(transitive, emptyList(),
            listOf(first.lower, first.upper, last.upper, first.proof, last.proof)))

    // Visit each source fact at most once. Its successors depend only on the
    // upper endpoint, so another path to that fact cannot expose a new bound.
    val reached = ArrayDeque<SlotOrderEdge>()
    val outstanding = edges.toMutableList()
    reached.add(SlotOrderEdge(lower, lower, LymTerm.App(LymTerm.Const(reflexive), lower)))
    while (reached.isNotEmpty()) {
        val path = reached.removeFirst()
        val finish = immediate(path.upper, upper)
        if (finish != null) return chain(path, SlotOrderEdge(path.upper, upper, finish)).proof
        val remaining = outstanding.iterator()
        while (remaining.hasNext()) {
            val edge = remaining.next()
            val bridge = immediate(path.upper, edge.lower) ?: continue
            reached.add(chain(chain(path, SlotOrderEdge(path.upper, edge.lower, bridge)), edge))
            remaining.remove()
        }
    }
    return null
}

internal fun proveInsideFrozenSlots(
    kernel: LymKernel, scope: CoreContext, proposition: LymTerm, facts: List<CheckedEffectStaticFact>,
): LymTerm? {
    val (family, arguments) = proposition.constantApplication() ?: return null
    if (family.name != insideFrozenSlots || arguments.size != 5) return null
    val (system, parent, lower, upper, address) = arguments
    val (constructor, operands) = kernel.whnf(scope, address).constantApplication() ?: return null
    if (constructor.name != placeAddress.child("slot") || operands.size != 3) return null
    val (_, actualParent, position) = operands
    val addressType = LymTerm.App(LymTerm.Const(placeAddress), system)
    if (!kernel.isDefEq(scope, addressType, actualParent, parent)) return null
    val from = proveSlotOrder(kernel, scope, lower, position, facts) ?: return null
    val until = proveSlotOrder(kernel, scope, nextSlot(position), upper, facts) ?: return null
    return applyConstant(insideFrozenSlots.child("at"), emptyList(), listOf(system, parent, lower, upper, position, from, until))
}
