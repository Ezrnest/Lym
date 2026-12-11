package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectLoopArguments
import lymc.sir.EffectValuePacket
import lymc.sir.EffectValueRefinement

internal data class CheckedPacketLambda(
    val context: CoreContext, val body: LymTerm, val projections: List<LymTerm>, val curried: LymTerm? = null,
)

/** Recover authored binders from the actual packed Core input. */
internal class EffectPacketCorrespondence(
    private val accessor: (LName) -> LName,
    private val operands: (LymTerm, LymTerm, Int) -> List<LymTerm>,
    private val reject: (String) -> Nothing,
    private val recordSpecialization: (LymTerm, LymTerm) -> Unit = { _, _ -> },
) {
    fun unpackLambda(
        scope: CoreContext, term: LymTerm, carried: List<LymTerm>, state: LymTerm,
        fields: List<LymTerm>? = null, sorts: List<CoreLevel> = List(carried.size) { level(1) },
    ): CheckedPacketLambda {
        val projections = fields ?: EffectValuePacket(carried, sorts).unpack(bound(0), accessor, addedBinders = 1)
        val outer = term as? LymTerm.Lam ?: reject("packed control input needs a typed lambda")
        if (outer.domain != state) reject("packet changes the carried state type")
        var application = outer.body
        for (field in projections.asReversed()) {
            val input = application as? LymTerm.App ?: reject("packet omits a carried value")
            if (input.argument != field) reject("packet changes the carried unpacking order")
            application = input.function
        }
        val curried = application.withoutInnerBinders(1)
            ?: reject("continuation uses the packed state outside its checked projections")
        var authored = curried
        var local = scope
        for ((index, type) in carried.withIndex()) {
            val binder = authored as? LymTerm.Lam ?: reject("packet omits a carried binder")
            // Explicit projections may open a dependent telescope. Product fields share the input scope.
            val expected = if (fields == null) type.weaken(index) else type
            if (binder.domain != expected) reject("packet changes the type of a carried binder")
            local = local.extend(binder.nameHint, binder.domain)
            authored = binder.body
        }
        recordSpecialization(application, curried)
        return CheckedPacketLambda(local, authored, projections, curried)
    }

    fun packetValues(
        packet: LymTerm, carried: List<LymTerm>, sorts: List<CoreLevel> = List(carried.size) { level(1) },
    ): List<LymTerm> = buildList {
        EffectValuePacket(carried, sorts).constructorArguments(packet, operands, reject, this)
    }

    fun loopValues(packet: LymTerm, arguments: EffectLoopArguments): List<LymTerm> =
        arguments.constructorArguments(packet, operands, reject)

    fun certifiedValue(
        packet: LymTerm, refinement: EffectValueRefinement, proof: LymTerm, message: String,
        acceptsPredicate: (LymTerm) -> Boolean = { it == refinement.predicate },
    ): LymTerm {
        val (data, predicate, value, witness) = operands(packet, refinement.constructor, 4)
        if (data != refinement.data || !acceptsPredicate(predicate) || witness != proof) reject(message)
        return value
    }
}
