package lymc.sir

import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.signature.NominalFieldName

/** A checked field read or write in one straight-line region. Local operand numbers survive pure evaluations. */
data class ReachedFieldValue(val value: LymTerm, val depth: Int) {
    fun at(scopeSize: Int): LymTerm = value.weaken(scopeSize - depth)
}

typealias ReachedFieldLookup = (SirValue.Local, NominalFieldName) -> ReachedFieldValue?

/** Entry operands are valid until the first interfering operation. Lexical
 * receiver slots omit registration parameters that are present in Core. */
fun EffectArgumentTelescope.entryFields(firstReceiver: Int, firstValue: Int, depth: Int): ReachedFieldLookup =
    { receiver, field ->
        val parameter = receiver.index - firstReceiver
        val index = entryObservations.indexOfFirst {
            it.parameter == parameter && (it.projection as? SirHeapProjection.Field)?.field == field
        }
        if (index < 0) null else ReachedFieldValue(bound(depth - 1 - firstValue - parameterTypes.size - index), depth)
    }

fun reachingFieldValue(
    before: Int, receiver: SirValue.Local, field: NominalFieldName,
    step: (Int) -> SirEffectTerminator, observation: (Int) -> ReachedFieldValue?,
    inherited: ReachedFieldLookup = { _, _ -> null },
): ReachedFieldValue? {
    for (index in before - 1 downTo 0) {
        when (val end = step(index)) {
            is SirEffectTerminator.Evaluate -> Unit
            is SirEffectTerminator.ReadField -> if (end.receiver == receiver && end.field == field) return observation(index)
            is SirEffectTerminator.WriteField -> {
                if (end.receiver == receiver && end.field == field) return observation(index)
                // Different lexical receivers can alias, including through a nominal parent.
                return null
            }
            else -> return null
        }
    }
    return inherited(receiver, field)
}
