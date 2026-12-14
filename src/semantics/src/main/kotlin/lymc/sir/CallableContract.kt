package lymc.sir

import lymc.core.LName
import lymc.core.LymTerm
import lymc.signature.CallPhase
import lymc.signature.CallableSignature

private const val purePostconditionSegment = "\$ensures"

/** The reserved Core theorem for an ordinary declaration's checked postcondition. */
fun purePostconditionName(callable: LName): LName = callable.child(purePostconditionSegment)

internal fun LName.purePostconditionOwner(): LName? = value.removeSuffix(".$purePostconditionSegment")
    .takeIf { it.isNotBlank() && it != value }?.let(::LName)

val defaultExceptionClass = LName("lym.core.RuntimeException")

data class CallableGuarantees(
    val pure: Boolean, val noThrow: Boolean, val terminating: Boolean,
    /** Only the signed convention authorizes projecting the worker reply as a value and its evidence. */
    val certifiedResult: Boolean = false,
)

/** A public observation selects a checked projection of an authored value argument. */
data class EffectEntryPath(val parameter: Int, val projection: SirHeapProjection)

/** The built-in source contract attached to an authored callable telescope. */
class CallableContract private constructor(
    val type: LymTerm,
    val signature: CallableSignature,
    val guarantees: CallableGuarantees,
    val access: SirDeclaredAccess?,
    postconditions: List<SirEffectPost>,
    val ordinaryPostcondition: LName?,
    exceptions: List<LName>,
    entryObservations: List<EffectEntryPath>,
) {
    val postconditions: List<SirEffectPost> = java.util.List.copyOf(postconditions)
    /** Roots of the admitted exception subtrees in the public body contract. */
    val exceptions: List<LName> = java.util.List.copyOf(exceptions)
    val entryObservations: List<EffectEntryPath> = java.util.List.copyOf(entryObservations)

    companion object {
        fun effect(
            type: LymTerm, signature: CallableSignature, guarantees: CallableGuarantees,
            access: SirDeclaredAccess?, postconditions: List<SirEffectPost>,
            exceptions: List<LName> = if (guarantees.noThrow) emptyList() else listOf(defaultExceptionClass),
            entryObservations: List<EffectEntryPath> = emptyList(),
        ): CallableContract {
            require(signature.phase == CallPhase.EFFECTFUL && signature.ghostParameters.isEmpty())
            require(guarantees.noThrow == exceptions.isEmpty()) { "exception roots disagree with #nothrow" }
            return CallableContract(type, signature, guarantees, access, postconditions,
                ordinaryPostcondition = null, exceptions = exceptions, entryObservations = entryObservations)
        }

        internal fun ordinary(type: LymTerm, signature: CallableSignature, postcondition: LName?): CallableContract {
            require(signature.phase == CallPhase.PROGRAM)
            return CallableContract(type, signature, CallableGuarantees(pure = true, noThrow = true, terminating = true),
                access = null, postconditions = emptyList(), ordinaryPostcondition = postcondition, exceptions = emptyList(),
                entryObservations = emptyList())
        }
    }
}
