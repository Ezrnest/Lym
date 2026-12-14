package lymc.sir

import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.level
import lymc.core.UncheckedDeclaration

/** Private worker of an authored effect function literal. Captures precede the invocation arguments. */
class EffectLiteralWorkerCandidate(
    val sir: SirEffectFunction, val definition: UncheckedDeclaration,
    loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
    postconditions: List<SirEffectPost> = emptyList(),
    val access: SirDeclaredAccess? = null, val terminating: Boolean = false,
) {
    val postconditions: List<SirEffectPost> = java.util.List.copyOf(postconditions)
    val loopWorkers: List<PartialLoopWorkerCandidate> = java.util.List.copyOf(loopWorkers)

    fun callSignature(ownerAccessor: LName): EffectCallSignature =
        EffectCallSignature(sir.name, sir.arguments, sir.returnType, preludeText(sir.name.value),
            LymTerm.Const(ownerAccessor, listOf(level(0))), noThrow = true, universeParameters = sir.universeParameters)

    companion object {
        fun name(owner: LName, ordinal: Int): LName = owner.child("\$literal\$$ordinal")
    }
}
