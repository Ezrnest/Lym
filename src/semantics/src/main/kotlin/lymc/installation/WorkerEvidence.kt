package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.CoreTransparency
import lymc.core.DeclarationShape
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymTerm
import lymc.core.termDependencies

internal fun linkedEntryOwner(symbol: LName): LName? =
    if (symbol.value.endsWith(".\$linkedEntry")) LName(symbol.value.substringBeforeLast('.')) else null

/** Evidence for the actual program referenced by a theorem. Never add the replayed worker to the client scope. */
class VerifiedWorkerEvidence internal constructor(
    val signature: PublishedEffectSignature,
    val dependencies: VerifiedTheoremEvidence,
    val implementation: List<WorkerDeclaration>,
)

class WorkerDeclaration internal constructor(
    val name: LName, val universes: List<Int>, val type: LymTerm, val value: LymTerm?, val transparency: CoreTransparency,
)

/** Commit to the installed computation and its local implementation closure, not to the result type
 * or to a source file. The signed interface separately pins all external providers and the public layout. */
internal fun LymEnvironment.workerDeclarations(
    entry: DeclarationShape, workers: Set<LName>, certificates: Map<LName, LymTerm>,
    postcondition: (LName) -> LName?, imported: (LName) -> Boolean,
): List<WorkerDeclaration> {
    val pending = ArrayDeque(workers.sorted())
    val local = sortedMapOf<LName, DeclarationShape>()
    local[entry.name] = entry
    pending.addAll(termDependencies(entry.type, entry.value))
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        if (name in local || imported(name)) continue
        val declaration = lookup(name) ?: throw CoreKernelException("missing worker dependency '$name'")
        local[name] = declaration
        postcondition(name)?.let(pending::add)
        if (declaration.kind == LDeclarationKind.CHECKED_THEOREM) pending.addAll(declaration.proofDependencies)
        else pending.addAll(termDependencies(declaration.type, declaration.value))
    }
    return local.map { (name, declaration) ->
        WorkerDeclaration(name, declaration.universeParameters, declaration.type, declaration.value ?: certificates[name],
            declaration.transparency)
    }
}
