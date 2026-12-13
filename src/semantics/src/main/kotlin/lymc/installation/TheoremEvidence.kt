package lymc.installation

import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.projectCoreInterface
import lymc.core.sameStructure
import lymc.core.termDependencies

/** Untrusted Core inputs for one theorem. The receiving publication determines its public identity. */
data class TheoremEvidence(
    val name: LName,
    val universes: List<Int>,
    val proposition: LymTerm,
    val proof: LymTerm,
)

/** Keep issuer-reported assumptions separate from axioms reached by checking the supplied proofs. */
class VerifiedTheoremEvidence internal constructor(
    val verified: Set<LName>,
    val opaque: Set<LName>,
    val opaqueDefinitions: Set<LName>,
    val axioms: Set<LName>,
    val reportedAxioms: Map<LName, Set<LName>>,
    val dependencyPaths: Map<LName, List<LName>>,
)

/** No attachment may shadow an import or change a statement in the pinned publication. */
internal fun LymKernel.checkedEvidenceNames(
    imports: LymEnvironment, target: LName, evidence: List<TheoremEvidence>,
): Set<LName> {
    val names = hashSetOf<LName>()
    for (item in evidence) {
        val name = item.name
        if (!names.add(name)) throw CoreKernelException("duplicate theorem certificate for '$name'")
        if (imports.lookup(name) != null) throw CoreKernelException("cannot replace imported declaration '$name'")
        val signature = environment.lookup(name) ?: continue // A private lemma, checked on the isolated fork.
        if (signature.kind != LDeclarationKind.IMPORTED_THEOREM || signature.universeParameters != item.universes ||
            !signature.type.sameStructure(item.proposition)) {
            throw CoreKernelException("certificate does not match published theorem '$name'")
        }
    }
    if (target !in names) throw CoreKernelException("missing certificate for '$target'")
    return names
}

/**
 * Project newly required equations and inductive blocks just before checking this proof.
 * Earlier proofs are already in scope. Never install a local theorem as an assumption,
 * including one reached only through the body of a transparent definition.
 */
internal fun LymKernel.theoremSupport(
    item: TheoremEvidence, installed: LymEnvironment, remaining: Set<LName>, supplied: Set<LName>,
): List<CoreInterfaceEntry> {
    val roots = termDependencies(item.proposition, item.proof).filterTo(linkedSetOf()) { installed.lookup(it) == null }
    if (roots.isEmpty()) return emptyList()
    fun missing(name: LName): Nothing {
        if (name in supplied) throw CoreKernelException("circular or forward theorem dependency '$name' of '${item.name}'")
        throw CoreKernelException("missing dependency '$name' of '${item.name}'", name)
    }
    for (name in roots) if (name !in remaining || name in supplied) missing(name)
    val projection = try {
        projectCoreInterface(remaining, roots, selectedInterfaceEquations(remaining))
    } catch (failure: CoreKernelException) {
        throw CoreKernelException("cannot recover logical support for '${item.name}': ${failure.message}", failure.missingDeclaration)
    }
    for (entry in projection.entries) {
        if (entry is CoreInterfaceEntry.Signature && entry.theorem) missing(entry.name)
    }
    return projection.entries
}

/** Only freshly checked terms and the pinned import scope contribute to this traversal. */
internal fun LymEnvironment.evidenceReport(target: LName, supplied: Set<LName>): VerifiedTheoremEvidence {
    val previous = hashMapOf<LName, LName>()
    val pending = ArrayDeque<LName>()
    val opaque = linkedSetOf<LName>()
    val definitions = linkedSetOf<LName>()
    val axioms = linkedSetOf<LName>()
    val reported = linkedMapOf<LName, Set<LName>>()
    fun enqueue(parent: LName, dependencies: Set<LName>) {
        for (name in dependencies.sorted()) {
            if (name != target && previous.putIfAbsent(name, parent) == null) pending.add(name)
        }
    }
    pending.add(target)
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        val declaration = checkNotNull(lookup(name))
        when (declaration.kind) {
            LDeclarationKind.CHECKED_THEOREM -> {
                // checkTheorem collected references from both the proposition and the actual proof.
                enqueue(name, declaration.proofDependencies)
                continue
            }
            LDeclarationKind.IMPORTED_THEOREM, LDeclarationKind.IMPORTED_DEFINITION -> {
                if (declaration.kind == LDeclarationKind.IMPORTED_THEOREM) opaque.add(name) else definitions.add(name)
                if (declaration.proofDependencies.isNotEmpty()) reported[name] = declaration.proofDependencies
            }
            LDeclarationKind.TRUSTED_AXIOM -> axioms.add(name)
            LDeclarationKind.KERNEL_DECLARATION, LDeclarationKind.CHECKED_DEFINITION -> Unit
        }
        enqueue(name, termDependencies(declaration.type, declaration.value))
    }
    for (name in supplied) {
        if (name != target && name !in previous) throw CoreKernelException("unrelated theorem certificate '$name' for '$target'")
    }
    // A reported axiom is an issuer's claim. Only checked references form edges in these paths.
    val paths = (opaque + definitions + axioms).associateWith { endpoint ->
        generateSequence(endpoint) { previous[it] }.toList().asReversed()
    }
    return VerifiedTheoremEvidence(java.util.Set.copyOf(supplied), java.util.Set.copyOf(opaque),
        java.util.Set.copyOf(definitions), java.util.Set.copyOf(axioms), java.util.Map.copyOf(reported), paths)
}
