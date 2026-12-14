package lymc.installation

import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.CoreTransparency
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.projectCoreInterface
import lymc.core.termDependencies

/** An untrusted proof or local equation. Neither kind can introduce an axiom or a bare signature. */
data class EvidenceDeclaration(
    val name: LName,
    val universes: List<Int>,
    val type: LymTerm,
    val value: LymTerm,
    val theorem: Boolean,
)

/** Keep issuer-reported assumptions separate from axioms reached by checking the supplied proofs. */
class VerifiedTheoremEvidence internal constructor(
    val verified: Set<LName>,
    val opaque: Set<LName>,
    val opaqueDefinitions: Set<LName>,
    val axioms: Set<LName>,
    val reportedAxioms: Map<LName, Set<LName>>,
    val dependencyPaths: Map<LName, List<LName>>,
    val linkedEntries: Map<LName, LName>,
)

/**
 * Follow the published view of each equation, interleaving private definitions with proofs.
 * The source kernel also holds implementations of opaque signatures. Their bodies and any
 * proofs reachable only through those bodies do not belong in this attachment.
 */
internal fun LymKernel.collectEvidence(
    target: LName, surface: PublishedModuleInterface, certificates: Map<LName, LymTerm>, providedElsewhere: (LName) -> Boolean,
): List<EvidenceDeclaration> {
    val published = surface.core.associateBy { it.providedName() }
    val verifier = copy()
    val seen = hashSetOf<LName>()
    val evidence = mutableListOf<EvidenceDeclaration>()
    fun visit(name: LName) {
        if (!seen.add(name) || providedElsewhere(name)) return
        val declaration = checkNotNull(environment.lookup(name))
        val entry = published[name]
        val theorem = declaration.kind == LDeclarationKind.CHECKED_THEOREM
        val value = when {
            theorem -> certificates[name] ?: throw CoreKernelException("missing certificate for '$name'")
            entry is CoreInterfaceEntry.Signature -> null
            else -> declaration.value
        }
        val dependencies = if (theorem) declaration.proofDependencies else termDependencies(declaration.type, value)
        for (dependency in dependencies.sorted()) visit(dependency)
        if (theorem) {
            verifier.replayTheorem(declaration, checkNotNull(value))
        } else {
            if (entry != null || declaration.kind != LDeclarationKind.CHECKED_DEFINITION) return
            if (declaration.transparency != CoreTransparency.TRANSPARENT) {
                throw CoreKernelException("cannot export opaque private definition '$name'")
            }
        }
        evidence.add(EvidenceDeclaration(name, declaration.universeParameters, declaration.type, checkNotNull(value), theorem))
    }
    visit(target)
    return evidence
}

/**
 * Project newly required equations and inductive blocks just before checking this declaration.
 * Earlier proofs are already in scope. Never install a local theorem as an assumption,
 * including one reached only through the body of a transparent definition.
 */
internal fun LymKernel.theoremSupport(
    item: EvidenceDeclaration, installed: LymEnvironment, remaining: Set<LName>, supplied: Set<LName>,
): List<CoreInterfaceEntry> {
    val roots = termDependencies(item.type, item.value).filterTo(linkedSetOf()) { installed.lookup(it) == null }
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
internal fun LymEnvironment.evidenceReport(
    target: LName, supplied: Set<LName>, additionalRoots: Set<LName> = emptySet(),
    types: WorkerTypes? = null, deployments: Map<LName, Set<LName>> = emptyMap(),
): VerifiedTheoremEvidence {
    val verified = linkedSetOf<LName>()
    val previous = hashMapOf<LName, LName>()
    val pending = ArrayDeque<LName>()
    val opaque = linkedSetOf<LName>()
    val definitions = linkedSetOf<LName>()
    val axioms = linkedSetOf<LName>()
    val reported = linkedMapOf<LName, Set<LName>>()
    val linkedEntries = linkedMapOf<LName, LName>()
    fun enqueue(parent: LName, dependencies: Set<LName>) {
        for (name in dependencies.sorted()) {
            if (name != target && previous.putIfAbsent(name, parent) == null) pending.add(name)
        }
    }
    pending.add(target)
    enqueue(target, additionalRoots)
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        val declaration = checkNotNull(lookup(name))
        linkedEntryOwner(name)?.let { linkedEntries[it] = name }
        deployments[name]?.let { enqueue(name, it) }
        if (types != null) enqueue(name, types.references(name))
        when (declaration.kind) {
            LDeclarationKind.CHECKED_THEOREM -> {
                // checkTheorem collected references from both the proposition and the actual proof.
                if (name in supplied) verified.add(name)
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
        if (name != target && name !in previous) throw CoreKernelException("unrelated evidence '$name' for '$target'")
    }
    // A reported axiom is an issuer's claim. Only checked references form edges in these paths.
    val paths = (opaque + definitions + axioms + linkedEntries.values).associateWith { endpoint ->
        generateSequence(endpoint) { previous[it] }.toList().asReversed()
    }
    return VerifiedTheoremEvidence(java.util.Set.copyOf(verified), java.util.Set.copyOf(opaque),
        java.util.Set.copyOf(definitions), java.util.Set.copyOf(axioms), java.util.Map.copyOf(reported), paths,
        java.util.Map.copyOf(linkedEntries))
}
