package lymc.installation

import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.CoreTransparency
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedInductiveBlock
import lymc.core.interfaceRecipe
import lymc.core.projectCoreInterface
import lymc.core.termDependencies

/** An untrusted proof or local equation. Neither kind can introduce an axiom or a bare signature. */
data class EvidenceDeclaration(
    val name: LName,
    val universes: List<Int>,
    val type: LymTerm,
    val value: LymTerm,
    val theorem: Boolean,
    /** Unpublished blocks to recheck before this step, in dependency order. */
    val inductives: List<UncheckedInductiveBlock> = emptyList(),
)

/** Reaching one family requires its entire mutual block, including unused constructor types. */
internal fun LymEnvironment.inductiveEvidenceReferences(name: LName): Set<LName> {
    val family = lookupInductive(name) ?: return emptySet()
    // Both local and imported constructor types are premises of the checked family.
    // Ownership restricts who can supply a block, not which premises a client uses.
    return buildSet {
        val block = family.recursor.blockInductiveNames
        if (name == block.first()) addAll(block) else add(block.first())
        family.constructors.mapTo(this) { it.name }
    }
}

internal fun UncheckedInductiveBlock.externalTypes(): Set<LName> = buildSet {
    for (family in inductives) {
        addAll(termDependencies(family.type, null))
        for (case in family.constructors) addAll(termDependencies(case.type, null))
    }
    for (family in inductives) remove(family.name)
}

/** Keep issuer-reported assumptions separate from axioms reached by checking the supplied proofs. */
class VerifiedTheoremEvidence internal constructor(
    val verified: Set<LName>,
    val opaque: Set<LName>,
    val opaqueDefinitions: Set<LName>,
    val axioms: Set<LName>,
    val reportedAxioms: Map<LName, Set<LName>>,
    val dependencyPaths: Map<LName, List<LName>>,
    val linkedEntries: Map<LName, LName>,
    /** The target and all checked references, excluding issuer claims. */
    val references: Set<LName>,
)

class PublishedCoreUsage internal constructor(val retained: Int, val reached: List<LName>)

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
    val pending = mutableListOf<UncheckedInductiveBlock>()
    fun visit(name: LName) {
        if (!seen.add(name) || providedElsewhere(name)) return
        val declaration = checkNotNull(environment.lookup(name))
        val entry = published[name]
        val family = environment.lookupInductive(name)
        if (family != null) {
            val group = family.recursor.blockInductiveNames
            if (name != group.first()) return visit(group.first())
            seen.addAll(group)
            val block = UncheckedInductiveBlock(group.map { checkNotNull(environment.lookupInductive(it)).interfaceRecipe() })
            for (dependency in block.externalTypes().sorted()) visit(dependency)
            if (entry == null) pending.add(block)
            return
        }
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
        evidence.add(EvidenceDeclaration(name, declaration.universeParameters, declaration.type, checkNotNull(value), theorem,
            pending.toList()))
        pending.clear()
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
    owner: LName, references: Set<LName>, installed: LymEnvironment, remaining: Set<LName>, supplied: Set<LName>,
): List<CoreInterfaceEntry> {
    val roots = references.filterTo(linkedSetOf()) { installed.lookup(it) == null }
    if (roots.isEmpty()) return emptyList()
    fun missing(name: LName): Nothing {
        if (name in supplied) throw CoreKernelException("circular or forward theorem dependency '$name' of '$owner'")
        throw CoreKernelException("missing dependency '$name' of '$owner'", name)
    }
    for (name in roots) if (name !in remaining || name in supplied) missing(name)
    val projection = try {
        projectCoreInterface(remaining, roots, selectedInterfaceEquations(remaining))
    } catch (failure: CoreKernelException) {
        throw CoreKernelException("cannot recover logical support for '$owner': ${failure.message}", failure.missingDeclaration)
    }
    for (entry in projection.entries) {
        if (entry is CoreInterfaceEntry.Signature && entry.theorem) missing(entry.name)
    }
    return projection.entries
}

/** Only freshly checked terms and the pinned import scope contribute to this traversal. */
internal fun LymEnvironment.evidenceReport(
    target: LName, supplied: Set<LName>, additionalRoots: Set<LName> = emptySet(),
    typeReferences: (LName) -> Set<LName> = ::inductiveEvidenceReferences, deployments: Map<LName, Set<LName>> = emptyMap(),
    publication: LymEnvironment? = null,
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
        // The small proof scope can project an already rechecked layout accessor
        // to a signature. Trace that dependency in the pinned interface, without
        // making any extra equations available to proof checking. Submitted proofs
        // and their private support always come from the isolated replay.
        val pinned = if (name in supplied) null else publication?.lookup(name)
        val declaration = pinned ?: checkNotNull(lookup(name))
        linkedEntryOwner(name)?.let { linkedEntries[it] = name }
        deployments[name]?.let { enqueue(name, it) }
        enqueue(name, if (pinned == null) typeReferences(name) else checkNotNull(publication).inductiveEvidenceReferences(name))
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
    val references = buildSet(previous.size + 1) {
        add(target)
        addAll(previous.keys)
    }
    return VerifiedTheoremEvidence(java.util.Set.copyOf(verified), java.util.Set.copyOf(opaque),
        java.util.Set.copyOf(definitions), java.util.Set.copyOf(axioms), java.util.Map.copyOf(reported), paths,
        java.util.Map.copyOf(linkedEntries), references)
}
