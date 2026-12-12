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
)

/**
 * Select support from the installed publication alone. Recreate required equations and whole
 * inductive blocks on the import scope, leaving every local theorem to be established by a proof.
 */
internal fun LymKernel.theoremSupport(
    imports: LymEnvironment, target: LName, evidence: List<TheoremEvidence>,
): List<CoreInterfaceEntry> {
    val names = linkedSetOf<LName>()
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

    val roots = linkedSetOf<LName>()
    val preceding = hashSetOf<LName>()
    for (item in evidence) {
        for (reference in termDependencies(item.proposition, item.proof)) {
            if (reference in names) {
                if (reference !in preceding) {
                    throw CoreKernelException("circular or forward theorem dependency '$reference' of '${item.name}'")
                }
            } else if (imports.lookup(reference) == null) {
                if (environment.lookup(reference) == null) {
                    throw CoreKernelException("missing dependency '$reference' of '${item.name}'", reference)
                }
                roots.add(reference)
            }
        }
        preceding.add(item.name)
    }
    if (roots.isEmpty()) return emptyList()
    val owned = environment.allDeclarations().mapNotNullTo(hashSetOf()) { declaration ->
        declaration.name.takeIf { imports.lookup(it) == null }
    }
    val projection = try {
        projectCoreInterface(owned, roots, selectedInterfaceEquations(owned))
    } catch (failure: CoreKernelException) {
        throw CoreKernelException("cannot recover logical support for '$target': ${failure.message}", failure.missingDeclaration)
    }
    for (entry in projection.entries) {
        if (entry is CoreInterfaceEntry.Signature && entry.theorem) {
            throw CoreKernelException("proof of '$target' requires local theorem '${entry.name}' before its use")
        }
    }
    return projection.entries
}

/** Only freshly checked terms and the pinned import scope contribute to this traversal. */
internal fun LymEnvironment.evidenceReport(target: LName, supplied: Set<LName>): VerifiedTheoremEvidence {
    val reached = hashSetOf<LName>()
    val pending = ArrayDeque<LName>()
    val opaque = linkedSetOf<LName>()
    val definitions = linkedSetOf<LName>()
    val axioms = linkedSetOf<LName>()
    val reported = linkedMapOf<LName, Set<LName>>()
    pending.add(target)
    while (pending.isNotEmpty()) {
        val name = pending.removeLast()
        if (!reached.add(name)) continue
        val declaration = checkNotNull(lookup(name))
        when (declaration.kind) {
            LDeclarationKind.CHECKED_THEOREM -> {
                // checkTheorem collected references from both the proposition and the actual proof.
                pending.addAll(declaration.proofDependencies)
                continue
            }
            LDeclarationKind.IMPORTED_THEOREM, LDeclarationKind.IMPORTED_DEFINITION -> {
                if (declaration.kind == LDeclarationKind.IMPORTED_THEOREM) opaque.add(name) else definitions.add(name)
                if (declaration.proofDependencies.isNotEmpty()) reported[name] = declaration.proofDependencies
            }
            LDeclarationKind.TRUSTED_AXIOM -> axioms.add(name)
            LDeclarationKind.KERNEL_DECLARATION, LDeclarationKind.CHECKED_DEFINITION -> Unit
        }
        pending.addAll(termDependencies(declaration.type, declaration.value))
    }
    for (name in supplied) {
        if (name !in reached) throw CoreKernelException("unrelated theorem certificate '$name' for '$target'")
    }
    return VerifiedTheoremEvidence(java.util.Set.copyOf(supplied), java.util.Set.copyOf(opaque),
        java.util.Set.copyOf(definitions), java.util.Set.copyOf(axioms), java.util.Map.copyOf(reported))
}
