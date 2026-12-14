package lymc.toolchain

import lymc.core.LName
import lymc.installation.CheckedModule

internal data class ProofAuditReport(
    val publication: String,
    val verified: Set<LName>,
    val pending: Map<LName, String>,
    val opaqueDefinitions: Set<LName>,
    val axioms: Set<LName>,
    val issuerClaims: Map<LName, Set<LName>>,
    val packageAxioms: Set<LName>,
    val kernelRules: List<String>,
    val dependencyPaths: Map<LName, List<LName>>,
) {
    val opaque: Set<LName> get() = pending.keys
    val reportedAxioms: Set<LName> get() = issuerClaims.values.flatten().toSet()
}

/** Additional proofs may discharge assumptions but never supply or replace the customer's logical environment. */
internal fun verifyProof(
    target: String, input: ProofInput, additions: List<ProofInput>, complete: Boolean,
    timings: CompilationTimings?,
): ProofAuditReport {
    val attachments = linkedMapOf<LName, ProofAttachment>()
    val root = timings.measurePhase("proof-read") {
        val main = ProofAttachment.read(input)
        if (main.target.value != target) throw LogicInputError("proof is for '${main.target}', expected '$target'")
        attachments[main.target] = main
        for (extra in additions) {
            val proof = ProofAttachment.read(extra, main)
            if (attachments.put(proof.target, proof) != null) throw LogicInputError("duplicate proof for '${proof.target}'")
        }
        main
    }
    val records = timings.measurePhase("proof-interfaces") {
        root.interfaces.map { (identity, logic) -> PublishedLogicLibrary.forProofAudit(input.file, identity, logic) }
    }
    val checked = CompilationSession.forProofAudit(records, timings).use { it.checkLibraryFor(target) }
    return timings.measurePhase("proof-evidence") {
        val selected = checked.selectExport(target)
        if (selected.name != root.target) throw LogicInputError("expected the original declaration '$target'")
        val certified = linkedMapOf<LName, CheckedModule>()
        val definitions = linkedSetOf<LName>()
        val pending = linkedMapOf<LName, String>()
        val axioms = linkedSetOf<LName>()
        val reported = linkedMapOf<LName, Set<LName>>()
        val paths = linkedMapOf<LName, List<LName>>()
        val required = linkedMapOf(root.target to selected.owner)
        val queue = ArrayDeque<LName>()
        queue.add(root.target)
        while (queue.isNotEmpty()) {
            val name = queue.removeFirst()
            val owner = required.getValue(name)
            val publication = checked.libraryPublicationOf(owner)
                ?: throw LogicInputError("missing publication for '$name'")
            val proof = attachments[name]
            if (proof == null) {
                pending[name] = publication
                continue
            }
            if (proof.publication.hex != publication || proof.rules != owner.kernelRules.sorted()) {
                throw LogicInputError("wrong publication or kernel rules for '$name'")
            }
            val result = owner.verifyTheoremEvidence(name, proof.evidence)
            // A private helper counts outside this check only if the same installed
            // interface pins its theorem signature. A fresh local name never suffices.
            for (theorem in result.verified) {
                if (owner.ownsPublishedTheorem(theorem)) certified[theorem] = owner
            }
            definitions.addAll(result.opaqueDefinitions)
            axioms.addAll(result.axioms)
            reported.putAll(result.reportedAxioms)
            val prefix = paths[name].orEmpty().dropLast(1)
            for ((endpoint, path) in result.dependencyPaths) {
                if (endpoint !in paths) paths[endpoint] = prefix + path
            }
            for (dependency in result.opaque) {
                if (dependency !in required) {
                    required[dependency] = checked.proofOwner(dependency)
                    queue.add(dependency)
                }
            }
        }
        // Check every supplied dependency even if a different attachment covered it.
        // A local proof is never an assumption in the proof of another local theorem.
        for (name in attachments.keys) {
            if (name !in required) throw LogicInputError("unrelated proof for '$name'")
        }
        for ((name, owner) in certified) {
            if (required[name] === owner) {
                pending.remove(name)
                reported.remove(name)
            }
        }
        if (complete && pending.isNotEmpty()) throw LogicInputError("unverified external theorems: ${pending.keys.sorted()}")
        if (complete && definitions.isNotEmpty()) throw LogicInputError("unverified opaque definitions: ${definitions.sorted()}")
        val publicProofs = certified.filter { (name, owner) -> name in owner.exports }.keys
        ProofAuditReport(root.publication.hex, publicProofs, pending, definitions, axioms, reported,
            selected.owner.trustedAxioms, root.rules, paths.filterKeys { it in pending || it in definitions || it in axioms })
    }
}
