package lymc.toolchain

import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.core.CorePositivityException
import lymc.core.LName
import lymc.installation.CheckedModule
import lymc.installation.EvidenceDeclaration
import lymc.installation.VerifiedTheoremEvidence
import lymc.installation.VerifiedWorkerEvidence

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
    val pendingWorkers: Map<LName, String>,
    val verifiedWorkers: Map<LName, String>,
    val materials: List<ProofMaterial>,
    val declarations: List<ProofDeclarations>,
) {
    val opaque: Set<LName> get() = pending.keys
    val reportedAxioms: Set<LName> get() = issuerClaims.values.flatten().toSet()
}

/** Use the original library publication, not the digest of the installed module. */
internal fun Map<CheckedModule, LibraryOrigin>.workerPublication(name: LName): Pair<CheckedModule, String> {
    val owner = keys.singleOrNull { it.effectInterfaceOf(name) != null && it.ownsDeclaration(name.child("\$linkedEntry")) }
        ?: throw LogicInputError("missing or ambiguous linked computation for '$name'")
    return owner to getValue(owner).publication.hex
}

/** A checked call needs its actual deployment before we can compare the enclosing entry.
 * The logical dependency traversal still visits each verified worker in its original scope. */
internal class WorkerVerification(
    private val publicationOf: (LName) -> Pair<CheckedModule, String>,
    records: List<PublishedLogicLibrary>,
    private val attachment: (LName) -> WorkerAttachment?,
) {
    private val publications = records.associateBy { it.publication.hex }
    private val active = linkedSetOf<LName>()
    private val completed = mutableMapOf<LName, VerifiedWorkerEvidence>()

    fun verify(target: LName): VerifiedWorkerEvidence {
        completed[target]?.let { return it }
        val (owner, publication) = publicationOf(target)
        val worker = attachment(target)
            ?: throw LogicInputError("missing implementation of '$target' from publication $publication" +
                active.lastOrNull()?.let { " required by '$it'" }.orEmpty())
        if (worker.target != target || worker.publication.hex != publication) {
            throw LogicInputError("wrong worker publication for '$target'")
        }
        val modules = publications[publication]?.contents?.modules.orEmpty()
        val surface = modules[owner.name]?.surface
            ?: throw LogicInputError("missing worker interface for '$target'")
        if (!active.add(target)) throw LogicInputError("circular worker deployment at '$target'")
        return try {
            worker.verify(owner, surface, modules.keys, ::verify).also { completed[target] = it }
        } finally {
            active.remove(target)
        }
    }
}

private fun ProofAttachment.verify(owner: CheckedModule, expectedPublication: String): VerifiedTheoremEvidence {
    if (publication.hex != expectedPublication) throw LogicInputError("wrong publication for '$target'")
    return owner.checkCertificate(target, rules, evidence)
}

private fun CheckedModule.checkCertificate(
    target: LName, rules: List<String>, evidence: List<EvidenceDeclaration>,
): VerifiedTheoremEvidence {
    if (rules != kernelRules.sorted()) {
        throw LogicInputError("wrong publication or kernel rules for '$target'")
    }
    return try {
        verifyTheoremEvidence(target, evidence)
    } catch (failure: CorePositivityException) {
        throw LogicInputError("invalid proof inductive for '$target': ${failure.message}")
    }
}

/** Check the serialized selection without the issuer's local equations before replacing any file. */
internal fun ProofAttachment.checkForExport(checked: CheckedCompilation, expected: LName, support: Boolean) {
    if (target != expected) throw LogicInputError("expected the original declaration '$expected'")
    val owner = if (support) checked.proofOwner(expected) else checked.selectExport(expected.value).owner
    if (support != (expected !in owner.exports)) throw LogicInputError("wrong proof visibility for '$expected'")
    val publication = checked.libraryPublicationOf(owner) ?: throw LogicInputError("missing publication for '$expected'")
    try {
        verify(owner, publication)
    } catch (failure: CoreKernelException) {
        throw LogicInputError("cannot export '$expected' against the published interface: ${failure.message}")
    }
}

/** Establish the authority for each proof from the customer's installed modules.
 * Recheck the proof before deriving its smaller interface so malformed certificates
 * still report the failing step. Commit only after exact comparison of every record. */
private fun CheckedCompilation.verifySupplements(
    root: ProofAttachment, records: List<PublishedLogicLibrary>, inputs: List<ProofInput>,
): Map<LName, VerifiedTheoremEvidence> = buildMap {
    val archives = records.associate { it.publication to it.contents }
    val index = AuditInterfaces(archives)
    val whole = mutableMapOf<CheckedModule, Map<ArtifactIdentity, ByteArray>>()
    for (input in inputs) {
        val record = ProofAttachment.readRecord(input)
        val name = record.target
        val identity = record.publication
        if (name == root.target || name in this) throw LogicInputError("duplicate proof for '$name'")
        if (identity !in root.interfaces) throw LogicInputError("mismatched publication ${identity.hex} for '$name'")
        val owner = proofOwnerOrNull(name) ?: throw LogicInputError("unrelated proof for '$name'")
        if (libraryPublicationOf(owner) != identity.hex) {
            throw LogicInputError("mismatched publication ${identity.hex} for '$name'")
        }
        val surface = archives.getValue(identity).modules[owner.name]?.surface
            ?: throw LogicInputError("missing interface for '$name'")
        val verified = owner.checkCertificate(name, record.rules, record.evidence)
        val selected = owner.proofInterface(surface, name, record.evidence)
        val expected = if (selected == null) whole.getOrPut(owner) {
            index.select(identity, owner.name, root.interfaces)
        } else index.select(identity, owner.name, root.interfaces, selected)
        record.bind(expected)
        put(name, verified)
    }
}

/** Additional proofs may discharge assumptions but never supply or replace the customer's logical environment. */
internal fun verifyProof(
    target: String, input: ProofInput, additions: List<ProofInput>, complete: Boolean,
    timings: CompilationTimings?, workerInputs: List<ProofInput> = emptyList(),
    includeDeclarations: Boolean = false,
): ProofAuditReport {
    val (root, workers) = timings.measurePhase("proof-read") {
        val main = ProofAttachment.read(input)
        if (main.target.value != target) throw LogicInputError("proof is for '${main.target}', expected '$target'")
        main to WorkerAttachment.readAll(workerInputs)
    }
    val records = timings.measurePhase("proof-interfaces") {
        root.interfaces.auditLibraries(input.file)
    }
    val checked = CompilationSession.forProofAudit(records, timings).use { it.checkLibraryFor(target) }
    val supplements = if (additions.isEmpty()) emptyMap() else timings.measurePhase("proof-supplements") {
        checked.verifySupplements(root, records, additions)
    }
    return timings.measurePhase("proof-evidence") {
        val selected = checked.selectExport(target)
        if (selected.name != root.target) throw LogicInputError("expected the original declaration '$target'")
        val certified = linkedMapOf<LName, CheckedModule>()
        val references = mutableMapOf<CheckedModule, MutableSet<LName>>()
        val definitions = linkedSetOf<LName>()
        val pending = linkedMapOf<LName, String>()
        val axioms = linkedSetOf<LName>()
        val reported = linkedMapOf<LName, Set<LName>>()
        val paths = linkedMapOf<LName, List<LName>>()
        val required = linkedMapOf(root.target to selected.owner)
        val linked = linkedMapOf<LName, LName>()
        val pendingWorkers = linkedMapOf<LName, String>()
        val verifiedWorkers = linkedMapOf<LName, String>()
        val deployment = WorkerVerification(checked::workerPublication, records, workers::get)
        val queue = ArrayDeque<LName>()
        queue.add(root.target)
        while (queue.isNotEmpty()) {
            val name = queue.removeFirst()
            val owner = required.getValue(name)
            val publication = checked.libraryPublicationOf(owner)
                ?: throw LogicInputError("missing publication for '$name'")
            val program = linked[name]
            val result = if (program == null) {
                val proof = if (name == root.target) root.verify(owner, publication) else supplements[name]
                if (proof == null) {
                    pending[name] = publication
                    continue
                }
                proof
            } else {
                val worker = workers[program]
                if (worker == null) {
                    pendingWorkers[program] = publication
                    continue
                }
                deployment.verify(program).dependencies.also { verifiedWorkers[program] = publication }
            }
            if (includeDeclarations) references.getOrPut(owner, ::hashSetOf).addAll(result.references)
            // A private helper counts outside this check only if the same installed
            // interface pins its theorem signature. A fresh local name never suffices.
            for (theorem in result.verified) {
                if (owner.ownsPublishedTheorem(theorem)) certified[theorem] = owner
            }
            definitions.addAll(result.opaqueDefinitions)
            axioms.addAll(result.axioms)
            reported.putAll(result.reportedAxioms)
            val prefix = if (program == null) paths[name].orEmpty().dropLast(1) else paths[name].orEmpty()
            for ((endpoint, path) in result.dependencyPaths) {
                if (endpoint !in paths) paths[endpoint] = prefix + path
            }
            for (dependency in result.opaque) {
                if (dependency !in required) {
                    required[dependency] = checked.proofOwner(dependency)
                    queue.add(dependency)
                }
            }
            for ((worker, symbol) in result.linkedEntries) {
                if (symbol !in required) {
                    required[symbol] = checked.workerPublication(worker).first
                    linked[symbol] = worker
                    queue.add(symbol)
                }
            }
        }
        // Check every supplied dependency even if a different attachment covered it.
        // A local proof is never an assumption in the proof of another local theorem.
        for (name in supplements.keys) {
            if (name !in required || name in linked) throw LogicInputError("unrelated proof for '$name'")
        }
        for (name in workers.keys) {
            if (name !in verifiedWorkers) throw LogicInputError("unrelated worker for '$name'")
        }
        for ((symbol, worker) in linked) {
            if (worker in verifiedWorkers) {
                definitions.remove(symbol)
                reported.remove(symbol)
            }
        }
        for ((name, owner) in certified) {
            if (required[name] === owner) {
                pending.remove(name)
                reported.remove(name)
            }
        }
        if (complete && pending.isNotEmpty()) throw LogicInputError("unverified external theorems: ${pending.keys.sorted()}")
        if (complete && pendingWorkers.isNotEmpty()) {
            throw LogicInputError("unverified worker implementations: ${pendingWorkers.keys.sorted()}")
        }
        if (complete && definitions.isNotEmpty()) throw LogicInputError("unverified opaque definitions: ${definitions.sorted()}")
        val publicProofs = certified.filter { (name, owner) -> name in owner.exports }.keys
        ProofAuditReport(root.publication.hex, publicProofs, pending, definitions, axioms, reported,
            selected.owner.trustedAxioms, root.rules, paths.filterKeys {
                it in pending || it in definitions || it in axioms || it in linked
            }, pendingWorkers, verifiedWorkers, records.map { record ->
                ProofMaterial(record.publication.hex, record.fileIdentity.hex, root.interfaces.getValue(record.publication).size,
                    record.contents.modules.keys.sorted(), record.contents.packageModules.keys.sorted())
            }.sortedBy(ProofMaterial::publication), if (includeDeclarations) checked.proofDeclarations(references) else emptyList())
    }
}
