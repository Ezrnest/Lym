package lymc.toolchain

import lymc.artifact.ArtifactIdentity
import lymc.artifact.CoreTermCodec
import lymc.core.LName
import lymc.core.renderDiagnostic

/** A diagnostic comparison of an exported source theorem in two checked environments.
 * The type hash covers the full encoded type, even when the display text is truncated. */
internal data class ProofReplaySummary(
    val name: String,
    val type: String,
    val typeSha256: String,
    val certificates: Int,
    val opaque: List<String>,
    val axioms: List<String>,
)

internal fun CheckedCompilation.replaySummary(spelling: String): ProofReplaySummary {
    val (name, owner) = selectExport(spelling)
    val local = owner.localDeclarationEvidence(name)?.takeIf { it.localProofAvailable }
        ?: throw LogicInputError("expected an exported source theorem for '$spelling'")
    val report = owner.replayDependencies(name)
    return ProofReplaySummary(name.value, local.type.renderDiagnostic(),
        ArtifactIdentity.content(CoreTermCodec().encode(listOf(local.type))).hex,
        report.certificates.size, report.opaqueTheorems.sorted().map(LName::value), report.axioms.sorted().map(LName::value))
}
