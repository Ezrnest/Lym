package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import lymc.artifact.ArtifactIdentity
import lymc.artifact.BoundedBytes
import lymc.artifact.CoreTermCodec
import lymc.artifact.format
import lymc.artifact.readCount
import lymc.artifact.readRequiredString
import lymc.artifact.writeString
import lymc.core.LName
import lymc.installation.TheoremEvidence

internal data class ProofInput(val file: Path, val sha256: String)

internal data class ProofExportReceipt(val target: LName, val publication: String, val sha256: String)

/**
 * The receiver pins the entire record, including the original publication identities and
 * the corresponding logic-only archives. A hash of an unabridged archive alone cannot
 * authenticate a projection. Never use these projections to execute a source tactic.
 */
internal data class ProofAttachment(
    val target: LName,
    val publication: ArtifactIdentity,
    val interfaces: Map<ArtifactIdentity, ByteArray>,
    val rules: List<String>,
    val evidence: List<TheoremEvidence>,
) {
    fun encode(): ByteArray {
        val metadata = BoundedBytes(LogicLibraryCodec.maxBytes)
        val writer = ReplayWriter(metadata)
        with(writer) {
            name(target)
            writeString(publication.hex)
            values(interfaces.entries.sortedBy { it.key.hex }) { (identity, bytes) ->
                writeString(identity.hex)
                writeInt(bytes.size)
                write(bytes)
            }
            values(rules, ::writeString)
            values(evidence) { item ->
                name(item.name)
                values(item.universes, ::writeInt)
                term(item.proposition)
                term(item.proof)
            }
        }
        val terms = CoreTermCodec().encode(writer.roots)
        val bytes = BoundedBytes(LogicLibraryCodec.maxBytes)
        DataOutputStream(bytes).apply {
            writeInt(FORMAT)
            writeInt(terms.size)
            write(terms)
            metadata.writeTo(this)
        }
        return bytes.toByteArray()
    }

    companion object {
        private const val FORMAT = 0x4C595001

        fun create(
            selected: CheckedDeclaration, contents: LogicLibraryContents, imports: List<PublishedLogicLibrary>,
        ): ProofAttachment {
            if (selected.owner.name !in contents.modules) {
                throw LogicInputError("export the proof from the defining module of '${selected.name}'")
            }
            val evidence = selected.owner.exportTheoremEvidence(selected.name)
            val publication = ArtifactIdentity.content(LogicLibraryCodec.encode(contents))
            val interfaces = buildMap {
                put(publication, LogicLibraryCodec.encode(contents, includeTactics = false))
                for (library in imports) {
                    put(library.publication, LogicLibraryCodec.encode(library.contents, includeTactics = false))
                }
            }
            return ProofAttachment(selected.name, publication, interfaces, selected.owner.kernelRules.sorted(), evidence)
        }

        fun read(input: ProofInput): ProofAttachment {
            if (!Files.isRegularFile(input.file)) throw LogicInputError("expected a proof file: ${input.file}")
            val bytes = Files.newInputStream(input.file).use { it.readNBytes(LogicLibraryCodec.maxBytes + 1) }
            if (bytes.size > LogicLibraryCodec.maxBytes) throw LogicInputError("proof attachment exceeds the byte limit")
            if (ArtifactIdentity.content(bytes).hex != input.sha256) {
                throw LogicInputError("proof SHA-256 mismatch for '${input.file}'")
            }
            try {
                val stream = DataInputStream(bytes.inputStream())
                format(stream.readInt() == FORMAT, "unsupported proof format")
                val roots = CoreTermCodec().decode(stream.readNBytes(stream.readCount(stream.available()))).roots
                with(ReplayReader(stream, roots)) {
                    val target = name()
                    val publication = ArtifactIdentity.parse(readRequiredString())
                    val materials = values {
                        ArtifactIdentity.parse(readRequiredString()) to readNBytes(readCount(available()))
                    }
                    val interfaces = materials.toMap()
                    format(materials.size == interfaces.size && publication in interfaces, "invalid proof publication records")
                    val rules = values(::readRequiredString)
                    val evidence = values { TheoremEvidence(name(), values(::index), term(), term()) }
                    format(available() == 0, "trailing proof metadata")
                    return ProofAttachment(target, publication, interfaces, rules, evidence)
                }
            } catch (failure: IOException) {
                throw LogicInputError("invalid proof attachment '${input.file}': ${failure.message}")
            } catch (failure: IllegalArgumentException) {
                throw LogicInputError("invalid proof attachment '${input.file}': ${failure.message}")
            }
        }
    }
}
