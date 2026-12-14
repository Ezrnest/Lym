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
import lymc.core.UncheckedInductiveBlock
import lymc.installation.EvidenceDeclaration

internal data class ProofInput(val file: Path, val sha256: String) {
    fun readBytes(kind: String): ByteArray {
        if (!Files.isRegularFile(file)) throw LogicInputError("expected a $kind file: $file")
        val bytes = Files.newInputStream(file).use { it.readNBytes(LogicLibraryCodec.maxBytes + 1) }
        if (bytes.size > LogicLibraryCodec.maxBytes) throw LogicInputError("$kind attachment exceeds the byte limit")
        if (ArtifactIdentity.content(bytes).hex != sha256) throw LogicInputError("$kind SHA-256 mismatch for '$file'")
        return bytes
    }
}

internal data class ProofExportReceipt(val target: LName, val publication: String, val sha256: String)

internal fun Map<ArtifactIdentity, ByteArray>.auditLibraries(origin: Path): List<PublishedLogicLibrary> =
    map { (identity, bytes) -> PublishedLogicLibrary.forProofAudit(origin, identity, bytes) }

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
    val evidence: List<EvidenceDeclaration>,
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
                values(item.inductives) { block -> values(block.inductives, ::inductive) }
                name(item.name)
                values(item.universes, ::writeInt)
                term(item.type)
                term(item.value)
                writeBoolean(item.theorem)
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
        private const val FORMAT = 0x4C595003

        fun create(selected: CheckedDeclaration, published: AuditPublication): ProofAttachment {
            val surface = published.contents.modules[selected.owner.name]?.surface
                ?: throw LogicInputError("export the proof from the defining module of '${selected.name}'")
            val evidence = selected.owner.exportTheoremEvidence(selected.name, surface)
            return ProofAttachment(selected.name, published.publication, published.interfaces, selected.owner.kernelRules.sorted(), evidence)
        }

        fun read(
            input: ProofInput,
            pinnedFor: ((LName, ArtifactIdentity) -> Map<ArtifactIdentity, ByteArray>)? = null,
        ): ProofAttachment = decode(input.readBytes("proof"), input.file, pinnedFor)

        fun decode(
            bytes: ByteArray, origin: Path,
            pinnedFor: ((LName, ArtifactIdentity) -> Map<ArtifactIdentity, ByteArray>)? = null,
        ): ProofAttachment {
            try {
                val stream = DataInputStream(bytes.inputStream())
                format(stream.readInt() == FORMAT, "unsupported proof format")
                val roots = CoreTermCodec().decode(stream.coreSection(bytes)).roots
                with(ReplayReader(stream, roots)) {
                    val target = name()
                    val publication = ArtifactIdentity.parse(readRequiredString())
                    val expected = pinnedFor?.invoke(target, publication)
                    val materials = values {
                        val identity = ArtifactIdentity.parse(readRequiredString())
                        val size = readCount(available() - Int.SIZE_BYTES)
                        if (expected == null) {
                            identity to ByteArray(size).also(::readFully)
                        } else {
                            // Never decode or install an interface supplied by a supplement.
                            val pinned = expected[identity]
                            val offset = bytes.size - available()
                            if (pinned == null || !java.util.Arrays.equals(bytes, offset, offset + size, pinned, 0, pinned.size)) {
                                throw LogicInputError("mismatched publication ${identity.hex} for '$target'")
                            }
                            skipNBytes(size.toLong())
                            identity to pinned
                        }
                    }
                    val interfaces = materials.toMap()
                    format(materials.size == interfaces.size && publication in interfaces, "invalid proof publication records")
                    if (expected != null && interfaces.keys != expected.keys) {
                        throw LogicInputError("mismatched publication set for '$target'")
                    }
                    val rules = values(::readRequiredString)
                    val evidence = values {
                        val blocks = values { UncheckedInductiveBlock(values(::inductive)) }
                        EvidenceDeclaration(name(), values(::index), term(), term(), flag(), blocks)
                    }
                    format(available() == 0, "trailing proof metadata")
                    return ProofAttachment(target, publication, interfaces, rules, evidence)
                }
            } catch (failure: IOException) {
                throw LogicInputError("invalid proof attachment '$origin': ${failure.message}")
            } catch (failure: IllegalArgumentException) {
                throw LogicInputError("invalid proof attachment '$origin': ${failure.message}")
            }
        }
    }
}
