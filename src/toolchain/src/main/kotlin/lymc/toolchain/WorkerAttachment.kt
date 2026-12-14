package lymc.toolchain

import java.io.DataInputStream
import java.io.IOException
import java.nio.file.Path
import lymc.artifact.ArtifactIdentity
import lymc.artifact.BoundedBytes
import lymc.artifact.CoreTermCodec
import lymc.artifact.format
import lymc.artifact.readRequiredString
import lymc.artifact.writeString
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.DeclarationCandidate
import lymc.installation.CheckedModule
import lymc.installation.EffectPostconditionException
import lymc.installation.ProgramPostconditionException
import lymc.installation.PublishedEffectSignature
import lymc.installation.PublishedModuleInterface
import lymc.installation.VerifiedTheoremEvidence
import lymc.installation.WorkerDeclaration

internal fun workerIdentity(declarations: List<WorkerDeclaration>): String =
    ArtifactIdentity.build("published linked computation") {
        val terms = ArrayList<LymTerm>()
        count(declarations.size)
        for (declaration in declarations) {
            text(declaration.name.value)
            text(declaration.transparency.name)
            count(declaration.universes.size)
            declaration.universes.forEach(::count)
            terms.add(declaration.type)
            flag(declaration.value != null)
            declaration.value?.let(terms::add)
        }
        hash(ArtifactIdentity.content(CoreTermCodec().encode(terms)))
    }.hex

/** Selected, untrusted implementation inputs. No source scopes, tactic bodies or library snapshots. */
internal data class WorkerAttachment(
    val target: LName, val publication: ArtifactIdentity, val steps: List<ModuleReplayStep>,
) {
    private fun validate() {
        val names = mutableSetOf<LName>()
        for ((index, step) in steps.withIndex()) {
            val candidate = step.candidate
            val recognized = when (candidate) {
                is DeclarationCandidate.EffectProgram -> candidate.sir.name == candidate.replayName
                is DeclarationCandidate.Program -> candidate.sir.name == candidate.replayName && candidate.sir.name != target &&
                    candidate.intrinsic == null && candidate.decision == null
                else -> false
            }
            if (step.file != 0 || step.declaration != index || step.recursiveMemberCount != 0 ||
                !recognized || !names.add(candidate.replayName)) {
                throw LogicInputError("invalid worker declaration for '$target'")
            }
        }
        if (target !in names) throw LogicInputError("missing worker implementation for '$target'")
    }

    fun encode(): ByteArray {
        validate()
        val bytes = BoundedBytes(LogicLibraryCodec.maxBytes)
        ReplayWriter(bytes).apply {
            writeInt(FORMAT)
            name(target)
            writeString(publication.hex)
            write(ModuleReplayCodec.encode(steps))
        }
        return bytes.toByteArray()
    }

    fun verify(owner: CheckedModule, surface: PublishedModuleInterface): VerifiedTheoremEvidence {
        val identity = surface.workerIdentities[target] ?: throw LogicInputError("missing worker identity for '$target'")
        val issued = surface.effects.single { it.name == target }
        val checked = try {
            owner.verifyWorkerEvidence(target) {
                for (step in steps) when (val input = step.candidate) {
                    is DeclarationCandidate.EffectProgram -> replayEffect(input, checkNotNull(step.effectProofs))
                    is DeclarationCandidate.Program -> program(input.sir, input.definition, input.certificate,
                        input.exported, input.exportEquation)
                    else -> throw LogicInputError("invalid worker declaration for '$target'")
                }
            }
        } catch (failure: EffectPostconditionException) {
            throw LogicInputError("invalid worker evidence for '$target': ${failure.message}")
        } catch (failure: ProgramPostconditionException) {
            throw LogicInputError("invalid helper evidence for '$target': ${failure.message}")
        }
        // Include all authored use conditions, paths, observations and captured callback admissions.
        fun contract(signature: PublishedEffectSignature) = LibraryInterfaceCodec.encode(
            PublishedModuleInterface(emptyList(), listOf(signature), emptyMap(), emptyList(), emptyMap()))
        if (!contract(checked.signature).contentEquals(contract(issued))) {
            throw LogicInputError("worker contract differs from the publication for '$target'")
        }
        if (workerIdentity(checked.implementation) != identity) {
            throw LogicInputError("worker implementation differs from the publication for '$target'")
        }
        return checked.dependencies
    }

    companion object {
        private const val FORMAT = 0x4C595701

        fun read(input: ProofInput): WorkerAttachment = decode(input.readBytes("worker"), input.file)

        fun decode(bytes: ByteArray, file: Path): WorkerAttachment {
            try {
                val reader = ReplayReader(DataInputStream(bytes.inputStream()), emptyList())
                with(reader) {
                    format(readInt() == FORMAT, "unsupported worker format")
                    val name = name()
                    val publication = ArtifactIdentity.parse(readRequiredString())
                    val attachment = WorkerAttachment(name, publication, ModuleReplayCodec.decode(reader, bytes))
                    attachment.validate()
                    return attachment
                }
            } catch (problem: IOException) {
                throw LogicInputError("invalid worker attachment '$file': ${problem.message}")
            } catch (problem: IllegalArgumentException) {
                throw LogicInputError("invalid worker attachment '$file': ${problem.message}")
            }
        }
    }
}
