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
import lymc.installation.PublishedNominalClass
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
        val groups = declarations.mapNotNull { it.recursiveGroup }
        if (groups.isNotEmpty()) {
            text("recursive deployments")
            count(groups.size)
            for (group in groups) {
                count(group.size)
                for (member in group) text(member.value)
            }
        }
        // A method's receiver grants access to the owner's private fields. The same
        // terms submitted as a top-level function must not bind to that method.
        val members = declarations.filter { it.member != null }
        if (members.isNotEmpty()) {
            text("nominal members")
            count(members.size)
            for (method in members) {
                val member = checkNotNull(method.member)
                text(method.name.value)
                text(member.owner.value)
                flag(member.exported)
            }
        }
        // The layout also commits to field visibility and storage, which need
        // not occur in the computation's reachable Core equations.
        val layouts = declarations.mapNotNull { declaration ->
            declaration.sourceLayout?.let { DeclarationCandidate.NominalClass(declaration.name, it, exported = false) }
        }
        if (layouts.isNotEmpty()) {
            text("private layouts")
            hash(ArtifactIdentity.content(ModuleReplayCodec.encode(layouts.mapIndexed { index, layout ->
                ModuleReplayStep(0, index, layout)
            })))
        }
    }.hex

/** Keep members in class order, consuming the original proof slot even for omitted methods. */
internal fun selectWorkerSteps(steps: List<ModuleReplayStep>, closure: Set<LName>): List<ModuleReplayStep> = buildList {
    steps.forEachSubmission { step, group ->
        if (group != null) {
            if (group.none { it.candidate.replayName in closure }) return@forEachSubmission
            check(group.all { it.candidate.replayName in closure }) { "partial checked worker group" }
            for (member in group) add(member.copy(file = 0, declaration = size))
            return@forEachSubmission
        }
        val input = step.candidate
        if (input.replayName !in closure) return@forEachSubmission
        if (input !is DeclarationCandidate.NominalClass) {
            add(step.copy(file = 0, declaration = size))
            return@forEachSubmission
        }
        val selected = input.membersWithProofs(step.memberProofs).filter { (member, _) ->
            member.program.replayName in closure
        }
        // For a public class without selected methods the pinned layout is sufficient.
        if (input.exported && selected.isEmpty()) return@forEachSubmission
        val owner = DeclarationCandidate.NominalClass(input.name, input.recipe, input.exported, selected.map { it.first })
        add(ModuleReplayStep(0, size, owner, memberProofs = selected.mapNotNull { it.second }))
    }
}

/** Selected, untrusted implementation inputs. No source scopes, tactic bodies or library snapshots. */
internal data class WorkerAttachment(
    val target: LName, val publication: ArtifactIdentity, val steps: List<ModuleReplayStep>,
    val publicLayouts: List<LName>,
) {
    private fun validate() {
        steps.recursiveGroupMismatch()?.let { throw LogicInputError("invalid worker group for '$target': $it") }
        if (publicLayouts != publicLayouts.distinct().sorted()) {
            throw LogicInputError("invalid public worker layouts for '$target'")
        }
        val names = mutableSetOf<LName>()
        fun programAllowed(program: DeclarationCandidate.MemberProgram): Boolean = when (program) {
            is DeclarationCandidate.EffectProgram -> program.sir.name == program.replayName
            is DeclarationCandidate.Program -> program.sir.name == program.replayName && program.sir.name != target &&
                program.intrinsic == null && program.decision == null
        }
        for ((index, step) in steps.withIndex()) {
            val candidate = step.candidate
            val recognized = when (candidate) {
                is DeclarationCandidate.MemberProgram -> programAllowed(candidate)
                is DeclarationCandidate.NominalClass -> candidate.name != target &&
                    candidate.exported == (candidate.name in publicLayouts) &&
                    (!candidate.exported || candidate.members.isNotEmpty()) &&
                    candidate.members.all { method ->
                        !method.kind.virtual && names.add(method.name) && programAllowed(method.program) &&
                            (method.program as? DeclarationCandidate.EffectProgram)?.literalWorkers.isNullOrEmpty()
                    }
                else -> false
            }
            if (step.file != 0 || step.declaration != index || !recognized || !names.add(candidate.replayName)) {
                throw LogicInputError("invalid worker declaration for '$target': '${candidate.replayName}'")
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
            values(publicLayouts, ::name)
            write(ModuleReplayCodec.encode(steps))
        }
        return bytes.toByteArray()
    }

    fun verify(owner: CheckedModule, surface: PublishedModuleInterface): VerifiedTheoremEvidence {
        val identity = surface.workerIdentities[target] ?: throw LogicInputError("missing worker identity for '$target'")
        val issued = surface.effects.single { it.name == target }
        val declared = steps.mapNotNullTo(hashSetOf()) {
            (it.candidate as? DeclarationCandidate.NominalClass)?.takeIf { layout -> layout.exported }?.name
        }
        val checked = try {
            owner.verifyWorkerEvidence(target, publicLayouts.toSet(), declared) {
                steps.forEachSubmission { step, group ->
                    if (group != null) replayRecursiveGroup(group)
                    else when (val input = step.candidate) {
                        is DeclarationCandidate.EffectProgram -> replayEffect(input, checkNotNull(step.effectProofs))
                        is DeclarationCandidate.Program -> program(input.sir, input.definition, input.certificate,
                            input.exported, input.exportEquation)
                        is DeclarationCandidate.NominalClass -> if (input.members.isEmpty()) {
                            nominalClass(input.name, input.recipe, exported = false)
                        } else replayMembers(input, step.memberProofs)
                        else -> throw LogicInputError("invalid worker declaration for '$target'")
                    }
                }
            }
        } catch (failure: EffectPostconditionException) {
            throw LogicInputError("invalid worker evidence for '$target': ${failure.message}")
        } catch (failure: ProgramPostconditionException) {
            throw LogicInputError("invalid helper evidence for '$target': ${failure.message}")
        }
        // Include all authored use conditions, paths, observations and captured callback admissions.
        fun contract(signature: PublishedEffectSignature, layouts: List<PublishedNominalClass>) = LibraryInterfaceCodec.encode(
            PublishedModuleInterface(emptyList(), listOf(signature), emptyMap(), emptyList(), emptyMap(), layouts))
        val expected = contract(issued, surface.nominalClasses.filter { it.name in declared })
        if (!contract(checked.signature, checked.declaredLayouts).contentEquals(expected)) {
            throw LogicInputError("worker contract differs from the publication for '$target'")
        }
        if (workerIdentity(checked.implementation) != identity) {
            throw LogicInputError("worker implementation differs from the publication for '$target'")
        }
        return checked.dependencies
    }

    companion object {
        private const val FORMAT = 0x4C595702

        fun read(input: ProofInput): WorkerAttachment = decode(input.readBytes("worker"), input.file)

        fun decode(bytes: ByteArray, file: Path): WorkerAttachment {
            try {
                val reader = ReplayReader(DataInputStream(bytes.inputStream()), emptyList())
                with(reader) {
                    format(readInt() == FORMAT, "unsupported worker format")
                    val name = name()
                    val publication = ArtifactIdentity.parse(readRequiredString())
                    val layouts = values(::name)
                    val attachment = WorkerAttachment(name, publication, ModuleReplayCodec.decode(reader, bytes), layouts)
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
