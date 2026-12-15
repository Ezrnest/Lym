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
import lymc.core.CorePositivityException
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.elab.DeclarationCandidate
import lymc.installation.CheckedModule
import lymc.installation.EffectPostconditionException
import lymc.installation.ProgramPostconditionException
import lymc.installation.PublishedEffectSignature
import lymc.installation.PublishedModuleInterface
import lymc.installation.PublishedNominalClass
import lymc.installation.VerifiedWorkerEvidence
import lymc.installation.WorkerDeclaration
import lymc.installation.WorkerSelection

internal fun workerIdentity(declarations: List<WorkerDeclaration>): String =
    ArtifactIdentity.build("published linked computation") {
        val terms = ArrayList<LymTerm>()
        count(declarations.size)
        for (declaration in declarations) {
            text(declaration.name.value)
            // A proof, a compile-time equation and a program with equal Core terms
            // have different checking obligations. Preserve the role chosen by the issuer.
            text(declaration.role.name)
            flag(declaration.exported)
            text(declaration.transparency.name)
            count(declaration.universes.size)
            declaration.universes.forEach(::count)
            terms.add(declaration.type)
            flag(declaration.value != null)
            declaration.value?.let(terms::add)
        }
        hash(ArtifactIdentity.content(CoreTermCodec().encode(terms)))
        // All constructor types are already in the term graph, including unused cases.
        // Record the information lost by sorting declarations by name.
        val families = declarations.mapNotNull { it.family }
        if (families.isNotEmpty()) {
            text("inductive families")
            count(families.size)
            for (checked in families) {
                val family = checked.family
                text(family.name.value)
                count(family.parameterCount)
                flag(family is LRecordClass)
                count(family.constructors.size)
                val block = family.recursor.blockInductiveNames
                text(block.first().value)
                if (block.first() == family.name) {
                    count(block.size)
                    block.forEach { text(it.value) }
                }
                count(checked.members.size)
                for (member in checked.members) {
                    text(member.value)
                    flag(member in checked.publicNames)
                    count(checked.constructorParameters[member] ?: 0)
                    val ghosts = checked.ghostParameters[member].orEmpty()
                    count(ghosts.size)
                    ghosts.sorted().forEach(::count)
                }
            }
        }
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
        val members = declarations.filter { it.memberOwner != null }
        if (members.isNotEmpty()) {
            text("nominal members")
            count(members.size)
            for (method in members) {
                text(method.name.value)
                text(checkNotNull(method.memberOwner).value)
            }
        }
        // The layout also commits to field visibility and storage, which need
        // not occur in the computation's reachable Core equations.
        val layouts = declarations.mapNotNull { declaration ->
            declaration.sourceLayout?.let { DeclarationCandidate.NominalClass(declaration.name, it, exported = false) }
        }
        if (layouts.isNotEmpty()) {
            text("private layouts")
            hash(ArtifactIdentity.content(ModuleReplayCodec.encodeWorker(layouts.mapIndexed { index, layout ->
                ModuleReplayStep(0, index, layout)
            })))
        }
    }.hex

/** Keep members in class order, consuming the original proof slot even for omitted methods. */
internal fun selectWorker(
    target: LName, publication: ArtifactIdentity, steps: List<ModuleReplayStep>, declarations: List<WorkerDeclaration>,
): WorkerAttachment {
    val closure = declarations.associateBy { it.name }
    val layouts = linkedMapOf<LName, Int>()
    val parameters = buildMap {
        for (declaration in declarations) declaration.family?.let { putAll(it.constructorParameters) }
    }
    val selection = mutableListOf<ModuleReplayStep>()
    steps.forEachSubmission { step, group ->
        if (group != null) {
            if (group.none { it.candidate.replayName in closure }) return@forEachSubmission
            check(group.all { it.candidate.replayName in closure }) { "partial checked worker group" }
            for (member in group) selection.add(member.copy(file = 0, declaration = selection.size))
            return@forEachSubmission
        }
        val input = step.candidate
        if (input.replayName !in closure) return@forEachSubmission
        if (input !is DeclarationCandidate.NominalClass) {
            selection.add(step.copy(file = 0, declaration = selection.size))
            return@forEachSubmission
        }
        val selected = input.membersWithProofs(step.memberProofs).filter { (member, _) ->
            member.program.replayName in closure
        }
        // A pinned layout alone cannot recover a private parent initializer.
        if (closure.getValue(input.name).sourceLayout == null) {
            layouts[input.name] = selection.size
            return@forEachSubmission
        }
        val owner = DeclarationCandidate.NominalClass(input.name, input.recipe, input.exported, selected.map { it.first })
        selection.add(ModuleReplayStep(0, selection.size, owner, memberProofs = selected.mapNotNull { it.second }))
    }
    return WorkerAttachment(target, publication, selection, layouts, parameters)
}

/** Selected, untrusted implementation inputs. No source scopes, tactic bodies or library snapshots. */
internal data class WorkerAttachment(
    val target: LName, val publication: ArtifactIdentity, val steps: List<ModuleReplayStep>,
    /** Regenerate the pinned layout before the numbered submission, in original declaration order. */
    val publicLayouts: Map<LName, Int>, val constructorParameters: Map<LName, Int>,
) {
    private fun validate() {
        steps.recursiveGroupMismatch()?.let { throw LogicInputError("invalid worker group for '$target': $it") }
        val offsets = hashSetOf<Int>()
        steps.forEachSubmission { step, _ -> offsets.add(step.declaration) }
        if (target in publicLayouts || publicLayouts.values.any { it !in offsets } ||
            publicLayouts.values.zipWithNext().any { it.first > it.second }) {
            throw LogicInputError("invalid public worker layouts for '$target'")
        }
        val names = publicLayouts.keys.toMutableSet()
        fun programAllowed(program: DeclarationCandidate.MemberProgram): Boolean = when (program) {
            is DeclarationCandidate.EffectProgram -> program.sir.name == program.replayName
            is DeclarationCandidate.Program -> program.sir.name == program.replayName && program.sir.name != target &&
                program.intrinsic == null && program.decision == null
        }
        for ((index, step) in steps.withIndex()) {
            val candidate = step.candidate
            val recognized = when (candidate) {
                is DeclarationCandidate.MemberProgram -> programAllowed(candidate)
                is DeclarationCandidate.Definition -> candidate.replayName != target && !candidate.declaration.trusted &&
                    candidate.declaration.value != null && candidate.callSignature?.tacticReferenceParameters == null
                is DeclarationCandidate.Theorem -> candidate.replayName != target && !candidate.declaration.trusted &&
                    candidate.declaration.value != null
                is DeclarationCandidate.Inductive -> candidate.replayName != target
                is DeclarationCandidate.MutualInductives -> candidate.families.size > 1 &&
                    candidate.families.none { it.replayName == target } &&
                    candidate.families.drop(1).all { names.add(it.replayName) }
                is DeclarationCandidate.NominalClass -> candidate.name != target &&
                    (!candidate.exported || candidate.members.isNotEmpty() || candidate.recipe.parent != null) &&
                    candidate.members.all { method ->
                        !method.kind.virtual && method.name == method.program.replayName &&
                            names.add(method.name) && programAllowed(method.program) &&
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
            values(publicLayouts.entries) { (layout, offset) -> name(layout); writeInt(offset) }
            values(constructorParameters.toSortedMap().entries) { (case, count) -> name(case); writeInt(count) }
            write(ModuleReplayCodec.encodeWorker(steps))
        }
        return bytes.toByteArray()
    }

    fun verify(
        owner: CheckedModule, surface: PublishedModuleInterface, publishedTogether: Set<String>,
        resolve: (LName) -> VerifiedWorkerEvidence,
    ): VerifiedWorkerEvidence {
        val identity = surface.workerIdentities[target] ?: throw LogicInputError("missing worker identity for '$target'")
        val issued = surface.effects.single { it.name == target }
        val declared = hashSetOf<LName>()
        val families = hashSetOf<LName>()
        val definitions = hashSetOf<LName>()
        val theorems = hashSetOf<LName>()
        for (step in steps) when (val input = step.candidate) {
            is DeclarationCandidate.NominalClass -> if (input.exported) declared.add(input.name)
            is DeclarationCandidate.Inductive -> families.add(input.replayName)
            is DeclarationCandidate.MutualInductives -> input.families.mapTo(families) { it.replayName }
            is DeclarationCandidate.Definition -> definitions.add(input.replayName)
            is DeclarationCandidate.Theorem -> theorems.add(input.replayName)
            else -> Unit
        }
        val selection = WorkerSelection(publicLayouts.keys, declared, families, constructorParameters, definitions, theorems,
            publishedTogether)
        val layouts = publicLayouts.entries.groupBy({ it.value }, { it.key })
        val checked = try {
            owner.verifyWorkerEvidence(target, selection, resolve) { regenerate ->
                steps.forEachSubmission { step, group ->
                    layouts[step.declaration]?.forEach(regenerate)
                    if (group != null) replayRecursiveGroup(group)
                    else when (val input = step.candidate) {
                        is DeclarationCandidate.Inductive, is DeclarationCandidate.MutualInductives,
                        is DeclarationCandidate.Definition, is DeclarationCandidate.Theorem -> installCandidate(input)
                        is DeclarationCandidate.EffectProgram -> replayEffect(input, checkNotNull(step.effectProofs))
                        is DeclarationCandidate.Program -> program(input.sir, input.definition, input.certificate,
                            input.exported, input.exportEquation)
                        is DeclarationCandidate.NominalClass -> if (input.members.isEmpty()) {
                            nominalClass(input.name, input.recipe, exported = input.exported)
                        } else replayMembers(input, step.memberProofs)
                        else -> throw LogicInputError("invalid worker declaration for '$target'")
                    }
                }
            }
        } catch (failure: CorePositivityException) {
            throw LogicInputError("invalid worker inductive for '$target': ${failure.message}")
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
        return checked
    }

    companion object {
        private const val FORMAT = 0x4C595703

        fun read(input: ProofInput): WorkerAttachment = decode(input.readBytes("worker"), input.file)

        fun readAll(inputs: List<ProofInput>): Map<LName, WorkerAttachment> = buildMap {
            for (input in inputs) {
                val worker = read(input)
                if (put(worker.target, worker) != null) throw LogicInputError("duplicate worker for '${worker.target}'")
            }
        }

        fun decode(bytes: ByteArray, file: Path): WorkerAttachment {
            try {
                val reader = ReplayReader(DataInputStream(bytes.inputStream()), emptyList())
                with(reader) {
                    format(readInt() == FORMAT, "unsupported worker format")
                    val name = name()
                    val publication = ArtifactIdentity.parse(readRequiredString())
                    fun counts(): Map<LName, Int> {
                        val entries = values { name() to index() }
                        return entries.toMap().also { format(it.size == entries.size, "duplicate worker metadata") }
                    }
                    val layouts = counts()
                    val parameters = counts()
                    val attachment = WorkerAttachment(name, publication, ModuleReplayCodec.decode(reader, bytes), layouts, parameters)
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
