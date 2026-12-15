package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import lymc.artifact.BoundedBytes
import lymc.artifact.CoreTermCodec
import lymc.artifact.CoreTermLimits
import lymc.artifact.CoreTermNodeLimitExceeded
import lymc.artifact.format
import lymc.artifact.readCount
import lymc.artifact.readRequiredString
import lymc.artifact.readString
import lymc.artifact.readTag
import lymc.artifact.writeString
import lymc.core.CoreBinding
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedRecordClass
import lymc.core.shareSubterms
import lymc.elab.DecisionClaim
import lymc.elab.DeclarationCandidate
import lymc.elab.NominalMemberCandidate
import lymc.frontend.SourceLocation
import lymc.frontend.SourceSpan
import lymc.installation.EffectObservationProof
import lymc.installation.EffectNormalProof
import lymc.installation.EffectProofs
import lymc.installation.PreludeOrigin
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.ParameterField
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.RuntimeRequirementFailure
import lymc.sir.EffectEntryObservation
import lymc.sir.EffectEntryPath
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalObservation
import lymc.sir.ReferenceProtocol
import lymc.sir.ReferenceProtocolMember
import lymc.sir.NominalMemberKind
import lymc.sir.NominalParameter
import lymc.sir.NominalParent
import lymc.sir.NominalStorage
import lymc.sir.EffectLiteralWorkerCandidate
import lymc.sir.PartialLoopWorkerCandidate
import lymc.sir.SirAccessBound
import lymc.sir.SirAccessPath
import lymc.sir.SirAccessSelector
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirEffectPost
import lymc.sir.SirFieldPost
import lymc.sir.SirFieldPostKind
import lymc.sir.SirHeapObservation
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirPostExit
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.SirValuePost

/** A successful source declaration submission and any effect proofs produced at installation. */
internal data class ModuleReplayStep(
    val file: Int, val declaration: Int, val candidate: DeclarationCandidate, val effectProofs: EffectProofs? = null,
    val memberProofs: List<EffectProofs> = emptyList(),
    val recursiveMemberCount: Int = 0,
) {
    init {
        require(recursiveMemberCount >= 0)
        require((candidate is DeclarationCandidate.EffectProgram) == (effectProofs != null)) {
            "exactly the effect replay steps require an effect proof payload"
        }
        require(memberProofs.size == (candidate as? DeclarationCandidate.NominalClass)?.members.orEmpty()
            .count { it.program is DeclarationCandidate.EffectProgram }) {
            "nominal member proof payload does not match the declaration schedule"
        }
    }
}

/** Only effect members own a proof slot. Pair it before selecting or replaying members. */
internal fun DeclarationCandidate.NominalClass.membersWithProofs(
    proofs: List<EffectProofs>,
): List<Pair<NominalMemberCandidate, EffectProofs?>> {
    val supplied = proofs.iterator()
    return members.map { it to if (it.program is DeclarationCandidate.EffectProgram) supplied.next() else null }
}

/** Iterate a checked replay schedule in the same atomic units used at installation. */
internal inline fun List<ModuleReplayStep>.forEachSubmission(
    install: (ModuleReplayStep, List<ModuleReplayStep>?) -> Unit,
) {
    var index = 0
    while (index < size) {
        val head = this[index]
        val count = head.recursiveMemberCount
        install(head, if (count == 0) null else subList(index, index + count))
        index += count.coerceAtLeast(1)
    }
}

internal fun List<ModuleReplayStep>.recursiveGroupMismatch(): String? {
    var start = 0
    while (start < size) {
        val head = this[start]
        val count = head.recursiveMemberCount
        if (count == 0) {
            start++
            continue
        }
        if (count > size - start) return "incomplete recursive effect group at step ${start + 1}"
        for (offset in 0 until count) {
            val member = this[start + offset]
            val candidate = member.candidate as? DeclarationCandidate.EffectProgram
            val proofs = member.effectProofs
            if (member.file != head.file || member.declaration - head.declaration != offset ||
                (offset > 0 && member.recursiveMemberCount != 0) || candidate == null || !candidate.supportsRecursiveEffectGroup() ||
                proofs == null || proofs.purity != null ||
                candidate.terminating && proofs.termination == null ||
                (proofs.dataAccess != null) != (candidate.access?.let { it.reads != null || it.modifies != null } == true) ||
                proofs.postconditions.size != candidate.postconditions.size) {
                return "invalid recursive effect group member at step ${start + offset + 1}"
            }
            if ((proofs.normalExits != null) != candidate.noThrow) {
                return "recursive effect group member at step ${start + offset + 1} changes its #nothrow proof payload"
            }
        }
        start += count
    }
    return null
}

internal fun DeclarationCandidate.EffectProgram.supportsRecursiveEffectGroup(): Boolean =
    literalWorkers.isEmpty() && !sir.pure &&
        if (sir.measure != null) terminating else !terminating && access?.reads == null && access?.modifies == null && postconditions.isEmpty()

internal val DeclarationCandidate.replayName: LName get() = when (this) {
    is DeclarationCandidate.Definition -> declaration.name
    is DeclarationCandidate.Theorem -> declaration.name
    is DeclarationCandidate.RuleGroup -> name
    is DeclarationCandidate.Quotient -> declaration.name
    is DeclarationCandidate.Inductive -> inductive.name
    is DeclarationCandidate.MutualInductives -> families.first().inductive.name
    is DeclarationCandidate.Program -> definition.name
    is DeclarationCandidate.NominalClass -> name
    is DeclarationCandidate.EffectProgram -> definition.name
}

/** Read a bounded graph in place when the caller owns the complete authenticated payload. */
internal fun DataInputStream.coreSection(payload: ByteArray?): DataInputStream {
    val size = readCount(available() - Int.SIZE_BYTES)
    if (payload == null) return DataInputStream(ByteArray(size).also(::readFully).inputStream())
    val section = payload.inputStream(payload.size - available(), size)
    skipNBytes(size.toLong())
    return DataInputStream(section)
}

/** Encodes installation inputs, including the untrusted proof terms to recheck. */
internal object ModuleReplayCodec {
    const val maxBytes = 64 * 1024 * 1024
    internal const val formatVersion = 75
    private val terms = CoreTermCodec(CoreTermLimits(bytes = maxBytes))

    fun encode(steps: List<ModuleReplayStep>): ByteArray = encode(steps, encodeCore = terms::encode)

    /** A deployment carries the checked declaration identity and diagnostic
     * positions. Local source paths belong only to source-backed replay. */
    fun encodeWorker(steps: List<ModuleReplayStep>): ByteArray =
        encode(steps, includeSourcePaths = false, encodeCore = terms::encode)

    // The publication keeps a single declaration schedule. Only audits need its theorem bodies.
    fun encodeBundled(steps: List<ModuleReplayStep>): ByteArray =
        encode(steps, proofs = mutableListOf(), encodeCore = ::encodeModuleTerms)

    fun encodeLocal(steps: List<ModuleReplayStep>): ByteArray = encode(steps, encodeCore = ::encodeModuleTerms)

    private fun encodeModuleTerms(roots: List<LymTerm>): ByteArray =
        try {
            terms.encode(roots)
        } catch (_: CoreTermNodeLimitExceeded) {
            // A whole module can exceed the input node budget before the codec interns its DAG.
            terms.encode(shareSubterms(roots))
        }

    private fun encode(
        steps: List<ModuleReplayStep>, proofs: MutableList<LymTerm>? = null, includeSourcePaths: Boolean = true,
        encodeCore: (List<LymTerm>) -> ByteArray,
    ): ByteArray {
        val metadata = BoundedBytes(maxBytes)
        val writer = ReplayWriter(metadata, includeSourcePaths)
        writer.values(steps) { step ->
            writer.writeInt(step.file)
            writer.writeInt(step.declaration)
            writer.writeInt(step.recursiveMemberCount)
            writer.candidate(step.candidate, proofs)
            when (val candidate = step.candidate) {
                is DeclarationCandidate.EffectProgram -> writer.effectProofs(checkNotNull(step.effectProofs), candidate)
                is DeclarationCandidate.NominalClass -> candidate.members.map { it.program }.filterIsInstance<DeclarationCandidate.EffectProgram>()
                    .forEachIndexed { index, member -> writer.effectProofs(step.memberProofs[index], member) }
                else -> Unit
            }
        }
        val core = encodeCore(writer.roots)
        val bytes = BoundedBytes(maxBytes)
        DataOutputStream(bytes).apply {
            if (proofs != null) {
                val evidence = encodeCore(proofs)
                writeInt(evidence.size)
                write(evidence)
            }
            writeInt(formatVersion)
            writeInt(core.size)
            write(core)
            metadata.writeTo(this)
        }
        return bytes.toByteArray()
    }

    fun decodeBundled(input: DataInputStream, payload: ByteArray, origin: PreludeOrigin): List<ModuleReplayStep> {
        val evidence = input.coreSection(payload)
        val proofs = if (origin == PreludeOrigin.SOURCE) terms.decode(evidence).roots.iterator() else null
        val steps = decode(input, payload) { name ->
            if (proofs == null) null else {
                format(proofs.hasNext(), "missing theorem evidence for '$name'")
                proofs.next()
            }
        }
        format(proofs?.hasNext() != true, "unused theorem evidence in Prelude")
        return steps
    }

    /** The input is the bounded payload of a single authenticated record. */
    fun decode(
        input: DataInputStream, payload: ByteArray? = null, evidence: ((LName) -> LymTerm?)? = null,
    ): List<ModuleReplayStep> {
        format(input.available() <= maxBytes, "module replay exceeds the byte limit")
        format(input.readInt() == formatVersion, "unknown module replay format")
        val core = terms.decode(input.coreSection(payload))
        val reader = ReplayReader(input, core.roots)
        val steps = reader.values {
            val file = reader.index()
            val declaration = reader.index()
            val recursiveMemberCount = reader.index()
            val candidate = reader.candidate(evidence)
            val proofs = if (candidate is DeclarationCandidate.EffectProgram) reader.effectProofs(candidate) else null
            val memberProofs = (candidate as? DeclarationCandidate.NominalClass)?.members.orEmpty()
                .map { it.program }.filterIsInstance<DeclarationCandidate.EffectProgram>().map(reader::effectProofs)
            ModuleReplayStep(file, declaration, candidate, proofs, memberProofs, recursiveMemberCount)
        }
        steps.recursiveGroupMismatch()?.let { throw IOException(it) }
        format(reader.available() == 0, "trailing module replay data")
        return steps
    }
}

private fun ReplayWriter.effectProofs(proofs: EffectProofs, candidate: DeclarationCandidate.EffectProgram) {
    effectWorkerProofs(proofs, candidate.sir.pure, candidate.terminating)
    require(proofs.literalWorkers.size == candidate.literalWorkers.size) { "wrong literal worker proof count" }
    var index = 0
    values(proofs.literalWorkers) { effectWorkerProofs(it, pure = false, terminating = candidate.literalWorkers[index++].terminating) }
}

private fun ReplayWriter.effectWorkerProofs(proofs: EffectProofs, pure: Boolean, terminating: Boolean) {
    optional(proofs.normalExits) { normal ->
        term(normal.term)
        writeByte((if (normal.usesUnprunedHandlers) 1 else 0) or (if (normal.returnedClosure != null) 2 else 0) or
            (if (normal.measuredFieldNormal != null) 4 else 0) or (if (normal.measuredFieldCompletion != null) 8 else 0) or
            (if (normal.returnedClosureCompletion != null) 16 else 0) or (if (normal.returnedValueClosure != null) 32 else 0))
        normal.returnedClosure?.let(::term)
        normal.measuredFieldNormal?.let(::term)
        normal.measuredFieldCompletion?.let(::term)
        normal.returnedClosureCompletion?.let(::term)
        normal.returnedValueClosure?.let(::term)
    }
    optional(proofs.dataAccess, ::term)
    values(proofs.postconditions, ::term)
    if (pure) optional(proofs.purity, ::term)
    optional(proofs.publicObservation) { observation ->
        term(observation.computation)
        term(observation.proof)
    }
    require(!terminating || proofs.termination != null) { "effect replay needs evidence for #terminating" }
    require(proofs.termination != null || proofs.completionPoints.isEmpty()) { "completion points need their worker proof" }
    optional(proofs.termination) { completion ->
        term(completion)
        values(proofs.completionPoints, ::term)
    }
}

private fun ReplayReader.effectProofs(candidate: DeclarationCandidate.EffectProgram): EffectProofs {
    val proof = effectWorkerProofs(candidate.sir.pure, candidate.terminating)
    var index = 0
    val literals = values {
        val worker = candidate.literalWorkers.getOrNull(index++) ?: throw IOException("wrong literal worker proof count")
        effectWorkerProofs(pure = false, terminating = worker.terminating)
    }
    format(literals.size == candidate.literalWorkers.size, "wrong literal worker proof count")
    return if (literals.isEmpty()) proof else EffectProofs(proof.normalExits, proof.dataAccess, proof.postconditions,
        proof.purity, proof.publicObservation, proof.termination, proof.completionPoints, literals)
}

private fun ReplayReader.effectWorkerProofs(pure: Boolean, terminating: Boolean): EffectProofs {
    val normal = optional {
        val proof = term()
        val flags = readUnsignedByte()
        format(flags in 0..63, "invalid normal exit guarantees")
        EffectNormalProof(proof, flags and 1 != 0, if (flags and 2 != 0) term() else null, if (flags and 4 != 0) term() else null,
            if (flags and 8 != 0) term() else null, if (flags and 16 != 0) term() else null, if (flags and 32 != 0) term() else null)
    }
    val access = optional(::term)
    val posts = values(::term)
    val purity = if (pure) optional(::term) else null
    val publicObservation = optional { EffectObservationProof(term(), term()) }
    val completion = optional { term() to values(::term) }
    format(!terminating || completion != null, "effect replay needs evidence for #terminating")
    return EffectProofs(normal, access, posts, purity, publicObservation, completion?.first, completion?.second.orEmpty())
}

private enum class CandidateTag {
    DEFINITION, THEOREM, INDUCTIVE, PROGRAM, NOMINAL_CLASS, EFFECT_PROGRAM,
    INDEXED_EFFECT_ACCESS, RANGED_EFFECT_ACCESS,
    PURE_EFFECT_PROGRAM, PARTIAL_LOOP_EFFECT_PROGRAM,
    TERMINATING_EFFECT_PROGRAM, QUOTIENT, PROGRAM_VALUE, NOMINAL_REFERENCE_PROTOCOL,
    MUTUAL_INDUCTIVES, CONTRACTED_LITERALS, BOUNDED_LITERALS, OBSERVED_CLASS, RULE_GROUP, CONTEXT_THEOREM,
}

private val effectBodyTags = setOf(CandidateTag.EFFECT_PROGRAM, CandidateTag.INDEXED_EFFECT_ACCESS,
    CandidateTag.RANGED_EFFECT_ACCESS)
private val effectWorkerTags = effectBodyTags + setOf(CandidateTag.PURE_EFFECT_PROGRAM, CandidateTag.PARTIAL_LOOP_EFFECT_PROGRAM)
private val effectProgramTags = effectWorkerTags + CandidateTag.TERMINATING_EFFECT_PROGRAM
private val effectCandidateTags = effectProgramTags + setOf(CandidateTag.CONTRACTED_LITERALS, CandidateTag.BOUNDED_LITERALS)

private fun ReplayWriter.nominalRecipe(recipe: NominalClassRecipe) {
    values(recipe.universeParameters, ::writeInt)
    values(recipe.typeParameters) { parameter ->
        writeString(parameter.nameHint)
        term(parameter.type)
    }
    writeBoolean(recipe.open)
    values(recipe.parameters) { (spelling, type, storage, privateToOwner) ->
        writeString(spelling)
        term(type)
        writeByte(storage.ordinal)
        writeBoolean(privateToOwner)
    }
    optional(recipe.parent) { parent ->
        term(parent.type)
        values(parent.arguments, ::term)
    }
    recipe.referenceProtocol?.let(::referenceProtocol)
    if (recipe.observations.isNotEmpty()) observations(recipe.observations)
}

internal fun ReplayWriter.observations(properties: List<NominalObservation>) = values(properties) {
    writeString(it.spelling)
    // The two original flag bytes continue to encode ordinary logical properties.
    writeByte((if (it.privateToOwner) 1 else 0) + (if (it.invariant) 2 else 0))
    values(it.inputs, ::writeInt)
    values(it.snapshots) { path ->
        writeInt(path.index)
        values(path.projections, ::name)
    }
    term(it.type)
    term(it.body)
}

internal fun ReplayReader.observations(): List<NominalObservation> = values {
    val name = readRequiredString()
    val flags = readUnsignedByte().also { require(it in 0..3) }
    val inputs = values(::index)
    val snapshots = values { SirHeapReceiver.Parameter(index(), values(::name)) }
    NominalObservation(name, flags and 1 != 0, inputs, term(), term(), invariant = flags and 2 != 0, snapshots = snapshots)
}

private fun ReplayReader.nominalRecipe(tag: CandidateTag): NominalClassRecipe {
    val universes = values(::index)
    val binders = values { CoreBinding(readString(), term()) }
    val open = flag()
    val parameters = values {
        NominalParameter(readRequiredString(), term(), readTag(NominalStorage.entries), flag())
    }
    val parent = optional { NominalParent(term(), values(::term)) }
    val protocol = if (tag == CandidateTag.NOMINAL_REFERENCE_PROTOCOL) referenceProtocol() else null
    val properties = if (tag == CandidateTag.OBSERVED_CLASS) observations().also { require(it.isNotEmpty()) } else emptyList()
    return NominalClassRecipe(parameters, open, parent, binders, universes, protocol, properties)
}

internal fun ReplayWriter.referenceProtocol(protocol: ReferenceProtocol) = values(protocol.members) {
    writeString(it.spelling)
    term(it.type)
}

internal fun ReplayReader.referenceProtocol(): ReferenceProtocol =
    ReferenceProtocol(values { ReferenceProtocolMember(readRequiredString(), term()) })

private fun ReplayWriter.candidate(value: DeclarationCandidate, proofs: MutableList<LymTerm>?) {
    writeBoolean(value.exported)
    when (value) {
        is DeclarationCandidate.Definition -> {
            writeByte(CandidateTag.DEFINITION.ordinal)
            declaration(value.declaration)
            writeBoolean(value.exportEquation)
            writeBoolean(value.typeAlias)
            optional(value.callSignature, ::callableSignature)
        }
        is DeclarationCandidate.Theorem -> {
            writeByte(if (value.callSignature == null) CandidateTag.THEOREM.ordinal else CandidateTag.CONTEXT_THEOREM.ordinal)
            declaration(value.declaration, proofs)
            value.callSignature?.let(::callableSignature)
        }
        is DeclarationCandidate.RuleGroup -> {
            writeByte(CandidateTag.RULE_GROUP.ordinal)
            name(value.name)
            values(value.members, ::name)
        }
        is DeclarationCandidate.Quotient -> {
            writeByte(CandidateTag.QUOTIENT.ordinal)
            declaration(value.declaration)
        }
        is DeclarationCandidate.Inductive -> {
            writeByte(CandidateTag.INDUCTIVE.ordinal)
            inductiveCandidate(value)
        }
        is DeclarationCandidate.MutualInductives -> {
            writeByte(CandidateTag.MUTUAL_INDUCTIVES.ordinal)
            values(value.families) {
                writeBoolean(it.exported)
                inductiveCandidate(it)
            }
        }
        is DeclarationCandidate.NominalClass -> {
            val tag = when {
                value.recipe.observations.isNotEmpty() -> CandidateTag.OBSERVED_CLASS
                value.recipe.referenceProtocol != null -> CandidateTag.NOMINAL_REFERENCE_PROTOCOL
                else -> CandidateTag.NOMINAL_CLASS
            }
            writeByte(tag.ordinal)
            name(value.name)
            nominalRecipe(value.recipe)
            values(value.members) { member ->
                name(member.name)
                writeByte(member.kind.ordinal)
                candidate(member.program, proofs)
            }
        }
        is DeclarationCandidate.EffectProgram -> effectCandidate(value)
        is DeclarationCandidate.Program -> {
            val tag = if (value.sir.callSignature.isValue) CandidateTag.PROGRAM_VALUE else CandidateTag.PROGRAM
            writeByte(tag.ordinal)
            declaration(value.definition)
            sirFunction(value.sir)
            optional(value.certificate) { declaration(it, proofs) }
            span(value.postconditionSpan)
            writeBoolean(value.exportEquation)
            writeString(value.intrinsic)
            optional(value.decision) { claim ->
                name(claim.proposition)
                span(claim.span)
            }
        }
    }
}

private fun ReplayWriter.effectCandidate(value: DeclarationCandidate.EffectProgram) {
    val paths = value.access?.let { it.reads.orEmpty() + it.modifies.orEmpty() }.orEmpty()
    val tag = when {
        paths.any { it.selector is SirAccessSelector.Range } -> CandidateTag.RANGED_EFFECT_ACCESS
        paths.any { it.selector != null } -> CandidateTag.INDEXED_EFFECT_ACCESS
        else -> CandidateTag.EFFECT_PROGRAM
    }
    val bounded = value.literalWorkers.any { it.access != null || it.terminating }
    val contracts = bounded || value.literalWorkers.any { it.postconditions.isNotEmpty() }
    if (bounded) writeByte(CandidateTag.BOUNDED_LITERALS.ordinal)
    else if (contracts) writeByte(CandidateTag.CONTRACTED_LITERALS.ordinal)
    if (value.terminating) writeByte(CandidateTag.TERMINATING_EFFECT_PROGRAM.ordinal)
    if (value.loopWorkers.isNotEmpty()) writeByte(CandidateTag.PARTIAL_LOOP_EFFECT_PROGRAM.ordinal)
    if (value.sir.pure) writeByte(CandidateTag.PURE_EFFECT_PROGRAM.ordinal)
    writeByte(tag.ordinal)
    declaration(value.definition)
    optional(value.sir.errorType, ::term)
    optional(value.sir.coreErrorType, ::term)
    writeBoolean(value.noThrow)
    optional(value.access) { declaredAccess(it, tag) }
    values(value.postconditions, ::effectPost)
    sirEffectFunction(value.sir)
    if (value.loopWorkers.isNotEmpty()) values(value.loopWorkers) { worker ->
        writeInt(worker.ordinal)
        term(worker.iteration)
    }
    values(value.literalWorkers) { worker ->
        declaration(worker.definition)
        optional(worker.sir.errorType, ::term)
        sirEffectFunction(worker.sir)
        if (contracts) values(worker.postconditions, ::effectPost)
        if (bounded) {
            optional(worker.access) { interfaceAccess(it) }
            writeBoolean(worker.terminating)
        }
        values(worker.loopWorkers) { local ->
            writeInt(local.ordinal)
            term(local.iteration)
        }
    }
}

private fun ReplayWriter.inductiveCandidate(value: DeclarationCandidate.Inductive) {
    inductive(value.inductive)
    values(value.hiddenMembers, ::name)
    values(value.ghostParameters.entries) { (constructor, positions) ->
        name(constructor)
        values(positions, ::writeInt)
    }
}

private fun ReplayReader.inductiveCandidate(exported: Boolean): DeclarationCandidate.Inductive {
    val family = inductive()
    val hidden = uniqueSet(values(::name))
    val entries = values { name() to uniqueSet(values(::index)) }
    val ghosts = entries.toMap()
    format(ghosts.size == entries.size, "duplicate constructor in module replay")
    return DeclarationCandidate.Inductive(family, exported, hidden, ghosts)
}

private fun ReplayReader.candidate(proofs: ((LName) -> LymTerm?)?): DeclarationCandidate {
    val exported = flag()
    return when (val tag = readTag(CandidateTag.entries)) {
        CandidateTag.DEFINITION -> {
            val declaration = declaration()
            val equation = flag()
            val alias = flag()
            val signature = optional(::callableSignature)
            DeclarationCandidate.Definition(declaration, exported, equation, alias, signature)
        }
        CandidateTag.THEOREM -> DeclarationCandidate.Theorem(declaration(proofs), exported)
        CandidateTag.CONTEXT_THEOREM -> DeclarationCandidate.Theorem(declaration(proofs), exported, callableSignature())
        CandidateTag.RULE_GROUP -> DeclarationCandidate.RuleGroup(name(), values(::name), exported)
        CandidateTag.QUOTIENT -> DeclarationCandidate.Quotient(declaration(), exported)
        CandidateTag.INDUCTIVE -> inductiveCandidate(exported)
        CandidateTag.MUTUAL_INDUCTIVES -> {
            val families = values { inductiveCandidate(flag()) }
            format(families.size > 1 && families.first().exported == exported, "invalid mutual inductive group in module replay")
            DeclarationCandidate.MutualInductives(families)
        }
        CandidateTag.NOMINAL_CLASS, CandidateTag.NOMINAL_REFERENCE_PROTOCOL, CandidateTag.OBSERVED_CLASS -> {
            val owner = name()
            val recipe = nominalRecipe(tag)
            val members = values {
                val name = name()
                val kind = readTag(NominalMemberKind.entries)
                val memberExported = flag()
                val memberTag = readTag(CandidateTag.entries)
                val program = when {
                    memberTag in effectCandidateTags -> effectCandidate(memberExported, memberTag)
                    memberTag == CandidateTag.PROGRAM -> programCandidate(memberExported, proofs)
                    else -> throw IOException("expected a nominal member program")
                }
                NominalMemberCandidate(name, kind, program)
            }
            DeclarationCandidate.NominalClass(owner, recipe, exported, members)
        }
        CandidateTag.EFFECT_PROGRAM, CandidateTag.INDEXED_EFFECT_ACCESS, CandidateTag.RANGED_EFFECT_ACCESS,
        CandidateTag.PURE_EFFECT_PROGRAM, CandidateTag.PARTIAL_LOOP_EFFECT_PROGRAM,
        CandidateTag.TERMINATING_EFFECT_PROGRAM, CandidateTag.CONTRACTED_LITERALS, CandidateTag.BOUNDED_LITERALS ->
            effectCandidate(exported, tag)
        CandidateTag.PROGRAM -> programCandidate(exported, proofs)
        CandidateTag.PROGRAM_VALUE -> programCandidate(exported, proofs, isValue = true)
    }
}

private fun ReplayReader.programCandidate(
    exported: Boolean, proofs: ((LName) -> LymTerm?)?, isValue: Boolean = false,
) = DeclarationCandidate.Program(
    definition = declaration(),
    sir = sirFunction(isValue),
    certificate = optional { declaration(proofs) },
    postconditionSpan = span(),
    exported = exported,
    exportEquation = flag(),
    intrinsic = readString(),
    decision = optional { DecisionClaim(name(), span()) },
)

private fun ReplayReader.effectCandidate(exported: Boolean, encoding: CandidateTag): DeclarationCandidate.EffectProgram {
    val bounded = encoding == CandidateTag.BOUNDED_LITERALS
    val contracts = bounded || encoding == CandidateTag.CONTRACTED_LITERALS
    val outer = if (contracts) readTag(CandidateTag.entries).also {
        format(it in effectProgramTags, "expected effect program with contracted literals")
    } else encoding
    val terminating = outer == CandidateTag.TERMINATING_EFFECT_PROGRAM
    val workerEncoding = if (terminating) readTag(CandidateTag.entries).also {
        format(it in effectWorkerTags, "expected an effect worker inside a termination declaration")
    } else outer
    val hasLoopWorkers = workerEncoding == CandidateTag.PARTIAL_LOOP_EFFECT_PROGRAM
    val bodyEncoding = if (hasLoopWorkers) readTag(CandidateTag.entries).also {
        format(it in effectBodyTags || it == CandidateTag.PURE_EFFECT_PROGRAM, "expected an effect body inside a partial loop declaration")
    } else workerEncoding
    val pure = bodyEncoding == CandidateTag.PURE_EFFECT_PROGRAM
    val tag = if (pure) readTag(CandidateTag.entries).also {
        format(it in effectBodyTags, "expected an effect body inside a purity declaration")
    } else bodyEncoding
    val definition = declaration()
    val carrier = optional(::term)
    val coreCarrier = optional(::term)
    val noThrow = flag()
    val access = optional { declaredAccess(tag) }
    val postconditions = values(::effectPost)
    val sir = sirEffectFunction(carrier, coreCarrier, pure)
    val loopWorkers = if (hasLoopWorkers) values { PartialLoopWorkerCandidate(index(), term()) }.also { workers ->
        format(workers.isNotEmpty(), "partial loop declaration has no worker bodies")
        format(workers.map { it.ordinal }.toSet().size == workers.size, "duplicate partial loop worker ordinal in module replay")
    } else emptyList()
    val literals = values {
        val definition = declaration()
        val worker = sirEffectFunction(optional(::term), null, pure = false)
        val posts = if (contracts) values(::effectPost) else emptyList()
        val bounds = if (bounded) optional { interfaceAccess() } else null
        val total = bounded && flag()
        val loops = values { PartialLoopWorkerCandidate(index(), term()) }
        EffectLiteralWorkerCandidate(worker, definition, loops, posts, bounds, total)
    }
    if (bounded) format(literals.any { it.access != null || it.terminating }, "missing literal bounds")
    else format(!contracts || literals.any { it.postconditions.isNotEmpty() }, "missing literal postconditions")
    return DeclarationCandidate.EffectProgram(sir, definition, exported, noThrow = noThrow,
        access = access, postconditions = postconditions, loopWorkers = loopWorkers, terminating = terminating,
        literalWorkers = literals)
}

private fun ReplayWriter.declaredAccess(access: SirDeclaredAccess, tag: CandidateTag) {
    fun path(path: SirAccessPath) {
        writeInt(path.parameter)
        values(path.root.projections, ::name)
        values(path.fields, ::nominalField)
        optional(path.selection) { values(it, ::name) }
        if (tag == CandidateTag.INDEXED_EFFECT_ACCESS) {
            optional((path.selector as? SirAccessSelector.Index)?.parameter, ::writeInt)
        }
        if (tag == CandidateTag.RANGED_EFFECT_ACCESS) optional(path.selector) { selector ->
            writeBoolean(selector is SirAccessSelector.Range)
            when (selector) {
                is SirAccessSelector.Index -> writeInt(selector.parameter)
                is SirAccessSelector.Range -> {
                    accessBound(selector.lower)
                    accessBound(selector.upper)
                }
            }
        }
    }
    // Tags 0 and 1 retain the original optional read bound. The extended
    // form adds protected positions before the two independent bounds.
    if (access.noEscape.isNotEmpty()) {
        writeByte(2)
        values(access.noEscape, ::writeInt)
    }
    optional(access.reads) { values(it, ::path) }
    optional(access.modifies) { values(it, ::path) }
}

private fun ReplayReader.declaredAccess(tag: CandidateTag): SirDeclaredAccess {
    fun path(): SirAccessPath {
        val parameter = index()
        val projections = values(::name)
        val fields = values(::nominalField)
        val selected = optional { values(::name) }
        format(fields.isNotEmpty() || selected == null, "a frozen record selection needs a field")
        val selector = when (tag) {
            CandidateTag.INDEXED_EFFECT_ACCESS -> optional { SirAccessSelector.Index(index()) }
            CandidateTag.RANGED_EFFECT_ACCESS -> optional {
                if (flag()) SirAccessSelector.Range(accessBound(), accessBound()) else SirAccessSelector.Index(index())
            }
            else -> null
        }
        return SirAccessPath(parameter, fields, selector, projections, selected)
    }
    val prefix = readUnsignedByte()
    val protected = if (prefix == 2) values(::index).also {
        format(it.isNotEmpty() && it == it.distinct().sorted(), "invalid #noescape parameter list")
    } else emptyList()
    val reads = when (prefix) {
        0 -> null
        1 -> values(::path)
        2 -> optional { values(::path) }
        else -> throw IOException("invalid access declaration")
    }
    return SirDeclaredAccess(reads, optional { values(::path) }, protected)
}

private fun ReplayWriter.accessBound(bound: SirAccessBound) {
    writeBoolean(bound is SirAccessBound.Parameter)
    when (bound) {
        is SirAccessBound.Parameter -> writeInt(bound.position)
        is SirAccessBound.Constant -> term(CorePrelude.natLiteral(bound.value))
    }
}

private fun ReplayReader.accessBound(): SirAccessBound {
    if (flag()) return SirAccessBound.Parameter(index())
    val literal = (term() as? LymTerm.Literal)?.value as? CoreLiteral.NatValue
    format(literal != null, "an array range bound must be a natural literal or an entry parameter")
    return SirAccessBound.Constant(checkNotNull(literal).value)
}

private fun ReplayWriter.accessPlace(place: ParameterField) {
    writeInt(place.parameter)
    nominalField(place.field)
}

private fun ReplayReader.accessPlace() = ParameterField(index(), nominalField())

internal fun ReplayWriter.interfaceAccess(access: SirDeclaredAccess) = declaredAccess(access, CandidateTag.RANGED_EFFECT_ACCESS)
internal fun ReplayReader.interfaceAccess(): SirDeclaredAccess = declaredAccess(CandidateTag.RANGED_EFFECT_ACCESS)

private enum class EffectPostTag { FIELD, VALUE, HEAP, RAISED }

private const val resultHeapReceiver = -1
private const val observedHeapReceiver = -2
private enum class HeapProjectionTag { FIELD, INDEXED_CONTENTS }

internal fun ReplayWriter.heapProjection(projection: SirHeapProjection) {
    when (projection) {
        is SirHeapProjection.Field -> {
            writeByte(HeapProjectionTag.FIELD.ordinal)
            nominalField(projection.field)
        }
        SirHeapProjection.IndexedContents -> writeByte(HeapProjectionTag.INDEXED_CONTENTS.ordinal)
    }
}

internal fun ReplayReader.heapProjection(): SirHeapProjection = when (readTag(HeapProjectionTag.entries)) {
    HeapProjectionTag.FIELD -> SirHeapProjection.Field(nominalField())
    HeapProjectionTag.INDEXED_CONTENTS -> SirHeapProjection.IndexedContents
}

internal fun ReplayWriter.entryPath(parameter: Int, projection: SirHeapProjection) {
    writeInt(parameter)
    heapProjection(projection)
}

internal fun ReplayReader.entryPath(): EffectEntryPath = EffectEntryPath(index(), heapProjection())

internal fun ReplayWriter.entryObservation(observation: EffectEntryObservation) {
    entryPath(observation.parameter, observation.projection)
    term(observation.type)
    term(LymTerm.Sort(observation.sort))
}

internal fun ReplayReader.entryObservation(): EffectEntryObservation {
    val path = entryPath()
    val type = term()
    val sort = term() as? LymTerm.Sort
    format(sort != null, "invalid entry observation sort")
    return EffectEntryObservation(path.parameter, path.projection, type, checkNotNull(sort).level)
}

internal fun ReplayWriter.effectPost(post: SirEffectPost) {
    when (post) {
        is SirFieldPost -> {
            writeByte(EffectPostTag.FIELD.ordinal)
            accessPlace(post.field)
            writeByte(post.kind.ordinal)
        }
        is SirValuePost -> {
            writeByte(EffectPostTag.VALUE.ordinal)
            term(post.proposition)
        }
        is SirHeapPost -> {
            writeByte((if (post.exit == SirPostExit.RAISED) EffectPostTag.RAISED else EffectPostTag.HEAP).ordinal)
            values(post.observations) { observation ->
                writeByte(observation.phase.ordinal)
                writeInt(when (val receiver = observation.receiver) {
                    is SirHeapReceiver.Parameter -> receiver.index
                    is SirHeapReceiver.Observed -> observedHeapReceiver
                    SirHeapReceiver.Result -> resultHeapReceiver
                })
                val receiver = observation.receiver
                if (receiver is SirHeapReceiver.Observed) writeInt(receiver.path.index)
                if (receiver != SirHeapReceiver.Result) values(receiver.projections, ::name)
                heapProjection(observation.projection)
            }
            term(post.proposition)
        }
    }
}

internal fun ReplayReader.effectPost(): SirEffectPost = when (val tag = readTag(EffectPostTag.entries)) {
    EffectPostTag.FIELD -> SirFieldPost(accessPlace(), readTag(SirFieldPostKind.entries))
    EffectPostTag.VALUE -> SirValuePost(term())
    EffectPostTag.HEAP, EffectPostTag.RAISED -> {
        val observations = values {
            val phase = readTag(SirHeapPhase.entries)
            val position = readInt()
            format(position >= observedHeapReceiver, "invalid heap observation receiver")
            val receiver = when (position) {
                resultHeapReceiver -> SirHeapReceiver.Result
                observedHeapReceiver -> SirHeapReceiver.Observed(SirHeapReceiver.Parameter(index(), values(::name)))
                else -> SirHeapReceiver.Parameter(position, values(::name))
            }
            SirHeapObservation(phase, receiver, heapProjection())
        }
        SirHeapPost(observations, term(), if (tag == EffectPostTag.RAISED) SirPostExit.RAISED else SirPostExit.RETURNED)
    }
}

private fun ReplayWriter.declaration(value: UncheckedDeclaration, proofs: MutableList<LymTerm>? = null) {
    name(value.name)
    term(value.type)
    if (proofs == null) optional(value.value, ::term) else {
        proofs.add(checkNotNull(value.value) { "missing theorem evidence for '${value.name}'" })
    }
    writeByte(value.transparency.ordinal)
    writeBoolean(value.trusted)
    values(value.universeParameters, ::writeInt)
}

private fun ReplayReader.declaration(proofs: ((LName) -> LymTerm?)? = null): UncheckedDeclaration {
    val name = name()
    val type = term()
    val body = if (proofs == null) optional(::term) else proofs(name)
    return UncheckedDeclaration(name, type, body, readTag(CoreTransparency.entries), flag(), values(::index))
}

internal fun ReplayWriter.inductive(value: UncheckedInductive) {
    name(value.name)
    term(value.type)
    values(value.constructors) { constructor ->
        name(constructor.name)
        term(constructor.type)
    }
    values(value.universeParameters, ::writeInt)
    writeInt(value.parameterCount)
    optional(value as? UncheckedRecordClass) { record -> values(record.fieldNames, ::writeString) }
}

internal fun ReplayReader.inductive(): UncheckedInductive {
    val name = name()
    val type = term()
    val constructors = values { UncheckedConstructor(name(), term()) }
    val universes = values(::index)
    val parameters = index()
    val fields = optional { values(::readRequiredString) }
    return if (fields == null) UncheckedInductive(name, type, constructors, universes, parameters)
    else UncheckedRecordClass(name, type, constructors, fields, universes, parameters)
}

private fun ReplayWriter.span(span: SourceSpan) {
    sourcePath(span.sourcePath)
    for (point in listOf(span.start, span.end)) {
        writeInt(point.offset)
        writeInt(point.line)
        writeInt(point.column)
    }
}

private fun ReplayReader.span(): SourceSpan {
    val path = readString()
    fun location() = SourceLocation(index(), index(), index(), path)
    return SourceSpan(location(), location())
}

private fun <T> uniqueSet(values: List<T>): Set<T> = values.toSet().also {
    format(values.size == it.size, "duplicate module replay entry")
}

/** Preserve the three existing phase tags when adding a program value to an interface. */
private enum class CallableTag(val phase: CallPhase) {
    LOGIC_ONLY(CallPhase.LOGIC_ONLY), PROGRAM(CallPhase.PROGRAM), EFFECTFUL(CallPhase.EFFECTFUL), PROGRAM_VALUE(CallPhase.PROGRAM),
}

internal class ReplayWriter(metadata: BoundedBytes, private val includeSourcePaths: Boolean = true) : DataOutputStream(metadata) {
    val roots = ArrayList<LymTerm>()

    fun name(value: LName) = writeString(value.value)

    fun sourcePath(path: String?) = writeString(if (includeSourcePaths) path else null)

    // Number occurrences in metadata order. CoreTermCodec shares the nodes themselves.
    // Sharing roots here by object identity would change indices on re-encoding.
    fun term(value: LymTerm) {
        writeInt(roots.size)
        roots.add(value)
    }

    fun requirements(values: List<CallRequirement>) = values(values, ::requirement)

    /** Keep the existing 0/1 encoding when there are no explicit ghost operands. */
    fun effectParameterFlags(certifiedResult: Boolean, ghosts: List<Int>) {
        writeByte((if (certifiedResult) 1 else 0) + (if (ghosts.isEmpty()) 0 else 2))
        if (ghosts.isNotEmpty()) values(ghosts, ::writeInt)
    }

    fun callableSignature(signature: CallableSignature) {
        val tag = if (signature.isValue) CallableTag.PROGRAM_VALUE else when (signature.phase) {
            CallPhase.LOGIC_ONLY -> CallableTag.LOGIC_ONLY
            CallPhase.PROGRAM -> CallableTag.PROGRAM
            CallPhase.EFFECTFUL -> CallableTag.EFFECTFUL
        }
        writeByte(tag.ordinal)
        writeInt(signature.genericParameterCount)
        writeInt(signature.explicitParameterCount)
        requirements(signature.requirements)
        values(signature.contextParameters, ::writeInt)
        values(signature.ghostParameters, ::writeInt)
        writeObservedFields(signature.tacticReferenceParameters != null, signature.observedFields)
        signature.tacticReferenceParameters?.let { values(it, ::writeInt) }
    }

    fun requirement(requirement: CallRequirement) {
        writeString(requirement.name)
        writeBoolean(requirement.isStatic)
        optional(requirement.runtime, ::runtimeRequirement)
    }

    private fun runtimeRequirement(requirement: RuntimeRequirement) {
        writeString(requirement.decision)
        values(requirement.decisionArguments, ::runtimeDecisionArgument)
        writeString(requirement.failure.owner)
        values(requirement.failure.arguments) { argument ->
            when (argument) {
                is RuntimeRequirementArgument.Parameter -> {
                    writeByte(RuntimeRequirementArgumentTag.PARAMETER.ordinal)
                    writeInt(argument.position)
                }
                is RuntimeRequirementArgument.Literal -> {
                    writeByte(RuntimeRequirementArgumentTag.LITERAL.ordinal)
                    term(argument.term)
                }
                is RuntimeRequirementArgument.SourceText -> {
                    writeByte(RuntimeRequirementArgumentTag.SOURCE_TEXT.ordinal)
                    writeString(argument.value)
                }
            }
        }
        values(requirement.decisionUniverses) { term(LymTerm.Sort(it)) }
        values(requirement.decisionStaticArguments, ::term)
    }

    private fun runtimeDecisionArgument(argument: RuntimeDecisionArgument) {
        when (argument) {
            is RuntimeDecisionArgument.Parameter -> {
                format(argument.position >= 0, "invalid runtime decision argument position")
                if (argument.projections.isEmpty()) {
                    writeInt(argument.position)
                } else {
                    writeInt(projectedDecisionArgument)
                    writeInt(argument.position)
                    values(argument.projections, ::name)
                }
            }
            is RuntimeDecisionArgument.Observation -> {
                format(argument.position >= 0, "invalid runtime decision observation position")
                writeInt(observedDecisionArgument)
                writeInt(argument.position)
                values(argument.projections, ::name)
            }
            is RuntimeDecisionArgument.Literal -> {
                writeInt(literalDecisionArgument)
                term(argument.term)
            }
        }
    }

    inline fun <T> values(values: Collection<T>, write: (T) -> Unit) {
        format(values.size <= maxReplayItems, "module replay list exceeds the entry limit")
        writeInt(values.size)
        values.forEach(write)
    }

    inline fun <T : Any> optional(value: T?, write: (T) -> Unit) {
        writeBoolean(value != null)
        if (value != null) write(value)
    }
}

internal class ReplayReader(metadata: DataInputStream, private val roots: List<LymTerm>) : DataInputStream(metadata) {
    fun index(): Int = readCount(Int.MAX_VALUE)
    fun name() = LName(readRequiredString())
    fun term(): LymTerm = roots[readCount(roots.lastIndex)]
    fun flag(): Boolean = when (readUnsignedByte()) {
        0 -> false
        1 -> true
        else -> throw IOException("invalid module replay flag")
    }

    fun requirements(): List<CallRequirement> = values(::requirement)

    fun effectParameterFlags(): Pair<Boolean, List<Int>> {
        val flags = readUnsignedByte()
        format(flags in 0..3, "invalid effect signature flags")
        val ghosts = if (flags and 2 == 0) emptyList() else values(::index).also {
            format(it.isNotEmpty(), "empty effect ghost parameter list")
        }
        return (flags and 1 != 0) to ghosts
    }

    fun callableSignature(): CallableSignature {
        val tag = readTag(CallableTag.entries)
        val generics = index()
        val explicit = index()
        val required = requirements()
        val contexts = values(::index)
        val ghosts = values(::index)
        val (tactic, fields) = readObservedFields()
        return CallableSignature(tag.phase, generics, explicit, required, contexts, ghosts,
            tacticReferenceParameters = if (tactic) values(::index) else null, observedFields = fields, isValue = tag == CallableTag.PROGRAM_VALUE)
    }

    fun requirement(): CallRequirement = CallRequirement(readString(), flag(), optional(::runtimeRequirement))

    private fun runtimeRequirement(): RuntimeRequirement {
        val decision = readRequiredString()
        val decisionArguments = values(::runtimeDecisionArgument)
        val owner = readRequiredString()
        val arguments = values {
            when (readTag(RuntimeRequirementArgumentTag.entries)) {
                RuntimeRequirementArgumentTag.PARAMETER -> RuntimeRequirementArgument.Parameter(index())
                RuntimeRequirementArgumentTag.LITERAL -> RuntimeRequirementArgument.Literal(term())
                RuntimeRequirementArgumentTag.SOURCE_TEXT -> RuntimeRequirementArgument.SourceText(
                    readString() ?: throw IOException("missing runtime failure text"))
            }
        }
        val universes = values {
            (term() as? LymTerm.Sort)?.level ?: throw IOException("invalid runtime decision universe")
        }
        val staticArguments = values(::term)
        return RuntimeRequirement(decision, decisionArguments, RuntimeRequirementFailure(owner, arguments), universes, staticArguments)
    }

    private fun runtimeDecisionArgument(): RuntimeDecisionArgument = when (val position = readInt()) {
        projectedDecisionArgument -> {
            val root = index()
            val projections = values(::name)
            format(projections.isNotEmpty(), "runtime decision projection chain is empty")
            RuntimeDecisionArgument.Parameter(root, projections)
        }
        literalDecisionArgument -> RuntimeDecisionArgument.Literal(term())
        observedDecisionArgument -> RuntimeDecisionArgument.Observation(index(), values(::name))
        else -> {
            format(position >= 0, "invalid runtime decision argument position")
            RuntimeDecisionArgument.Parameter(position)
        }
    }

    inline fun <T> values(read: () -> T): List<T> = List(readCount(minOf(maxReplayItems, available()))) { read() }
    inline fun <T> optional(read: () -> T): T? = if (flag()) read() else null
}

private enum class RuntimeRequirementArgumentTag { PARAMETER, LITERAL, SOURCE_TEXT }

// Source telescope slots are nonnegative in every format.
private const val projectedDecisionArgument = -1
private const val literalDecisionArgument = -2
private const val observedDecisionArgument = -3
private const val maxReplayItems = 1_000_000
