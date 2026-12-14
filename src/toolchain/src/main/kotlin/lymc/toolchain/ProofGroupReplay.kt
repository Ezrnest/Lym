package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import lymc.artifact.ArtifactIdentity
import lymc.artifact.BoundedBytes
import lymc.artifact.CoreInterfaceCodec
import lymc.artifact.CoreTermCodec
import lymc.artifact.CoreTermLimits
import lymc.artifact.format
import lymc.artifact.readCount
import lymc.artifact.readRequiredString
import lymc.artifact.writeString
import lymc.core.LDeclarationOrigin
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.UncheckedDeclaration
import lymc.core.termDependencies
import lymc.core.trustedAxiomsOf
import lymc.elab.DeclarationCandidate
import lymc.elab.SourceElaborator
import lymc.elab.usesEffectWorker
import lymc.frontend.SourceFile
import lymc.frontend.ast.Decl
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Program
import lymc.frontend.ast.ProofDecl
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.TopValDecl
import lymc.frontend.ast.TypeAliasDecl
import lymc.frontend.ast.TypeAst
import lymc.installation.CheckedModule
import lymc.installation.InstallationTransaction

/** Checked proof inputs for one source declaration. Effects always re-elaborate before trying the saved proofs. */
internal data class ProofGroupReplay(
    val source: ArtifactIdentity,
    val step: ModuleReplayStep,
    val lexical: ProofGroupDependencies? = null,
) {
    init {
        require((step.candidate is DeclarationCandidate.EffectProgram) == (lexical == null))
    }
}

internal data class ProofGroupDependencies(val queries: ProofGroupQueries, val reads: ArtifactIdentity)

internal data class ProofGroupQueries(
    val lookups: List<String>,
    val equations: List<LName>,
    val visibility: List<LName>,
)

/** Use the authored declaration and its file's lexical setup independently of its schedule position. */
internal fun Program.proofGroupSources(source: SourceFile): Map<Int, ArtifactIdentity> {
    val candidates = declarations.withIndex().filter { it.value.supportsProofGroupReplay() }
    if (candidates.isEmpty()) return emptyMap()
    val scope = ArtifactIdentity.build("v0.43 theorem source scope") {
        text(source.path)
        optionalText(packageName)
        flag(isTrusted)
        count(imports.size)
        for (spec in imports) {
            text(spec.name)
            flag(spec.isPublic)
            optionalText(spec.alias)
        }
        count(universeParameters.size)
        universeParameters.forEach { text(it.name) }
    }
    return candidates.associate { (index, declaration) ->
        val span = declaration.span
        index to ArtifactIdentity.build("v0.43 theorem source declaration") {
            hash(scope)
            text(source.text.substring(span.start.offset, span.end.offset))
        }
    }
}

/** Restrict reuse to scripts whose searches use direct lexical reads and local evidence. */
private fun Decl.supportsProofGroupReplay(): Boolean {
    when (this) {
        is FunDecl -> return usesEffectWorker && mutualGroup == null
        is TopValDecl -> return type?.directLogicalType() != false && value.directLogicalTerm()
        is TypeAliasDecl -> return body.directLogicalType() && typeParams.all { it.bound.directLogicalType() } &&
            params.all { it.type.directLogicalType() && !it.isContext && it.coercionRoles.isEmpty() }
        else -> Unit
    }
    val theorem = this as? ProofDecl ?: return false
    return theorem.proof.statements.all { it.directLogicalStep() } && theorem.proposition.directLogicalTerm() &&
        theorem.typeParams.all { it.bound.directLogicalType() } &&
        theorem.params.all { it.type.directLogicalType() && !it.isContext && it.coercionRoles.isEmpty() }
}

private fun ProofStmt.directLogicalStep(): Boolean {
    if (this !is ProofStmt.Action || body != null || caseBlock != null) return false
    return when (name) {
        "exact" -> args.singleOrNull()?.directLogicalTerm() == true
        "solve", "apply", "assumption", "rewrite", "rewriteBack", "simp", "simpOnly" ->
            args.all { it is Expr.Name && it.directLogicalTerm() }
        else -> !isBuiltin && call.directLogicalTerm()
    }
}

private fun Expr.directLogicalTerm(): Boolean = when (this) {
    is Expr.Name -> resolution == null && '.' !in value
    is Expr.IntLiteral, is Expr.BoolLiteral, is Expr.UnitLiteral -> true
    is Expr.Sort -> true
    is Expr.Binary -> op == "==" && left.directLogicalTerm() && right.directLogicalTerm()
    is Expr.TypeApply -> callee is Expr.Name && callee.directLogicalTerm() && args.all { it.directLogicalType() }
    is Expr.Call -> (callee is Expr.Name || callee is Expr.TypeApply) && callee.directLogicalTerm() &&
        args.all { it.directLogicalTerm() } && using.isEmpty() && gives == null && argumentNames.isEmpty()
    else -> false
}

private fun TypeAst.directLogicalType(): Boolean = when (this) {
    is TypeAst.Name -> resolution == null && parts.size == 1
    is TypeAst.Sort, is TypeAst.Literal -> true
    is TypeAst.App -> callee.directLogicalType() && argumentNames.isEmpty() && args.all { it.directLogicalType() }
    is TypeAst.Equality -> left.directLogicalType() && right.directLogicalType()
    is TypeAst.Pi -> domain.directLogicalType() && codomain.directLogicalType()
    else -> false
}

/** The checked implementation for one entry includes the private definitions it can execute.
 * Hash that section once per request, independently of other entries from the same publication.
 */
internal class ProofGroupInputs(val prelude: CheckedModule, libraries: Collection<PublishedLogicLibrary>) {
    private val implementations by lazy(LazyThreadSafetyMode.NONE) {
        libraries.distinct().flatMap { it.contents.modules.values }
            .flatMap { it.surface?.tacticImplementations.orEmpty().entries }
            .groupBy({ it.key }, { it.value })
    }
    private val identities = mutableMapOf<LName, ArtifactIdentity>()

    fun tactic(name: LName): ArtifactIdentity? = identities.getOrPut(name) {
        val entries = implementations[name]?.singleOrNull() ?: return null
        try {
            ArtifactIdentity.content(CoreInterfaceCodec().encode(entries))
        } catch (_: IOException) {
            return null
        }
    }
}

/** A candidate-selection callback is reusable only when it was a direct lexical lookup. */
internal class ProofGroupReads(
    private val elaborator: SourceElaborator, private val source: ArtifactIdentity,
    private val inputs: ProofGroupInputs,
) {
    private val lookups = linkedSetOf<String>()
    private val equations = linkedSetOf<LName>()
    private val visibility = linkedSetOf<LName>()
    private var complete = true

    fun lookup(spelling: String, choices: List<LName>) {
        val lexical = elaborator.lexicalBindings(spelling).map { it.binding.name }.distinct()
        if (lexical == choices) lookups.add(spelling) else unsupported()
    }

    fun equation(name: LName) { equations.add(name) }
    fun visibility(name: LName) { visibility.add(name) }
    fun unsupported() { complete = false }

    fun finish(transaction: InstallationTransaction, step: ModuleReplayStep): ProofGroupReplay? {
        if (!complete) return null
        val queries = ProofGroupQueries(lookups.toList(), equations.toList(), visibility.toList())
        val reads = queries.readIdentity(transaction, elaborator, step, inputs) ?: return null
        return ProofGroupReplay(source, step, ProofGroupDependencies(queries, reads))
    }
}

internal fun ProofGroupDependencies.matches(
    step: ModuleReplayStep,
    transaction: InstallationTransaction, elaborator: SourceElaborator, inputs: ProofGroupInputs,
): Boolean = reads == queries.readIdentity(transaction, elaborator, step, inputs)

private val groupTerms = CoreTermCodec(CoreTermLimits(bytes = ModuleReplayCodec.maxBytes))

/** Only direct declarations with no separate contract or implementation obligations. */
private fun DeclarationCandidate.groupDeclaration(): UncheckedDeclaration? = when (this) {
    is DeclarationCandidate.Theorem -> declaration
    is DeclarationCandidate.Definition -> declaration
    is DeclarationCandidate.Program -> definition.takeIf {
        sir.callSignature.isValue && sir.parameterTypes.isEmpty() && certificate == null && decision == null && intrinsic == null
    }
    else -> null
}

/** Every generated member's type will be read by the caller. Also pin the ordering,
 * source-level field metadata and elimination permissions lost in a set of types. */
private fun InstallationTransaction.readFamily(
    family: LInductiveClass, elaborator: SourceElaborator, pending: ArrayDeque<LName>,
): ArtifactIdentity {
    val block = family.recursor.blockInductiveNames
    val members = family.generatedMembers()
    val first = block.first()
    if (family.name == first) pending.addAll(block) else pending.addLast(first)
    pending.addAll(members)
    return ArtifactIdentity.build("checked induction dependency") {
        text(family.name.value)
        count(family.parameterCount)
        flag(family is LRecordClass)
        text(first.value)
        if (family.name == first) {
            count(block.size)
            block.forEach { text(it.value) }
        }
        count(members.size)
        for (member in members) {
            text(member.value)
            flag(elaborator.lexicallyVisible(member))
            count(elaborator.implicitParameterCount(member))
            val ghosts = queryGhostParameters(member)
            count(ghosts.size)
            ghosts.sorted().forEach(::count)
        }
        flag(canUseEliminator(family.recursor.recursorName))
        family.nestedRecursor?.let { flag(canUseEliminator(it.recursorName)) }
    }
}

private fun ProofGroupQueries.readIdentity(
    transaction: InstallationTransaction, elaborator: SourceElaborator, step: ModuleReplayStep,
    inputs: ProofGroupInputs,
): ArtifactIdentity? {
    val declaration = step.candidate.groupDeclaration() ?: return null
    val kernel = transaction.queryKernel()
    val environment = kernel.environment
    val unfolded = equations.toSet()
    val lexical = lookups.map { it to elaborator.lexicalBindings(it) }
    val pending = ArrayDeque(termDependencies(declaration.type, declaration.value) + equations)
    lexical.forEach { (_, bindings) -> bindings.forEach { pending.addLast(it.binding.name) } }
    val dependencies = linkedSetOf<LName>()
    val signatures = mutableListOf<ArtifactIdentity>()
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        // The group key already fixes the complete checked Prelude, including its generated declarations.
        if (!dependencies.add(name) || inputs.prelude.ownsDeclaration(name)) continue
        val checked = environment.lookup(name)
        if (checked == null) {
            val members = transaction.queryRuleGroup(name) ?: return null
            // The final proof omits failed candidates. A change to one of their signatures or
            // the order in which the rules were tried can change the next successful proof.
            signatures.add(ArtifactIdentity.build("ordered source rule group") {
                text(name.value)
                count(members.size)
                members.forEach { text(it.value) }
            })
            pending.addAll(members)
            continue
        }
        // A constructor, projection or recursor mentions its owner in its type. Follow that
        // edge below even if the client did not import the family's name. A single case can
        // depend on another case's type, their order, and the rest of the mutual block.
        if (checked.origin == LDeclarationOrigin.KERNEL_GENERATED) {
            if (step.candidate !is DeclarationCandidate.Theorem) return null
            environment.lookupInductive(name)?.let { signatures.add(transaction.readFamily(it, elaborator, pending)) }
        }
        val visibleEquation = kernel.hasVisibleEquation(name)
        if (name in unfolded && !visibleEquation) return null
        val body = checked.value.takeIf { visibleEquation && name in unfolded }
        val shape = try {
            ArtifactIdentity.content(groupTerms.encode(listOfNotNull(checked.type, body)))
        } catch (_: IOException) {
            return null
        }
        pending.addAll(termDependencies(checked.type, body))
        val axioms = environment.trustedAxiomsOf(name).sorted()
        pending.addAll(axioms)
        val callable = transaction.queryCallable(name)
        val tactic = if (callable?.tacticReferenceParameters != null) {
            if (callable.contextParameters.isNotEmpty()) return null
            val implementation = transaction.queryTacticImplementation(name) ?: return null
            pending.addAll(implementation.externalReferences.sorted())
            inputs.tactic(name) ?: return null
        } else null
        signatures.add(ArtifactIdentity.build("v0.43 theorem dependency") {
            text(name.value)
            text(checked.kind.name)
            text(checked.transparency.name)
            flag(checked.trusted)
            flag(visibleEquation)
            count(checked.universeParameters.size)
            checked.universeParameters.forEach(::count)
            hash(shape)
            count(axioms.size)
            axioms.forEach { text(it.value) }
            optionalText(callable?.phase?.name)
            if (callable != null) {
                flag(callable.isValue)
                count(callable.genericParameterCount)
                count(callable.explicitParameterCount)
                count(callable.contextParameters.size)
                callable.contextParameters.forEach(::count)
                count(callable.ghostParameters.size)
                callable.ghostParameters.forEach(::count)
                if (callable.observedFields.isNotEmpty()) {
                    text("observed fields")
                    count(callable.observedFields.size)
                    for (path in callable.observedFields) {
                        count(path.parameter)
                        val field = path.field
                        text(field.owner.value)
                        text(field.spelling)
                    }
                }
                val tacticReferences = callable.tacticReferenceParameters
                flag(tacticReferences != null)
                if (tacticReferences != null) {
                    hash(checkNotNull(tactic))
                    count(tacticReferences.size)
                    tacticReferences.forEach(::count)
                }
                count(callable.requirements.size)
                for (requirement in callable.requirements) {
                    optionalText(requirement.name)
                    flag(requirement.isStatic)
                }
            }
        })
    }
    return ArtifactIdentity.build("v0.43 theorem source reads") {
        count(visibility.size)
        for (name in visibility) {
            text(name.value)
            flag(elaborator.lexicallyVisible(name))
        }
        count(lexical.size)
        for ((spelling, candidates) in lexical) {
            text(spelling)
            count(candidates.size)
            for ((binding, genericCount, primaryConstructor) in candidates) {
                text(binding.name.value)
                count(genericCount)
                flag(primaryConstructor)
                flag(binding.receiverLookup)
                flag(binding.member != null)
                binding.member?.let {
                    count(it.arity)
                    text(it.kind.name)
                }
                optionalText(binding.operatorName)
                flag(binding.parameterNames != null)
                binding.parameterNames?.let {
                    count(it.size)
                    it.forEach(::text)
                }
                binding.sourceShape.writeShape(::count, ::count)
                count(binding.finalRequirementNames.size)
                binding.finalRequirementNames.forEach(::optionalText)
                flag(binding.effectGroupWorker)
            }
        }
        count(signatures.size)
        signatures.forEach(::hash)
    }
}

internal object ProofGroupReplayCodec {
    private const val formatVersion = 8

    fun encode(groups: List<ProofGroupReplay>): ByteArray {
        val steps = ModuleReplayCodec.encodeLocal(groups.map { it.step })
        val bytes = BoundedBytes(ModuleReplayCodec.maxBytes)
        DataOutputStream(bytes).apply {
            writeInt(formatVersion)
            writeInt(steps.size)
            write(steps)
            for (group in groups) {
                writeString(group.source.hex)
                val lexical = group.lexical ?: continue
                val queries = lexical.queries
                writeInt(queries.lookups.size)
                queries.lookups.forEach(::writeString)
                writeInt(queries.equations.size)
                queries.equations.forEach { writeString(it.value) }
                writeInt(queries.visibility.size)
                queries.visibility.forEach { writeString(it.value) }
                writeString(lexical.reads.hex)
            }
        }
        return bytes.toByteArray()
    }

    fun decode(input: DataInputStream): List<ProofGroupReplay> = with(input) {
        format(readInt() == formatVersion, "unknown proof group replay format")
        val sectionSize = readCount(available())
        val steps = DataInputStream(readNBytes(sectionSize).inputStream()).use(ModuleReplayCodec::decode)
        val sources = mutableSetOf<ArtifactIdentity>()
        val groups = steps.map { step ->
            val source = ArtifactIdentity.parse(readRequiredString())
            format(sources.add(source) && step.recursiveMemberCount == 0, "invalid declaration replay group")
            if (step.candidate is DeclarationCandidate.EffectProgram) return@map ProofGroupReplay(source, step)
            format(step.candidate.groupDeclaration() != null, "unsupported declaration replay group")
            val lookups = List(readCount(available() / Int.SIZE_BYTES)) { readRequiredString() }
            val equations = List(readCount(available() / Int.SIZE_BYTES)) { LName(readRequiredString()) }
            val visibility = List(readCount(available() / Int.SIZE_BYTES)) { LName(readRequiredString()) }
            val queries = ProofGroupQueries(lookups, equations, visibility)
            ProofGroupReplay(source, step, ProofGroupDependencies(queries, ArtifactIdentity.parse(readRequiredString())))
        }
        format(available() == 0, "trailing proof group replay data")
        groups
    }
}
