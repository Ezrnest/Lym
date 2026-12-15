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
import lymc.elab.BindingQuery
import lymc.elab.DeclarationCandidate
import lymc.elab.DeclarationReads
import lymc.elab.SourceElaborator
import lymc.elab.usesEffectWorker
import lymc.frontend.SourceFile
import lymc.frontend.SourceOperatorMetadata
import lymc.frontend.SourceOperators
import lymc.frontend.ast.Decl
import lymc.frontend.ast.DestructureValStmt
import lymc.frontend.ast.Expr
import lymc.frontend.ast.ExprStmt
import lymc.frontend.ast.FormalFunMember
import lymc.frontend.ast.FormalInterfaceDecl
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Param
import lymc.frontend.ast.Pattern
import lymc.frontend.ast.Program
import lymc.frontend.ast.ProofBlock
import lymc.frontend.ast.ProofCaseBranch
import lymc.frontend.ast.ProofDecl
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.ReturnStmt
import lymc.frontend.ast.ScopedContextRule
import lymc.frontend.ast.Stmt
import lymc.frontend.ast.TopValDecl
import lymc.frontend.ast.TypeAliasDecl
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.ValStmt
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
    val lookups: List<BindingQuery>,
    val equations: List<LName>,
    val visibility: List<LName>,
    val projections: List<LName>,
    val parents: List<LName>,
    val families: List<LName>,
)

/** Use the authored declaration and its file's lexical setup independently of its schedule position. */
internal fun Program.proofGroupSources(source: SourceFile, imported: List<SourceOperatorMetadata>): Map<Int, ArtifactIdentity> {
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
        // Imported and local syntax can both change the parse of an unchanged proof.
        val custom = declarations.flatMap { declaration ->
            when (declaration) {
                is FunDecl -> listOf(declaration)
                is FormalInterfaceDecl -> declaration.members.filterIsInstance<FormalFunMember>().map { it.declaration }
                else -> emptyList()
            }
        }.mapNotNull { function ->
            function.operatorSpec?.let(SourceOperators::syntaxMetadataForSpec)?.takeUnless { it.isBuiltin }
        } + imported
        count(custom.size)
        for (op in custom) {
            text(op.token)
            text(op.fixity.name)
            count(op.precedence)
        }
    }
    return candidates.associate { (index, declaration) ->
        val span = declaration.span
        index to ArtifactIdentity.build("v0.43 theorem source declaration") {
            hash(scope)
            text(source.text.substring(span.start.offset, span.end.offset))
        }
    }
}

/** Keep implicit dictionary and projection queries local to theorem checking. */
private fun Decl.supportsProofGroupReplay(): Boolean {
    when (this) {
        is FunDecl -> return usesEffectWorker && mutualGroup == null
        is TopValDecl -> return type?.directLogicalType() != false && value.directLogicalTerm()
        is TypeAliasDecl -> return body.directLogicalType() && typeParams.all { it.bound.directLogicalType() } &&
            params.all { it.type.directLogicalType() && !it.isContext && it.coercionRoles.isEmpty() }
        else -> Unit
    }
    val theorem = this as? ProofDecl ?: return false
    return theorem.proof.directProof() && theorem.proposition.directLogicalTerm(proof = true) &&
        theorem.typeParams.all { it.bound.directLogicalType(proof = true) } &&
        theorem.params.all { it.type.directLogicalType(proof = true) && it.coercionRoles.isEmpty() }
}

/** Nested blocks share the declaration's reads, including unsuccessful
 * alternatives. A spelling in a pattern or an annotation can select a
 * declaration that does not occur in the finished proof. */
private fun ProofBlock.directProof(): Boolean {
    val blocks = ArrayDeque<ProofBlock>()
    fun cases(branches: List<ProofCaseBranch>): Boolean {
        for (branch in branches) {
            if (!branch.pattern.directPattern() ||
                branch.inductionHypothesisTypes.any { it?.directLogicalTerm(proof = true) == false }) return false
            blocks.addLast(branch.proof)
        }
        return true
    }
    blocks.addLast(this)
    while (blocks.isNotEmpty()) for (step in blocks.removeLast().statements) when (step) {
        is ProofStmt.Unsupported -> return false
        is ProofStmt.When -> if (!step.subject.directLogicalTerm(proof = true) || !cases(step.branches)) return false
        is ProofStmt.Action -> {
            step.body?.let(blocks::addLast)
            if (step.caseBlock?.let(::cases) == false) return false
            // Both built-in actions and published plans elaborate their arguments
            // in the proof's lexical scope, including fully applied rewrite rules.
            if (!step.call.directLogicalTerm(proof = true)) return false
        }
    }
    return true
}

private fun Pattern.directPattern(): Boolean = when (this) {
    is Pattern.Binding -> type?.directLogicalType(proof = true) != false
    is Pattern.Alias -> pattern.directPattern()
    is Pattern.Constructor -> shortCandidates == null && args.all { it.directPattern() }
    is Pattern.Wildcard -> true
}

private fun Param.directBinder(): Boolean = !isContext && coercionRoles.isEmpty() &&
    (type is TypeAst.Hole || type.directLogicalType(proof = true))

private fun Stmt.directLogicalStatement(): Boolean = when (this) {
    is ValStmt -> type?.directLogicalType(proof = true) != false && value.directLogicalTerm(proof = true)
    is DestructureValStmt -> value.directLogicalTerm(proof = true)
    is ExprStmt -> expr.directLogicalTerm(proof = true)
    is ReturnStmt -> value?.directLogicalTerm(proof = true) != false
    else -> false
}

private fun Expr.directLogicalTerm(proof: Boolean = false): Boolean = when (this) {
    is Expr.Name -> resolution == null && '.' !in value
    is Expr.IntLiteral, is Expr.BoolLiteral, is Expr.UnitLiteral -> true
    is Expr.Sort -> true
    is Expr.TypeOperand -> proof && type.directLogicalType(proof)
    is Expr.Pi -> proof && param.directBinder() && body.directLogicalTerm(proof)
    is Expr.Lambda -> proof && params.all { it.directBinder() } && body.directLogicalTerm(proof)
    is Expr.Block -> proof && statements.all { it.directLogicalStatement() } && result?.directLogicalTerm(proof) != false
    is Expr.Check -> proof && proposition.directLogicalTerm(proof) && this.proof?.directProof() != false
    is Expr.If -> proof && condition.directLogicalTerm(proof) && thenBranch.directLogicalTerm(proof) && elseBranch.directLogicalTerm(proof)
    is Expr.When -> proof && subject.directLogicalTerm(proof) && motive?.result?.directLogicalType(proof) != false &&
        cases.all { branch ->
            branch.pattern.directPattern() && branch.alternatives.all { it.directPattern() } &&
                branch.guard?.directLogicalTerm(proof) != false && branch.body.directLogicalTerm(proof)
        }
    is Expr.ListLiteral -> proof && elements.all { it.directLogicalTerm(proof) }
    is Expr.PairLiteral -> proof && first.directLogicalTerm(proof) && second.directLogicalTerm(proof)
    is Expr.Unary -> proof && expr.directLogicalTerm(proof)
    is Expr.Binary -> (proof || op == "==") && left.directLogicalTerm(proof) && right.directLogicalTerm(proof)
    is Expr.TypeApply -> (callee is Expr.Name || proof && callee is Expr.Field) &&
        callee.directLogicalTerm(proof) && args.all { it.directLogicalType(proof) }
    is Expr.Call -> (callee is Expr.Name || callee is Expr.TypeApply || proof && callee is Expr.Field) && callee.directLogicalTerm(proof) &&
        args.all { it.directLogicalTerm(proof) } && using.isEmpty() && gives == null && argumentNames.isEmpty()
    is Expr.Field -> proof && resolution == null && target.directLogicalTerm(proof)
    is Expr.WithContext -> proof && entries.all {
        (it.rule == null || it.rule == ScopedContextRule.INSTANCE) && it.value.directLogicalTerm(proof)
    } && body is Expr.Block && body.directLogicalTerm(proof)
    else -> false
}

private fun TypeAst.directLogicalType(proof: Boolean = false): Boolean = when (this) {
    is TypeAst.Name -> resolution == null && (proof || parts.size == 1)
    is TypeAst.Sort, is TypeAst.Literal -> true
    is TypeAst.Field -> proof && target.directLogicalType(proof)
    is TypeAst.App -> callee.directLogicalType(proof) && argumentNames.isEmpty() && args.all { it.directLogicalType(proof) }
    is TypeAst.Equality -> left.directLogicalType(proof) && right.directLogicalType(proof)
    is TypeAst.Operator -> proof && left?.directLogicalType(proof) != false && right.directLogicalType(proof)
    is TypeAst.Pi -> domain.directLogicalType(proof) && codomain.directLogicalType(proof)
    is TypeAst.Lambda -> proof && params.all { it.directBinder() } && body.directLogicalType(proof)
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

/** Keep field reads separate from unqualified overloads and from reads of implicit parent roles. */
internal class ProofGroupReads(
    private val elaborator: SourceElaborator, private val source: ArtifactIdentity,
    private val inputs: ProofGroupInputs,
) : DeclarationReads {
    private val lookups = linkedMapOf<BindingQuery, List<LName>>()
    private val equations = linkedSetOf<LName>()
    private val visibility = linkedSetOf<LName>()
    private val projections = linkedSetOf<LName>()
    private val parents = linkedSetOf<LName>()
    private val families = linkedSetOf<LName>()
    private var complete = true

    override fun lookup(query: BindingQuery, choices: List<LName>) {
        val previous = lookups.putIfAbsent(query, choices)
        if (previous != null && previous != choices) unsupported()
    }

    fun equation(name: LName) { equations.add(name) }
    override fun visibility(name: LName) { visibility.add(name) }
    override fun family(name: LName) { families.add(name) }
    override fun projection(name: LName) { projections.add(name) }
    override fun parents(family: LName) { parents.add(family) }
    override fun unsupported() { complete = false }

    fun finish(transaction: InstallationTransaction, step: ModuleReplayStep): ProofGroupReplay? {
        if (!complete) return null
        val queries = ProofGroupQueries(lookups.keys.toList(), equations.toList(), visibility.toList(),
            projections.toList(), parents.toList(), families.toList())
        val reads = queries.readIdentity(transaction, elaborator, step, inputs, lookups) ?: return null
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
        val outputs = elaborator.dictionaryOutputs(family.name)
        count(outputs.size)
        outputs.sorted().forEach(::count)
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
    inputs: ProofGroupInputs, observed: Map<BindingQuery, List<LName>>? = null,
): ArtifactIdentity? {
    val declaration = step.candidate.groupDeclaration() ?: return null
    val kernel = transaction.queryKernel()
    val environment = kernel.environment
    val unfolded = equations.toSet()
    val lexical = lookups.map { query ->
        val bindings = elaborator.bindings(query, environment, transaction::queryCallable)
        if (observed != null && observed.getValue(query) != bindings.map { it.binding.name }.distinct()) return null
        query to bindings
    }
    val pending = ArrayDeque(termDependencies(declaration.type, declaration.value) + equations)
    for (name in families) {
        if (environment.lookupInductive(name) == null) return null
        pending.addLast(name)
    }
    for ((query, bindings) in lexical) for (choice in bindings) {
        val name = choice.binding.name
        pending.addLast(name)
        // In a proposition a comparison reads the reflected relation from the public certificate.
        if (query is BindingQuery.Operator) transaction.queryPurePostcondition(name)?.let(pending::addLast)
    }
    val dependencies = linkedSetOf<LName>()
    val signatures = mutableListOf<ArtifactIdentity>()
    // The entire ordered answer matters even when no path won. An explicit field use
    // alone does not read the field's role in dictionary search.
    val requestedFields = projections.toMutableSet()
    for (name in parents) {
        val record = environment.lookupInductive(name) as? LRecordClass ?: return null
        pending.addLast(name)
        val roles = elaborator.visibleParents(record)
        requestedFields.addAll(roles)
        signatures.add(ArtifactIdentity.build("visible parent projections") {
            text(name.value)
            count(roles.size)
            roles.forEach { text(it.value) }
        })
    }
    for (name in requestedFields) {
        if (!elaborator.lexicallyVisible(name)) return null
        val field = transaction.queryRecordAccessor(name) ?: return null
        pending.addLast(field.family)
        pending.addLast(field.accessor)
        signatures.add(ArtifactIdentity.build("selected record projection") {
            text(name.value)
            text(field.family.value)
            text(field.accessor.value)
            flag(field.isGhost)
        })
    }
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        // The group key already fixes the complete checked Prelude, including its generated declarations.
        if (!dependencies.add(name) || inputs.prelude.ownsDeclaration(name)) continue
        if (transaction.knowsNominalClass(name)) return null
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
        for ((query, candidates) in lexical) {
            query.writeTo(::count, ::text)
            count(candidates.size)
            for ((binding, genericCount, primaryConstructor, primaryShape) in candidates) {
                text(binding.name.value)
                count(genericCount)
                flag(primaryConstructor)
                if (primaryConstructor) primaryShape.writeShape(::count, ::count, ::optionalText) { text(it.value) }
                flag(binding.receiverLookup)
                flag(binding.member != null)
                binding.member?.let {
                    count(it.arity)
                    text(it.kind.name)
                    text(it.nominalKind.name)
                }
                optionalText(binding.operatorName)
                binding.customOperator?.let {
                    text(it.fixity.name)
                    count(it.precedence)
                }
                if (query is BindingQuery.Operator) optionalText(transaction.queryPurePostcondition(binding.name)?.value)
                flag(binding.parameterNames != null)
                binding.parameterNames?.let {
                    count(it.size)
                    it.forEach(::text)
                }
                binding.sourceShape.writeShape(::count, ::count, ::optionalText) { text(it.value) }
                count(binding.finalRequirementNames.size)
                binding.finalRequirementNames.forEach(::optionalText)
                flag(binding.effectGroupWorker)
            }
        }
        count(signatures.size)
        signatures.forEach(::hash)
    }
}

private fun BindingQuery.writeTo(number: (Int) -> Unit, text: (String) -> Unit) {
    number(when (this) {
        is BindingQuery.Direct -> 0
        is BindingQuery.Operator -> 1
        is BindingQuery.Receiver -> if (property) 2 else 3
        is BindingQuery.Instances -> 4
        is BindingQuery.Decisions -> 5
    })
    text(spelling)
    if (this is BindingQuery.Receiver && !property) number(arity)
    if (this is BindingQuery.Instances) text(target.value)
}

private fun DataInputStream.readQuery(): BindingQuery = when (readCount(5)) {
    0 -> BindingQuery.Direct(readRequiredString())
    1 -> BindingQuery.Operator(readRequiredString())
    2 -> BindingQuery.Receiver(readRequiredString(), 0, true)
    3 -> BindingQuery.Receiver(readRequiredString(), readCount(Int.MAX_VALUE), false)
    4 -> BindingQuery.Instances(LName(readRequiredString()), LName(readRequiredString()))
    else -> BindingQuery.Decisions(readRequiredString())
}

internal object ProofGroupReplayCodec {
    private const val formatVersion = 13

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
                queries.lookups.forEach { it.writeTo(::writeInt, ::writeString) }
                for (names in listOf(queries.equations, queries.visibility, queries.projections, queries.parents, queries.families)) {
                    writeInt(names.size)
                    names.forEach { writeString(it.value) }
                }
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
            val lookups = List(readCount(available() / (2 * Int.SIZE_BYTES))) { readQuery() }
            fun names() = List(readCount(available() / Int.SIZE_BYTES)) { LName(readRequiredString()) }
            val queries = ProofGroupQueries(lookups, names(), names(), names(), names(), names())
            ProofGroupReplay(source, step, ProofGroupDependencies(queries, ArtifactIdentity.parse(readRequiredString())))
        }
        format(available() == 0, "trailing proof group replay data")
        groups
    }
}
