package lymc.elab

import kotlinx.collections.immutable.PersistentList
import kotlinx.collections.immutable.PersistentMap
import kotlinx.collections.immutable.PersistentSet
import kotlinx.collections.immutable.persistentHashMapOf
import kotlinx.collections.immutable.persistentHashSetOf
import kotlinx.collections.immutable.persistentListOf
import kotlinx.collections.immutable.persistentMapOf
import kotlinx.collections.immutable.toPersistentList
import kotlinx.collections.immutable.toPersistentMap
import lymc.core.*
import lymc.frontend.*
import lymc.frontend.ast.*
import lymc.signature.CallPhase
import lymc.signature.CallableSignature
import lymc.signature.NominalFieldName
import lymc.signature.proofPlanName
import lymc.signature.proofReferenceName
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectCallSignature
import lymc.sir.LinkedEntrySignature
import lymc.sir.EffectEvaluationObservation
import lymc.sir.EffectLiteralWorkerCandidate
import lymc.sir.NominalObservationOperand
import lymc.sir.PartialLoopWorkerCandidate
import lymc.sir.EffectBoundMethod
import lymc.sir.ExceptionAncestry
import lymc.sir.IndexedObjectOperand
import lymc.sir.IndexedOperation
import lymc.sir.NominalAllocationOperand
import lymc.sir.NominalConstructorCall
import lymc.sir.NominalExceptionView
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalFieldOperand
import lymc.sir.NominalParameter
import lymc.sir.NominalParent
import lymc.sir.NominalParentShape
import lymc.sir.NominalStableFieldOperand
import lymc.sir.NominalStorage
import lymc.sir.NominalSuperMethod
import lymc.sir.NominalUpcast
import lymc.sir.VirtualEffectCall
import lymc.sir.PureNominalMember
import lymc.sir.ProgramLocalDefinition
import lymc.sir.RecordFieldBinding
import lymc.sir.ReferenceIdentity
import lymc.sir.RuntimeDecisionProjection
import lymc.sir.RuntimeFailureOperand
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirHeapPredicate
import lymc.sir.SirProofHeapInput
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectPost
import lymc.sir.SirFunction
import lymc.sir.SirValue

open class LogicDiagnostic(val span: SourceSpan, message: String) : IllegalArgumentException(message)

/** A logical expression whose value has no executable source in this scope. */
internal class StaticValueRequired(span: SourceSpan, message: String) : LogicDiagnostic(span, message)

/** A visible default program and the proposition arguments it accepts in callable order. */
data class DefaultDecisionCandidate(val program: LName, val parameterPositions: List<Int>)

data class LexicalBindingRead(
    val binding: LogicNameBinding, val implicitParameters: Int, val primaryConstructor: Boolean,
    val primaryShape: DeclarationShape.Function?,
)

/** Reads made while checking one declaration, including trials that did not win. A projection
 * selected from a receiver and an ordered parent search have different invalidation rules. */
interface DeclarationReads {
    fun lookup(query: BindingQuery, choices: List<LName>)
    fun family(name: LName)
    fun visibility(name: LName)
    fun projection(name: LName)
    fun parents(family: LName)
    fun unsupported()
}

/** A proof can require a declaration by identity without ever resolving its source spelling. */
internal class LexicalVisibility(
    private val names: Set<LName> = emptySet(), private val onRead: ((LName) -> Unit)? = null,
) {
    operator fun contains(name: LName?): Boolean {
        if (name == null) return false
        onRead?.invoke(name)
        return name in names
    }
}

fun parseLogic(source: SourceFile, allowNativeBindings: Boolean = false): Program =
    Parser(Lexer(source).lex()).parseLogic(source, allowNativeBindings)

fun Parser.parseLogic(source: SourceFile, allowNativeBindings: Boolean): Program {
    val (program, diagnostics) = parseProgram()
    diagnostics.firstOrNull { it.severity == Severity.ERROR }?.let {
        throw LogicDiagnostic(it.span ?: spanOf(source.text, 0, 0, source.path), it.message)
    }
    if (!allowNativeBindings) program.nativeBindings.firstOrNull()?.let {
        throw LogicDiagnostic(it.span, "native binding requires a checked project target")
    }
    return program.freezeSourceTree()
}

/** Untrusted inputs. Only the installer can admit the terms to the published environment. */
sealed interface DeclarationCandidate {
    val exported: Boolean

    data class Definition(
        val declaration: UncheckedDeclaration,
        override val exported: Boolean,
        val exportEquation: Boolean = false,
        val typeAlias: Boolean = false,
        val callSignature: CallableSignature? = null,
    ) : DeclarationCandidate
    data class Theorem(
        val declaration: UncheckedDeclaration, override val exported: Boolean, val callSignature: CallableSignature? = null,
    ) : DeclarationCandidate
    data class RuleGroup(val name: LName, val members: List<LName>, override val exported: Boolean) : DeclarationCandidate
    data class Quotient(val declaration: UncheckedDeclaration, override val exported: Boolean) : DeclarationCandidate
    data class Inductive(
        val inductive: UncheckedInductive,
        override val exported: Boolean,
        val hiddenMembers: Set<LName>,
        val ghostParameters: Map<LName, Set<Int>>,
    ) : DeclarationCandidate
    data class MutualInductives(val families: List<Inductive>) : DeclarationCandidate {
        override val exported: Boolean get() = families.first().exported
    }
    class NominalClass(
        val name: LName,
        val recipe: NominalClassRecipe,
        override val exported: Boolean,
        members: List<NominalMemberCandidate> = emptyList(),
    ) : DeclarationCandidate {
        val members: List<NominalMemberCandidate> = java.util.List.copyOf(members)

        constructor(name: LName, fields: List<Pair<String, LymTerm>>, exported: Boolean) :
            this(name, NominalClassRecipe.mutableFields(fields), exported)
    }
    sealed interface MemberProgram : DeclarationCandidate {
        val definition: UncheckedDeclaration
        val valueParameterCount: Int
        val genericParameterCount: Int
    }

    data class Program(
        override val definition: UncheckedDeclaration,
        val sir: SirFunction,
        val certificate: UncheckedDeclaration?,
        val postconditionSpan: SourceSpan,
        override val exported: Boolean,
        val exportEquation: Boolean,
        val intrinsic: String?,
        val decision: DecisionClaim?,
    ) : MemberProgram {
        override val valueParameterCount get() = sir.callSignature.explicitParameterCount - sir.genericParameterCount
        override val genericParameterCount get() = sir.genericParameterCount
    }
    data class EffectProgram(
        val sir: SirEffectFunction,
        override val definition: UncheckedDeclaration,
        override val exported: Boolean,
        val noThrow: Boolean = false,
        val access: SirDeclaredAccess? = null,
        val postconditions: List<SirEffectPost> = emptyList(),
        val loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
        val terminating: Boolean = false,
        val literalWorkers: List<EffectLiteralWorkerCandidate> = emptyList(),
    ) : MemberProgram {
        override val valueParameterCount get() = sir.parameterTypes.size
        override val genericParameterCount get() = sir.arguments.typeParameters.size
    }
}

data class DecisionClaim(val proposition: LName, val span: SourceSpan)

private val FunDecl.indexedOperation: IndexedOperation?
    get() = IndexedOperation.entries.singleOrNull { it.intrinsic == intrinsic?.id }

/** Ordinary bodies without full totality and bundled indexed operations use checked effect workers. */
val FunDecl.usesEffectWorker: Boolean get() = !isTotal && (body != null || indexedOperation != null)

private fun List<Param>.contextSlots(prefix: Int): List<Int> =
    mapIndexedNotNull { index, parameter -> if (parameter.isContext) prefix + index else null }

private fun List<Param>.ghostSlots(prefix: Int): List<Int> =
    mapIndexedNotNull { index, parameter -> if (parameter.isGhost) prefix + index else null }

internal fun FunDecl.contextParameterPositions(): List<Int> = params.contextSlots(typeParams.size)

internal fun FunDecl.ghostParameterPositions(): List<Int> = params.ghostSlots(typeParams.size)

internal fun logicName(expression: Expr): String? = when (expression) {
    is Expr.Name -> expression.value
    is Expr.Field -> logicName(expression.target)?.let { "$it.${expression.name}" }
    else -> null
}

internal fun logicNameCandidates(bindings: List<LogicNameBinding>?): List<LogicNameBinding> =
    bindings.orEmpty().distinctBy { it.name }

internal fun checkedLexicalCandidates(
    layers: List<List<LogicNameBinding>>, hasFamilyMember: (LName, LName) -> Boolean,
): List<LogicNameBinding> {
    for (layer in layers) {
        val checked = layer.filter { candidate ->
            val owner = candidate.checkedFamilyMemberOf
            owner == null || hasFamilyMember(owner, candidate.name)
        }
        if (checked.isNotEmpty()) return logicNameCandidates(checked)
    }
    return emptyList()
}

internal fun resolveLogicName(
    name: String, where: SourceSpan, candidates: List<LogicNameBinding>,
    onLookup: (String, SourceSpan, List<LName>) -> Unit,
): LName {
    val choices = candidates.map { it.name }
    onLookup(name, where, choices)
    return when (choices.size) {
        0 -> throw LogicDiagnostic(where, "unknown logical name '$name'")
        1 -> choices.single()
        else -> throw LogicDiagnostic(where, "ambiguous logical name '$name': ${choices.joinToString()}")
    }
}

class SourceElaborator(
    private val program: Program,
    importedNames: Map<String, List<LogicNameBinding>> = emptyMap(),
    implicitParameters: Map<LName, Int> = emptyMap(),
    primaryConstructors: Set<LName> = emptySet(),
    private val onLookup: (String, SourceSpan, List<LName>) -> Unit = { _, _, _ -> },
    private val onGoal: ((SourceSpan, List<CoreBinding>, LymTerm) -> Unit)? = null,
    private val bundledPrelude: Boolean = false,
    packageNames: Map<String, List<LogicNameBinding>> = emptyMap(),
    private val pendingEffectTargets: Set<LName> = emptySet(),
    declarationSymbols: List<List<LogicSymbol>> = standaloneSymbols(program, importedNames, packageNames),
    private val tacticLimits: TacticLimits = TacticLimits(),
    private val onTactic: ((TacticTrace) -> Unit)? = null,
    dictionaryOutputs: Map<LName, Set<Int>>? = null,
    private val onContext: ((ContextTrace) -> Unit)? = null,
) {
    private val declarationSlots = program.declarations.zip(declarationSymbols).toMap()
    private val symbols = declarationSymbols.flatten()
    // Module checks supply complete, frozen tables. Standalone callers can supply
    // just their imports, in which case local declarations complete the tables.
    private val generics = if (symbols.all { implicitParameters[it.name] == it.implicitParameters }) {
        java.util.Map.copyOf(implicitParameters)
    } else implicitParameters + symbols.associate { it.name to it.implicitParameters }
    private val primary = if (symbols.all { !it.primaryConstructor || it.name in primaryConstructors }) {
        java.util.Set.copyOf(primaryConstructors)
    } else primaryConstructors + symbols.filter { it.primaryConstructor }.map { it.name }
    private val declarations = symbols.associate { it.spelling to it.name }
    // A checked callable can require a dictionary whose type name was not imported by the caller.
    private val outputs = dictionaryOutputs ?: buildMap {
        for (symbol in symbols) (symbol.sourceShape as? DeclarationShape.Outputs)?.let { put(symbol.name, it.positions) }
        for (bindings in importedNames.values) for (binding in bindings) {
            (binding.sourceShape as? DeclarationShape.Outputs)?.let { put(binding.name, it.positions) }
        }
    }
    private val lexicalNames = lexicalBindings(program, symbols, importedNames, packageNames)
    private val parameterGroups = applicationGroups(lexicalNames, generics)
    private val virtualMembers = hashSetOf<LName>()
    private val sourceBindings = buildMap {
        // A provisional family can reveal a hidden layer. Keep its declaration
        // metadata, including virtual dispatch, for every term checked in this file.
        for (layers in lexicalNames.values) for (bindings in layers) for (binding in bindings) {
            put(binding.name, binding)
            if (binding.member?.nominalKind?.virtual == true) virtualMembers.add(binding.name)
        }
    }

    // A package can supply its own builders before their definitions are checked.
    // Imports carry builders on the record binding even when only that name was imported.
    private val instances = buildMap<BindingQuery.Instances, MutableMap<LName, LogicNameBinding>> {
        fun register(binding: LogicNameBinding) {
            val key = binding.instance ?: return
            getOrPut(key, ::linkedMapOf)[binding.name] = binding
        }
        for (binding in sourceBindings.values) {
            register(binding)
            binding.attached.forEach(::register)
        }
    }.mapValues { (_, bindings) -> bindings.values.sortedBy { it.name.value } }

    private fun visibleBindings(spelling: String) = lexicalNames[spelling]?.first().orEmpty()

    private val accessible = hashSetOf<LName>()
    private val visibility = LexicalVisibility(accessible)
    private val operators = mutableMapOf<String, MutableList<LName>>()
    private val memberDecisions = mutableMapOf<String, MutableList<LogicNameBinding>>()
    private val receiverNames: Map<String, List<LogicNameBinding>>

    init {
        // Only the visible layer contributes to unqualified operator and receiver lookup.
        val receivers = mutableMapOf<String, MutableSet<LogicNameBinding>>()
        for ((spelling, layers) in lexicalNames) for (binding in layers.first()) {
            if (accessible.add(binding.name)) {
                binding.operatorName?.let { operators.getOrPut(it, ::mutableListOf).add(binding.name) }
                binding.memberDecision?.let { memberDecisions.getOrPut(it.value, ::mutableListOf).add(binding) }
            }
            if (binding.receiverLookup) {
                receivers.getOrPut(spelling.substringAfterLast('.'), ::linkedSetOf).add(binding)
            }
        }
        receiverNames = receivers.mapValues { it.value.toList() }
    }

    /** Reissue a source lookup against this file's current imports and checked callable slots. */
    fun bindings(
        query: BindingQuery, environment: LymEnvironment, callable: (LName) -> CallableSignature?,
    ): List<LexicalBindingRead> {
        val selected = when (query) {
            is BindingQuery.Direct -> visibleBindings(query.spelling)
            is BindingQuery.Decisions -> memberDecisions[query.spelling].orEmpty()
            is BindingQuery.Instances -> instanceBindings(query)
            is BindingQuery.Operator -> operators[query.spelling].orEmpty().map(sourceBindings::getValue)
            is BindingQuery.Receiver -> query.candidates(receiverNames, environment, callable)
        }
        return selected.map { binding ->
            val usesPrimary = binding.name in primary
            // Box(f) resolves the family and obtains the field groups without
            // doing a separate source lookup for the spelling Box.intro.
            val constructor = if (usesPrimary) environment.lookupInductive(binding.name)?.constructors?.singleOrNull() else null
            val shape = constructor?.let { sourceBindings[it.name]?.sourceShape as? DeclarationShape.Function }
            LexicalBindingRead(binding, implicitParameterCount(binding.name), usesPrimary, shape)
        }
    }

    private fun instanceBindings(query: BindingQuery.Instances): List<LogicNameBinding> =
        if (query.source in accessible) instances[query].orEmpty() else emptyList()

    fun implicitParameterCount(name: LName): Int = generics[name] ?: 0

    fun instanceAttachment(declaration: FunDecl): BindingQuery.Instances =
        checkNotNull(declarationSlots.getValue(declaration).single().instance)

    fun dictionaryOutputs(name: LName): Set<Int> = outputs[name].orEmpty()

    fun visibleParents(record: LRecordClass): List<LName> = record.projectionNames.filter { name ->
        name in accessible && sourceBindings[name]?.sourceShape == DeclarationShape.Parent
    }

    fun lexicallyVisible(name: LName): Boolean = name in accessible

    /** Resolve source spellings and exact tool queries against the same installed lexical view. */
    fun checkedLexicalNames(spelling: String, hasFamilyMember: (LName, LName) -> Boolean): List<LName> {
        if ('$' !in spelling) {
            return checkedLexicalCandidates(lexicalNames[spelling].orEmpty(), hasFamilyMember).map(LogicNameBinding::name)
        }
        // An imported alias or a file-private declaration may have no lexical key matching its identity.
        for (layers in lexicalNames.values) {
            if (layers.none { layer -> layer.any { it.name.value == spelling } }) continue
            val visible = checkedLexicalCandidates(layers, hasFamilyMember).firstOrNull { it.name.value == spelling }
            if (visible != null) return listOf(visible.name)
        }
        return emptyList()
    }

    private fun qualified(spelling: String): LName = declarations.getValue(spelling)

    private fun qualified(declaration: FunDecl): LName =
        declarationSlots[declaration]?.firstOrNull()?.name ?: qualified(declaration.name)

    fun nominalMethod(owner: ClassDecl, method: ClassMethod, universeParameters: List<Int>): FunDecl =
        nominalMethodDeclaration(owner, method, universeParameters.takeIf { it.isNotEmpty() }?.map { id ->
            val parameter = program.universeParameters[id]
            LevelAst.Name(parameter.name, method.span)
        })

    private fun decisionClaim(declaration: FunDecl, observe: (String, SourceSpan, List<LName>) -> Unit): DecisionClaim? =
        declaration.decisionFor?.takeUnless { declaration.params.firstOrNull()?.isInterfaceReceiver == true }?.let { annotation ->
            val spelling = logicName(annotation.proposition)
                ?: throw LogicDiagnostic(annotation.span, "@decisionFor expects a proposition declaration name")
            DecisionClaim(resolveLogicName(spelling, annotation.span, logicNameCandidates(visibleBindings(spelling)), observe), annotation.span)
        }

    fun decisionProposition(declaration: FunDecl): LName? = decisionClaim(declaration) { _, _, _ -> }?.proposition

    /** Only rigid, explicitly known nominal arguments can rule out a pending registration. */
    fun decisionFixedNominals(declaration: FunDecl, predicate: LName, isInductive: (LName) -> Boolean): Map<Int, LName> {
        fun named(type: TypeAst): LName? {
            val name = (type as? TypeAst.Name)?.parts ?: return null
            val first = name.first()
            if (declaration.typeParams.any { it.name == first } || declaration.params.any { it.name == first }) return null
            return visibleBindings(name.joinToString(".")).map { it.name }.distinct().singleOrNull()
        }
        fun nominal(type: TypeAst): LName? = named((type as? TypeAst.App)?.callee ?: type)?.takeIf(isInductive)
        val result = declaration.returnType as? TypeAst.App ?: return emptyMap()
        if (named(result.callee) != decisionFamily) return emptyMap()
        return when (val target = result.args.singleOrNull()) {
            is TypeAst.Equality -> {
                if (predicate != CorePrelude.EQ) return emptyMap()
                val left = (target.left as? TypeAst.Name)?.parts?.singleOrNull() ?: return emptyMap()
                val type = declaration.params.singleOrNull { it.name == left }?.type ?: return emptyMap()
                nominal(type)?.let { mapOf(0 to it) }.orEmpty()
            }
            is TypeAst.App -> {
                if (named(target.callee) != predicate || target.argumentNames.isNotEmpty()) return emptyMap()
                val offset = if (target.isValueApplication) generics[predicate] ?: 0 else 0
                buildMap { target.args.forEachIndexed { index, arg -> nominal(arg)?.let { put(offset + index, it) } } }
            }
            else -> emptyMap()
        }
    }

    /** Prepare every authored signature before checking the bodies of one top-level effect group. */
    fun elaborateEffectGroup(
        declarations: List<FunDecl>,
        kernel: LymKernel,
        checkedCallable: (LName) -> CallableSignature?,
        checkedAccessor: (LName) -> RecordFieldBinding?,
        ghostParametersOf: (LName) -> Set<Int> = { emptySet() },
        isNominalClass: (LName) -> Boolean = { false },
        guardProjection: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
        nominalObservation: (CoreContext, LymTerm, String) -> NominalObservationOperand? = { _, _, _ -> null },
        nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
        nominalAllocation: (CoreContext, LymTerm) -> NominalAllocationOperand? = { _, _ -> null },
        nominalArraySlot: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand? = { _, _, _ -> null },
        runtimeFailure: (LName) -> RuntimeFailureOperand? = { null },
        effectCall: (LName) -> EffectCallSignature? = { null },
        exceptionClass: (LName) -> ExceptionAncestry? = { null },
        exceptionView: (LymTerm, LymTerm) -> NominalExceptionView? = { _, _ -> null },
        exceptionUpcast: (LymTerm, LymTerm) -> NominalUpcast? = { _, _ -> null },
        exceptionLineage: (LName) -> List<LName> = { emptyList() },
        defaultDecisions: (LName, Map<Int, LName>, SourceSpan) -> List<DefaultDecisionCandidate> = { _, _, _ -> emptyList() },
        pureNominalMember: (LName, String) -> PureNominalMember? = { _, _ -> null },
        nominalStableField: (CoreContext, LymTerm, String) -> NominalStableFieldOperand? = { _, _, _ -> null },
        nominalUpcast: (CoreContext, LymTerm, LymTerm) -> NominalUpcast? = { _, _, _ -> null },
        knowsNominalClass: (LName) -> Boolean = isNominalClass,
        effectNominalMember: (LName, String) -> EffectCallSignature? = { _, _ -> null },
        virtualNominalMember: (LName, String) -> Boolean = { _, _ -> false },
        virtualEffectCall: (LymTerm, String) -> VirtualEffectCall? = { _, _ -> null },
        nominalConstructorCall: (LName) -> NominalConstructorCall? = { null },
        runtimeDecisionProjection: (CoreContext, LName, LymTerm) -> RuntimeDecisionProjection? = { _, _, _ -> null },
        referenceIdentity: (CoreContext, LymTerm, LymTerm) -> ReferenceIdentity? = { _, _, _ -> null },
        indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand? = { _, _ -> null },
        nominalLayoutEvidence: (CoreContext, LymTerm) -> LymTerm? = { _, _ -> null },
    ): List<DeclarationCandidate.EffectProgram> {
        require(declarations.isNotEmpty())
        val group = declarations.first().mutualGroup
            ?: throw LogicDiagnostic(declarations.first().span, "expected a top-level mutual group")
        if (declarations != program.declarations.filterIsInstance<FunDecl>().filter { it.mutualGroup == group }) {
            throw LogicDiagnostic(group, "a mutual group must be checked together in source order")
        }
        val measured = declarations.any { it.requiresTermination || it.hasDecreaseClause }
        for (declaration in declarations) {
            if (declaration.usesEffectGroupWorker) {
                throw LogicDiagnostic(declaration.span, "a contracted parameter group requires a non-mutual function")
            }
            if (!declaration.usesEffectWorker || declaration.extensionMemberName != null) {
                throw LogicDiagnostic(declaration.span, "this mutual group needs ordinary effect function members")
            }
            if (measured && (!declaration.requiresTermination || !declaration.hasDecreaseClause)) {
                throw LogicDiagnostic(declaration.span, "a measured mutual effect group needs #terminating and #decreases on every member")
            }
            if (declaration.isPure) {
                throw LogicDiagnostic(declaration.span, "this mutual effect group does not support #pure")
            }
            if (!measured && (declaration.hasAccessBound || declaration.contracts.any { it !is Requires })) {
                throw LogicDiagnostic(declaration.span, "this partial mutual group supports only preconditions and #nothrow")
            }
        }

        fun newTerms(observations: EffectBodyPass): LogicTerms = LogicTerms(
            kernel.typeQueries(), program.universeParameters, lexicalNames, receiverNames, operators, visibility, generics, primary,
            observations.lookup, observations.goal,
            checkedCallable, checkedAccessor, ghostParametersOf, isNominalClass, defaultDecisions,
            pureNominalMember = pureNominalMember, nominalStableField = nominalStableField, nominalUpcast = nominalUpcast,
            knowsNominalClass = knowsNominalClass, effectNominalMember = effectNominalMember,
            virtualNominalMember = virtualNominalMember, virtualEffectCall = virtualEffectCall,
            runtimeDecisionProjection = runtimeDecisionProjection, referenceIdentity = referenceIdentity,
            nominalField = nominalField, nominalObservation = nominalObservation, guardProjection = guardProjection,
            nominalArraySlot = nominalArraySlot, nominalAllocation = nominalAllocation,
            nominalLayoutEvidence = nominalLayoutEvidence, parameterGroups = parameterGroups, sourceBindings = sourceBindings,
            memberDecisions = memberDecisions,
            virtualMembers = virtualMembers, dictionaryOutputs = outputs, visibleParents = ::visibleParents, instanceBindings = ::instanceBindings,
            exceptionClass = exceptionClass,
            exceptionLineage = exceptionLineage, tacticLimits = tacticLimits, onTactic = observations.tactic,
            onContext = observations.context,
        )
        fun <T> checkMember(declaration: FunDecl, check: () -> T): T = try {
            check()
        } catch (failure: CoreKernelException) {
            throw LogicDiagnostic(declaration.span, failure.message ?: "core type query failed")
        }

        val members = declarations.map { declaration ->
            checkMember(declaration) {
                val terms = newTerms(EffectBodyPass(onLookup, onGoal, onTactic, onContext))
                val parameters = terms.bind(LogicScope(), declaration.typeParams, declaration.params)
                prepareEffectSource(declaration, qualified(declaration), terms, parameters,
                    terms.typeTerm(declaration.returnType, parameters), kernel, exceptionClass, nominalField) { clause, prefix ->
                    runtimeRequirementFailure(clause, prefix, terms, kernel.typeQueries(), nominalAllocation, exceptionClass)
                }
            }
        }
        val peers = members.associate { it.signature.name to it.signature }
        if (peers.size != members.size) throw LogicDiagnostic(group, "mutual group has duplicate members")
        val order = members.first().signature.measure
        if (order != null) for (member in members.drop(1)) {
            checkMember(member.declaration) {
                if (!order.sharesOrder(kernel, checkNotNull(member.signature.measure))) {
                    val where = member.declaration.wellFoundedDecrease?.span ?: member.declaration.span
                    throw LogicDiagnostic(where, "mutual effect members need the same decrease relation and carrier")
                }
            }
        }
        return elaborateEffectBodies(members) { member, carrier, observations ->
            checkMember(member.declaration) {
                elaborateEffectBody(member, newTerms(observations), kernel, nominalField, nominalAllocation,
                    nominalArraySlot, runtimeFailure, exceptionClass, exceptionView, exceptionUpcast, exceptionLineage,
                    pendingEffectTargets, effectCall, nominalConstructorCall, peers, carrier, indexedObject)
            }
        }
    }

    private class EffectBodyPass(
        val lookup: (String, SourceSpan, List<LName>) -> Unit,
        val goal: ((SourceSpan, List<CoreBinding>, LymTerm) -> Unit)?,
        val tactic: ((TacticTrace) -> Unit)?,
        val context: ((ContextTrace) -> Unit)?,
        val tryCertifiedResult: Boolean = false,
    )

    private fun elaborateEffectBodies(
        members: List<PreparedEffectSource>,
        elaborate: (PreparedEffectSource, LymTerm.Const?, EffectBodyPass) -> ElaboratedEffectBody,
    ): List<DeclarationCandidate.EffectProgram> {
        var knownCarrier: LymTerm.Const? = null
        val eventsByMember = List(members.size) { mutableListOf<() -> Unit>() }
        fun plan(index: Int, carrier: LymTerm.Const?, certify: Boolean = true): ElaboratedEffectBody {
            val events = eventsByMember[index]
            events.clear()
            val observations = EffectBodyPass(
                { spelling, span, options -> events += { onLookup(spelling, span, options) } },
                onGoal?.let { observe -> { span, bindings, goal -> events += { observe(span, bindings, goal) } } },
                onTactic?.let { observe -> { trace -> events += { observe(trace) } } },
                onContext?.let { observe -> { trace -> events += { observe(trace) } } },
                certify,
            )
            return try {
                elaborate(members[index], carrier, observations)
            } catch (deferred: NeedsExitProof) {
                if (!certify) throw deferred
                plan(index, carrier, certify = false)
            }
        }
        try {
            val bodies = members.indices.map { index ->
                plan(index, knownCarrier).also { if (knownCarrier == null) knownCarrier = it.inferredError }
            }
            val carrier = knownCarrier
            return bodies.mapIndexed { index, body ->
                val ready = if (carrier != null && body.needsPeerFailureState) plan(index, carrier) else body
                ready.close(carrier)
            }
        } finally {
            eventsByMember.forEach { events -> events.forEach { it() } }
        }
    }

    /** kernel is a private query snapshot for the current transaction. */
    fun elaborate(
        declaration: Decl,
        kernel: LymKernel,
        checkedCallable: (LName) -> CallableSignature?,
        checkedAccessor: (LName) -> RecordFieldBinding?,
        ghostParametersOf: (LName) -> Set<Int> = { emptySet() },
        isNominalClass: (LName) -> Boolean = { false },
        guardProjection: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
        nominalObservation: (CoreContext, LymTerm, String) -> NominalObservationOperand? = { _, _, _ -> null },
        nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
        nominalAllocation: (CoreContext, LymTerm) -> NominalAllocationOperand? = { _, _ -> null },
        nominalArraySlot: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand? = { _, _, _ -> null },
        runtimeFailure: (LName) -> RuntimeFailureOperand? = { null },
        nominalParent: (CoreContext, LymTerm) -> NominalParentShape? = { _, _ -> null },
        effectCall: (LName) -> EffectCallSignature? = { null },
        exceptionClass: (LName) -> ExceptionAncestry? = { null },
        exceptionView: (LymTerm, LymTerm) -> NominalExceptionView? = { _, _ -> null },
        exceptionUpcast: (LymTerm, LymTerm) -> NominalUpcast? = { _, _ -> null },
        exceptionLineage: (LName) -> List<LName> = { emptyList() },
        defaultDecisions: (LName, Map<Int, LName>, SourceSpan) -> List<DefaultDecisionCandidate> = { _, _, _ -> emptyList() },
        pureNominalMember: (LName, String) -> PureNominalMember? = { _, _ -> null },
        nominalStableField: (CoreContext, LymTerm, String) -> NominalStableFieldOperand? = { _, _, _ -> null },
        nominalUpcast: (CoreContext, LymTerm, LymTerm) -> NominalUpcast? = { _, _, _ -> null },
        knowsNominalClass: (LName) -> Boolean = isNominalClass,
        effectNominalMember: (LName, String) -> EffectCallSignature? = { _, _ -> null },
        virtualNominalMember: (LName, String) -> Boolean = { _, _ -> false },
        virtualEffectCall: (LymTerm, String) -> VirtualEffectCall? = { _, _ -> null },
        nominalWorker: LName? = null,
        superMethod: ((CoreContext, LymTerm, String) -> NominalSuperMethod?)? = null,
        inheritedVirtualArguments: EffectArgumentTelescope? = null,
        checksInheritedVirtualEntry: Boolean = false,
        nominalConstructorCall: (LName) -> NominalConstructorCall? = { null },
        runtimeDecisionProjection: (CoreContext, LName, LymTerm) -> RuntimeDecisionProjection? = { _, _, _ -> null },
        purePostcondition: (LName) -> LName? = { null },
        indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand? = { _, _ -> null },
        referenceIdentity: (CoreContext, LymTerm, LymTerm) -> ReferenceIdentity? = { _, _, _ -> null },
        linkedEntry: (LName, LymKernel) -> LinkedEntrySignature? = { _, _ -> null },
        nominalLayoutEvidence: (CoreContext, LymTerm) -> LymTerm? = { _, _ -> null },
        tacticImplementation: (LName) -> CheckedCoreImplementation? = { null },
        ruleGroup: (LName) -> List<LName>? = { null },
        canUseEliminator: (LName) -> Boolean = { true },
        reads: DeclarationReads? = null,
    ): DeclarationCandidate {
        val names = if (reads == null) visibility else LexicalVisibility(accessible, reads::visibility)
        fun termElaborator(
            queries: CoreTypeQueries,
            provisional: Map<LName, LymTerm.Const> = emptyMap(),
            observations: EffectBodyPass = EffectBodyPass(onLookup, onGoal, onTactic, onContext),
        ) =
            LogicTerms(queries, program.universeParameters, lexicalNames, receiverNames, operators, names, generics,
                primary, observations.lookup, observations.goal, checkedCallable, checkedAccessor, ghostParametersOf, isNominalClass,
                defaultDecisions, provisional,
                pureNominalMember, nominalStableField, nominalUpcast, knowsNominalClass, effectNominalMember,
                virtualNominalMember, virtualEffectCall, runtimeDecisionProjection, purePostcondition, referenceIdentity,
                nominalField = nominalField, nominalObservation = nominalObservation, guardProjection = guardProjection,
                nominalArraySlot = nominalArraySlot, nominalAllocation = nominalAllocation,
                superMethod = superMethod, linkedEntry = { linkedEntry(it, kernel) },
                nominalLayoutEvidence = nominalLayoutEvidence, parameterGroups = parameterGroups, sourceBindings = sourceBindings,
                memberDecisions = memberDecisions,
                virtualMembers = virtualMembers, dictionaryOutputs = outputs, visibleParents = ::visibleParents, instanceBindings = ::instanceBindings, reads = reads,
                exceptionClass = exceptionClass, exceptionLineage = exceptionLineage, tacticLimits = tacticLimits,
                onTactic = observations.tactic, onContext = observations.context,
                tacticImplementation = tacticImplementation, ruleGroup = ruleGroup, canUseEliminator = canUseEliminator)
        val terms = termElaborator(kernel.typeQueries())
        val root = LogicScope()
        val exported = declaration.sourceVisibility() == Visibility.PUBLIC
        fun candidate(name: String, binders: LogicScope, type: LymTerm, value: LymTerm?, trusted: Boolean = false) =
            UncheckedDeclaration(qualified(name), binders.pi(type), value?.let(binders::lambda),
                trusted = trusted, universeParameters = terms.usedUniverses())
        fun familySignature(source: InductiveClassDecl, headerTerms: LogicTerms): UncheckedInductive {
            val parameters = headerTerms.bind(root, source.typeParams, emptyList())
            val type = parameters.pi(source.sort?.let { headerTerms.typeTerm(it, parameters) } ?: type(0))
            return UncheckedInductive(qualified(source.name), type, emptyList(), headerTerms.usedUniverses(),
                source.inferredParameterCount())
        }
        fun constructorTerms(signatures: UncheckedInductiveBlock): LogicTerms = termElaborator(
            kernel.constructorTypeQueries(signatures),
            signatures.inductives.associate { it.name to LymTerm.Const(it.name, it.levelArguments) },
        )
        fun inductive(
            source: InductiveClassDecl, header: UncheckedInductive, constructorTerms: LogicTerms, mutual: Boolean,
        ): DeclarationCandidate.Inductive {
            val count = header.parameterCount
            val parameters = constructorTerms.bind(root, source.typeParams.take(count), emptyList())
            val record = if (mutual) null else source.recordConstructor(program.packageName)
            val constructors = source.constructors.map { ctor ->
                val scope = constructorTerms.bind(parameters, ctor.typeParams, ctor.fields, recordFields = ctor === record)
                UncheckedConstructor(qualified(ctor.name), scope.pi(constructorTerms.typeTerm(ctor.returnType, scope)))
            }
            if (constructorTerms.usedUniverses().any { it !in header.universeParameters }) {
                throw LogicDiagnostic(source.span, "constructor uses a universe absent from the family signature")
            }
            val inductive = if (record == null) {
                UncheckedInductive(header.name, header.type, constructors, header.universeParameters, count)
            } else {
                UncheckedRecordClass(header.name, header.type, constructors, record.fields.map { it.name },
                    header.universeParameters, count)
            }
            val hidden = if (mutual) {
                source.constructors.filter { it.visibilityIn(source) != Visibility.PUBLIC }
                    .mapTo(mutableSetOf()) { qualified(it.name) }
            } else {
                (declarationSlots[source] ?: logicSymbols(program, source))
                    .filter { it.visibility != Visibility.PUBLIC && it.name != inductive.name && it.spelling != "${source.name}.rec" &&
                        !(it.checkedFamilyMemberOf == inductive.name && it.name == inductive.name.child("nestedRec") &&
                            record?.fields.orEmpty().none { field -> field.name == "nestedRec" }) }
                    .mapTo(mutableSetOf(), LogicSymbol::name)
            }
            val ghosts = buildMap {
                for (ctor in source.constructors) {
                    val offset = count + ctor.typeParams.size
                    val positions = buildSet {
                        ctor.fields.forEachIndexed { index, field -> if (field.isGhost) add(offset + index) }
                    }
                    if (positions.isNotEmpty()) put(qualified(ctor.name), positions)
                }
            }
            return DeclarationCandidate.Inductive(inductive, source.visibility == Visibility.PUBLIC, hidden, ghosts)
        }
        try {
            return when (declaration) {
                is RuleGroupDecl -> {
                    val name = qualified(declaration.name)
                    DeclarationCandidate.RuleGroup(name, terms.ruleGroupMembers(name, declaration), exported)
                }
                is ProofDecl -> {
                    val scope = terms.bind(root, declaration.typeParams, declaration.params)
                    val goal = terms.proposition(declaration.proposition, scope)
                    val proof = terms.prove(declaration.proof, scope, goal)
                    val prefix = declaration.typeParams.size
                    val contexts = declaration.params.contextSlots(prefix)
                    val signature = if (contexts.isEmpty()) null else CallableSignature(
                        CallPhase.LOGIC_ONLY, prefix, scope.bindings.size, emptyList(),
                        contextParameters = contexts, ghostParameters = declaration.params.ghostSlots(prefix))
                    DeclarationCandidate.Theorem(candidate(declaration.name, scope, goal, proof), exported, signature)
                }
                is AxiomDecl -> {
                    if (!program.isTrusted) throw LogicDiagnostic(declaration.span, "axiom requires an explicit trusted package")
                    val scope = terms.bind(root, declaration.typeParams, declaration.params)
                    val goal = terms.proposition(declaration.proposition, scope)
                    DeclarationCandidate.Definition(candidate(declaration.name, scope, goal, null, trusted = true), exported)
                }
                is QuotientDecl -> {
                    if (!bundledPrelude) {
                        throw LogicDiagnostic(declaration.span, "@primitive(\"quotient\") requires the bundled Prelude")
                    }
                    if (declaration.params.any { it.isContext || it.isGhost }) {
                        throw LogicDiagnostic(declaration.span, "quotient parameters must be ordinary parameters")
                    }
                    val scope = terms.bind(root, emptyList(), declaration.params)
                    val sort = terms.typeTerm(declaration.sort, scope)
                    DeclarationCandidate.Quotient(candidate(declaration.name, scope, sort, null), exported)
                }
                is FormalInterfaceDecl -> {
                    val name = qualified(declaration.name)
                    if (declaration.reference) return elaborateReferenceProtocol(declaration, name, terms)
                    val hidden = (declarationSlots[declaration] ?: logicSymbols(program, declaration))
                        .filter { it.checkedFamilyMemberOf == name && it.visibility != Visibility.PUBLIC }
                        .mapTo(linkedSetOf(), LogicSymbol::name)
                    elaborateInterfaceRecord(declaration, name, terms, kernel, hidden)
                }
                is FormalObjectDecl -> elaborateInterfaceObject(declaration, qualified(declaration.name), terms, kernel)
                is ClassDecl -> {
                    val name = qualified(declaration.name)
                    val indexed = bundledPrelude && name == IndexedObjectOperand.preludeName
                    val layoutRule = LName("lym.program.heap.separatedObjectFieldLayoutFromProduct")
                    if (kernel.environment.lookup(layoutRule) == null) throw LogicPendingDeclaration(layoutRule, declaration.span)
                    if (declaration.modality == ClassModality.ABSTRACT ||
                        declaration.interfaces.size > 1 || declaration.parent != null && declaration.interfaces.isNotEmpty() ||
                        declaration.members.any { it !is ClassMethod && (it !is ClassFieldInitializer || !it.field.parameter.isGhost) } ||
                        declaration.constructor.any { field ->
                            val parameter = field.parameter
                            parameter.isGhost || parameter.isContext || parameter.coercionRoles.isNotEmpty()
                        }) {
                        throw LogicDiagnostic(declaration.span,
                            "this checked fragment supports classes with primary constructor storage")
                    }
                    if (declaration.methods.any { method ->
                            method.isAbstract ||
                                method.declaredVisibility == Visibility.PRIVATE || method.declaredVisibility == Visibility.PROTECTED ||
                                method.declaration.decisionFor != null ||
                                method.declaration.intrinsic != null && (!indexed || method.declaration.indexedOperation == null) ||
                                (method.nominalKind().virtual && method.declaration.typeParams.isNotEmpty()) ||
                                method.declaration.typeParams.any { parameter -> declaration.typeParams.any { it.name == parameter.name } }
                        }) {
                        throw LogicDiagnostic(declaration.span,
                            "this checked fragment requires supported concrete members")
                    }
                    for (method in declaration.methods.filter { it.nominalKind().virtual }) {
                        val function = method.declaration
                        if (function.usesEffectWorker && (!function.noThrow || function.throwsTypes != null)) {
                            throw LogicDiagnostic(method.span, "this checked virtual slot requires the #nothrow exception carrier")
                        }
                        if (!function.usesEffectWorker || function.modifiers.any { it != FunModifier.TERMINATING } ||
                            function.hasDecreaseClause || function.noEscape.isNotEmpty() ||
                            function.params.any { it.isContext || it.isGhost } || method.receiverUniverse != null ||
                            function.mutualGroup != null || function.transparent) {
                            throw LogicDiagnostic(method.span,
                                "this virtual member fragment requires a concrete #nothrow worker with positional data parameters and optional preconditions")
                        }
                    }
                    val classScope = terms.bind(root, declaration.typeParams, emptyList())
                    val parameterTerms = if (declaration.modality == ClassModality.FINAL && declaration.parent == null &&
                        declaration.constructor.all { it.mutableField == true }) {
                        val universes = terms.usedUniverses()
                        // The reference contains only the address. Its type is known before checking mutable storage.
                        termElaborator(kernel.constructorTypeQueries(name, classScope.pi(type(0)), universes),
                            mapOf(name to LymTerm.Const(name, universes.map(::universeParam))))
                    } else terms
                    val parameters = declaration.constructor.map { (parameter, mutable) ->
                        if (parameter.fieldVisibility == Visibility.PROTECTED ||
                            (parameter.fieldVisibility == Visibility.INTERNAL && declaration.visibility == Visibility.PUBLIC)) {
                            throw LogicDiagnostic(parameter.span, "this checked class fragment supports public and private primary fields")
                        }
                        val storage = when (mutable) {
                            null -> NominalStorage.ARGUMENT
                            false -> NominalStorage.STABLE
                            true -> NominalStorage.MUTABLE
                        }
                        NominalParameter(parameter.name, parameterTerms.typeTerm(parameter.type, classScope), storage,
                            privateToOwner = parameter.fieldVisibility == Visibility.PRIVATE)
                    }
                    val parent = declaration.parent?.let { parent ->
                        val type = terms.typeTerm(parent.type, classScope)
                        val constructor = nominalParent(classScope.context, type)
                        if (constructor?.open != true || constructor.referenceProtocol) {
                            throw LogicDiagnostic(parent.span, "the parent must be an open checked nominal class")
                        }
                        if (parent.arguments.size != constructor.argumentTypes.size) {
                            throw LogicDiagnostic(parent.span, "wrong number of parent constructor arguments")
                        }
                        val scope = parameters.fold(classScope) { out, parameter -> out.extend(parameter.spelling, parameter.type) }
                        val arguments = parent.arguments.zip(constructor.argumentTypes).map { (expression, domain) ->
                            val pure = when (expression) {
                                is Expr.Name -> scope.local(expression.value) != null
                                is Expr.StringLiteral, is Expr.CharLiteral, is Expr.IntLiteral, is Expr.BoolLiteral, is Expr.UnitLiteral -> true
                                else -> false
                            }
                            if (!pure) throw LogicDiagnostic(expression.span, "parent argument needs a constructor parameter or a literal")
                            val expected = domain.weaken(parameters.size)
                            terms.expr(expression, scope, expected).also { kernel.checkTerm(scope.context, it, expected) }
                        }
                        NominalParent(type, arguments)
                    } ?: declaration.interfaces.singleOrNull()?.let { interfaceType ->
                        if (classScope.bindings.isNotEmpty() || terms.usedUniverses().isNotEmpty()) {
                            throw LogicDiagnostic(interfaceType.span, "reference protocol implementation needs a non-generic class")
                        }
                        val type = terms.typeTerm(interfaceType, classScope)
                        if (nominalParent(classScope.context, type)?.referenceProtocol != true) {
                            throw LogicDiagnostic(interfaceType.span, "the class needs an installed reference protocol")
                        }
                        NominalParent(type, emptyList())
                    }
                    val observations = elaborateNominalObservations(declaration, parameters, classScope, parameterTerms, kernel,
                        indexedObject, pendingEffectTargets)
                    DeclarationCandidate.NominalClass(name,
                        NominalClassRecipe(parameters, declaration.modality == ClassModality.OPEN, parent,
                            typeParameters = classScope.bindings,
                            universeParameters = (terms.usedUniverses() + parameterTerms.usedUniverses()).distinct(),
                            observations = observations), exported)
                }
                is InductiveClassDecl -> {
                    val header = familySignature(declaration, terms)
                    inductive(declaration, header, constructorTerms(UncheckedInductiveBlock(listOf(header))), mutual = false)
                }
                is MutualInductiveDecl -> {
                    val names = declaration.families.mapTo(hashSetOf()) { qualified(it.name) }
                    val signatures = declaration.families.map { family ->
                        try {
                            familySignature(family, termElaborator(kernel.typeQueries()))
                        } catch (pending: LogicPendingDeclaration) {
                            if (pending.dependency !in names) throw pending
                            throw LogicDiagnostic(pending.span, "mutual inductive headers cannot refer to their own group")
                        }
                    }
                    val universes = signatures.flatMap { it.universeParameters }.distinct().sorted()
                    val headers = signatures.map { UncheckedInductive(it.name, it.type, emptyList(), universes, it.parameterCount) }
                    val constructorTerms = constructorTerms(UncheckedInductiveBlock(headers))
                    DeclarationCandidate.MutualInductives(declaration.families.zip(headers).map { (family, header) ->
                        inductive(family, header, constructorTerms, mutual = true)
                    })
                }
                is TypeAliasDecl -> {
                    val scope = terms.bind(root, declaration.typeParams, declaration.params)
                    val value = terms.typeTerm(declaration.body, scope)
                    val sort = kernel.whnf(scope.context, kernel.infer(scope.context, value)) as? LymTerm.Sort
                        ?: throw LogicDiagnostic(declaration.body.span, "a type alias must denote a type")
                    DeclarationCandidate.Definition(candidate(declaration.name, scope, sort, value), exported, exportEquation = true, typeAlias = true)
                }
                is TopValDecl -> {
                    val declared = declaration.type?.let { terms.typeTerm(it, root) }
                    terms.grouping.expect(declaration.value, terms.grouping.type(declaration.type))
                    val runtime = terms.valueInitializer(declaration.value, root, declared)
                    val value = runtime?.term ?: terms.expr(declaration.value, root, declared)
                    val type = declared ?: kernel.infer(root.context, value)
                    if (runtime != null && !kernel.isTypeBinding(root.context, type) && !terms.isProofType(root, type)) {
                        programValueCandidate(qualified(declaration.name), type, runtime, terms, declaration.span,
                            exported, declaration.transparent)
                    } else {
                        DeclarationCandidate.Definition(candidate(declaration.name, root, type, value), exported,
                            exportEquation = declaration.transparent)
                    }
                }
                is FunDecl -> {
                    if (!bundledPrelude) declaration.intrinsic?.let {
                        throw LogicDiagnostic(it.span, "@intrinsic is reserved for the bundled Prelude")
                    }
                    val indexedOperation = declaration.indexedOperation
                    if (indexedOperation != null && (declaration.body != null || declaration.proofBody != null ||
                            nominalWorker != IndexedObjectOperand.preludeName.child(declaration.name.substringAfterLast('.')) ||
                            declaration.isTotal || declaration.isGhost ||
                            declaration.params.size != indexedOperation.arity || !declaration.noThrow ||
                            FunModifier.TERMINATING !in declaration.modifiers || declaration.contracts.isNotEmpty() ||
                            declaration.params.any { it.isContext })) {
                        throw LogicDiagnostic(declaration.span,
                            "${indexedOperation.intrinsic} requires a body-less #terminating #nothrow indexed method with its checked operands")
                    }
                    val worker = if (declaration.usesEffectGroupWorker) {
                        if (nominalWorker != null) {
                            throw LogicDiagnostic(declaration.span, "a contracted parameter group needs a top-level function")
                        }
                        declaration.effectGroupWorker()
                    } else declaration
                    if (!worker.usesEffectWorker) terms.grouping.definition(worker)
                    val parameters = terms.bind(root, worker.typeParams, worker.params)
                    val returnType = terms.typeTerm(worker.returnType, parameters)
                    if (declaration.params.firstOrNull()?.isInterfaceReceiver == true) {
                        declaration.decisionFor?.let {
                            terms.checkDecisionMember(it, returnType, parameters, declaration.params.size - 1)
                        }
                        declaration.operatorSpec?.let {
                            if (it.token in logicalOperatorTokens || it.token == "==")
                                throw LogicDiagnostic(it.span, "reserved operator cannot be a derived member")
                        }
                    }
                    declaration.comparisonToken?.let { token ->
                        val relation = token in orderOperators && returnType == prop()
                        if (!relation && (!declaration.isTotal || declaration.isGhost ||
                            !kernel.isTypeDefEq(parameters.context, returnType, CorePrelude.boolType()))) {
                            throw LogicDiagnostic(declaration.span, "comparison operator '$token' requires a total function returning Bool")
                        }
                    }
                    val tacticReferences = declaration.tacticAnnotation?.let { span ->
                        if (!declaration.isTotal || declaration.extensionMemberName != null ||
                            nominalWorker != null || declaration.mutualGroup != null) {
                            throw LogicDiagnostic(span, "@tactic requires a top-level total fun without a receiver")
                        }
                        if (!kernel.isTypeDefEq(parameters.context, returnType, LymTerm.Const(proofPlanName))) {
                            throw LogicDiagnostic(span, "@tactic must return lym.proof.plan.ProofPlan")
                        }
                        declaration.params.mapIndexedNotNull { index, parameter ->
                            val slot = declaration.typeParams.size + index
                            val domain = parameters.bindings[slot].type.weaken(parameters.bindings.size - slot)
                            val reference = kernel.isTypeDefEq(parameters.context, domain, LymTerm.Const(proofReferenceName))
                            if (reference && parameter.isContext) {
                                throw LogicDiagnostic(parameter.span, "@tactic ProofRef parameters must be explicit")
                            }
                            slot.takeIf { reference }
                        }
                    }
                    if (declaration.usesEffectWorker) {
                        val workerName = nominalWorker ?: qualified(declaration)
                        if (declaration.mutualGroup != null) {
                            throw LogicDiagnostic(declaration.span, "a mutual group must be checked together")
                        }
                        val prepared = prepareEffectSource(worker, workerName, terms, parameters, returnType, kernel,
                            exceptionClass, nominalField, inheritedVirtualArguments, virtual = workerName != qualified(declaration),
                            checksInheritedVirtualEntry = checksInheritedVirtualEntry) { clause, prefix ->
                            runtimeRequirementFailure(clause, prefix, terms, kernel.typeQueries(), nominalAllocation, exceptionClass)
                        }
                        val peers = if (symbols.any { it.name == workerName && it.member == null }) {
                            mapOf(workerName to prepared.signature)
                        } else emptyMap()
                        return elaborateEffectBodies(listOf(prepared)) { member, carrier, observations ->
                            val bodyTerms = termElaborator(kernel.typeQueries(), observations = observations)
                            elaborateEffectBody(member, bodyTerms, kernel, nominalField, nominalAllocation, nominalArraySlot,
                                runtimeFailure, exceptionClass, exceptionView, exceptionUpcast, exceptionLineage,
                                pendingEffectTargets, effectCall, nominalConstructorCall, peers, carrier, indexedObject, indexedOperation,
                                literalTerms = if (nominalWorker == null) {
                                    { termElaborator(kernel.typeQueries(), observations = observations) }
                                } else null,
                                tryCertifiedResult = observations.tryCertifiedResult && workerName == qualified(declaration) &&
                                    workerName !in virtualMembers)
                        }.single()
                    }
                    val definesType = declaration.isTotal && kernel.whnf(parameters.context, returnType) is LymTerm.Sort
                    if (!declaration.isGhost && !definesType && declaration.tacticAnnotation == null) {
                        return elaboratePureProgram(declaration, qualified(declaration), terms, parameters, returnType,
                            kernel, decisionClaim(declaration, onLookup), nominalAllocation, exceptionClass, nominalField)
                    }
                    if (declaration.contracts.any { (!declaration.isGhost && declaration.tacticAnnotation == null) || it !is Requires } ||
                        declaration.hasAccessBound ||
                        declaration.hasDecreaseClause || declaration.noThrowProof != null || declaration.noEscape.isNotEmpty() ||
                        declaration.throwsTypes != null || declaration.intrinsic != null || declaration.decisionFor != null ||
                        declaration.coercionRoles.isNotEmpty() || declaration.mutualGroup != null) {
                        throw LogicDiagnostic(declaration.span, "annotated definition requires the corresponding verification phase")
                    }
                    val bound = terms.bindRequirements(declaration, parameters)
                    val scope = bound.scope
                    val requirements = bound.signatures
                    val result = returnType.weaken(scope.bindings.size - parameters.bindings.size)
                    val name = qualified(declaration)
                    terms.totalDefinition = TotalDefinition(name, requirements)
                    val body = declaration.body?.let { terms.logicalDefinition(it, scope, result, declaration.typeParams.size, name) }
                        ?: declaration.proofBody?.let {
                            scope.lambda(terms.prove(it, scope, result))
                        }
                        ?: throw LogicDiagnostic(declaration.span, "logical definition requires a body")
                    DeclarationCandidate.Definition(
                        UncheckedDeclaration(name, scope.pi(result), body, universeParameters = terms.usedUniverses()),
                        exported, exportEquation = declaration.transparent,
                        callSignature = CallableSignature(
                            CallPhase.LOGIC_ONLY, declaration.typeParams.size, parameters.bindings.size, requirements,
                            contextParameters = declaration.contextParameterPositions(), ghostParameters = declaration.ghostParameterPositions(),
                            tacticReferenceParameters = tacticReferences,
                        ),
                    )
                }
                else -> throw LogicDiagnostic(declaration.span, "declaration is outside the logical bootstrap fragment")
            }
        } catch (e: CoreKernelException) {
            throw LogicDiagnostic(declaration.span, e.message ?: "core type query failed").also { it.initCause(e) }
        }
    }
}

internal sealed interface LocalBoundEffectMethod {
    val receiver: SirValue.Local

    data class Registered(val method: EffectBoundMethod, override val receiver: SirValue.Local) : LocalBoundEffectMethod
    data class Virtual(val call: VirtualEffectCall, override val receiver: SirValue.Local) : LocalBoundEffectMethod

    fun receiverValue(scope: LogicScope): PureValue =
        PureValue(receiver, bound(scope.bindings.lastIndex - receiver.index))
}

/** Source names can expire independently of their Core slots, for example on leaving a value block. */
@ConsistentCopyVisibility
internal data class LexicalBindings private constructor(
    val entries: PersistentList<CoreBinding>,
    val latest: PersistentMap<String, Int>,
) {
    fun append(binding: CoreBinding) = LexicalBindings(entries.add(binding),
        binding.nameHint?.let { latest.put(it, entries.size) } ?: latest)

    /** Restore the visible prefix and keep the actual types of the anonymous tail. */
    fun namesFrom(outer: LexicalBindings, shared: Int = outer.entries.size, suppressed: Set<String> = emptySet()): LexicalBindings {
        val prefix = if (shared == outer.entries.size && suppressed.isEmpty()) outer else {
            var visible = empty
            for (position in 0 until shared) {
                val entry = outer.entries[position]
                visible = visible.append(if (entry.nameHint in suppressed) CoreBinding(entry.type) else entry)
            }
            visible
        }
        if (shared == entries.size) return prefix
        val result = prefix.entries.builder()
        for (position in shared until entries.size) result.add(CoreBinding(entries[position].type))
        return LexicalBindings(result.build(), prefix.latest)
    }

    companion object {
        val empty = LexicalBindings(persistentListOf(), persistentHashMapOf())
    }
}

internal data class LogicScope(
    private val lexical: LexicalBindings = LexicalBindings.empty,
    val context: CoreContext = CoreContext.empty,
    val recursion: StructuralCall? = null,
    val matchDepth: Int = 0,
    val proofBranch: LName? = null,
    private val proofInductionOrigins: PersistentMap<Int, ProofInductionOrigin> = persistentHashMapOf(),
    private val aliases: PersistentMap<String, ScopedValue> = persistentMapOf(),
    private val programLocals: PersistentMap<Int, ProgramLocalDefinition> = persistentHashMapOf(),
    val groupedParameters: PersistentMap<Int, ApplicationGroups> = persistentHashMapOf(),
    val dynamicGroupCalls: PersistentMap<Int, DynamicGroupCall> = persistentHashMapOf(),
    val pendingPostconditions: PersistentMap<Int, LocalCallProof> = persistentHashMapOf(),
    private val evaluationObservations: PersistentMap<Int, EffectEvaluationObservation> = persistentHashMapOf(),
    private val hiddenBindings: Set<Int> = emptySet(),
    private val anonymousProofBindings: Set<Int> = emptySet(),
    private val facts: PersistentList<FactGroup> = persistentListOf(),
    private val contextBindings: PersistentMap<Int, Int> = persistentMapOf(),
    private val contextDepth: Int = 0,
    val instanceRules: List<ScopedInstanceRule> = emptyList(),
    private val scopedCoercions: Map<CoercionRole, List<LName>> = emptyMap(),
    private val boundMethods: PersistentMap<Int, LocalBoundEffectMethod> = persistentHashMapOf(),
    private val ghostBindings: PersistentSet<Int> = persistentHashSetOf(),
    val ghostLoop: GhostLoopFrame? = null,
    val heapObservation: LogicalHeapObservationScope? = null,
    val entryFieldSlots: Map<Pair<Int, NominalFieldName>, Int> = emptyMap(),
    private val heapValues: PersistentMap<String, ScopedHeapValue> = persistentHashMapOf(),
    private val heapFacts: PersistentMap<String, ScopedHeapFact> = persistentHashMapOf(),
    /** Slots of the declared parents currently in scope inside an interface telescope. */
    val interfaceParents: IntRange? = null,
    val interfaceReceiver: Int? = null,
    /** Earlier operator fields are available to laws before the record itself exists. */
    val interfaceOperators: Map<LName, Int> = emptyMap(),
    // Keep an expired capture's spelling reserved until a new local shadows it.
    private val unavailableProofNames: Map<String, SourceSpan> = emptyMap(),
) {
    val bindings: List<CoreBinding> get() = lexical.entries

    internal data class ScopedHeapValue(val value: LymTerm, val types: Map<SirProofHeapInput, LymTerm>, val depth: Int)
    internal data class ScopedHeapFact(val predicate: SirHeapPredicate, val types: Map<SirProofHeapInput, LymTerm>, val depth: Int)
    internal data class ScopedValue(
        val term: LymTerm?,
        val depth: Int,
        val shadowsBefore: Int,
        val match: Int?,
        val contextDepth: Int? = null,
        val isGhost: Boolean = false,
        val parameterGroups: ApplicationGroups? = null,
        val effectGroup: EffectGroupPrefix? = null,
        val ghostVariable: GhostVariable? = null,
        val deferred: SourceSpan? = null,
    )
    internal sealed interface FactGroup {
        val depth: Int
        val proofs: List<LymTerm>
        data class Given(val proof: LymTerm, override val depth: Int, val constructorEquation: Boolean) : FactGroup {
            override val proofs = listOf(proof)
        }
        class Derived(override val depth: Int, derive: () -> List<LymTerm>) : FactGroup {
            override val proofs by lazy(LazyThreadSafetyMode.NONE, derive)
        }

        fun rebase(newDepth: Int, transform: (LymTerm) -> LymTerm?): FactGroup? = when (this) {
            is Given -> transform(proof)?.let { copy(proof = it, depth = newDepth) }
            is Derived -> Derived(newDepth) { proofs.mapNotNull(transform) }
        }
    }
    internal data class ProofInductionOrigin(val constructor: LName, val fieldOffset: Int, val fieldPosition: Int)

    fun entryField(receiver: LymTerm, field: NominalFieldName): LymTerm? =
        localPosition(receiver)?.let { entryFieldSlots[it to field] }?.let(::valueAt)

    fun enterMatch(constructor: LName) = copy(matchDepth = matchDepth + 1, proofBranch = constructor)

    fun withInductionOrigin(position: Int, constructor: LName, fieldOffset: Int, fieldPosition: Int) =
        copy(proofInductionOrigins = proofInductionOrigins.put(position, ProofInductionOrigin(constructor, fieldOffset, fieldPosition)))

    fun inductionOrigin(position: Int): ProofInductionOrigin? = proofInductionOrigins[position]

    fun withAnonymousProofBinding(position: Int) = copy(anonymousProofBindings = anonymousProofBindings + position)

    fun proofBindingPositions(): List<Int> {
        return bindings.indices.filter { position ->
            position !in hiddenBindings && bindings[position].nameHint?.let { name ->
                name !in unavailableProofNames &&
                    lexical.latest[name] == position && aliases[name]?.let { position < it.shadowsBefore } != true
            } != false
        }
    }

    fun proofBindingAliases(): Map<Int, String> = buildMap {
        for (name in aliases.keys) {
            if (name in unavailableProofNames || effectGroup(name) != null || hasDeferredWitness(name)) continue
            val position = local(name)?.let(::localPosition) ?: continue
            put(position, name)
        }
    }

    fun extend(
        name: String?, type: LymTerm, isContext: Boolean = false, contextBinderDepth: Int = contextDepth, isGhost: Boolean = false,
        parameterGroups: ApplicationGroups? = null,
    ): LogicScope {
        val extended = context.extend(name, type)
        return copy(
            lexical = lexical.append(checkNotNull(extended.lookup(0))), context = extended,
            groupedParameters = if (parameterGroups == null) groupedParameters else groupedParameters.put(bindings.size, parameterGroups),
            contextBindings = if (isContext) contextBindings.put(bindings.size, contextBinderDepth) else contextBindings,
            ghostBindings = if (isGhost) ghostBindings.add(bindings.size) else ghostBindings,
            unavailableProofNames = namesAfterBinding(name),
        )
    }

    fun isGhostBinding(position: Int): Boolean = position in ghostBindings

    fun enterContextFrame(): LogicScope = copy(contextDepth = contextDepth + 1)

    fun contextDepthOf(position: Int): Int? = contextBindings[position]

    fun hasContextBindings(): Boolean = contextBindings.isNotEmpty() || contextDepth > 0

    fun activateInstance(rule: InstanceRule): LogicScope {
        if (instanceRules.any { it.depth == contextDepth && it.rule.name == rule.name }) return this
        return copy(instanceRules = instanceRules + ScopedInstanceRule(rule, contextDepth))
    }

    fun activatedCoercions(role: CoercionRole): List<LName> = scopedCoercions[role].orEmpty()

    fun activateCoercion(role: CoercionRole, name: LName): LogicScope {
        val active = activatedCoercions(role)
        if (name in active) return this
        return copy(scopedCoercions = scopedCoercions + (role to (active + name)))
    }

    fun bindMethod(name: String?, type: LymTerm, captured: LocalBoundEffectMethod): LogicScope =
        extend(name, type).copy(boundMethods = boundMethods.put(bindings.size, captured))

    fun boundMethodAt(position: Int): LocalBoundEffectMethod? = boundMethods[position]

    fun visibleContextBindings(): Sequence<LexicalContextBinding> = sequence {
        for ((position, depth) in contextBindings) {
            val name = bindings[position].nameHint ?: continue
            if (name in unavailableProofNames) continue
            if (aliases[name]?.let { it.isGhost && position < it.shadowsBefore } == true) continue
            if (local(name)?.let(::localPosition) == position) yield(LexicalContextBinding(name, position, depth))
        }
        for ((name, alias) in aliases) {
            if (name in unavailableProofNames) continue
            val depth = alias.contextDepth ?: continue
            if (lastNamedPosition(name) >= alias.shadowsBefore) continue
            val position = local(name)?.let(::localPosition) ?: continue
            yield(LexicalContextBinding(name, position, depth))
        }
    }.sortedByDescending { it.depth }.distinctBy { it.position }

    fun visibleContextPositions(): Sequence<Int> = visibleContextBindings().map { it.position }

    fun withContextAlias(name: String, position: Int, groups: ApplicationGroups? = groupedParameters[position]): LogicScope {
        val size = bindings.size
        val alias = ScopedValue(valueAt(position), size, size, match = null, contextDepth = contextDepth, parameterGroups = groups)
        return copy(aliases = aliases.put(name, alias), unavailableProofNames = namesAfterBinding(name),
            groupedParameters = if (groups == null) groupedParameters else groupedParameters.put(position, groups))
    }

    fun withAlias(name: String, term: LymTerm, match: Int? = null, isGhost: Boolean = false) =
        copy(aliases = aliases.put(name, ScopedValue(term, bindings.size, bindings.size, match, isGhost = isGhost)),
            heapValues = heapValues.remove(name), heapFacts = heapFacts.remove(name), unavailableProofNames = namesAfterBinding(name))

    fun withGhostVariable(variable: GhostVariable, value: LymTerm): LogicScope {
        val scope = withAlias(variable.name, value, isGhost = true)
        val alias = scope.aliases.getValue(variable.name).copy(ghostVariable = variable)
        return scope.copy(aliases = scope.aliases.put(variable.name, alias))
    }

    fun ghostVariable(name: String): GhostVariable? = visibleAlias(name)?.ghostVariable

    fun deferWitness(name: String, variable: GhostVariable?, span: SourceSpan): LogicScope =
        copy(aliases = aliases.put(name, ScopedValue(null, bindings.size, bindings.size, match = null,
            isGhost = true, ghostVariable = variable, deferred = span)), heapValues = heapValues.remove(name),
            heapFacts = heapFacts.remove(name), unavailableProofNames = namesAfterBinding(name))

    fun hasDeferredWitness(name: String): Boolean = visibleAlias(name)?.deferred != null

    fun newGhostLocals(previous: LogicScope): List<String> = aliases.keys.filter { name ->
        val value = visibleAlias(name)
        value != null && value.isGhost && value !== previous.visibleAlias(name)
    }

    fun newGhostFacts(previous: LogicScope): List<LymTerm> =
        facts.drop(previous.facts.size).flatMap { group ->
            group.proofs.map { it.weaken(bindings.size - group.depth) }
        }

    /** An alias may present a grouped type without introducing a new runtime slot. */
    fun withLocalGroups(name: String, slot: Int, groups: ApplicationGroups?): LogicScope {
        if (groups == null) return this
        val alias = visibleAlias(name)
        return if (alias == null) copy(groupedParameters = groupedParameters.put(slot, groups))
        else copy(aliases = aliases.put(name, alias.copy(parameterGroups = groups)))
    }

    private fun visibleAlias(name: String): ScopedValue? =
        aliases[name]?.takeIf { lastNamedPosition(name) < it.shadowsBefore }

    fun hasLocalName(name: String): Boolean = lastNamedPosition(name) >= 0 || visibleAlias(name) != null

    fun localGroups(name: String): ApplicationGroups? {
        val alias = visibleAlias(name)
        return if (alias != null) alias.parameterGroups else groupedParameters[lastNamedPosition(name)]
    }

    fun aliasGroups(name: String): ApplicationGroups? = visibleAlias(name)?.parameterGroups

    fun withGroupBinding(name: String, groups: ApplicationGroups?): LogicScope =
        copy(aliases = aliases.put(name, ScopedValue(null, bindings.size, bindings.size, match = null, parameterGroups = groups)))

    fun withEffectGroup(name: String, prefix: EffectGroupPrefix): LogicScope =
        copy(aliases = aliases.put(name, ScopedValue(null, bindings.size, bindings.size, match = null,
            parameterGroups = prefix.groups.drop(prefix.next), effectGroup = prefix)),
            heapValues = heapValues.remove(name), heapFacts = heapFacts.remove(name), unavailableProofNames = namesAfterBinding(name))

    fun effectGroup(name: String): EffectGroupPrefix? = visibleAlias(name)?.effectGroup

    fun aliasGroups(expression: Expr): ApplicationGroups? {
        if (aliases.isEmpty()) return null
        var head = expression
        var applications = 0
        while (head is Expr.Call) {
            head = head.callee
            applications++
        }
        val groups = aliasGroups((head as? Expr.Name)?.value ?: return null)
        return if (applications == 0) groups else groups?.drop(applications)
    }

    fun withHeapValue(name: String, value: LymTerm, types: Map<SirProofHeapInput, LymTerm>): LogicScope =
        copy(aliases = aliases.remove(name), heapValues = heapValues.put(name, ScopedHeapValue(value, types, bindings.size)),
            heapFacts = heapFacts.remove(name), unavailableProofNames = namesAfterBinding(name))

    fun heapValue(name: String): ScopedHeapValue? = heapValues[name]?.takeIf { value ->
        lastNamedPosition(name) < value.depth
    }

    fun withHeapFact(name: String, predicate: SirHeapPredicate, types: Map<SirProofHeapInput, LymTerm>): LogicScope =
        copy(aliases = aliases.remove(name), heapValues = heapValues.remove(name),
            heapFacts = heapFacts.put(name, ScopedHeapFact(predicate, types, bindings.size)),
            unavailableProofNames = namesAfterBinding(name))

    fun heapFact(name: String): ScopedHeapFact? = heapFacts[name]?.takeIf { fact ->
        lastNamedPosition(name) < fact.depth
    }

    fun bindProgramLocal(
        name: String, type: LymTerm, initializer: LymTerm, isContext: Boolean = false, isGhost: Boolean = false,
        parameterGroups: ApplicationGroups? = null,
    ): LogicScope =
        extend(name, type, isContext, isGhost = isGhost, parameterGroups = parameterGroups).copy(
            programLocals = programLocals.put(bindings.size, ProgramLocalDefinition(type, initializer)),
        )

    fun withProgramLocalAlias(name: String, position: Int, definition: ProgramLocalDefinition): LogicScope {
        val defined = copy(programLocals = programLocals.put(position, definition))
        return defined.withAlias(name, defined.valueAt(position))
    }

    fun withPendingPostcondition(value: PureValue): LogicScope {
        if (value.remainingPostGroups == 0 || value.postconditionProof == null) return this
        val pending = LocalCallProof(value.postconditionProof, value.remainingPostGroups)
        return copy(pendingPostconditions = pendingPostconditions.put(bindings.lastIndex, pending))
    }

    fun programLocalDefinition(position: Int): ProgramLocalDefinition? = programLocals[position]

    fun programLocalUse(position: Int): LymTerm? =
        programLocalDefinition(position)?.use(bindings.lastIndex - position)

    fun valueAt(position: Int): LymTerm =
        programLocalUse(position) ?: bound(bindings.lastIndex - position, bindings[position].nameHint)

    fun localPosition(term: LymTerm): Int? {
        val variable = when (term) {
            is LymTerm.BVar -> term
            is LymTerm.Let -> term.value as? LymTerm.BVar
            else -> null
        } ?: return null
        val position = bindings.lastIndex - variable.index
        if (position !in bindings.indices || position in hiddenBindings) return null
        return position.takeIf { term is LymTerm.BVar || term == programLocalUse(position) }
    }

    fun abstractProgramLocals(term: LymTerm, depth: Int, positions: Set<Int>): LymTerm {
        if (programLocals.isEmpty()) return term
        var result = term
        for (position in positions.filter { it < depth }.sortedDescending()) {
            val definition = programLocals[position] ?: continue
            val index = depth - 1 - position
            val body = result.abstractOccurrences(definition.use(index)) ?: continue
            result = body.instantiateArguments(listOf(bound(index)))
        }
        return result
    }

    fun withFact(proof: LymTerm, constructorEquation: Boolean = false) =
        copy(facts = facts.add(FactGroup.Given(proof, bindings.size, constructorEquation)))

    /** Derived evidence is scoped to the original branch. Do not compare unrelated
     * conditions unless the branch actually asks for its consequences. */
    fun withDerivedFacts(derive: () -> List<LymTerm>) =
        copy(facts = facts.add(FactGroup.Derived(bindings.size, derive)))

    fun constructorEquations(): Sequence<LymTerm> = facts.asReversed().asSequence()
        .filterIsInstance<FactGroup.Given>().filter { it.constructorEquation }.map { it.proof.weaken(bindings.size - it.depth) }

    fun withEvaluationObservation(position: Int, observation: EffectEvaluationObservation) =
        copy(evaluationObservations = evaluationObservations.put(position, observation))

    fun evaluationObservation(position: Int): EffectEvaluationObservation? = evaluationObservations[position]

    /** Keep the appended Core reply slots, while ending the lifetime of their source names and facts. */
    fun leaveValueBlock(outer: LogicScope): LogicScope = copy(
        lexical = lexical.namesFrom(outer.lexical),
        proofBranch = outer.proofBranch,
        proofInductionOrigins = outer.proofInductionOrigins,
        aliases = outer.aliases,
        ghostLoop = outer.ghostLoop,
        facts = outer.facts,
        heapValues = outer.heapValues,
        heapFacts = outer.heapFacts,
        contextBindings = outer.contextBindings,
        contextDepth = outer.contextDepth,
        instanceRules = outer.instanceRules,
        scopedCoercions = outer.scopedCoercions,
        unavailableProofNames = outer.unavailableProofNames,
    )

    /** Select lexical names while retaining the reached goal and every actual proof binder. */
    fun proofNamesFrom(outer: LogicScope): LogicScope = leaveValueBlock(outer).copy(
        anonymousProofBindings = anonymousProofBindings + (outer.bindings.size until bindings.size),
        hiddenBindings = outer.hiddenBindings + hiddenBindings.filter { it >= outer.bindings.size },
        proofBranch = proofBranch,
        proofInductionOrigins = proofInductionOrigins,
    )

    fun enterProofBlock(captured: LogicScope, span: SourceSpan): LogicScope {
        val shared = context.sharedPrefixSize(captured.context)
        val retainsCapture = shared == captured.bindings.size
        if (retainsCapture && hiddenBindings.containsAll(captured.hiddenBindings)) {
            return proofNamesFrom(captured).copy(facts = (facts + captured.facts).distinct().toPersistentList(), hiddenBindings = hiddenBindings)
        }

        fun LymTerm.inSharedScope(depth: Int): LymTerm? = withoutInnerBinders(maxOf(0, depth - shared))
        val capturedAliases = buildMap {
            for ((name, alias) in captured.aliases) {
                val retained = alias.term?.inSharedScope(alias.depth) ?: continue
                put(name, alias.copy(term = retained, depth = minOf(alias.depth, shared),
                    shadowsBefore = minOf(alias.shadowsBefore, shared), match = alias.match.takeIf { retainsCapture }))
            }
        }
        val capturedHeapValues = captured.heapValues.filterValues { it.depth <= shared }
        val capturedHeapFacts = captured.heapFacts.filterValues { it.depth <= shared }
        val lastNamedBinding = captured.lexical.latest
        val unavailable = captured.unavailableProofNames.toMutableMap()
        val hiddenNames = mutableSetOf<String>()
        val capturedNames = lastNamedBinding.keys + captured.aliases.keys + captured.heapValues.keys + captured.heapFacts.keys
        for (name in capturedNames) {
            val position = lastNamedBinding[name] ?: -1
            val lost = when {
                captured.heapValues[name]?.let { position < it.depth } == true -> name !in capturedHeapValues
                captured.heapFacts[name]?.let { position < it.depth } == true -> name !in capturedHeapFacts
                captured.aliases[name]?.let { position < it.shadowsBefore } == true -> name !in capturedAliases
                position in captured.hiddenBindings -> {
                    hiddenNames.add(name)
                    false
                }
                else -> position >= shared
            }
            if (lost) unavailable.putIfAbsent(name, span)
        }
        val capturedFacts = captured.facts.mapNotNull { fact ->
            if (fact.depth <= shared) fact else fact.rebase(shared) { it.inSharedScope(fact.depth) }
        }
        val suppressedNames = hiddenNames + unavailable.keys
        val suppressedBindings = proofBindingPositions().filter {
            it < shared && bindings[it].nameHint != null && captured.bindings[it].nameHint in suppressedNames
        }
        return copy(
            lexical = lexical.namesFrom(captured.lexical, shared, suppressedNames),
            aliases = (capturedAliases - hiddenNames).toPersistentMap(),
            anonymousProofBindings = anonymousProofBindings + (shared until bindings.size) + suppressedBindings,
            facts = (facts + capturedFacts).distinct().toPersistentList(),
            heapValues = (capturedHeapValues - suppressedNames).toPersistentMap(),
            heapFacts = (capturedHeapFacts - suppressedNames).toPersistentMap(),
            contextBindings = captured.contextBindings.filterKeys { it < shared }.toPersistentMap(),
            contextDepth = captured.contextDepth,
            instanceRules = captured.instanceRules,
            scopedCoercions = captured.scopedCoercions,
            unavailableProofNames = unavailable,
        )
    }

    fun localFacts(): Sequence<LymTerm> = sequence {
        for (fact in facts.asReversed()) {
            for (proof in fact.proofs.asReversed()) yield(proof.weaken(bindings.size - fact.depth))
        }
    }

    fun localEvidence(includeGhostValues: () -> Boolean = { false }): Sequence<LymTerm> = sequence {
        yieldAll(localFacts())
        val names = mutableSetOf<String>()
        for (position in bindings.indices.reversed()) {
            val name = bindings[position].nameHint
            if (name != null && name !in unavailableProofNames && names.add(name) && effectGroup(name) == null && !hasDeferredWitness(name)) {
                local(name)?.let { yield(it) }
            }
            if (name == null && position in anonymousProofBindings && position !in hiddenBindings) yield(valueAt(position))
        }
        if (includeGhostValues()) {
            for ((name, alias) in aliases) {
                if (alias.isGhost && alias.deferred == null && name !in unavailableProofNames && names.add(name)) local(name)?.let { yield(it) }
            }
        }
    }

    fun refineAliases(outerDepth: Int, replacements: Map<Int, LymTerm>): LogicScope {
        if (aliases.isEmpty() || replacements.isEmpty()) return this
        val arguments = refinementArguments(outerDepth, replacements)
        return copy(aliases = aliases.mapValues { (_, alias) ->
            val term = alias.term?.weaken(outerDepth - alias.depth) ?: return@mapValues alias
            val abstracted = abstractProgramLocals(term, outerDepth, replacements.keys)
            alias.copy(term = abstracted.instantiateArguments(arguments), depth = bindings.size)
        }.toPersistentMap())
    }

    fun refineFacts(outerDepth: Int, replacements: Map<Int, LymTerm>): LogicScope {
        if (facts.isEmpty() || replacements.isEmpty()) return this
        val arguments = refinementArguments(outerDepth, replacements)
        return copy(facts = facts.map { fact ->
            // The motive generalizes a whole evaluated local, including its initializer.
            // Replacing only the slot in its let would leave the old value in the proof.
            checkNotNull(fact.rebase(bindings.size) { proof ->
                val lifted = proof.weaken(outerDepth - fact.depth)
                val abstracted = abstractProgramLocals(lifted, outerDepth, replacements.keys)
                abstracted.instantiateArguments(arguments)
            })
        }.toPersistentList())
    }

    private fun refinementArguments(outerDepth: Int, replacements: Map<Int, LymTerm>): List<LymTerm> =
        List(outerDepth) { position -> replacements[position] ?: bound(bindings.lastIndex - position) }
    fun hideBindings(positions: List<Int>) = if (positions.isEmpty()) this else copy(hiddenBindings = hiddenBindings + positions)

    fun usesBinding(position: Int, target: LymTerm?): Boolean {
        // Recursive calls use the checked field-to-hypothesis mapping. The presence
        // of a recursion scope does not turn its unnamed hypotheses into data.
        if (recursion != null && inductionOrigin(position) == null) return true
        if (target?.usesOuterBinder(bindings.lastIndex - position) == true) return true
        if (aliases.values.any { it.depth > position && it.term?.usesOuterBinder(it.depth - 1 - position) != false }) return true
        if (facts.any { fact -> fact.depth > position && fact.proofs.any { it.usesOuterBinder(fact.depth - 1 - position) } }) return true
        return (position + 1 until bindings.size).any { bindings[it].type.usesOuterBinder(it - 1 - position) }
    }

    fun pi(result: LymTerm, from: Int = 0): LymTerm =
        bindings.subList(from, bindings.size).foldRight(result) { b, body -> LymTerm.Pi(b.nameHint, b.type, body) }
    fun lambda(result: LymTerm, from: Int = 0): LymTerm =
        bindings.subList(from, bindings.size).foldRight(result) { b, body -> LymTerm.Lam(b.nameHint, b.type, body) }
    fun lastNamedPosition(name: String): Int = lexical.latest[name] ?: -1
    fun local(name: String): LymTerm? = lookupLocal(name, null)

    fun runtimeLocal(name: String, span: SourceSpan): LymTerm? {
        if (heapValue(name) != null || heapFact(name) != null) {
            throw LogicDiagnostic(span, "ghost heap binding '$name' cannot be used as a runtime value")
        }
        return lookupLocal(name) {
            throw StaticValueRequired(span, "ghost binding '$name' cannot be used as a runtime value")
        }
    }

    fun isGhostLocal(name: String): Boolean {
        var ghost = false
        lookupLocal(name) {
            ghost = true
            null
        }
        return ghost
    }

    private fun lookupLocal(name: String, onGhost: (() -> LymTerm?)?): LymTerm? {
        unavailableProofNames[name]?.let {
            throw LogicDiagnostic(it, "captured binding '$name' is unavailable in the selected goal")
        }
        val alias = visibleAlias(name)
        if (alias != null) {
            if (alias.isGhost && onGhost != null) return onGhost()
            alias.deferred?.let { throw LogicDiagnostic(it, "ghost binding '$name' needs its loop witness in a proof") }
            return alias.term?.weaken(bindings.size - alias.depth)
                ?: throw LogicDiagnostic(checkNotNull(alias.effectGroup).span, "a contracted parameter group can only be applied or copied locally")
        }
        val pos = lastNamedPosition(name)
        if (pos < 0 || pos in hiddenBindings) return null
        if (isGhostBinding(pos) && onGhost != null) return onGhost()
        return valueAt(pos)
    }

    private fun namesAfterBinding(name: String?): Map<String, SourceSpan> =
        if (name != null && name in unavailableProofNames) unavailableProofNames - name else unavailableProofNames

    fun matchedSubject(name: String): Int? =
        visibleAlias(name)?.match
}
