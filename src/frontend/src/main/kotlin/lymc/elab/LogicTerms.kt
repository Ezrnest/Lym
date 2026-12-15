package lymc.elab

import java.math.BigInteger
import java.util.IdentityHashMap
import lymc.core.*
import lymc.elab.proof.Equality
import lymc.elab.proof.RewriteDirection
import lymc.elab.proof.RewriteRule
import lymc.elab.proof.SelectedRuleGroup
import lymc.elab.proof.SourceProofPlan
import lymc.elab.proof.rewriteEqualityGoal
import lymc.frontend.ContextTrace
import lymc.frontend.Lexer
import lymc.frontend.SourceOperators
import lymc.frontend.SourceSpan
import lymc.frontend.TacticLimits
import lymc.frontend.TacticTrace
import lymc.frontend.defaultLogicConnectiveSpellings
import lymc.frontend.ast.*
import lymc.frontend.permitsLanguageExceptions
import lymc.intrinsic.FixedWidthInteger
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.NominalFieldName
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.RuntimeRequirementFailure
import lymc.signature.ScopedCallRequirement
import lymc.signature.preludeName
import lymc.signature.proofPlanName
import lymc.sir.EffectCallSignature
import lymc.sir.LinkedEntrySignature
import lymc.sir.CallbackBounds
import lymc.sir.CallbackGuards
import lymc.sir.CallbackHeapContract
import lymc.sir.EffectCallbackType
import lymc.sir.NominalObservationOperand
import lymc.sir.SirAccessPath
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapReceiver
import lymc.sir.SirHeapProjection
import lymc.sir.ExceptionAncestry
import lymc.sir.EffectCore
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectRecursionOrder
import lymc.sir.EffectRequirement
import lymc.sir.EffectValueRefinement
import lymc.sir.NominalAllocationOperand
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.NominalStableFieldOperand
import lymc.sir.NominalSuperMethod
import lymc.sir.NominalUpcast
import lymc.sir.VirtualEffectCall
import lymc.sir.PureNominalMember
import lymc.sir.ProgramLocalDefinition
import lymc.sir.RecordFieldBinding
import lymc.sir.ReferenceIdentity
import lymc.sir.RuntimeDecisionProjection
import lymc.sir.RuntimeGuardCallee
import lymc.sir.RuntimeGuardSite
import lymc.sir.SirLoopLayout
import lymc.sir.SirSourcePoint
import lymc.sir.SirValue
import lymc.sir.effectPayloadUniverse
import lymc.sir.erasedIndexRecursion
import lymc.sir.nominalTypeHead
import lymc.sir.runtimeRequirementLiteral

/** The theorem is scoped before its evaluated slot. A prefix still needs the remaining arguments. */
internal class LocalCallProof(val proof: LymTerm, val remaining: Int) {
    fun use(operand: SirValue, term: LymTerm, added: Int): PureValue =
        PureValue(operand, term, proof.weaken(added), remainingPostGroups = remaining)
}

internal data class PureValue(
    val sir: SirValue, val term: LymTerm, val postconditionProof: LymTerm? = null,
    val dynamicGroup: DynamicGroupCall? = null,
    val argumentFacts: List<LymTerm> = emptyList(),
    val remainingPostGroups: Int = 0,
) {
    val completedPostcondition: LymTerm? get() = postconditionProof?.takeIf { remainingPostGroups == 0 }

    fun weakenCore(added: Int): PureValue =
        if (added == 0) this else copy(term = term.weaken(added), postconditionProof = postconditionProof?.weaken(added),
            argumentFacts = argumentFacts.map { it.weaken(added) })

    fun weakenOperand(added: Int): PureValue =
        if (added == 0) this else weakenCore(added).copy(sir = weakenStaticOperand(sir, added))
}

internal fun weakenStaticOperand(input: SirValue, added: Int): SirValue {
    if (added == 0) return input
    return when (input) {
        is SirValue.TypeValue -> input.copy(term = input.term.weaken(added))
        is SirValue.Proof -> input.copy(term = input.term.weaken(added))
        is SirValue.Ghost -> input.copy(term = input.term.weaken(added))
        else -> input
    }
}
internal data class PureProgramBody(val value: PureValue, val postconditionProof: LymTerm? = null)
internal data class TotalDefinition(
    val name: LName, val requirements: List<CallRequirement>, val finalRequirementNames: List<String?> = emptyList(),
    val wellFounded: WellFoundedCall? = null,
)
internal class BoundCallRequirements(val scope: LogicScope, val clauses: List<ScopedCallRequirement>) {
    val signatures: List<CallRequirement> get() = clauses.map { it.declaration }
}
internal data class EffectCallTrial<T>(val value: T, val exactExplicit: Boolean, val commitUsage: () -> Unit)
internal data class ProgramRuntimeGuard(
    val decision: PureValue,
    val failure: RuntimeRequirementFailure,
    val actuals: List<PureValue>,
    val span: SourceSpan,
    val site: RuntimeGuardSite,
)

internal class ProgramGuardEvaluation<T>(
    val retain: (PureValue, LymTerm, SourceSpan) -> PureValue,
    val select: (ProgramRuntimeGuard, (LymTerm) -> T) -> T,
    val remember: (LymTerm) -> Unit,
)

internal class CallEntryObservationEvaluation(
    val count: Int,
    val positionsForRequirement: (Int) -> Set<Int>,
    val current: (Int) -> LymTerm?,
    val read: (RuntimeGuardSite, Int) -> PureValue,
)

/** Supplies values in an ordered computation's normal continuation. */
internal class ProgramCallEvaluation(
    val scope: () -> LogicScope,
    val declaredResult: (Expr) -> LymTerm?,
    val evaluate: (Expr, LymTerm?) -> PureValue,
    val evaluateField: (Expr, LymTerm?) -> PureValue,
    val retain: (PureValue, SourceSpan) -> PureValue,
    val trials: CallEvaluationTrials,
    val guard: ProgramGuardEvaluation<PureValue>? = null,
    val fieldValue: ((SirValue.Local, lymc.signature.NominalFieldName) -> LymTerm?)? = null,
)

/** An application trial can retain its emitted continuation without publishing it. */
internal interface CallEvaluationTrials {
    fun <T> stage(build: () -> T): StagedCallEvaluation<T>
}

internal class StagedCallEvaluation<T>(val value: T, publish: () -> Unit) {
    private var publication: (() -> Unit)? = publish

    fun commit() {
        val publish = checkNotNull(publication) { "call trial already committed" }
        publication = null
        publish()
    }
}

private class OrderedCall(
    val evaluation: ProgramCallEvaluation,
    val arguments: List<Expr>,
    val pretypedOperands: Map<Int, LymTerm> = emptyMap(),
)

private class FixedWidthLiteralOutOfRange(span: SourceSpan, kind: FixedWidthInteger) :
    LogicDiagnostic(span, "integer literal is out of range for ${kind.sourceName}")

private val Expr.Unary.isNegation: Boolean
    get() = !postfix && (op == "!" || op == "¬")

/** Use the same conditional evaluation order in pure and effectful expressions. */
internal fun Expr.shortCircuitConditional(): Expr.If? = when (this) {
    is Expr.Unary if isNegation -> Expr.If(expr, Expr.BoolLiteral(false, span), Expr.BoolLiteral(true, span), span)
    is Expr.Binary -> when (op) {
        "!=" -> Expr.If(copy(op = "=="), Expr.BoolLiteral(false, span), Expr.BoolLiteral(true, span), span)
        "&&", "∧" -> Expr.If(left, right, Expr.BoolLiteral(false, span), span)
        "||", "∨" -> Expr.If(left, Expr.BoolLiteral(true, span), right, span)
        else -> null
    }
    else -> null
}

private class ProgramOperand(
    val span: SourceSpan,
    private val logical: ((LymTerm?) -> LymTerm)? = null,
    val source: Expr? = null,
    val build: (LymTerm?) -> PureValue,
) {
    fun typeValue(domain: LymTerm?): PureValue {
        val term = logicalTerm(domain)
        return PureValue(SirValue.TypeValue(term), term)
    }

    fun ghostValue(domain: LymTerm?): PureValue {
        val term = logicalTerm(domain)
        return PureValue(SirValue.Ghost(term), term)
    }

    fun logicalTerm(domain: LymTerm?): LymTerm = logical?.invoke(domain) ?: build(domain).term
}

internal data class BlockBinding<T>(
    val name: String?, val type: LymTerm, val initializer: T, val loop: SirLoopLayout? = null,
    val parameterGroups: ApplicationGroups? = null,
)

/** A final check yields its evidence unless the surrounding block discards its result. */
internal inline fun Expr.Block.checkAsStatementIf(discard: () -> Boolean): Expr.Block {
    val check = result as? Expr.Check ?: return this
    if (!discard()) return this
    return copy(statements = statements + ExprStmt(check, check.span), result = null)
}

internal class BlockFrame<T>(
    var scope: LogicScope,
    private val bind: (LogicScope, BlockBinding<T>) -> LogicScope,
) {
    val bindings = mutableListOf<BlockBinding<T>>()

    fun append(
        name: String?, type: LymTerm, initializer: T, loop: SirLoopLayout? = null, parameterGroups: ApplicationGroups? = null,
    ) {
        val binding = BlockBinding(name, type, initializer, loop, parameterGroups)
        bindings.add(binding)
        scope = bind(scope, binding)
    }

    fun closeTerm(term: LymTerm, termOf: (T) -> LymTerm): LymTerm =
        bindings.foldRight(term) { binding, rest ->
            LymTerm.Let(binding.name, binding.type, termOf(binding.initializer), rest)
        }
}

internal data class ProgramDecision(
    val scope: LogicScope,
    val subject: PureValue,
    val initializers: List<BlockBinding<PureValue>> = emptyList(),
)

internal class PureCondition(
    val scope: LogicScope,
    val subject: PureValue,
    val isDecision: Boolean,
    val initializers: List<BlockBinding<PureValue>> = emptyList(),
) {
    fun close(term: LymTerm): LymTerm = initializers.foldRight(term) { binding, rest ->
        LymTerm.Let(binding.name, binding.type, binding.initializer.term, rest)
    }
}

internal val logicalOperatorTokens = setOf("&&", "||", "∧", "∨", "->", "↔", "!", "¬", "!=")
internal val trueConstructor = CorePrelude.BOOL.child("true")
internal val falseConstructor = CorePrelude.BOOL.child("false")
private val unitConstructor = CorePrelude.UNIT.child("unit")
private val sizeFamily = CorePrelude.SIZE
private val sizeConstructor = sizeFamily.child("intro")
private val pairFamily = LName("lym.core.Pair")
private val pairConstructor = pairFamily.child("intro")
private val pairFirst = pairFamily.child("first")
private val pairSecond = pairFamily.child("second")
private val coercionFamily = LName("lym.core.Coercion")
private val ofNatFamily = LName("lym.core.OfNat")
private val ofNatValue = ofNatFamily.child("value")
private val pairProjections = listOf(pairFirst, pairSecond)
private val sigmaFamily = EffectCallbackType.packet
private val closureHandle = EffectCallbackType.handle
private val listFamily = LName("lym.core.List")
private val emptyListConstructor = listFamily.child("nil")
private val listConstructor = listFamily.child("cons")
private val textFamily = LName("lym.core.String")
private val textConstructor = textFamily.child("intro")
private val characterFamily = LName("lym.core.Char")
private val characterConstructor = characterFamily.child("intro")
private val nonNegativeInteger = CorePrelude.INT.child("NonNeg")
private val negativeSuccessorInteger = CorePrelude.INT.child("NegSucc")
private val fixedWidthLiteralTypes: Map<LymTerm, FixedWidthInteger> =
    FixedWidthInteger.entries.associateBy { LymTerm.Const(LName("lym.core.${it.sourceName}")) }
private val fixedWidthWrappingFunctions =
    FixedWidthInteger.entries.associateWith { preludeName("lym.core.${it.sourceName.lowercase()}FromIntWrapping") }
private val decisionBool = preludeName("lym.logic.decidable.decide")
internal val decisionFamily = LName("lym.logic.Decidable")
private val negationFamily = LName("lym.logic.Not")
internal val decisionNegation = preludeName("lym.logic.decidable.decidableNot")
internal val iteratorFamily = LName("lym.program.iteration.Iterator")
internal val pullResultFamily = LName("lym.program.iteration.PullResult")

/** Core references introduced by term and proof syntax, independently of explicit imports. */
val implicitCoreReferences: Set<LName> = java.util.Set.of(
    CorePrelude.EQ, CorePrelude.EQ_REFL, CorePrelude.EQ_REC,
    trueConstructor, falseConstructor, CorePrelude.UNIT, unitConstructor, sizeConstructor,
    ofNatFamily, ofNatValue,
    pairFamily, pairConstructor, pairFirst, pairSecond, listFamily, emptyListConstructor, listConstructor,
    sigmaFamily, sigmaFamily.child("first"), sigmaFamily.child("second"), closureHandle, EffectCallbackType.ensures, CorePrelude.NOTHING,
    EffectCallbackType.nonthrowingIdentity, EffectCallbackType.certified, CallbackGuards.input, CallbackGuards.family, CallbackGuards.decision, CallbackGuards.failure, CallbackGuards.argument, CallbackGuards.text,
    CallbackBounds.family, CallbackBounds.scope, CallbackBounds.location, CallbackBounds.protection,
    CallbackBounds.projection, CallbackBounds.member, CallbackBounds.dereference,
    CallbackBounds.offset, CallbackBounds.literal, CallbackBounds.range,
    CallbackHeapContract.state, CallbackHeapContract.field, CallbackHeapContract.fact, CallbackOutcome.predicate, CallbackOutcome.truth,
    preludeName("lym.program.semantics.contractArgument"), preludeName("lym.program.semantics.fragmentEntry"),
    preludeName("lym.program.semantics.stateEntry"), preludeName("lym.program.semantics.stateReturned"),
    preludeName("lym.program.semantics.stateRaised"),
    preludeName("lym.program.semantics.contractEntry"), preludeName("lym.program.semantics.contractResult"),
    preludeName("lym.program.semantics.fragmentResult"), preludeName("lym.core.eqTrans"),
    LName("lym.logic.And"), LName("lym.logic.And.intro"), LName("lym.logic.And.left"), LName("lym.logic.And.right"),
    EffectValueRefinement.family, EffectValueRefinement.intro.name,
    EffectValueRefinement.family.child("property"), EffectValueRefinement.family.child("value"),
    EffectCallbackType.runtimeError.name, CorePrelude.RESULT,
    textFamily, textConstructor, characterFamily, characterConstructor, CorePrelude.INT, nonNegativeInteger, negativeSuccessorInteger,
    fixedWidthWrappingFunctions.getValue(FixedWidthInteger.UINT16),
    fixedWidthWrappingFunctions.getValue(FixedWidthInteger.INT32),
    fixedWidthWrappingFunctions.getValue(FixedWidthInteger.INT64),
    decisionFamily, decisionFamily.child("rec"), decisionFamily.child("isTrue"), decisionFamily.child("isFalse"),
    pullResultFamily, pullResultFamily.child("rec"), pullResultFamily.child("item"), pullResultFamily.child("end"),
    wellFoundedRecursor, measureRecursor, EffectLoopOperands.less, EffectRecursionOrder.reflexive,
    negationFamily, decisionNegation, decisionBool, boolTrueProof, boolFalseRefutation,
    boolNot, reflectNegation, decisionOfBool, decidableOfNotNot,
) + defaultLogicConnectiveSpellings.map { LName("lym.logic.$it") }

internal class ResolvedProjection(val field: RecordFieldBinding, val levels: List<CoreLevel>, val arguments: List<LymTerm>) {
    fun apply(receiver: LymTerm): LymTerm = (arguments + receiver).fold(LymTerm.Const(field.accessor, levels) as LymTerm, LymTerm::App)

    fun weaken(count: Int): ResolvedProjection =
        if (count == 0) this else ResolvedProjection(field, levels, arguments.map { it.weaken(count) })

    fun lower(receiver: SirValue): SirValue = SirValue.Projection(field, levels, arguments, receiver)

    fun programValue(receiver: PureValue): PureValue = PureValue(lower(receiver.sir), apply(receiver.term))
}

/** One checked immutable projection before or after a frozen heap read.
 * Records use the source projection key, stable object fields the name of
 * the installed getter. The receiver is applied only at the selected heap. */
internal class HeapPathStep(val key: LName, val accessor: LymTerm) {
    fun apply(receiver: LymTerm): LymTerm = LymTerm.App(accessor, receiver)
}

internal sealed interface ResolvedCoercion {
    data class Projected(val binding: LexicalContextBinding, val projection: ResolvedProjection) : ResolvedCoercion
    data class Direct(val callee: LymTerm.Const, val implicit: List<LymTerm>, val signature: CallableSignature) : ResolvedCoercion
}

private class LexicalCallHead(val spelling: String, val shadowed: Boolean, val candidates: List<LogicNameBinding>) {
    val isQualified = candidates.isNotEmpty() && !shadowed

    fun directTarget(): LName? = if (shadowed) null else candidates.singleOrNull()?.name
}

internal class LogicTerms(
    private val kernel: CoreTypeQueries,
    val universeParams: List<UniverseParam>,
    private val lexicalNames: Map<String, List<List<LogicNameBinding>>>,
    private val receiverNames: Map<String, List<LogicNameBinding>>,
    private val operators: Map<String, List<LName>>,
    private val visibleNames: LexicalVisibility,
    private val implicitParameters: Map<LName, Int>,
    private val primaryConstructors: Set<LName>,
    private val observeLookup: (String, SourceSpan, List<LName>) -> Unit,
    private val onGoal: ((SourceSpan, List<CoreBinding>, LymTerm) -> Unit)?,
    private val checkedCallable: (LName) -> CallableSignature?,
    private val recordBinding: (LName) -> RecordFieldBinding?,
    private val ghostParametersOf: (LName) -> Set<Int>,
    private val isNominalClass: (LName) -> Boolean,
    private val defaultDecisions: (LName, Map<Int, LName>, SourceSpan) -> List<DefaultDecisionCandidate>,
    private val provisional: Map<LName, LymTerm.Const> = emptyMap(),
    private val pureNominalMember: (LName, String) -> PureNominalMember? = { _, _ -> null },
    private val nominalStableField: (CoreContext, LymTerm, String) -> NominalStableFieldOperand? = { _, _, _ -> null },
    private val nominalUpcast: (CoreContext, LymTerm, LymTerm) -> NominalUpcast? = { _, _, _ -> null },
    private val knowsNominalClass: (LName) -> Boolean = isNominalClass,
    private val effectNominalMember: (LName, String) -> EffectCallSignature? = { _, _ -> null },
    private val virtualNominalMember: (LName, String) -> Boolean = { _, _ -> false },
    private val virtualEffectCall: (LymTerm, String) -> VirtualEffectCall? = { _, _ -> null },
    private val runtimeDecisionProjection: (CoreContext, LName, LymTerm) -> RuntimeDecisionProjection? = { _, _, _ -> null },
    private val purePostcondition: (LName) -> LName? = { null },
    private val referenceIdentity: (CoreContext, LymTerm, LymTerm) -> ReferenceIdentity? = { _, _, _ -> null },
    val guardProjection: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
    val nominalObservation: (CoreContext, LymTerm, String) -> NominalObservationOperand? = { _, _, _ -> null },
    private val nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand? = { _, _, _ -> null },
    private val nominalAllocation: (CoreContext, LymTerm) -> NominalAllocationOperand? = { _, _ -> null },
    private val nominalArraySlot: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand? = { _, _, _ -> null },
    private val superMethod: ((CoreContext, LymTerm, String) -> NominalSuperMethod?)? = null,
    private val linkedEntry: (LName) -> LinkedEntrySignature? = { null },
    private val nominalLayoutEvidence: (CoreContext, LymTerm) -> LymTerm? = { _, _ -> null },
    private val parameterGroups: Map<LName, ApplicationGroups>,
    private val sourceBindings: Map<LName, LogicNameBinding>,
    private val memberDecisions: Map<String, List<LogicNameBinding>>,
    private val dictionaryOutputs: Map<LName, Set<Int>> = emptyMap(),
    private val visibleParents: (LRecordClass) -> List<LName>,
    private val instanceBindings: (BindingQuery.Instances) -> List<LogicNameBinding>,
    private val reads: DeclarationReads? = null,
    private val virtualMembers: Set<LName>,
    tacticLimits: TacticLimits,
    onTactic: ((TacticTrace) -> Unit)? = null,
    private val onContext: ((ContextTrace) -> Unit)? = null,
    private val tacticImplementation: (LName) -> CheckedCoreImplementation? = { null },
    private val ruleGroup: (LName) -> List<LName>? = { null },
    canUseEliminator: (LName) -> Boolean = { true },
    private val exceptionClass: (LName) -> ExceptionAncestry? = { null },
    private val exceptionLineage: (LName) -> List<LName> = { emptyList() },
) {
    private val permitsElimination: (LName) -> Boolean = if (reads == null) canUseEliminator else { name ->
        val recursor = kernel.environment.lookupRecursorByName(name)
        if (recursor == null) reads.unsupported() else reads.family(recursor.inductiveName)
        canUseEliminator(name)
    }

    private val onLookup: (String, SourceSpan, List<LName>) -> Unit = if (reads == null) observeLookup
        else { spelling, span, options ->
            reads.lookup(BindingQuery.Direct(spelling), options)
            observeLookup(spelling, span, options)
        }

    private fun observeProjection(field: String, span: SourceSpan, projection: ResolvedProjection?) {
        if (projection != null) reads?.projection(projection.field.projection) else reads?.unsupported()
        observeLookup(field, span, listOfNotNull(projection?.field?.projection))
    }

    private data class RecursiveUniverses(val levels: List<CoreLevel>, val span: SourceSpan)
    private data class ElaborationUsage(val parameters: Set<Int>, val recursiveCalls: Set<RecursiveUniverses>, val implicitConversions: Int)
    private data class OverloadMatch<T>(val finish: () -> T, val usage: ElaborationUsage, val commit: (() -> Unit)?)
    private class CallTrial(val target: LName, var context: ContextOverloadRank = ContextOverloadRank()) {
        var checkOperands: ((LogicScope, LexicalContextResolution.Selected) -> LogicDiagnostic?)? = null
    }
    private class SelectedCallContinuation(val finish: () -> Any) : RuntimeException(null, null, false, false)
    private var callTrial: CallTrial? = null

    private fun takeCallTrial(target: LName): CallTrial? = callTrial?.takeIf { it.target == target }?.also { callTrial = null }

    fun <T> stageEffectCall(build: () -> T): EffectCallTrial<T> {
        val before = elaborationUsage()
        return try {
            val value = build()
            val usage = elaborationUsage()
            EffectCallTrial(value, usage.implicitConversions == before.implicitConversions) {
                restoreUsage(usage.copy(implicitConversions = before.implicitConversions))
            }
        } finally {
            restoreUsage(before)
        }
    }

    /** Test applicability without emitting the call. A known target may
     * select a specific parent even if other roles have different indices. */
    fun canProjectResult(scope: LogicScope, source: LymTerm, target: LymTerm, span: SourceSpan): Boolean =
        nominalUpcast(scope.context, source, target) != null ||
            inheritance.view(scope.extend(null, source), bound(0), target.weaken(1), span) != null

    private data class PropositionCondition(
        val term: LymTerm,
        val operands: List<Expr?> = emptyList(),
        val negatedOperand: PropositionCondition? = null,
        val evaluated: List<PureValue>? = null,
    )
    private data class DefaultDecision(val binding: DefaultDecisionCandidate, val call: ResolvedApplication, val genericCount: Int)

    private val universes = universeParams.mapIndexed { i, p -> p.name to i }.toMap()
    private val used = sortedSetOf<Int>()
    private val recursiveUniverses = linkedSetOf<RecursiveUniverses>()
    private var implicitConversions = 0
    /** A receiver, omitted contexts or the shorthand name of a primary constructor can
     * hide the actual signature until the call convention has been resolved. */
    fun resolvedInputs(
        target: LName, contexts: List<Int>, types: List<TypeAst?>, scope: LogicScope,
        primary: Boolean = false, operands: () -> List<Expr?>,
    ): FunctionGrouping.Inputs? {
        val binding = sourceBindings[target] ?: return null
        if (binding.member == null && contexts.isEmpty() && !primary) return null
        val signature = binding.functionShape ?: return null
        if (signature.parameters.all { it == null }) return null
        val inputs = grouping.Inputs(signature, types)
        operands().forEachIndexed { index, actual -> if (actual != null) inputs.written(index, actual, scope) }
        return inputs
    }

    fun checkGroup(name: String, groups: ApplicationGroups, supplied: Int, span: SourceSpan, index: Int = 0) {
        val width = groups.sizes[index]
        if (supplied != width) {
            throw LogicDiagnostic(span, "parameter group ${index + 1} of '$name' needs $width arguments, got $supplied")
        }
    }

    fun effectWorkerGroups(target: LName): ApplicationGroups? =
        parameterGroups[target]?.takeIf { it.effectWorker }

    private fun hasParameterGroups(target: LName): Boolean = (parameterGroups[target]?.sizes?.size ?: 0) > 1

    fun groupedEffectTarget(
        reference: Expr, scope: LogicScope, peers: Set<LName>, lookup: (LName) -> EffectCallSignature?,
    ): EffectCallSignature? {
        if (parameterGroups.isEmpty()) return null
        val source = (reference as? Expr.TypeApply)?.callee ?: reference
        val (spelling, target) = directCallee(source, scope) ?: return null
        if (effectWorkerGroups(target) == null || target in peers || target in virtualMembers) return null
        val signature = lookup(target) ?: return null
        onLookup(spelling, reference.span, listOf(target))
        return signature
    }

    private fun returnedRequirements(
        term: LymTerm, scope: LogicScope, supplied: Int, span: SourceSpan, alias: ApplicationGroups? = null,
        using: List<RequireArgument> = emptyList(), currentScope: (() -> LogicScope)? = null,
    ): List<LogicArgument> {
        var proofs = emptyList<LogicArgument>()
        fun check(name: String, groups: ApplicationGroups, index: Int) {
            checkGroup(name, groups, supplied, span, index)
            val requirements = if (index == 0 && groups.totalContract != null)
                checkNotNull(groups.totalContract).requirements.map { CallRequirement(it, isStatic = true) }
            else if (index == groups.sizes.lastIndex) groups.finalRequirements else emptyList()
            if (requirements.isNotEmpty()) {
                proofs = requirementArguments(name, requirements, using, scope, span,
                    scopeOf = currentScope ?: { scope })
            }
        }
        if (alias != null && alias.sizes.isNotEmpty()) check("local function", alias, 0)
        else nextParameterGroup(term, scope, found = ::check)
        if (proofs.isEmpty()) rejectUsing(using)
        return proofs
    }

    fun remainingGroups(term: LymTerm, scope: LogicScope, depth: Int): ApplicationGroups? {
        var remaining: ApplicationGroups? = null
        nextParameterGroup(term, scope, depth) { _, groups, index -> remaining = groups.drop(index) }
        return remaining
    }

    // The core represents a group as successive Pi binders. Recover the next source
    // boundary from the checked head, including aliases of a partial application.
    private fun nextParameterGroup(
        term: LymTerm, scope: LogicScope, at: Int = scope.bindings.size, found: (String, ApplicationGroups, Int) -> Unit,
    ) {
        if (parameterGroups.isEmpty() && scope.groupedParameters.isEmpty()) return
        fun next(name: String, groups: ApplicationGroups, applied: Int, declaration: LName? = null) {
            var skip = applied
            for ((index, width) in groups.sizes.withIndex()) {
                if (skip == 0 && width > 0) return found(name, groups, index)
                skip -= width
            }
            if (groups.resultSizes.isEmpty()) return
            // Explicit arrow results start after the declaration's proof and observation slots.
            // A flattened dynamic worker exposes its final premises in both views.
            val callable = declaration?.let(checkedCallable)
            skip -= callable?.observedFields.orEmpty().size +
                maxOf(groups.finalRequirements.size, callable?.requirements.orEmpty().size)
            val returned = groups.drop(groups.sizes.size) ?: return
            for ((index, width) in returned.sizes.withIndex()) {
                if (skip == 0) return found(name, returned, index)
                skip -= width
            }
        }
        var head = term
        var applied = 0
        var depth = at
        var localBinders = 0
        while (true) when (head) {
            is LymTerm.App -> {
                applied++
                head = head.function
            }
            is LymTerm.Lam -> {
                // programFunctionValue eta-expands a named reference over its first group.
                var binders = 0
                while (head is LymTerm.Lam) {
                    binders++
                    head = head.body
                }
                for (index in 0 until binders) {
                    val application = head as? LymTerm.App ?: return
                    if (application.argument != bound(index)) return
                    head = application.function
                }
                localBinders += binders
            }
            is LymTerm.Let -> {
                // A program local carries the evaluated slot and the checked initializer.
                // Its declared grouping takes precedence over that initializer's source shape.
                val variable = head.value as? LymTerm.BVar
                if (variable != null && variable.index >= localBinders) {
                    val slot = depth + localBinders - variable.index - 1
                    val groups = scope.groupedParameters[slot]
                    if (groups != null && scope.programLocalDefinition(slot)?.use(variable.index) == head) {
                        return next(scope.bindings[slot].nameHint ?: "_", groups, applied)
                    }
                }
                if (head.body == bound(0)) head = head.value else {
                    localBinders++
                    head = head.body
                }
            }
            is LymTerm.BVar -> {
                // Only follow earlier scope entries. A let-bound variable belongs to the term itself.
                if (head.index < localBinders) return
                depth -= head.index - localBinders + 1
                if (depth < 0) return
                localBinders = 0
                scope.groupedParameters[depth]?.let { groups ->
                    return next(scope.bindings[depth].nameHint ?: "_", groups, applied)
                }
                head = scope.evaluationObservation(depth)?.initializer
                    ?: scope.programLocalDefinition(depth)?.initializer ?: return
            }
            is LymTerm.Const -> {
                val groups = parameterGroups[head.name] ?: return
                applied -= groups.implicitCount
                return next(head.name.sourceDeclarationSpelling(), groups, applied, head.name)
            }
            else -> return
        }
    }
    val grouping = FunctionGrouping(lexicalNames, reads)
    val fieldConflict = RecordFieldConflict(kernel, visibleNames, recordBinding)

    var totalDefinition: TotalDefinition? = null
    private var conditionApplications: IdentityHashMap<LymTerm, List<LogicArgument>>? = null

    private val elimination =
        LogicElimination(kernel, ::resolveConstructor, ::canAccessConstructor, visibleNames::contains, permitsElimination, ghostParametersOf,
            isNominalClass, ::expr) { ast, scope ->
            typeTerm(ast, scope)
        }
    private val proofs = LogicProofScripts(kernel, elimination, ::expr, ::rewriteRule, ::namedRuleGroup, visibleNames, onGoal,
        ::proofCheckpoint, ::sourceTacticPlan, tacticLimits, onTactic, ::visibleProofName) { type, field, span ->
            val projection = findProjection(type, field, span)
            observeProjection(field, span, projection)
            projection
        }

    fun effectMatch(
        ast: Expr.When, scope: LogicScope, subject: LymTerm, subjectType: LymTerm, subjectSort: CoreLevel, observesSubject: Boolean,
    ): EffectMatchPlan = elimination.effectMatch(ast, scope, subject, subjectType, subjectSort, observesSubject)

    fun effectBooleanMatch(
        span: SourceSpan, outer: LogicScope, subject: LymTerm, positive: EffectRegionBody, negative: EffectRegionBody,
    ): EffectMatchPlan = elimination.effectBooleanMatch(span, outer, subject, positive, negative)

    fun usedUniverses(): List<Int> {
        val parameters = used.toList()
        if (recursiveUniverses.isNotEmpty()) {
            val identity = parameters.map(::universeParam)
            for ((levels, span) in recursiveUniverses) {
                if (levels.size != identity.size || levels.indices.any { !levels[it].equivalentTo(identity[it]) }) {
                    throw LogicDiagnostic(span, "structural recursive call must keep its universe arguments")
                }
            }
        }
        return parameters
    }

    private fun elaborationUsage() = ElaborationUsage(used.toSet(), recursiveUniverses.toSet(), implicitConversions)

    private fun restoreUsage(usage: ElaborationUsage) {
        used.clear()
        used.addAll(usage.parameters)
        recursiveUniverses.clear()
        recursiveUniverses.addAll(usage.recursiveCalls)
        implicitConversions = usage.implicitConversions
    }

    /** Restore the elaboration decisions belonging to this proof tree, never its work counters or read observations. */
    private fun proofCheckpoint(): () -> Unit {
        val before = elaborationUsage()
        val trial = callTrial
        val contextRank = trial?.context
        return {
            restoreUsage(before)
            callTrial = trial
            if (trial != null) trial.context = checkNotNull(contextRank)
        }
    }

    /** Operand conversions belong to this call trial, not to an enclosing call's result operand. */
    fun <T> withinCall(build: () -> T): T {
        val before = implicitConversions
        return try {
            build()
        } finally {
            implicitConversions = before
        }
    }

    fun prove(script: ProofBlock, scope: LogicScope, goal: LymTerm): LymTerm = proofs.prove(script, scope, goal)

    fun observeGoal(span: SourceSpan, scope: LogicScope, goal: LymTerm) {
        onGoal?.invoke(span, scope.bindings, goal)
    }

    fun assumption(scope: LogicScope, goal: LymTerm, includeGhostValues: Boolean = false): LymTerm? =
        proofs.assumption(scope, goal, includeGhostValues)

    private fun sourceTacticPlan(action: ProofStmt.Action, scope: LogicScope, evaluator: SourceProofPlan): SourceTacticCall {
        val call = action.call
        val applied = call.callee as? Expr.TypeApply
        val spelling = ((applied?.callee ?: call.callee) as? Expr.Name)?.value
            ?: throw LogicDiagnostic(call.callee.span, "this source tactic call needs a named function")
        if (scope.local(spelling.substringBefore('.')) != null) {
            throw LogicDiagnostic(call.callee.span, "'$spelling' is not a checked @tactic function")
        }
        val name = resolve(spelling, call.callee.span)
        val declaration = kernel.environment.lookup(name) ?: throw LogicPendingDeclaration(name, call.callee.span)
        val signature = checkedCallable(name)
        val referenceParameters = signature?.tacticReferenceParameters
            ?: throw LogicDiagnostic(call.callee.span, "'$spelling' has no checked @tactic entry")
        if (applied != null && applied.args.size > signature.genericParameterCount) {
            throw LogicDiagnostic(applied.span, "wrong number of type arguments for '$spelling'")
        }
        val valueSlots = signature.genericParameterCount until signature.authoredParameterCount
        val body = action.body
        val bodySlot = body?.let {
            val final = valueSlots.lastOrNull { it !in signature.contextParameters }
            var type = declaration.type
            var telescope = CoreContext.empty
            repeat(final ?: 0) {
                val parameter = kernel.whnf(telescope, type) as LymTerm.Pi
                telescope = telescope.extend(parameter.nameHint, parameter.domain)
                type = parameter.codomain
            }
            val parameter = kernel.whnf(telescope, type) as? LymTerm.Pi
            if (final == null || parameter == null || !kernel.isTypeDefEq(telescope, parameter.domain, LymTerm.Const(proofPlanName))) {
                throw LogicDiagnostic(body.span, "a trailing proof block requires a final explicit ProofPlan parameter on '$spelling'")
            }
            final
        }
        val authoredCount = call.args.size + if (bodySlot == null) 0 else 1
        val contextPlan = contextArgumentPlan(signature, authoredCount, call.span)
        val parameterSlots = contextPlan?.mapIndexedNotNull { index, actual ->
            (valueSlots.first + index).takeIf { actual != null }
        } ?: valueSlots.toList()
        if (authoredCount != parameterSlots.size) {
            val expected = parameterSlots.size - if (bodySlot == null) 0 else 1
            throw LogicDiagnostic(call.span, "source tactic '$spelling' expects $expected arguments")
        }
        val implementation = tacticImplementation(name)
        if (implementation == null && !kernel.hasVisibleEquation(name)) {
            throw LogicDiagnostic(call.callee.span,
                "source tactic '$spelling' needs a visible equation or a published compile-time implementation")
        }
        var callScope = scope
        val references = linkedMapOf<Int, LymTerm>()
        val groups = linkedMapOf<Int, SelectedRuleGroup>()
        val deferred = body?.let { evaluator.defer() }
        val written = call.args.iterator()
        val arguments = parameterSlots.map { slot ->
            if (slot == bodySlot) {
                val slotName = "\$proofBody"
                callScope = callScope.withAlias(slotName, checkNotNull(deferred).second)
                Expr.Name(slotName, checkNotNull(body).span)
            } else {
                val argument = written.next()
                if (slot in referenceParameters) {
                    val (identity, reference) = evaluator.allocateReference()
                    val slotName = "\$proofReference$identity"
                    callScope = callScope.withAlias(slotName, reference)
                    references[identity] = expr(argument, scope)
                    Expr.Name(slotName, argument.span)
                } else {
                    val group = namedRuleGroup(argument, scope) ?: return@map argument
                    val (identity, handle) = evaluator.allocateGroup()
                    val slotName = "\$proofGroup$identity"
                    callScope = callScope.withAlias(slotName, handle)
                    groups[identity] = group
                    Expr.Name(slotName, argument.span)
                }
            }
        }
        val configuration = expr(call.copy(args = arguments), callScope, LymTerm.Const(proofPlanName))
        val program = closeTacticConfiguration(configuration, scope)
        if (program.maxLooseBVarIndex >= 0 || program.maxUniverseParameterId >= 0) {
            throw LogicDiagnostic(call.span, "source tactic configuration must be closed; pass symbolic terms through ProofRef")
        }
        return SourceTacticCall(evaluator.start(program, implementation), references, deferred?.first, implementation, groups)
    }

    /** A lexical context can supply a value whose checked initializer is available at the call site. */
    private fun closeTacticConfiguration(configuration: LymTerm, scope: LogicScope): LymTerm {
        if (configuration.maxLooseBVarIndex < 0 || !scope.hasContextBindings()) return configuration
        val bindings = ArrayList<LymTerm>(scope.bindings.size)
        for (slot in scope.bindings.indices) {
            val initializer = scope.programLocalDefinition(slot)?.initializer
            bindings.add(initializer?.instantiateArguments(bindings) ?: bound(scope.bindings.lastIndex - slot))
        }
        return configuration.instantiateArguments(bindings)
    }

    fun ruleGroupMembers(name: LName, group: RuleGroupDecl): List<LName> {
        val seen = hashSetOf<LName>()
        return group.members.map { member ->
            val target = resolve(member.name, member.span)
            if (target == name || ruleGroup(target) != null) {
                throw LogicDiagnostic(member.span, "rule group '$name' expects a checked theorem, found rule group '${member.name}'")
            }
            val declaration = kernel.environment.lookup(target) ?: throw LogicPendingDeclaration(target, member.span)
            if (!declaration.kind.theorem) {
                throw LogicDiagnostic(member.span, "rule group '$name' expects a checked theorem, found '${member.name}'")
            }
            if (!seen.add(target)) throw LogicDiagnostic(member.span, "duplicate theorem '${member.name}' in rule group '$name'")
            target
        }
    }

    private fun namedRuleGroup(argument: Expr, scope: LogicScope): SelectedRuleGroup? {
        val spelling = logicName(argument) ?: return null
        if (scope.local(spelling.substringBefore('.')) != null) return null
        val target = lexicalCandidates(spelling, argument.span).singleOrNull()?.name ?: return null
        val members = ruleGroup(target) ?: return null
        onLookup(spelling, argument.span, listOf(target))
        return SelectedRuleGroup(target, members)
    }

    private fun rewriteRule(argument: Expr, scope: LogicScope): RewriteRule {
        val spelling = logicName(argument)
        if (spelling != null && scope.local(spelling.substringBefore('.')) == null &&
            (argument is Expr.Name || qualifiedField(spelling, scope, argument.span))) {
            val target = resolve(spelling, argument.span)
            if (ruleGroup(target) != null) throw LogicDiagnostic(argument.span, "rule group '$spelling' requires @solve or @simpOnly")
            val global = checkedAccessor(target)?.accessor ?: target
            if (global != totalDefinition?.name && global !in provisional) {
                val declaration = kernel.environment.lookup(global) ?: throw LogicPendingDeclaration(global, argument.span)
                return RewriteRule(declaration.type, declaration.universeParameters, spelling) { LymTerm.Const(global, it) }
            }
        }
        val proof = expr(argument, scope, null)
        return RewriteRule(kernel.infer(scope.context, proof), emptyList(), spelling) { proof }
    }

    fun levelTerm(ast: LevelAst): CoreLevel = levelTerm(ast, recordUse = true)

    private fun levelTerm(ast: LevelAst, recordUse: Boolean): CoreLevel = when (ast) {
        is LevelAst.Fixed -> level(ast.value)
        is LevelAst.Name -> {
            val id = universes[ast.name] ?: throw LogicDiagnostic(ast.span, "unknown universe '${ast.name}'")
            if (recordUse) used.add(id)
            universeParam(id)
        }
        is LevelAst.Succ -> CoreLevel.Succ(levelTerm(ast.level, recordUse))
        is LevelAst.Max -> CoreLevel.Max(levelTerm(ast.left, recordUse), levelTerm(ast.right, recordUse))
        is LevelAst.IMax -> CoreLevel.IMax(levelTerm(ast.left, recordUse), levelTerm(ast.right, recordUse))
    }

    fun totalParameterGroups(source: TypeAst?, checked: LymTerm?): ApplicationGroups? =
        if (checked == null) null else grouping.type(source).applicationGroups()

    fun initializerGroups(value: Expr, scope: LogicScope, annotation: TypeAst?): ApplicationGroups? {
        val declared = grouping.type(annotation)
        grouping.expect(value, declared)
        val inferred = expressionGroups(value, scope)
        return if (declared != null && (declared.applicationGroups()?.totalContract != null ||
            inferred?.finalRequirements.isNullOrEmpty())) declared.applicationGroups()
            else inferred
    }

    /** Premises stay on the last declaration group, even after generic substitution. */
    private fun expressionGroups(value: Expr, scope: LogicScope): ApplicationGroups? {
        val shape = grouping.shape(value, scope)
        var head = value
        var supplied = 0
        while (head is Expr.Call) {
            head = head.callee
            supplied++
        }
        if (head is Expr.TypeApply) head = head.callee
        val spelling = logicName(head) ?: return shape.applicationGroups()
        val groups = if (scope.hasLocalName(spelling.substringBefore('.'))) scope.localGroups(spelling)
            else lexicalNames[spelling]?.firstOrNull()?.singleOrNull()?.let { parameterGroups[it.name] }
        val remaining = groups?.drop(supplied)
        return when {
            remaining == null -> shape.applicationGroups()
            shape == null -> remaining
            else -> remaining.copy(shape = shape)
        }
    }

    fun bind(start: LogicScope, typeParams: List<TypeParam>, params: List<Param>, recordFields: Boolean = false,
             interfaceParameters: Boolean = false): LogicScope {
        var scope = start
        for (p in typeParams) {
            if (p.isOutput && !interfaceParameters) throw LogicDiagnostic(p.span, "only an interface can declare output parameters")
            val bound = typeAnnotation(p.bound, scope)
            scope = scope.extend(p.name, bound, parameterGroups = totalParameterGroups(p.bound, bound))
        }
        for (p in params) {
            if (!recordFields && p.coercionRoles.isNotEmpty()) throw LogicDiagnostic(p.span, "parameter requires instance elaboration")
            val type = typeAnnotation(p.type, scope)
            if (p.isContext && (recordFields || !p.isGhost &&
                    (kernel.isTypeBinding(scope.context, type) || isProofType(scope, type)))) {
                throw LogicDiagnostic(p.span, "context parameter requires an ordinary value type")
            }
            scope = scope.extend(p.name, type, p.isContext || p.isInterfaceReceiver, isGhost = p.isGhost,
                parameterGroups = totalParameterGroups(p.type, type))
            if (p.isInterfaceReceiver) scope = scope.copy(interfaceReceiver = scope.bindings.lastIndex)
        }
        return scope
    }

    private fun equality(left: LymTerm, right: LymTerm, scope: LogicScope): LymTerm {
        val domain = kernel.infer(scope.context, left)
        val sort = kernel.whnf(scope.context, kernel.infer(scope.context, domain)) as? LymTerm.Sort
            ?: throw CoreKernelException("equality operands require a type")
        return CorePrelude.eqType(domain, left, right, sort.level)
    }

    private fun resolve(name: String, where: SourceSpan): LName =
        resolveLogicName(name, where, lexicalCandidates(name, where), onLookup)

    private fun lexicalCandidates(spelling: String, where: SourceSpan): List<LogicNameBinding> =
        checkedLexicalCandidates(lexicalNames[spelling].orEmpty()) { owner, member ->
            val family = kernel.environment.lookupInductive(owner) ?: throw LogicPendingDeclaration(owner, where)
            if (family.nestedRecursor?.recursorName == member) permitsElimination(member)
            else family is LRecordClass && member in family.projectionNames
        }

    private fun lexicalCallHead(spelling: String, scope: LogicScope, where: SourceSpan): LexicalCallHead {
        val shadowed = scope.local(spelling.substringBefore('.')) != null
        return LexicalCallHead(spelling, shadowed, if (shadowed) emptyList() else lexicalCandidates(spelling, where))
    }

    private fun receiverCandidates(member: String, arity: Int, property: Boolean): List<LName> {
        val query = BindingQuery.Receiver(member, arity, property)
        val names = query.candidates(receiverNames, kernel.environment, checkedCallable).map { it.name }.distinct()
        reads?.lookup(query, names)
        // The declared getter was considered on the actual receiver before extension lookup.
        // Another class's getter (even the one currently being checked) is never an extension.
        return if (!property) names else names.filterNot { sourceBindings[it]?.member?.kind == ReceiverMemberKind.NOMINAL_PROPERTY }
    }

    /** Receiver syntax is a source contract, independent of the worker's zero-argument ABI. */
    fun isGetter(name: LName): Boolean {
        val member = sourceBindings[name]?.member ?: return false
        if (!member.nominal || member.arity != 0) return false
        // Changing a method into a getter invalidates cached access even if the worker type is unchanged.
        if (reads != null) receiverCandidates(name.value.substringAfterLast('.'), 0, property = true)
        return member.property
    }

    private fun hasGetter(spelling: String): Boolean =
        receiverNames[spelling].orEmpty().any { it.member?.kind == ReceiverMemberKind.NOMINAL_PROPERTY }

    private fun rejectVirtualCall(name: LName, span: SourceSpan): Nothing =
        throw LogicDiagnostic(span, "virtual member '$name' needs checked receiver dispatch")

    private fun checkNominalCall(owner: LName, spelling: String, span: SourceSpan) {
        val name = owner.child(spelling)
        if (name in virtualMembers || knowsNominalClass(owner) && virtualNominalMember(owner, spelling)) {
            rejectVirtualCall(name, span)
        }
    }

    private fun <T : Any> namedCall(
        head: LexicalCallHead, arity: Int, span: SourceSpan, evaluation: ProgramCallEvaluation? = null,
        elaborate: (LName) -> T,
    ): T {
        val spelling = head.spelling
        val visible = head.candidates
        val ordinaryFamily = visible.isOrdinaryOverloadFamily()
        if (visible.size <= 1 || !ordinaryFamily && visible.any { it.member == null }) {
            return withinCall { elaborate(resolveLogicName(spelling, span, visible, onLookup)) }
        }
        val candidates = visible.filter {
            ordinaryFamily || it.acceptsMemberArity(arity - 1, false, kernel.environment, checkedCallable)
        }.map { it.name }
        onLookup(spelling, span, candidates)
        return overload(spelling, span, candidates, evaluation = evaluation, elaborate = elaborate)
    }

    private fun qualifiedField(spelling: String?, scope: LogicScope, where: SourceSpan): Boolean {
        if (spelling == null || scope.local(spelling.substringBefore('.')) != null) return false
        val qualified = lexicalCandidates(spelling, where)
        // A later import can turn a projection of a global into a qualified name.
        if (qualified.isEmpty()) reads?.lookup(BindingQuery.Direct(spelling), emptyList())
        else if (inheritance.implicitMember(scope, spelling.substringBefore('.'), where) != null) return false
        return qualified.isNotEmpty()
    }

    fun isQualifiedValue(field: Expr.Field, scope: LogicScope): Boolean = qualifiedField(logicName(field), scope, field.span)

    private fun <T> synthesize(build: () -> T): T? {
        val before = elaborationUsage()
        return try {
            build()
        } catch (_: LogicUnsolved) {
            restoreUsage(before)
            null
        }
    }

    /** Candidate trials can query names. Only the chosen term commits universes and ordered steps. */
    private fun <T> overload(
        spelling: String,
        span: SourceSpan,
        candidates: List<LName>,
        fallback: ((LogicDiagnostic) -> T)? = null,
        evaluation: ProgramCallEvaluation? = null,
        preserveLiteralRange: Boolean = false,
        elaborate: (LName) -> T,
    ): T {
        val before = elaborationUsage()
        val matches = mutableListOf<ContextOverload<OverloadMatch<T>>>()
        var pending: LogicPendingDeclaration? = null
        var failure: LogicDiagnostic? = null
        var missing: Pair<LName, MissingLexicalContext>? = null
        for (candidate in candidates) {
            val previousTrial = callTrial
            val trial = CallTrial(candidate)
            callTrial = trial
            fun elaborateCandidate(): () -> T {
                try {
                    val value = elaborate(candidate)
                    return { value }
                } catch (continuation: SelectedCallContinuation) {
                    @Suppress("UNCHECKED_CAST")
                    return { continuation.finish() as T }
                }
            }
            try {
                val staged = evaluation?.trials?.stage(::elaborateCandidate)
                val finish = staged?.value ?: elaborateCandidate()
                val usage = elaborationUsage()
                matches.add(ContextOverload(OverloadMatch(finish, usage, staged?.let { it::commit }),
                    usage.implicitConversions == before.implicitConversions, trial.context))
            } catch (problem: LogicPendingDeclaration) {
                if (pending == null) pending = problem
            } catch (problem: LogicDiagnostic) {
                if (problem is IncompleteInstanceSearch) throw problem
                if (problem is MissingLexicalContext && problem.span == span && missing == null) {
                    missing = candidate to problem
                }
                if (failure == null || preserveLiteralRange && problem is FixedWidthLiteralOutOfRange) failure = problem
            } catch (problem: CoreKernelException) {
                if (failure == null) failure = LogicDiagnostic(span, problem.message.orEmpty())
            } finally {
                callTrial = previousTrial
                restoreUsage(before)
            }
        }
        if (pending != null) throw pending
        selectContextOverload(spelling, span, matches)?.let { (finish, usage, commit) ->
            restoreUsage(usage.copy(implicitConversions = before.implicitConversions))
            commit?.invoke()
            return finish()
        }
        val problem = failure?.takeIf { candidates.size == 1 || preserveLiteralRange && it is FixedWidthLiteralOutOfRange }
            ?: LogicDiagnostic(span, "no applicable declaration for '$spelling'" +
                missing?.let { (name, reason) -> " (${name.sourceDeclarationSpelling()}: ${reason.message})" }.orEmpty())
        if (fallback != null) return withinCall { fallback(problem) }
        throw problem
    }

    private fun sourceType(ast: TypeAst, scope: LogicScope) = LogicArgument(ast.span, Expr.TypeOperand(ast),
        if (ast is TypeAst.Hole) null else { expected ->
            val value = typeTerm(ast, scope, expected)
            parentView(scope, value, expected)?.term ?: value
        }).withInputHints { scope }

    private fun operand(ast: Expr, scope: LogicScope) = LogicArgument(ast.span, ast,
        if (ast is Expr.Hole) null else { expected -> expr(ast, scope, expected) }).withInputHints(ast) { scope }

    // A predicate such as { x: Int -> x == y } needs its Prop codomain before
    // elaborating ==. Only the annotated prefix contributes constraints here.
    // The full lambda, including its inputs, is still checked against the solved type.
    private inline fun LogicArgument.withInputHints(
        source: Expr? = this.source,
        crossinline project: (RecordPath, LymTerm) -> LymTerm = { path, _ -> path.term },
        crossinline scope: () -> LogicScope,
    ): LogicArgument {
        if (source == null) return this
        if (source !is Expr.Lambda) return copy(inferView = { formal, term ->
            // In particular, do not probe a call by elaborating its arguments
            // twice. Both the logical and executable paths use this one value.
            inheritance.inferView(scope(), formal, source.span, term)?.let { path ->
                implicitConversions++
                project(path, term)
            } ?: term
        })
        if (source.params.isEmpty() || source.params.first().type is TypeAst.Hole) return this
        return copy(inputHint = { formal, inference, arity ->
            var pattern = formal
            var local = scope()
            for ((depth, parameter) in source.params.withIndex()) {
                if (parameter.type is TypeAst.Hole || pattern !is LymTerm.Pi) break
                val type = typeAnnotation(parameter.type, local)
                inference.match(pattern.domain, type, arity, depth)
                local = local.extend(parameter.name, type)
                pattern = pattern.codomain
            }
            null
        })
    }

    private fun integerLiteral(ast: Expr): BigInteger? = when (ast) {
        is Expr.IntLiteral -> ast.value
        is Expr.Unary if !ast.postfix && ast.op == "-" -> (ast.expr as? Expr.IntLiteral)?.value?.negate()
        else -> null
    }

    private fun inferredType(ast: Expr, scope: LogicScope): LymTerm? =
        synthesize { kernel.infer(scope.context, expr(ast, scope)) }

    private fun conditionProposition(ast: Expr, scope: LogicScope, retainOperands: Boolean = false): PropositionCondition? {
        if (ast is Expr.Binary && ast.op == "!=") {
            val operands = if (retainOperands) listOf(null, ast.left, ast.right) else emptyList()
            return negateCondition(PropositionCondition(propositionEquality(ast, scope), operands))
        }
        if (ast is Expr.Unary && ast.isNegation) {
            return conditionProposition(ast.expr, scope, retainOperands)?.let(::negateCondition)
        }
        val before = elaborationUsage()
        val outerApplications = conditionApplications
        val applications = if (retainOperands) IdentityHashMap<LymTerm, List<LogicArgument>>() else null
        conditionApplications = applications
        val proposition = try {
            val term = expr(ast, scope)
            term.takeIf { kernel.whnf(scope.context, kernel.infer(scope.context, it)) == prop() }
        } catch (pending: LogicPendingDeclaration) {
            throw pending
        } catch (_: LogicDiagnostic) {
            null // The existing Bool path retains its expected type and diagnostics.
        } finally {
            conditionApplications = outerApplications
        }
        if (proposition == null) restoreUsage(before)
        return proposition?.let { PropositionCondition(it, applications?.get(it).orEmpty().map(LogicArgument::source)) }
    }

    private fun negateCondition(proposition: PropositionCondition): PropositionCondition =
        PropositionCondition(LymTerm.App(LymTerm.Const(negationFamily), proposition.term), negatedOperand = proposition)

    private fun negateDecision(proposition: LymTerm, decision: LymTerm, span: SourceSpan): LymTerm {
        if (kernel.environment.lookup(decisionNegation) == null) throw LogicPendingDeclaration(decisionNegation, span)
        return LymTerm.App(LymTerm.App(LymTerm.Const(decisionNegation), proposition), decision)
    }

    private fun decisionType(proposition: LymTerm) = LymTerm.App(LymTerm.Const(decisionFamily), proposition)

    private fun relationName(head: LymTerm, scope: LogicScope): String? = when (head) {
        is LymTerm.Const -> (recordBinding(head.name)?.projection ?: head.name).value.substringAfterLast('.')
        is LymTerm.BVar -> scope.bindings.getOrNull(scope.bindings.lastIndex - head.index)?.nameHint
        else -> null
    }

    fun checkDecisionMember(annotation: DecisionAnnotation, result: LymTerm, scope: LogicScope, count: Int) {
        val predicate = annotation.relationName().value
        fun invalid(): Nothing = throw LogicDiagnostic(annotation.span,
            "@decisionFor($predicate) requires Decidable of that relation applied to the declared operands in order")
        val (family, terms) = familyApplication(result)
        if (family?.name != decisionFamily) invalid()
        val (head, arguments) = applicationSpine(terms.singleOrNull() ?: invalid())
        if (relationName(head, scope) != predicate) invalid()
        val prefix = when (head) {
            is LymTerm.BVar -> {
                if (head.index < count || scope.interfaceReceiver != null) invalid()
                0
            }
            is LymTerm.Const -> {
                val ownerName = recordBinding(head.name)?.family ?: run {
                    if (sourceBindings[head.name]?.member?.derived != true) invalid()
                    LName(head.name.value.substringBeforeLast('.'))
                }
                val record = kernel.environment.lookupInductive(ownerName) as? LRecordClass ?: invalid()
                val receiver = arguments.getOrNull(record.parameterCount) ?: invalid()
                val roots = scope.interfaceReceiver?.let { it..it } ?: (0 until scope.bindings.size - count)
                if (roots.none { receiver.usesOuterBinder(scope.bindings.lastIndex - it) }) invalid()
                record.parameterCount + 1
            }
            else -> invalid()
        }
        if (arguments.size != prefix + count ||
            arguments.takeLast(count).withIndex().any { (index, term) -> term != bound(count - 1 - index) }) invalid()
    }

    private fun memberDecision(proposition: LymTerm, expected: LymTerm, scope: LogicScope, span: SourceSpan): MemberDecision? {
        val predicate = familyApplication(proposition).first ?: return null
        val projection = recordBinding(predicate.name)
        if (projection == null && sourceBindings[predicate.name]?.member?.derived != true) return null
        val name = relationName(predicate, scope) ?: return null
        val candidates = memberDecisions[name].orEmpty()
        reads?.lookup(BindingQuery.Decisions(name), candidates.map { it.name })
        if (candidates.isEmpty()) return null
        val byOwner = candidates.groupBy { it.name.value.substringBeforeLast('.') }
        return selectMemberDecision(kernel, scope, span, proposition, expected, byOwner, ::checkedAccessor) {
            parentBindings(it, span)
        }?.also { observeLookup("decision for $name", span, listOf(it.member)) }
    }

    private fun lexicalDecision(expected: LymTerm, scope: LogicScope, span: SourceSpan): Int? =
        when (val result = LexicalContextSearch(scope, kernel, span, grouping, { _, _ -> null }, false, emptyList(),
            onContext = onContext, kind = "decision").resolve(expected)) {
            is LexicalContextResolution.Selected -> (result.evidence as ContextEvidence.Local).position
            is LexicalContextResolution.Ambiguous -> throw LogicDiagnostic(span,
                "ambiguous lexical Decidable for proposition condition from ${result.names.joinToString()}")
            is LexicalContextResolution.Missing -> null
        }

    fun attachedInstances(source: LRecordClass, target: LName, span: SourceSpan): List<InstanceRule> {
        val query = BindingQuery.Instances(source.name, target)
        val bindings = instanceBindings(query)
        val choices = bindings.map { it.name }
        reads?.lookup(query, choices)
        if (choices.isNotEmpty()) observeLookup("instances of " + source.name, span, choices)
        return bindings.map { binding ->
            val declaration = kernel.environment.lookup(binding.name) ?: throw LogicPendingDeclaration(binding.name, span)
            val signature = checkedCallable(binding.name)
                ?: throw LogicDiagnostic(span, "missing checked instance function '${binding.name}'")
            InstanceRule(declaration, signature, binding.functionShape, kernel, span, dictionaryOutputs, query)
        }
    }

    private fun parentBindings(record: LRecordClass, span: SourceSpan): List<RecordFieldBinding> {
        reads?.parents(record.name)
        val parents = visibleParents(record).map { name ->
            checkedAccessor(name)?.takeUnless { it.isGhost }
                ?: throw LogicDiagnostic(span, "parent '$name' has no checked value accessor")
        }
        // Both the empty and non-empty lookup depend on this record's visible parent roles.
        observeLookup("parents of " + record.name, span, listOf(record.name) + parents.map { it.projection })
        return parents
    }

    private val inheritance = RecordInheritance(kernel, ::parentBindings, ::findProjection, ::observeProjection) { type, field ->
        val owner = familyApplication(type).first?.name
        if (owner == null || kernel.environment.lookupInductive(owner) !is LRecordClass) null else {
            val name = owner.child(field)
            reads?.visibility(name)
            sourceBindings[name]?.takeIf { it.member?.derived == true && name in visibleNames }
        }
    }

    private fun contextSearch(scope: LogicScope, span: SourceSpan, ghost: Boolean) =
        LexicalContextSearch(scope, kernel, span, grouping, { source, target -> nominalUpcast(scope.context, source, target) },
            ghost, scope.instanceRules, dictionaryOutputs, onContext, attached = ::attachedInstances) { record -> parentBindings(record, span) }

    fun contextLookup(span: SourceSpan, ghost: Boolean = false) = ContextLookup(kernel, dictionaryOutputs, span) {
        contextSearch(it, span, ghost)
    }

    private fun contextArgument(
        scope: () -> LogicScope, span: SourceSpan, trial: CallTrial?, ghost: Boolean,
        inputs: () -> FunctionGrouping.Inputs?, slot: Int, evaluation: ProgramCallEvaluation? = null,
        save: (PureValue) -> Unit = {},
    ): LogicArgument {
        val lookup = contextLookup(span, ghost)
        return LogicArgument(span, null, { type ->
            contextValue(scope(), type, span, trial, ghost, inputs(), slot, evaluation, lookup).also(save).term
        }, if (!lookup.hasOutputs) null else { formal, solver, arity -> lookup.infer(scope(), formal, solver, arity) })
    }

    private fun contextValue(
        scope: LogicScope, expected: LymTerm?, span: SourceSpan, trial: CallTrial?, ghost: Boolean,
        inputs: FunctionGrouping.Inputs?, slot: Int, evaluation: ProgramCallEvaluation?, lookup: ContextLookup,
    ): PureValue {
        val type = expected ?: throw LogicUnsolved(span, "cannot infer the type of the lexical context argument")
        val resolved = lookup.resolve(scope, type)
        val selected = resolved.requireCandidate(type, span)
        val ambiguity = resolved.ambiguity(type, span) ?: trial?.checkOperands?.invoke(scope, selected)
        if (trial != null) trial.context = trial.context.withContext(selected, ambiguity)
        else if (ambiguity != null) throw ambiguity
        val evidence = selected.evidence
        inputs?.context(slot, evidence.shape, span)
        if (ghost) return PureValue(SirValue.Ghost(evidence.term), evidence.term)
        return evidence.valueAt(scope, span, evaluation)
    }

    private fun ContextEvidence.valueAt(scope: LogicScope, span: SourceSpan, evaluation: ProgramCallEvaluation?): PureValue =
        if (evaluation == null) materialize() else
            materialize({ evaluation.scope().bindings.size - scope.bindings.size }) { evaluation.retain(it, span) }

    private fun findDefaultDecision(proposition: LymTerm, expected: LymTerm, scope: LogicScope, span: SourceSpan): DefaultDecision? {
        val (predicateHead, arguments) = familyApplication(proposition)
        val matching = predicateHead?.let { predicate ->
            val nominals = buildMap {
                arguments.forEachIndexed { index, argument ->
                    val nominal = head(argument)?.name
                    if (nominal != null && kernel.environment.lookupInductive(nominal) != null) put(index, nominal)
                }
            }
            defaultDecisions(predicate.name, nominals, span).distinctBy { it.program }.mapNotNull { decision ->
                val program = checkNotNull(kernel.environment.lookup(decision.program))
                val signature = checkNotNull(checkedCallable(decision.program))
                val inputs = decision.parameterPositions.map { position ->
                    val actual = arguments.getOrNull(position) ?: return@mapNotNull null
                    LogicArgument(span) { actual }
                }
                try {
                    val call = LogicApplication(kernel, universeParams, scope.context, program, null, inputs, span).solveSaturated(expected)
                    val term = call.term()
                    val (_, decided) = familyApplication(kernel.whnf(scope.context, kernel.infer(scope.context, term)))
                    val checkedProposition = decided.singleOrNull() ?: return@mapNotNull null
                    val (decidedHead, decidedArguments) = familyApplication(checkedProposition)
                    if (decidedHead?.name != predicate.name || decidedArguments.size != arguments.size) return@mapNotNull null
                    if (arguments.zip(decidedArguments).any { (goal, actual) ->
                            !kernel.isDefEq(scope.context, kernel.infer(scope.context, goal), actual, goal)
                        }) return@mapNotNull null
                    kernel.checkTerm(scope.context, term, expected)
                    DefaultDecision(decision, call, signature.genericParameterCount)
                } catch (_: LogicDiagnostic) {
                    null
                } catch (_: CoreKernelException) {
                    null
                }
            }
        }.orEmpty()
        if (matching.size > 1) {
            val names = matching.joinToString { it.binding.program.value }
            throw LogicDiagnostic(span, "ambiguous default Decidable for proposition condition: $names")
        }
        return matching.singleOrNull()
    }

    private fun defaultDecision(proposition: LymTerm, expected: LymTerm, scope: LogicScope, span: SourceSpan): DefaultDecision =
        findDefaultDecision(proposition, expected, scope, span)
            ?: throw LogicDiagnostic(span, "missing executable Decidable for proposition condition")

    private data class LiteralField<T>(val value: T, val span: SourceSpan)

    /** A local initializer has no further argument or result constraints to wait for. */
    fun localLiteralType(
        expression: Expr, scope: LogicScope, declaredResult: ((Expr) -> LymTerm?)? = null,
    ): LymTerm? = when {
        integerLiteral(expression) != null -> CorePrelude.intType()
        expression is Expr.ListLiteral || expression is Expr.PairLiteral ->
            literalPeerType(listOf(expression), scope, declaredResult, defaultNumbers = true)
        else -> null
    }

    private fun literalPeerType(
        expressions: List<Expr>, scope: LogicScope, declaredResult: ((Expr) -> LymTerm?)?, defaultNumbers: Boolean,
    ): LymTerm? {
        val literals = mutableListOf<Expr>()
        for (expression in expressions) {
            if (expression is Expr.ListLiteral || expression is Expr.PairLiteral || integerLiteral(expression) != null) {
                literals += expression
            } else {
                val known = declaredResult?.invoke(expression) ?: probeProgramOperand(expression, scope, null, ghost = true)
                if (known != null) return known
            }
        }
        val span = literals.firstOrNull()?.span ?: return null
        return when {
            literals.all { it is Expr.ListLiteral } -> {
                val elements = literals.flatMap { (it as Expr.ListLiteral).elements }
                val element = literalPeerType(elements, scope, declaredResult, defaultNumbers) ?: return null
                appliedLiteralFamily(listFamily, listOf(element), scope, span)
            }
            literals.all { it is Expr.PairLiteral } -> {
                val pairs = literals.map { it as Expr.PairLiteral }
                val first = literalPeerType(pairs.map(Expr.PairLiteral::first), scope, declaredResult, defaultNumbers) ?: return null
                val second = literalPeerType(pairs.map(Expr.PairLiteral::second), scope, declaredResult, defaultNumbers) ?: return null
                appliedLiteralFamily(pairFamily, listOf(first, second), scope, span)
            }
            defaultNumbers && literals.any { integerLiteral(it) != null } -> CorePrelude.intType()
            else -> null
        }
    }

    private fun appliedLiteralFamily(family: LName, arguments: List<LymTerm>, scope: LogicScope, span: SourceSpan): LymTerm =
        LogicApplication(kernel, universeParams, scope.context, literalFamily(family, span).declaration, null,
            arguments.map { argument -> LogicArgument(span) { argument } }, span).solveSaturated(null).term()

    private fun <T> listLiteral(
        ast: Expr.ListLiteral,
        scope: LogicScope,
        expected: LymTerm?,
        declaredResult: ((Expr) -> LymTerm?)? = null,
        elaborate: (LymTerm) -> List<T>,
        construct: (LName, List<LiteralField<T>>, LymTerm) -> T,
    ): T {
        val contextual = (expected?.let { kernel.whnf(scope.context, it) } as? LymTerm.App)
            ?.takeIf { (it.function as? LymTerm.Const)?.name == listFamily }
        val elementType = contextual?.argument ?: literalPeerType(ast.elements, scope, declaredResult, defaultNumbers = false)
            ?: throw LogicUnsolved(ast.span, "list literal needs an expected List type or a typed element")
        val listType = contextual ?: appliedLiteralFamily(listFamily, listOf(elementType), scope, ast.span)

        val values = elaborate(elementType)
        check(values.size == ast.elements.size) { "list elaboration changed the element count" }
        val elements = ast.elements.zip(values) { element, value -> LiteralField(value, element.span) }
        var tail = construct(emptyListConstructor, emptyList(), listType)
        // The resulting constructor spine evaluates each head before its tail.
        for (element in elements.asReversed()) {
            tail = construct(listConstructor, listOf(element, LiteralField(tail, ast.span)), listType)
        }
        return tail
    }

    private fun literalFamily(name: LName, span: SourceSpan): LInductiveClass =
        kernel.environment.lookupInductive(name) ?: throw LogicPendingDeclaration(name, span)

    private fun logicalLiteralConstructor(
        family: LName, name: LName, fields: List<LogicArgument>,
        span: SourceSpan, scope: LogicScope, expected: LymTerm?,
    ): LymTerm {
        val data = literalFamily(family, span)
        val constructor = data.constructors.singleOrNull { it.name == name }
            ?: throw LogicDiagnostic(span, "literal requires the checked constructor '$name'")
        val arguments = List(data.parameterCount) { LogicArgument(span, null) } + fields
        return LogicApplication(kernel, universeParams, scope.context, constructor.declaration, null, arguments, span)
            .solveSaturated(expected).term()
    }

    private fun Expr.StringLiteral.units(): Expr.ListLiteral =
        Expr.ListLiteral(value.map { Expr.CharLiteral(it, span) }, span)

    private fun compactTextLiteral(ast: Expr.StringLiteral, scope: LogicScope, expected: LymTerm?): LymTerm? {
        val type = kernel.environment.registeredTextType() ?: return null
        if (expected != null && !kernel.isTypeDefEq(scope.context, type, expected)) {
            throw LogicDiagnostic(ast.span, "string literal requires the expected type String")
        }
        return CorePrelude.textLiteral(ast.value)
    }

    private fun characterLiteral(
        ast: Expr.CharLiteral, scope: LogicScope, expected: LymTerm?, evaluation: ProgramCallEvaluation? = null,
    ): PureValue {
        val code = BigInteger.valueOf(ast.value.code.toLong())
        val unit = integer(code, ast.span, scope, LymTerm.Const(LName("lym.core.UInt16")))
        val field = evaluation?.retain?.invoke(unit, ast.span) ?: unit
        val current = evaluation?.scope?.invoke() ?: scope
        val result = expected?.weaken(current.bindings.size - scope.bindings.size)
        return programNamedApplication(characterConstructor, "character literal", null, listOf(ProgramOperand(ast.span) { field }),
            ast.span, current, result, explicitCall = true)
    }

    /** A getter or a nested operator can depend on an effectful call just like
     * an explicit application. Probe only the nonliteral operand in a detached
     * continuation. Its result type must be independent of all trial locals. */
    private fun effectOperandHint(operand: Expr, scope: LogicScope, evaluation: ProgramCallEvaluation): LymTerm? {
        evaluation.declaredResult(operand)?.let { return it }
        probeProgramOperand(operand, scope, null, ghost = true)?.let { return it }
        val before = elaborationUsage()
        return try {
            evaluation.trials.stage {
                val value = evaluation.evaluate(operand, null)
                val current = evaluation.scope()
                kernel.infer(current.context, value.term).withoutInnerBinders(current.bindings.size - scope.bindings.size)
            }.value
        } catch (pending: LogicPendingDeclaration) {
            throw pending
        } catch (_: LogicDiagnostic) {
            null
        } finally {
            restoreUsage(before)
        }
    }

    private class LiteralInput(val type: LymTerm, val positionWithPeer: Int? = null)

    private fun literalOperandType(
        token: String, operands: List<Expr>, scope: LogicScope, expected: LymTerm?,
        evaluation: ProgramCallEvaluation?,
    ): LiteralInput? {
        val position = operands.indexOfFirst { integerLiteral(it) != null }
        if (position == -1) return null
        // The exponent can have a different type, even in a chain of powers.
        // An integer base takes the arithmetic hint; the exponent gets its own domain.
        if (token == "^" && position == 0)
            return LiteralInput(expected ?: CorePrelude.intType())
        if (operands.size == 2) {
            val other = operands[1 - position]
            if (integerLiteral(other) == null) {
                val peer = if (evaluation == null) inferredType(other, scope)
                    else effectOperandHint(other, scope, evaluation)
                if (peer != null) return LiteralInput(peer, position)
            }
        }
        // An expected result can guide a literal, but is never evidence about the other operand.
        return LiteralInput(expected?.takeIf { token in setOf("+", "-", "*", "/", "%") } ?: CorePrelude.intType())
    }

    private fun isBuiltinNumeric(scope: LogicScope, expected: LymTerm): Boolean {
        val type = kernel.whnf(scope.context, expected)
        return type == CorePrelude.intType() || type == LymTerm.Const(CorePrelude.NAT) ||
            type == LymTerm.Const(sizeFamily) || type in fixedWidthLiteralTypes
    }

    /** Operator notation supplies the receiver of this checked field as a context
     * argument. Ordinary field reads and explicitly named calls keep their own arity. */
    private fun projectedOperator(name: LName, arity: Int, span: SourceSpan): CallableSignature? {
        val field = checkedAccessor(name) ?: return null
        val owner = kernel.environment.lookupInductive(field.family) as? LRecordClass
            ?: throw LogicDiagnostic(span, "operator '$name' has no checked record family")
        val count = owner.parameterCount
        return CallableSignature(CallPhase.PROGRAM, count, count + 1 + arity, emptyList(), contextParameters = listOf(count))
    }

    private fun operatorInput(
        name: LName, projection: CallableSignature?, arity: Int, digit: Int, peer: LymTerm?, scope: LogicScope, span: SourceSpan,
    ): LymTerm? {
        val signature = projection ?: checkedCallable(name) ?: return null
        val declaration = kernel.environment.lookup(checkedAccessor(name)?.accessor ?: name) ?: return null
        return operatorLiteralInput(kernel, scope, declaration, signature, dictionaryOutputs, arity, digit, peer) { goal ->
            // Inference sees only available values and parent records. No builder is
            // allowed to manufacture a missing operand type through a speculative call.
            val ghost = signature.contextParameters.any { it in signature.ghostParameters }
            LexicalContextSearch(scope, kernel, span, grouping, { _, _ -> null }, ghost, emptyList(),
                onContext = onContext, kind = "literal input") { parentBindings(it, span) }.resolve(goal)
        }
    }

    private fun <T : Any> operatorCall(
        token: String,
        operands: List<Expr>,
        span: SourceSpan,
        scope: LogicScope,
        expected: LymTerm?,
        termOf: (T) -> LymTerm,
        evaluation: ProgramCallEvaluation? = null,
        postfix: Boolean = false,
        apply: (LName, List<LymTerm>, CallableSignature?) -> T,
    ): T {
        if (!postfix && token in logicalOperatorTokens) {
            throw LogicDiagnostic(span, "operator '$token' requires boolean or logical expression elaboration")
        }
        val canonical = SourceOperators.canonicalNameForToken(token, operands.size, postfix)
        val candidates = canonical?.let(operators::get).orEmpty()
        if (canonical != null) reads?.lookup(BindingQuery.Operator(canonical), candidates) else reads?.unsupported()
        observeLookup(token, span, candidates)
        val literalType = literalOperandType(token, operands, scope, expected, evaluation)
        val result = overload(token, span, candidates, evaluation = evaluation, preserveLiteralRange = literalType != null) { name ->
            val projection = projectedOperator(name, operands.size, span)
            fun input(digit: Int, peer: LymTerm?) =
                operatorInput(name, projection, operands.size, digit, peer, scope, span)
            val targets = when {
                literalType == null -> emptyList()
                // In e.g. 5! or 48 gcd 18 there is no typed peer. A notation's
                // fixed argument domains constrain the literals just as in a named call.
                literalType.positionWithPeer == null && (postfix || Lexer.isIdentifier(token)) ->
                    operands.indices.map { input(it, null) ?: literalType.type }
                token == "^" && literalType.positionWithPeer == null && integerLiteral(operands[0]) != null -> {
                    val base = input(0, null) ?: literalType.type
                    val exponent = if (integerLiteral(operands[1]) == null) base
                        else input(1, base) ?: base
                    listOf(base, exponent)
                }
                else -> {
                    val target = literalType.positionWithPeer?.let { digit ->
                        input(digit, literalType.type)
                    } ?: literalType.type
                    List(operands.size) { target }
                }
            }
            if (targets.any { !isBuiltinNumeric(scope, it) }) {
                callTrial?.checkOperands = { local, operation ->
                    operands.indices.firstNotNullOfOrNull { index ->
                        val operand = operands[index]
                        val n = integerLiteral(operand) ?: return@firstNotNullOfOrNull null
                        val hint = targets[index]
                        if (isBuiltinNumeric(scope, hint)) return@firstNotNullOfOrNull null
                        val type = hint.weaken(local.bindings.size - scope.bindings.size)
                        val expected = appliedLiteralFamily(ofNatFamily,
                            listOf(type, CorePrelude.natLiteral(n.abs())), local, operand.span)
                        contextSearch(local, operand.span, ghost = false).linkedMismatch(operation, ofNatFamily, expected)
                    }
                }
            }
            apply(name, targets, projection)
        }
        if (token == "==") {
            try {
                val context = evaluation?.scope?.invoke()?.context ?: scope.context
                kernel.checkTerm(context, termOf(result), CorePrelude.boolType())
            } catch (_: CoreKernelException) {
                throw LogicDiagnostic(span, "value equality must return Bool")
            }
        }
        return result
    }

    private fun operatorArguments(operands: List<Expr>, types: List<LymTerm>, scope: LogicScope) =
        operands.mapIndexed { index, ast ->
            if (integerLiteral(ast) == null) operand(ast, scope)
            else LogicArgument(ast.span, ast) { expr(ast, scope, types[index]) }
        }

    private fun logicalOperator(
        token: String, operands: List<Expr>, span: SourceSpan, scope: LogicScope, expected: LymTerm?,
        postfix: Boolean = false,
    ): LymTerm = operatorCall(token, operands, span, scope, expected, { it }, postfix = postfix) { name, literalType, projection ->
        scope.interfaceOperators[name]?.let { slot ->
            // Interface fields are bound in the outer frame alongside context val
            // entries. An explicit withContext inside the law still takes priority.
            takeCallTrial(name)?.context = ContextOverloadRank(depth = 0)
            return@operatorCall applyChecked(kernel, scope.context, scope.valueAt(slot), operands.map { operand(it, scope) })
        }
        val term = namedApplication(name, token, null, emptyList(), operatorArguments(operands, literalType, scope),
            scope, span, null, valueCall = true, operatorProjection = projection)
        if (expected == CorePrelude.boolType() && kernel.infer(scope.context, term) == prop()) {
            throw SelectedCallContinuation {
                val proof = decideLogicalCondition(PropositionCondition(term, operands), scope, span)
                LymTerm.App(LymTerm.App(LymTerm.Const(decisionBool), term), proof)
            }
        }
        term
    }

    private fun returnsProposition(name: LName): Boolean {
        var type = kernel.environment.lookup(checkedAccessor(name)?.accessor ?: name)?.type ?: return false
        while (type is LymTerm.Pi) type = type.codomain
        return type == prop()
    }

    private fun programOperator(
        token: String, operands: List<Expr>, span: SourceSpan, scope: LogicScope, expected: LymTerm?,
        genericCount: Int, evaluation: ProgramCallEvaluation?,
        postfix: Boolean = false,
    ): PureValue = operatorCall(token, operands, span, scope, expected, PureValue::term, evaluation, postfix) { name, literalType, projection ->
        if (returnsProposition(name)) {
            // An effectful argument has no logical spelling until its result is bound.
            // Overload trials retain the chosen evaluation and discard every other one.
            val evaluated = evaluation?.let {
                val replies = operands.mapIndexed { index, ast ->
                    val hint = if (integerLiteral(ast) == null) null else
                        literalType[index].weaken(it.scope().bindings.size - scope.bindings.size)
                    orderedArgument(it, ast, hint) to it.scope().bindings.size
                }
                replies.map { (value, at) -> value.weakenOperand(it.scope().bindings.size - at) }
            }
            val local = evaluation?.scope?.invoke() ?: scope
            val args = evaluated?.mapIndexed { i, value ->
                LogicArgument(operands[i].span, operands[i]) { value.term }
            } ?: operatorArguments(operands, literalType, local)
            val term = namedApplication(name, token, null, emptyList(), args, local, span, null, valueCall = true,
                operatorProjection = projection)
            // Determine the relation before checking whether it can be computed.
            throw SelectedCallContinuation {
                val condition = PropositionCondition(term, operands, evaluated = evaluated)
                val decision = decideProgramCondition(condition, local, span, genericCount, evaluation == null)
                    ?: throw LogicDiagnostic(span, "missing executable Decidable for relation '$token'")
                if (evaluation != null) {
                    for (initializer in decision.initializers) evaluation.retain(initializer.initializer, span)
                }
                val subject = if (evaluation == null || decision.subject.sir is SirValue.Local) decision.subject
                    else evaluation.retain(decision.subject, span)
                val current = evaluation?.scope?.invoke() ?: decision.scope
                val predicate = term.weaken(current.bindings.size - local.bindings.size)
                if (kernel.environment.lookup(decisionBool) == null) throw LogicPendingDeclaration(decisionBool, span)
                val call = SirValue.Call(decisionBool, emptyList(), listOf(predicate), listOf(subject.sir))
                val result = checkedPureCall(call, listOf(predicate, subject.term))
                if (evaluation == null) decision.initializers.foldRight(result, ::programLet) else result
            }
        }
        val literals = operands.map(::integerLiteral)
        val arguments = operands.mapIndexed { index, ast ->
            val literal = literals[index]
            if (literal == null) programOperand(ast, scope, genericCount)
            else ProgramOperand(ast.span) {
                val current = evaluation?.scope?.invoke() ?: scope
                val type = literalType[index].weaken(current.bindings.size - scope.bindings.size)
                // A user interpretation can involve calls or projections. Evaluate these at
                // the operand's position before passing its value to an ordered operation.
                builtInInteger(literal, ast.span, current, type)
                    ?: evaluation?.evaluate?.invoke(ast, type)
                    ?: programValue(ast, current, type, genericCount)
            }
        }
        val ordered = evaluation?.let {
            val literalTypes = buildMap {
                for ((index, literal) in literals.withIndex()) {
                    if (literal != null) put(index, literalType[index])
                }
            }
            OrderedCall(it, operands, literalTypes)
        }
        programNamedApplication(name, token, null, arguments, span, scope, null, explicitCall = true, ordered = ordered,
            operatorProjection = projection)
    }

    private fun head(term: LymTerm): LymTerm.Const? {
        var cursor = term
        while (cursor is LymTerm.App) cursor = cursor.function
        return cursor as? LymTerm.Const
    }

    private fun checkedAccessor(projection: LName): RecordFieldBinding? =
        recordBinding(projection)?.takeIf { it.projection == projection }

    private fun visibleProofName(name: LName): LName? {
        val source = recordBinding(name)?.projection ?: name
        return source.takeIf { it in visibleNames }
    }

    private fun findProjection(receiverType: LymTerm, field: String, span: SourceSpan): ResolvedProjection? {
        val (owner, arguments) = familyApplication(receiverType)
        if (owner == null) return null
        val record = kernel.environment.lookupInductive(owner.name) as? LRecordClass
        val id = record?.let { it.projectionNames.getOrNull(it.fieldNames.indexOf(field)) }
            ?.also { reads?.visibility(it) }?.takeIf { it in visibleNames } ?: return null
        val accessor = checkedAccessor(id) ?: throw LogicDiagnostic(span, "field '$id' has no checked accessor")
        return ResolvedProjection(accessor, owner.levels, arguments)
    }

    private fun stableField(scope: LogicScope, receiverType: LymTerm, spelling: String, span: SourceSpan): NominalStableFieldOperand? =
        nominalStableField(scope.context, receiverType, spelling)?.also {
            onLookup(spelling, span, listOf(checkNotNull(head(it.accessor)).name))
        }

    fun observationProjection(scope: LogicScope, type: LymTerm, member: HeapObservationSyntax.Member): HeapPathStep? {
        val projection = findProjection(type, member.name, member.span)
        if (projection != null) {
            if (projection.field.isGhost) return null
            val key = projection.field.projection
            onLookup(member.name, member.span, listOf(key))
            val accessor: LymTerm = LymTerm.Const(projection.field.accessor, projection.levels)
            return HeapPathStep(key, projection.arguments.fold(accessor, LymTerm::App))
        }
        val getter = stableField(scope, type, member.name, member.span)?.accessor ?: return null
        return HeapPathStep(checkNotNull(head(getter)).name, getter)
    }

    private fun programDerived(
        scope: LogicScope, path: RecordPath, receiver: PureValue, span: SourceSpan, expected: LymTerm?,
        applied: Expr.TypeApply? = null, operands: List<ProgramOperand> = emptyList(),
        using: List<RequireArgument> = emptyList(), labels: List<String?> = emptyList(), read: Boolean = true,
        ordered: OrderedCall? = null,
    ): PureValue {
        val binding = checkNotNull(path.derived)
        val name = binding.name.value.substringAfterLast('.')
        observeLookup(name, span, listOf(binding.name))
        val self = ProgramOperand(span) { path.programValue(receiver) }
        val inputs = if (binding.instance == null) listOf(self) + operands else operands + self
        val evaluation = if (binding.instance == null || ordered == null) ordered else
            OrderedCall(ordered.evaluation, ordered.arguments.drop(1) + ordered.arguments.first())
        val owner = familyApplication(kernel.whnf(scope.context, kernel.infer(scope.context, path.term))).second
        return withinCall {
            programNamedApplication(binding.name, name, applied, inputs, span, scope, expected, explicitCall = true,
                using = using, labels = labels.withReceiver(binding), inferredOwnerArguments = owner.size,
                ownerArguments = owner, allowPartial = read, ordered = evaluation)
        }
    }

    private fun programRecordField(
        scope: LogicScope, receiver: PureValue, receiverType: LymTerm, field: Expr.Field, expected: LymTerm?,
        evaluation: ProgramCallEvaluation?,
    ): PureValue? {
        val path = inheritance.member(scope, receiver.term, receiverType, field.name, field.span) ?: return null
        if (path.derived == null) checkRuntimeField(path.steps.last().field, field.span)
        if (evaluation == null) return if (path.derived == null) path.programValue(receiver)
            else programDerived(scope, path, receiver, field.span, expected)

        val current = path.evaluate(receiver, evaluation, field.span, retainLast = path.derived != null)
        val owner = RecordPath(current.term, derived = path.derived ?: return current)
        val added = evaluation.scope().bindings.size - scope.bindings.size
        return programDerived(evaluation.scope(), owner, current, field.span, expected?.weaken(added))
    }

    fun pairBindings(scope: LogicScope, statement: DestructureValStmt, type: LymTerm): List<Pair<String, ResolvedProjection>> {
        val (head, arguments) = familyApplication(kernel.whnf(scope.context, type))
        if (head?.name != pairFamily || arguments.size != pairProjections.size) {
            throw LogicDiagnostic(statement.value.span, "two-name destructuring requires a Pair value")
        }
        return statement.bindings.zip(pairProjections).mapNotNull { (name, projection) ->
            if (name == "_") return@mapNotNull null
            val accessor = checkedAccessor(projection)
                ?: throw LogicDiagnostic(statement.span, "field '$projection' has no checked accessor")
            name to ResolvedProjection(accessor, head.levels, arguments)
        }
    }

    fun programStableField(scope: LogicScope, receiver: PureValue, receiverType: LymTerm, field: Expr.Field): Pair<PureValue, LymTerm>? {
        val selected = stableField(scope, receiverType, field.name, field.span) ?: return null
        return PureValue(SirValue.StableField(receiver.sir, selected.field), LymTerm.App(selected.accessor, receiver.term)) to selected.type
    }

    fun stableFieldType(scope: LogicScope, receiverType: LymTerm, spelling: String): LymTerm? =
        nominalStableField(scope.context, receiverType, spelling)?.type

    private data class ParentView(val sourceType: LymTerm, val targetType: LymTerm, val term: LymTerm)

    fun nominalExpectedType(scope: LogicScope, expected: LymTerm?): LymTerm? {
        val type = expected?.let { kernel.whnf(scope.context, it) } ?: return null
        val head = nominalTypeHead(type) ?: return null
        return type.takeIf { knowsNominalClass(head.name) }
    }

    private fun parentView(scope: LogicScope, term: LymTerm, expected: LymTerm?): ParentView? {
        val targetType = nominalExpectedType(scope, expected) ?: return null
        val target = checkNotNull(nominalTypeHead(targetType))
        val sourceType = kernel.whnf(scope.context, kernel.infer(scope.context, term))
        val source = nominalTypeHead(sourceType) ?: return null
        if (source.name == target.name) return null
        val view = nominalUpcast(scope.context, sourceType, targetType) ?: return null
        implicitConversions++
        return ParentView(sourceType, targetType, view.apply(term))
    }

    private fun recordView(scope: LogicScope, term: LymTerm, expected: LymTerm?, span: SourceSpan): RecordPath? =
        inheritance.view(scope, term, expected, span)?.also { implicitConversions++ }

    private fun logicalView(scope: LogicScope, value: LymTerm, expected: LymTerm?, span: SourceSpan): LymTerm =
        parentView(scope, value, expected)?.term ?: recordView(scope, value, expected, span)?.term ?: value

    fun programView(
        scope: LogicScope, value: PureValue, expected: LymTerm?, span: SourceSpan, evaluation: ProgramCallEvaluation? = null,
    ): PureValue? =
        parentView(scope, value.term, expected)?.let { view ->
            PureValue(SirValue.NominalUpcast(value.sir, view.sourceType, view.targetType), view.term)
        } ?: recordView(scope, value.term, expected, span)?.let { path ->
            if (evaluation == null) path.programValue(value) else path.evaluate(value, evaluation, span, retainLast = false)
        }

    fun activateContextRule(scope: LogicScope, entry: ContextEntry): LogicScope {
        val rule = checkNotNull(entry.rule)
        fun invalid(): Nothing = throw LogicDiagnostic(entry.span, if (rule == ScopedContextRule.INSTANCE)
            "instance requires a visible, unambiguous total function with only context parameters"
            else "${rule.keyword} requires a visible checked total function with one ordinary value parameter")
        val (spelling, name) = directCallee(entry.value, scope) ?: invalid()
        val declaration = kernel.environment.lookup(name) ?: throw LogicPendingDeclaration(name, entry.span)
        val signature = checkedCallable(name) ?: invalid()
        onLookup(spelling, entry.span, listOf(name))
        val role = when (rule) {
            ScopedContextRule.INSTANCE -> {
                if (hasParameterGroups(name)) invalid()
                return scope.activateInstance(InstanceRule(declaration, signature, sourceBindings[name]?.functionShape,
                    kernel, entry.span, dictionaryOutputs))
            }
            ScopedContextRule.VALUE_COERCION -> CoercionRole.VALUE
            ScopedContextRule.TYPE_COERCION -> CoercionRole.TYPE
            ScopedContextRule.FUNCTION_COERCION -> CoercionRole.CALL
        }
        if (!declaration.kind.definition ||
            signature.phase == CallPhase.EFFECTFUL || signature.explicitParameterCount - signature.genericParameterCount != 1 ||
            signature.contextParameters.isNotEmpty() || signature.ghostParameters.isNotEmpty()) invalid()
        return scope.activateCoercion(role, name)
    }

    private fun directCoercion(
        scope: LogicScope, name: LName, role: CoercionRole, actual: LymTerm, expected: LymTerm?, span: SourceSpan,
        runtime: Boolean, operand: LymTerm?,
    ): ResolvedCoercion.Direct? {
        val declaration = checkNotNull(kernel.environment.lookup(name))
        val signature = checkNotNull(checkedCallable(name))
        if (runtime && signature.phase != CallPhase.PROGRAM) return null
        val added = if (operand == null) 1 else 0
        val context = if (operand == null) scope.context.extend(null, actual) else scope.context
        val domains = List(signature.genericParameterCount) { LogicArgument(span, null) }
        val arguments = domains + LogicArgument(span) { operand ?: bound(0) }
        val resolved = try {
            LogicApplication(kernel, universeParams, context, declaration, null, arguments, span)
                .resolvePrefix(expected?.weaken(added), deferredBinders = signature.requirements.size)
        } catch (_: LogicDiagnostic) {
            return null // This activated declaration does not match the operand at this use.
        }
        val implicit = resolved.arguments.dropLast(1).map { it.withoutInnerBinders(added) ?: return null }
        val head = implicit.fold(resolved.callee as LymTerm, LymTerm::App)
        val binder = kernel.whnf(scope.context, kernel.infer(scope.context, head)) as LymTerm.Pi
        if (!kernel.isTypeDefEq(scope.context, actual, binder.domain)) return null
        var result = resolved.resultType(declaration)
        repeat(signature.requirements.size) { result = (result as LymTerm.Pi).codomain }
        val target = result.withoutInnerBinders(signature.requirements.size) ?: return null
        val applicable = when (role) {
            CoercionRole.TYPE -> {
                val sort = kernel.whnf(context, target) as? LymTerm.Sort ?: return null
                val limit = expected?.let { kernel.whnf(scope.context, it) as LymTerm.Sort }
                limit == null || sort.level.leq(limit.level)
            }
            CoercionRole.CALL -> kernel.whnf(context, target) is LymTerm.Pi
            CoercionRole.VALUE -> kernel.isTypeDefEq(context, target, checkNotNull(expected).weaken(added))
        }
        return if (applicable) ResolvedCoercion.Direct(resolved.callee, implicit, signature) else null
    }

    private fun projectedValueCoercions(
        scope: LogicScope, actual: LymTerm, expected: LymTerm, span: SourceSpan, runtime: Boolean,
    ): Sequence<ResolvedCoercion.Projected> = scope.visibleContextBindings().mapNotNull { binding ->
        if (runtime && scope.isGhostBinding(binding.position)) return@mapNotNull null
        val context = scope.context
        val receiver = scope.valueAt(binding.position)
        val type = kernel.whnf(context, kernel.infer(context, receiver))
        val (family, arguments) = familyApplication(type)
        if (family?.name != coercionFamily || arguments.size != 2 ||
            !kernel.isTypeDefEq(context, arguments[0], actual) ||
            !kernel.isTypeDefEq(context, arguments[1], expected)) return@mapNotNull null
        val projection = findProjection(type, "convert", span) ?: return@mapNotNull null
        ResolvedCoercion.Projected(binding, projection)
    }

    private fun resolveCoercion(
        scope: LogicScope, role: CoercionRole, actual: LymTerm, expected: LymTerm?, span: SourceSpan, runtime: Boolean,
        operand: LymTerm? = null,
    ): ResolvedCoercion? {
        val candidates = scope.activatedCoercions(role).mapNotNull {
            directCoercion(scope, it, role, actual, expected, span, runtime, operand)
        }
        val matching = if (role == CoercionRole.VALUE) candidates +
            projectedValueCoercions(scope, actual, checkNotNull(expected), span, runtime) else candidates
        val first = matching.firstOrNull() ?: return null
        if (matching.size > 1) {
            val conversion = coercionFunction(scope, first)
            val type = kernel.infer(scope.context, conversion)
            if (matching.drop(1).any { other ->
                    val function = coercionFunction(scope, other)
                    val otherType = kernel.infer(scope.context, function)
                    !kernel.isTypeDefEq(scope.context, type, otherType) ||
                        !kernel.isDefEq(scope.context, type, conversion, function)
                }) {
                val names = matching.joinToString { candidate -> when (candidate) {
                    is ResolvedCoercion.Direct -> candidate.callee.name.value
                    is ResolvedCoercion.Projected -> candidate.binding.name
                } }
                val label = when (role) {
                    CoercionRole.VALUE -> "value coercion"
                    CoercionRole.CALL -> "function coercion"
                    CoercionRole.TYPE -> "type coercion"
                }
                throw LogicDiagnostic(span, "ambiguous $label from $names")
            }
        }
        if (first is ResolvedCoercion.Projected) onLookup("convert", span, listOf(first.projection.field.projection))
        return first
    }

    fun resolveValueCoercion(
        scope: LogicScope, actual: LymTerm, expected: LymTerm, span: SourceSpan, runtime: Boolean, operand: LymTerm? = null,
    ): ResolvedCoercion? {
        if (actual == expected || !scope.hasContextBindings()) return null
        return resolveCoercion(scope, CoercionRole.VALUE, actual, expected, span, runtime, operand)
    }

    private fun lexicalValueCoercion(
        scope: LogicScope, value: LymTerm, expected: LymTerm?, span: SourceSpan, runtime: Boolean,
    ): ResolvedCoercion? {
        if (expected == null || !scope.hasContextBindings()) return null
        val actual = kernel.infer(scope.context, value)
        if (actual == expected || kernel.isTypeDefEq(scope.context, actual, expected)) return null
        val reduced = kernel.whnf(scope.context, actual)
        if (reduced is LymTerm.Sort || reduced is LymTerm.Pi) try {
            kernel.checkTerm(scope.context, value, expected)
            return null // Ordinary checking includes universe cumulativity.
        } catch (_: CoreKernelException) {
            // Try one conversion once ordinary type compatibility fails.
        }
        return resolveValueCoercion(scope, actual, expected, span, runtime, value)
    }

    private fun coercionFunction(scope: LogicScope, selected: ResolvedCoercion, weakening: Int = 0): LymTerm = when (selected) {
        is ResolvedCoercion.Projected -> selected.projection.weaken(weakening).apply(scope.valueAt(selected.binding.position))
        is ResolvedCoercion.Direct -> selected.implicit.fold(selected.callee as LymTerm) { function, actual ->
            LymTerm.App(function, actual.weaken(weakening))
        }
    }

    fun programCoercionFunction(
        scope: LogicScope, selected: ResolvedCoercion.Projected, span: SourceSpan, genericCount: Int, weakening: Int = 0,
    ): PureValue {
        val binding = selected.binding
        val receiver = localValue(scope, binding.position, binding.name, span, genericCount)
        return selected.projection.weaken(weakening).programValue(PureValue(receiver, scope.valueAt(binding.position)))
    }

    private fun directCoercionArguments(
        scope: LogicScope, selected: ResolvedCoercion.Direct, value: LymTerm, span: SourceSpan, weakening: Int = 0,
    ): List<LymTerm> {
        val function = coercionFunction(scope, selected, weakening)
        val applied = LymTerm.App(function, value)
        val arguments = requirementArguments(selected.callee.name.value, selected.signature.requirements, emptyList(), scope, span)
        val call = applyChecked(kernel, scope.context, applied, arguments)
        return familyApplication(call).second
    }

    fun applyProgramCoercion(
        scope: LogicScope, selected: ResolvedCoercion, value: PureValue, span: SourceSpan, genericCount: Int,
        weakening: Int = 0, projection: PureValue? = null,
    ): PureValue {
        implicitConversions++
        return when (selected) {
            is ResolvedCoercion.Direct -> {
                val arguments = directCoercionArguments(scope, selected, value.term, span, weakening)
                val staticCount = selected.signature.genericParameterCount
                val operands = listOf(value.sir) + arguments.drop(staticCount + 1).map { SirValue.Proof(it) }
                checkedPureCall(SirValue.Call(selected.callee.name, selected.callee.levels, arguments.take(staticCount), operands),
                    arguments)
            }
            is ResolvedCoercion.Projected -> {
                val function = projection ?: programCoercionFunction(scope, selected, span, genericCount, weakening)
                PureValue(SirValue.Apply(function.sir, listOf(value.sir)), LymTerm.App(function.term, value.term))
            }
        }
    }

    private fun applyLogicalCoercion(scope: LogicScope, selected: ResolvedCoercion, value: LymTerm, span: SourceSpan): LymTerm {
        implicitConversions++
        return when (selected) {
            is ResolvedCoercion.Projected -> LymTerm.App(coercionFunction(scope, selected), value)
            is ResolvedCoercion.Direct -> directCoercionArguments(scope, selected, value, span)
                .fold(selected.callee as LymTerm, LymTerm::App)
        }
    }

    private fun coerceType(term: LymTerm, scope: LogicScope, span: SourceSpan, expected: LymTerm.Sort? = null): LymTerm {
        if (scope.activatedCoercions(CoercionRole.TYPE).isEmpty()) return term
        val actual = kernel.infer(scope.context, term)
        if (kernel.whnf(scope.context, actual) is LymTerm.Sort) return term
        val selected = resolveCoercion(scope, CoercionRole.TYPE, actual, expected, span, runtime = false, operand = term)
            ?: return term
        return applyLogicalCoercion(scope, selected, term, span)
    }

    private fun callableCoercion(scope: LogicScope, head: LymTerm, span: SourceSpan, runtime: Boolean): ResolvedCoercion? {
        if (scope.activatedCoercions(CoercionRole.CALL).isEmpty()) return null
        val actual = kernel.infer(scope.context, head)
        if (kernel.whnf(scope.context, actual) is LymTerm.Pi) return null
        return resolveCoercion(scope, CoercionRole.CALL, actual, null, span, runtime, head)
    }

    private fun logicalCallable(scope: LogicScope, head: LymTerm, span: SourceSpan, groups: ApplicationGroups? = null): LymTerm {
        if (groups?.totalContract?.hasPostcondition == true) {
            val contract = checkNotNull(groups.totalContract)
            val packet = checkNotNull(contract.refinement(kernel, scope, kernel.infer(scope.context, head), span))
            return packet.value(head) { effectArgumentAccessor(it, span) }
        }
        val selected = callableCoercion(scope, head, span, runtime = false) ?: return head
        return applyLogicalCoercion(scope, selected, head, span)
    }

    private fun logicalDerived(
        path: RecordPath, scope: LogicScope, span: SourceSpan, expected: LymTerm?, levels: List<LevelAst>?,
        generics: List<LogicArgument>, operands: List<LogicArgument>, call: Boolean,
        using: List<RequireArgument> = emptyList(), labels: List<String?> = emptyList(),
    ): LymTerm {
        val binding = checkNotNull(path.derived)
        val name = binding.name.value.substringAfterLast('.')
        observeLookup(name, span, listOf(binding.name))
        val receiver = LogicArgument(span) { path.term }
        val owner = familyApplication(kernel.whnf(scope.context, kernel.infer(scope.context, path.term))).second
        val arguments = owner.map { type -> LogicArgument(span) { type } } + generics
        val inputs = if (binding.instance == null) listOf(receiver) + operands else operands + receiver
        return withinCall {
            namedApplication(binding.name, name, levels, arguments, inputs, scope, span, expected, valueCall = call,
                using = using, labels = labels.withReceiver(binding))
        }
    }

    private fun logicalRead(
        receiver: LogicArgument, field: String, scope: LogicScope, span: SourceSpan, expected: LymTerm? = null,
        levels: List<LevelAst>? = null, generics: List<LogicArgument> = emptyList(),
    ): LymTerm {
        val value = synthesize { receiver.build?.invoke(null) }
        if (value != null) {
            val receiverType = kernel.whnf(scope.context, kernel.infer(scope.context, value))
            val wanted = expected as? LymTerm.App
            val slot = wanted?.function as? LymTerm.Const
            if (slot?.name == NominalFieldOperand.slotFamily && slot.levels.size == 1) {
                val owner = nominalTypeHead(receiverType)
                val member = owner?.let { nominalField(scope.context, NominalFieldName(it.name, field), receiverType) }
                if (member != null) {
                    if (!levels.isNullOrEmpty() || generics.isNotEmpty() || !kernel.isTypeDefEq(scope.context, member.type, wanted.argument)) {
                        throw LogicDiagnostic(span, "nominal slot '$field' requires the declared mutable field type")
                    }
                    onLookup(field, span, listOf(member.field.owner))
                    return member.logicalSlot(value, slot.levels.single())
                }
            }
            val projection = inheritance.member(scope, value, receiverType, field, span)
            if (projection != null) {
                if (projection.derived != null) return logicalDerived(projection, scope, span, expected, levels, generics,
                    emptyList(), false)
                if (!levels.isNullOrEmpty()) throw LogicDiagnostic(span, "record field '$field' has no explicit universe parameters")
                return applyChecked(kernel, scope.context, projection.term, generics)
            }
            val stable = stableField(scope, receiverType, field, span)
            if (stable != null) {
                if (!levels.isNullOrEmpty()) throw LogicDiagnostic(span, "nominal field '$field' has no explicit universe parameters")
                return applyChecked(kernel, scope.context, LymTerm.App(stable.accessor, value), generics)
            }
            nominalTypeHead(receiverType)?.let { checkNominalCall(it.name, field, span) }
            if (hasGetter(field)) lookupPureNominalMember(scope, receiverType, field, span)?.takeIf { isGetter(it.name) }?.let {
                observeLookup(field, span, listOf(it.name))
                val owner = List(it.ownerParameterCount) { LogicArgument(span, null) }
                val argument = receiver.copy(build = { type -> logicalView(scope, value, type, span) })
                return withinCall {
                    namedApplication(it.name, field, levels, owner + generics, listOf(argument), scope, span, expected,
                        valueCall = true)
                }
            }
        }
        val candidates = receiverCandidates(field, 0, property = true)
        observeLookup(field, span, candidates)
        return overload(field, span, candidates) {
            val argument = if (value == null) receiver else receiver.copy(build = { type ->
                logicalView(scope, value, type, span)
            })
            namedApplication(it, field, levels, generics, listOf(argument), scope, span, expected, valueCall = true)
        }
    }

    /** Attached rules place their pinned source after any inferred input. */
    private fun List<String?>.withReceiver(binding: LogicNameBinding? = null): List<String?> = when {
        isEmpty() -> this
        binding?.instance != null -> this + "this"
        else -> listOf(null) + this
    }

    private fun logicalMemberCall(
        receiver: LogicArgument, member: String, levels: List<LevelAst>?, generics: List<LogicArgument>,
        args: List<LogicArgument>, scope: LogicScope, span: SourceSpan, expected: LymTerm?,
        using: List<RequireArgument> = emptyList(), labels: List<String?> = emptyList(),
    ): LymTerm {
        declaredReceiver(scope, member, span, { receiver.build?.invoke(null) }, { it }) { _, path ->
            if (path.derived != null) return logicalDerived(path, scope, span, expected, levels, generics, args,
                true, using, labels)
            rejectNamedArguments(labels, span)
            rejectUsing(using)
            if (!levels.isNullOrEmpty()) throw LogicDiagnostic(span, "record field '$member' has no explicit universe parameters")
            return withinCall {
                applyChecked(kernel, scope.context, logicalCallable(scope, path.term, span), generics + args)
            }
        }?.let { (value, method) ->
            rejectNamedArguments(labels, span)
            if (isGetter(method.name)) {
                rejectUsing(using)
                if (args.isEmpty()) throw LogicDiagnostic(span, "read computed property '$member' without parentheses")
                val getter = logicalRead(receiver.copy(build = { value }), member, scope, span, levels = levels, generics = generics)
                return applyChecked(kernel, scope.context, logicalCallable(scope, getter, span), args)
            }
            onLookup(member, span, listOf(method.name))
            val ownerArguments = List(method.ownerParameterCount) { LogicArgument(span, null) }
            val argument = receiver.copy(build = { type -> logicalView(scope, value, type, span) })
            return withinCall {
                namedApplication(method.name, member, levels, ownerArguments + generics, listOf(argument) + args,
                    scope, span, expected, valueCall = true, using = using)
            }
        }
        val candidates = receiverCandidates(member, args.size, property = false)
        observeLookup(member, span, candidates)
        val typedReceiver = if (candidates.size > 1) synthesize { receiver.build?.invoke(null) } else null
        val receiverOperand = if (typedReceiver == null) receiver else receiver.copy(build = { type ->
            logicalView(scope, typedReceiver, type, span)
        })
        return overload(member, span, candidates, fallback = { failure ->
            if (!levels.isNullOrEmpty() || generics.isNotEmpty() || using.isNotEmpty() || labels.isNotEmpty()) throw failure
            val callable = try {
                logicalRead(receiverOperand, member, scope, span)
            } catch (pending: LogicPendingDeclaration) {
                throw pending
            } catch (problem: LogicDiagnostic) {
                throw if (candidates.isEmpty() || problem is AmbiguousInheritance || problem is IncompleteInstanceSearch) problem else failure
            }
            applyChecked(kernel, scope.context, logicalCallable(scope, callable, span), args)
        }) {
            namedApplication(it, member, levels, generics, listOf(receiverOperand) + args, scope, span, expected,
                valueCall = true, using = using, labels = labels.withReceiver())
        }
    }

    /** Resolve declared members (including inherited ones) before extension overloads. */
    private inline fun <T : Any> declaredReceiver(
        scope: LogicScope, spelling: String, span: SourceSpan, build: () -> T?, term: (T) -> LymTerm,
        onRecord: (T, RecordPath) -> Nothing,
    ): Pair<T, PureNominalMember>? {
        val before = elaborationUsage()
        val receiver = try {
            build()
        } catch (problem: LogicDiagnostic) {
            if (problem is AmbiguousInheritance || problem is IncompleteInstanceSearch) throw problem
            null
        }
        if (receiver != null) {
            val value = term(receiver)
            val type = kernel.whnf(scope.context, kernel.infer(scope.context, value))
            val method = lookupPureNominalMember(scope, type, spelling, span)
            if (method != null) return receiver to method
            inheritance.member(scope, value, type, spelling, span)?.let { onRecord(receiver, it) }
        }
        restoreUsage(before)
        return null
    }

    private fun lookupPureNominalMember(scope: LogicScope, receiver: LymTerm, name: String, span: SourceSpan): PureNominalMember? {
        val owner = nominalTypeHead(kernel.whnf(scope.context, receiver))?.name ?: return null
        checkNominalCall(owner, name, span)
        return pureNominalMember(owner, name)
    }

    fun pureGetter(scope: LogicScope, receiver: LymTerm, field: Expr.Field): PureNominalMember? {
        if (!hasGetter(field.name)) return null
        return lookupPureNominalMember(scope, receiver, field.name, field.span)?.takeIf { isGetter(it.name) }
    }

    fun hasOrdinaryNominalMember(field: Expr.Field, receiver: LymTerm, scope: LogicScope): Boolean =
        lookupPureNominalMember(scope, receiver, field.name, field.span) != null

    private fun valueCallee(id: LName, spelling: String, where: SourceSpan): LName {
        if (id !in primaryConstructors) return id
        val family = kernel.environment.lookupInductive(id) ?: throw LogicPendingDeclaration(id, where)
        val constructor = family.constructors.singleOrNull()?.name
            ?: throw LogicDiagnostic(where, "'$spelling' has no unique checked primary constructor")
        val visible = constructor in visibleNames
        reads?.family(family.name)
        observeLookup(spelling, where, if (visible) listOf(constructor) else emptyList())
        if (!visible) throw LogicDiagnostic(where, "inaccessible constructor '$constructor'")
        return constructor
    }

    private fun canAccessConstructor(name: LName): Boolean = name in visibleNames || name in implicitCoreReferences

    private fun resolveConstructor(family: LInductiveClass, spelling: String, where: SourceSpan): LName {
        // A short case name is resolved against the selected family before
        // ordinary lexical lookup. The family can change even after a failed try.
        reads?.family(family.name)
        val contextual = when (spelling) {
            "unit" -> unitConstructor
            "true" -> trueConstructor
            "false" -> falseConstructor
            else -> family.constructors.singleOrNull { it.name.value.substringAfterLast('.') == spelling }
                ?.name?.takeIf(::canAccessConstructor)
        }
        if (contextual == null) return valueCallee(resolve(spelling, where), spelling, where)
        observeLookup(spelling, where, listOf(contextual))
        return contextual
    }

    private fun recursiveCall(
        scope: LogicScope, self: TotalDefinition, arity: Int, generics: List<LogicArgument>, levels: List<LevelAst>?, where: SourceSpan,
    ): RecursiveTarget {
        val recursion = self.wellFounded ?: scope.recursion?.takeIf { it.target == self.name }
            ?: throw LogicDiagnostic(where, "total function '${self.name}' requires a termination proof for its recursive reference")
        if (generics.size > recursion.genericParameterCount || arity != recursion.arity) {
            throw LogicDiagnostic(where, "${recursion.kind} recursive call requires the same type arguments and all value arguments")
        }
        if (recursion is WellFoundedCall && generics.isNotEmpty()) recursion.staticArguments(kernel, scope, generics, where)
        // The body and postcondition may still contribute declaration universes.
        if (levels != null) recursiveUniverses.add(RecursiveUniverses(levels.map { levelTerm(it, recordUse = false) }, where))
        return recursion
    }

    // The type parser keeps dotted names together. A declared name wins over a
    // projection, just as in expressions. Record missing longer names for replay.
    private fun globalReceiver(head: LexicalCallHead, scope: LogicScope, where: SourceSpan): Pair<String, LymTerm>? {
        if (head.isQualified) return null
        var prefix = head.spelling
        while ('.' in prefix) {
            reads?.lookup(BindingQuery.Direct(prefix), emptyList())
            prefix = prefix.substringBeforeLast('.')
            val candidate = lexicalCallHead(prefix, scope, where)
            if (!candidate.isQualified) continue
            val type = candidate.directTarget()?.let { kernel.environment.lookup(it)?.type }
            if (type != null && kernel.isTypeBinding(CoreContext.empty, type)) return null
            val value = namedCall(candidate, 0, where) {
                namedApplication(it, prefix, null, emptyList(), emptyList(), scope, where, null, false, emptyList(), emptyList())
            }
            return prefix to value
        }
        return null
    }

    private fun application(
        name: String, levels: List<LevelAst>?, generics: List<LogicArgument>, operands: List<LogicArgument>,
        scope: LogicScope, where: SourceSpan, expected: LymTerm? = null, valueCall: Boolean = false,
        using: List<RequireArgument> = emptyList(), labels: List<String?> = emptyList(),
    ): LymTerm {
        val first = name.substringBefore('.')
        val local = if (scope.heapValue(first) != null || scope.heapFact(first) != null) {
            scope.heapObservation?.resolve(HeapObservationSyntax.Expression(Expr.Name(first, where)), scope, null)
                ?: throw LogicDiagnostic(where, "ghost heap binding '$first' needs its checked proof point")
        } else scope.local(first) ?: inheritance.implicitMember(scope, first, where)?.let { path ->
            if (path.derived == null) path.term
            else if (name == first) return logicalDerived(path, scope, where, expected, levels, generics, operands,
                valueCall, using, labels)
            else logicalDerived(path, scope, where, null, null, emptyList(), emptyList(), false)
        }
        if (local != null && name == first) {
            rejectNamedArguments(labels, where)
            if (!valueCall) rejectUsing(using)
            if (!levels.isNullOrEmpty()) throw LogicDiagnostic(where, "local '$first' has no universe parameters")
            return withinCall {
                val groups = scope.localGroups(first)
                val callable = if (valueCall && operands.isNotEmpty()) logicalCallable(scope, local, where, groups) else local
                val proofs = if (valueCall) returnedRequirements(callable, scope, operands.size, where,
                    groups, using) else emptyList()
                applyChecked(kernel, scope.context, callable, generics + operands + proofs)
            }
        }
        val (prefix, root) = if (local != null) first to local else {
            val head = lexicalCallHead(name, scope, where)
            globalReceiver(head, scope, where) ?: return namedCall(head, operands.size, where) {
                namedApplication(it, name, levels, generics, operands, scope, where, expected, valueCall, using, labels)
            }
        }
        if (!valueCall) rejectNamedArguments(labels, where)
        val fields = name.substring(prefix.length + 1).split('.')
        val target = fields.dropLast(1).fold(root) { term, field ->
            logicalRead(LogicArgument(where) { term }, field, scope, where)
        }
        val receiver = LogicArgument(where) { target }
        return if (valueCall) logicalMemberCall(receiver, fields.last(), levels, generics, operands, scope, where, expected, using, labels)
        else withinCall {
            applyChecked(kernel, scope.context, logicalRead(receiver, fields.last(), scope, where, expected, levels, generics), operands)
        }
    }

    private fun namedApplication(
        resolved: LName, name: String, levels: List<LevelAst>?, generics: List<LogicArgument>, operands: List<LogicArgument>,
        scope: LogicScope, where: SourceSpan, expected: LymTerm?, valueCall: Boolean,
        using: List<RequireArgument> = emptyList(), labels: List<String?> = emptyList(),
        postcondition: Boolean = false, operatorProjection: CallableSignature? = null,
    ): LymTerm {
        if (resolved in virtualMembers) rejectVirtualCall(resolved, where)
        val trial = takeCallTrial(resolved)
        val global = checkedAccessor(resolved)?.accessor ?: if (valueCall) valueCallee(resolved, name, where) else resolved
        val self = totalDefinition
        if (!postcondition && global == self?.name) {
            rejectNamedArguments(labels, where)
            val requirements = requirementArguments(name, self.requirements, using, scope, where)
            val recursion = recursiveCall(scope, self, operands.size + requirements.size, generics, levels, where)
            if (recursion is WellFoundedCall) {
                val call = recursion.reference(scope, kernel, where, ::caseOperand)
                val edge = recursion.edge(this, scope, where) { operands[it].span }
                return applyChecked(kernel, scope.context, call.term, operands + requirements + edge)
            }
            check(recursion is StructuralCall)
            if (recursion.subjectOperand !in operands.indices) {
                throw LogicDiagnostic(where, "structural recursion requires a smaller value argument")
            }
            val smaller = operands[recursion.subjectOperand]
            val descent = recursion.descent(kernel, scope, smaller.build?.invoke(null), generics, smaller.span)
            val others = operands.filterIndexed { index, _ -> index != recursion.subjectOperand }
            return applyChecked(kernel, scope.context, descent.result(), others + requirements)
        }
        val family = provisional[global]
        if (!postcondition && family != null) {
            rejectNamedArguments(labels, where)
            rejectUsing(using)
            val ref = if (levels == null) family else LymTerm.Const(global, levels.map(::levelTerm))
            return applyChecked(kernel, scope.context, ref, generics + operands)
        }
        val callable = operatorProjection ?: checkedCallable(global)
        val linked = if (callable?.phase == CallPhase.EFFECTFUL) {
            if (postcondition || expected?.let { nominalTypeHead(kernel.whnf(scope.context, it))?.name } !=
                LName("lym.program.linking.LinkedComputation")) {
                throw LogicDiagnostic(where, "effectful function '$name' needs a checked computation call")
            }
            linkedEntry(global) ?: throw LogicDiagnostic(where, "no checked linked computation is published for '$name'")
        } else null
        val source = kernel.environment.lookup(linked?.name ?: global) ?: run {
            if (ruleGroup(global) != null) {
                throw LogicDiagnostic(where, "rule group '$name' is not a term; use @solve or pass it to a tactic")
            }
            throw LogicPendingDeclaration(global, where)
        }
        val decl = if (postcondition) {
            val certificate = purePostcondition(global)
                ?: throw LogicDiagnostic(where, "'$global' has no checked success postcondition")
            checkNotNull(kernel.environment.lookup(certificate))
        } else source
        val guarded = linked == null && hasParameterGroups(global) && callable?.requirements?.any { it.runtime != null } == true
        if (guarded && valueCall) checkGroup(name, parameterGroups.getValue(global), operands.size, where)
        val signature = callable?.takeIf {
            !guarded && (linked != null || postcondition || it.requirements.isNotEmpty() || (valueCall && it.contextParameters.isNotEmpty()))
        }
        val count = signature?.genericParameterCount ?: implicitParameters[global] ?: implicitParameters[resolved] ?: 0
        var inputGroups: FunctionGrouping.Inputs? = null
        fun context(slot: Int) = contextArgument({ scope }, where, trial, slot in signature?.ghostParameters.orEmpty(),
            { inputGroups }, slot - count)
        fun solve(prefix: List<LogicArgument>, remaining: List<LogicArgument> = emptyList()): LymTerm {
            if (valueCall && !postcondition) {
                inputGroups = resolvedInputs(global, signature?.contextParameters.orEmpty(),
                    generics.map { (it.source as? Expr.TypeOperand)?.type }, scope,
                    primary = resolved in primaryConstructors) { prefix.drop(count).map { it.source } }
            }
            val requirements = signature?.requirements.orEmpty()
            fun premises() = requirementArguments(name, requirements, using, scope, where)
            val universeArguments = levels?.map(::levelTerm)
            val observedFields = linked?.observedFields ?: signature?.observedFields.orEmpty()
            if (observedFields.isNotEmpty()) {
                val checked = LogicApplication(kernel, universeParams, scope.context, decl, universeArguments, prefix, where)
                    .resolvePrefix(expected.takeIf { remaining.isEmpty() }, deferredBinders = observedFields.size + requirements.size)
                fun finish(): LymTerm {
                    val observations = observedFields.map { path ->
                        val field = path.field
                        LogicArgument(where) {
                            scope.entryField(checked.arguments[count + path.parameter], field)
                                ?: throw LogicDiagnostic(where, "cannot prove requires $name: no current observation of '${field.spelling}'")
                        }
                    }
                    val rest = observations + premises() + remaining
                    return applyChecked(kernel, scope.context, checked.term(), rest).also { conditionApplications?.put(it, prefix + rest) }
                }
                if (trial != null) throw SelectedCallContinuation { finish() }
                return finish()
            }
            if (trial != null && (requirements.isNotEmpty() || using.isNotEmpty())) {
                val checked = LogicApplication(kernel, universeParams, scope.context, decl, universeArguments, prefix, where)
                    .resolvePrefix(expected.takeIf { remaining.isEmpty() }, deferredBinders = requirements.size)
                throw SelectedCallContinuation {
                    val actual = premises() + remaining
                    applyChecked(kernel, scope.context, checked.term(), actual).also {
                        conditionApplications?.put(it, prefix + actual)
                    }
                }
            }
            val arguments = prefix + premises() + remaining
            return LogicApplication(kernel, universeParams, scope.context, decl, universeArguments, arguments, where, fieldConflict).solve(expected).also {
                conditionApplications?.put(it, arguments)
            }
        }
        if (labels.isNotEmpty()) {
            val record = if (valueCall) constructorFamily(decl) as? LRecordClass else null
            if (record != null) {
                if (generics.size > count) throw LogicDiagnostic(where, "wrong number of type arguments for '$name'")
                val fields = recordArguments(record, labels, operands.map { it.span }, where).byField.map(operands::get)
                return solve(generics + List(count - generics.size) { LogicArgument(where, null) } + fields)
            }
            val contexts = signature?.contextParameters.orEmpty().toSet()
            val arguments = bindNamedArguments(decl, sourceBindings[global]?.parameterNames, count, generics, operands, labels, where,
                contexts, ::context)
            return solve(arguments)
        }
        val directCount = signature?.let { it.authoredParameterCount - count } ?: operands.size
        val plan = signature?.takeIf { valueCall }?.let { contextArgumentPlan(it, operands.size, where) }
        val supplied = plan?.mapIndexed { index, position ->
            position?.let(operands::get) ?: context(count + index)
        } ?: operands
        if (valueCall && !postcondition) parameterGroups[global]?.let { checkGroup(name, it, supplied.size, where) }
        if (signature != null && (!valueCall || generics.size > count || supplied.size < directCount)) {
            throw LogicDiagnostic(where, "'$name' needs a fully applied call to establish its preconditions")
        }
        val missing = List((count - generics.size).coerceAtLeast(0)) { LogicArgument(where, null) }
        return solve(generics + missing + supplied.take(directCount), supplied.drop(directCount))
    }

    private fun rejectUsing(using: List<RequireArgument>) {
        using.firstOrNull()?.let { throw LogicDiagnostic(it.proof.span, "using needs a named function with preconditions") }
    }

    private fun rejectNamedArguments(labels: List<String?>, span: SourceSpan) {
        if (labels.isNotEmpty()) throw LogicDiagnostic(span, "named arguments require a directly named checked declaration")
    }

    private fun constructorFamily(declaration: LDeclaration, type: LymTerm = declaration.type): LInductiveClass? {
        var result = type
        while (result is LymTerm.Pi) result = result.codomain
        return head(result)?.let { kernel.environment.lookupInductive(it.name) }
            ?.takeIf { family -> family.constructors.any { it.name == declaration.name } }
    }

    private class RecordArguments(val writtenSlots: List<Int>, val byField: List<Int>)

    /** A visible record constructor binds its checked fields, independently of projection imports. */
    private fun recordArguments(
        record: LRecordClass, labels: List<String?>, spans: List<SourceSpan>, span: SourceSpan,
    ): RecordArguments {
        val slots = bindAuthoredArgumentSlots(record.constructorName, record.fieldNames, 0, labels.zip(spans))
        val byField = MutableList(record.fieldCount) { -1 }
        slots.forEachIndexed { index, slot -> byField[slot] = index }
        val missing = byField.indexOf(-1)
        if (missing >= 0) {
            throw LogicDiagnostic(span, "missing argument '${record.fieldNames[missing]}' for '${record.constructorName}'")
        }
        return RecordArguments(slots, byField)
    }

    fun bindRequirements(
        declaration: FunDecl,
        parameters: LogicScope,
        runtimeFailure: ((Requires, LogicScope) -> RuntimeRequirementFailure)? = null,
        entryObservationCount: Int = 0,
    ): BoundCallRequirements = bindRequirements(declaration.contracts.filterIsInstance<Requires>(), parameters,
        declaration.params.size, declaration.isGhost, runtimeFailure, entryObservationCount)

    internal fun bindRequirements(
        clauses: List<Requires>, parameters: LogicScope, parameterCount: Int, ghost: Boolean,
        runtimeFailure: ((Requires, LogicScope) -> RuntimeRequirementFailure)? = null,
        entryObservationCount: Int = 0,
        recordDecision: ((LogicScope, LymTerm, LymTerm, RuntimeRequirement) -> Unit)? = null,
    ): BoundCallRequirements {
        val firstObservation = parameters.bindings.size - entryObservationCount
        val observations = firstObservation until parameters.bindings.size
        val firstValueParameter = firstObservation - parameterCount
        var scope = parameters
        val requirements = clauses.map { clause ->
            val isStatic = ghost || clause.isStatic
            if (clause.error != null && isStatic) {
                throw LogicDiagnostic(clause.span, "a static precondition cannot declare a runtime failure")
            }
            val needsRuntime = !isStatic && clause.span.permitsLanguageExceptions
            val failure = runtimeFailure?.takeIf { needsRuntime }
            if (failure == null && (clause.error != null || needsRuntime)) {
                throw LogicDiagnostic(clause.span, "this program fragment requires static precondition evidence at each call")
            }
            val proofName = clause.proofName
            if (proofName != null && scope.local(proofName) != null) {
                throw LogicDiagnostic(clause.span, "precondition proof '$proofName' shadows a parameter")
            }
            val authored = proposition(clause.expr, scope)
            kernel.checkTerm(scope.context, authored, prop())
            // The state protocol may capture a receiver or exception solely in its
            // exit clauses. Keep such captures out of the callback argument packet.
            val premise = if (clause.projectedEntry) kernel.whnf(scope.context, authored) else authored
            val runtime = failure?.let {
                bindRuntimeRequirement(clause, scope, premise, firstValueParameter, observations, it, recordDecision)
            }
            val checked = ScopedCallRequirement(CallRequirement(proofName, isStatic, runtime), premise, scope.bindings.size)
            scope = scope.extend(proofName, premise).withFact(bound(0))
            checked
        }
        return BoundCallRequirements(scope.copy(heapObservation = null), requirements)
    }

    private fun bindRuntimeRequirement(
        clause: Requires, scope: LogicScope, premise: LymTerm, firstValueParameter: Int, observations: IntRange,
        failure: (Requires, LogicScope) -> RuntimeRequirementFailure,
        recordDecision: ((LogicScope, LymTerm, LymTerm, RuntimeRequirement) -> Unit)?,
    ): RuntimeRequirement {
        val decision = defaultDecision(premise, decisionType(premise), scope, clause.expr.span)
        // Selecting an input from a fragment's logical argument group can leave
        // projections of a freshly constructed pair in the decision operands.
        // Reduce those selections, then check the actual runtime sources as usual.
        val call = if (!clause.projectedEntry) decision.call else {
            val actuals = decision.call.arguments.mapIndexed { index, value ->
                if (index < decision.genericCount || value !is LymTerm.App ||
                    runtimeRequirementLiteral(value, kernel.environment) != null) value
                else kernel.whnf(scope.context, value).takeIf {
                    it is LymTerm.BVar || runtimeRequirementLiteral(it, kernel.environment) != null
                } ?: value
            }
            decision.call.copy(arguments = actuals).also {
                kernel.checkTerm(scope.context, it.term(), decisionType(premise))
            }
        }
        fun isRuntimeOperand(position: Int): Boolean = position in firstValueParameter..scope.bindings.lastIndex &&
            !scope.isGhostBinding(position) &&
            !kernel.isTypeBinding(scope.context, kernel.infer(scope.context, bound(scope.bindings.lastIndex - position)))
        fun decisionArgument(argument: LymTerm): RuntimeDecisionArgument {
            if (runtimeRequirementLiteral(argument, kernel.environment) != null) return RuntimeDecisionArgument.Literal(argument)
            fun unsupported(): Nothing = throw LogicDiagnostic(clause.span,
                "runtime precondition decision '${call.callee.name}' needs a literal, a parameter or a checked entry observation")
            val projections = mutableListOf<LName>()
            var receiver = argument
            while (receiver !is LymTerm.BVar) {
                val (head, operands) = familyApplication(receiver)
                val accessor = head?.name ?: unsupported()
                val target = operands.lastOrNull() ?: unsupported()
                val checked = runtimeDecisionProjection(scope.context, accessor, target) ?: unsupported()
                if (checked.field.projection !in visibleNames || checked.term != receiver) unsupported()
                projections += accessor
                receiver = target
            }
            val position = scope.bindings.lastIndex - receiver.index
            if (position in observations) return RuntimeDecisionArgument.Observation(position - observations.first, projections.reversed())
            if (!isRuntimeOperand(position)) unsupported()
            return RuntimeDecisionArgument.Parameter(position, projections.reversed())
        }
        val operands = call.arguments.drop(decision.genericCount).map(::decisionArgument)
        val failureBinding = failure(clause, scope)
        for (argument in failureBinding.arguments) {
            if (argument is RuntimeRequirementArgument.Parameter && !isRuntimeOperand(argument.position)) {
                throw LogicDiagnostic(clause.error?.span ?: clause.span,
                    "runtime precondition failure needs direct value or proof parameters")
            }
        }
        return RuntimeRequirement(call.callee.name.value, operands, failureBinding,
            decisionUniverses = call.callee.levels, decisionStaticArguments = call.arguments.take(decision.genericCount)).also {
            recordDecision?.invoke(scope, premise, call.term(), it)
        }
    }

    /** Each domain is open over the authored arguments, entry observations, and preceding proofs. */
    fun <T> establishCallRequirements(
        callee: RuntimeGuardCallee, requirements: List<CallRequirement>, domains: List<LymTerm>, arguments: List<PureValue>,
        call: Expr.Call, scope: () -> LogicScope,
        guard: ProgramGuardEvaluation<T>?, observations: CallEntryObservationEvaluation? = null,
        finish: (arguments: List<PureValue>, guarded: Boolean) -> T,
    ): T = establishCallRequirements(callee, requirements, domains, arguments,
        requirementProofPositions(requirements, call.using), call.span, scope, guard, observations = observations,
        refining = call.isCallbackRefinement, finish = finish)

    private fun <T> establishCallRequirements(
        callee: RuntimeGuardCallee, requirements: List<CallRequirement>, domains: List<LymTerm>, arguments: List<PureValue>,
        explicit: Map<Int, Expr>, span: SourceSpan, scope: () -> LogicScope,
        guard: ProgramGuardEvaluation<T>?, universeSubstitution: Map<Int, CoreLevel> = emptyMap(),
        observations: CallEntryObservationEvaluation? = null,
        refining: Boolean = false,
        finish: (arguments: List<PureValue>, guarded: Boolean) -> T,
    ): T {
        check(requirements.size == domains.size) { "a checked call needs one domain per precondition" }
        val permitsRuntimeGuard = !refining && span.permitsLanguageExceptions
        fun rejectImplicitGuard(requirement: CallRequirement, index: Int) {
            if (refining && !requirement.isStatic) {
                throw LogicDiagnostic(span, "callback refinement cannot establish precondition " +
                    "${requirement.displayName(index)} of '${callee.name}' from the public entry; " +
                    "use an explicit lambda to run the check")
            }
        }
        // The guard protocol reads its packet in declaration order. Reuse an
        // erased packet only if all premises hold, so a failed attempt never
        // feeds a ghost operand to a run-time decision or duplicates a read.
        val dynamicPacket = observations != null && permitsRuntimeGuard && guard != null && requirements.any { it.runtime != null }
        if (observations != null && dynamicPacket) {
            val local = scope()
            fun provedPacket(): List<PureValue>? {
                val packet = arguments.toMutableList()
                for (index in 0 until observations.count) {
                    val value = observations.current(index) ?: return null
                    packet.add(PureValue(SirValue.Ghost(value), value))
                }
                for ((index, domain) in domains.withIndex()) {
                    val goal = domain.instantiateArguments(packet.map(PureValue::term))
                    val proof = requirementProof(explicit[index], local, goal) ?: return null
                    if (index !in explicit) kernel.checkTerm(local.context, proof, goal)
                    packet.add(PureValue(SirValue.Proof(proof), proof))
                }
                return packet
            }
            provedPacket()?.let { return finish(it, false) }
        }
        val initialDepth = scope().bindings.size
        data class ReachedObservation(val value: PureValue, val depth: Int)
        val firstObservation = arguments.size
        val firstProof = firstObservation + (observations?.count ?: 0)
        fun workerArguments(
            actuals: List<PureValue>, reached: Map<Int, ReachedObservation>, depth: Int,
        ): List<PureValue> = if (observations == null) actuals else object : AbstractList<PureValue>() {
            override val size = actuals.size + observations.count
            override fun get(index: Int): PureValue = when {
                index < firstObservation -> actuals[index]
                index < firstProof -> reached.getValue(index - firstObservation).let { value ->
                    value.value.weakenOperand(depth - value.depth)
                }
                else -> actuals[index - observations.count]
            }
        }

        fun establish(index: Int, actuals: List<PureValue>, observed: Map<Int, ReachedObservation>, guarded: Boolean): T {
            val before = scope().bindings.size
            if (index == requirements.size) {
                check(observed.size == (observations?.count ?: 0)) { "a checked call needs its full entry observation packet" }
                return finish(workerArguments(actuals, observed, before), guarded)
            }
            val requirement = requirements[index]
            val written = explicit[index]
            val site = RuntimeGuardSite(callee, index)
            val needed = observations?.positionsForRequirement?.invoke(index).orEmpty().filterNot(observed::containsKey)
            val current = if (needed.isEmpty() || dynamicPacket) observed else buildMap {
                putAll(observed)
                for (position in needed) {
                    val actual = checkNotNull(observations).current(position) ?: continue
                    put(position, ReachedObservation(PureValue(SirValue.Ghost(actual), actual), before))
                }
            }
            val missing = needed.filterNot(current::containsKey)
            if (missing.isNotEmpty() && (written != null || requirement.runtime == null || guard == null || !permitsRuntimeGuard)) {
                rejectImplicitGuard(requirement, index)
                throw LogicDiagnostic(written?.span ?: span,
                    "precondition ${requirement.displayName(index)} of '${callee.name}' needs evidence about the current entry heap")
            }
            val reached = if (missing.isEmpty()) current else buildMap {
                putAll(current)
                for (position in missing.sorted()) {
                    val value = checkNotNull(observations).read(site, position)
                    put(position, ReachedObservation(value, scope().bindings.size))
                }
            }
            val local = scope()
            val scopeExtension = local.bindings.size - initialDepth
            val preceding = actuals.weakenOperands(local.bindings.size - before)
            val worker = workerArguments(preceding, reached, local.bindings.size)
            val actualTerms = if (observations == null) worker.map(PureValue::term) else object : AbstractList<LymTerm>() {
                override val size = worker.size
                override fun get(index: Int): LymTerm = worker[index].term
            }
            val domain = domains[index].weaken(scopeExtension, under = actualTerms.size)
            val premise = domain.instantiateArguments(actualTerms)
            val proof = if (missing.isEmpty()) requirementProof(written, local, premise) else null
            if (proof != null) {
                if (written == null) kernel.checkTerm(local.context, proof, premise)
                return establish(index + 1, preceding + PureValue(SirValue.Proof(proof), proof), reached, guarded)
            }
            val runtime = requirement.runtime
            if (runtime == null || guard == null || !permitsRuntimeGuard) {
                rejectImplicitGuard(requirement, index)
                missingRequirement(callee.name.value, requirement, index, span, permitsRuntimeGuard)
            }
            val binding = runtime.atUniverses(universeSubstitution)
            val decisionHead = binding.decisionHead
            val staticArguments = binding.staticArgumentsAt(actualTerms, scopeExtension)
            fun project(argument: PureValue, accessors: List<LName>): PureValue {
                var current = argument.weakenOperand(scope().bindings.size - local.bindings.size)
                for (accessor in accessors) {
                    val projection = runtimeDecisionProjection(scope().context, accessor, current.term)
                        ?: throw LogicDiagnostic(span, "runtime precondition needs its checked record accessor '$accessor'")
                    val operand = SirValue.Projection(projection.field, projection.universes, projection.parameters, current.sir)
                    current = guard.retain(PureValue(operand, projection.term), projection.type, span)
                }
                return current
            }
            val evaluated = binding.decisionArguments.map { argument ->
                val value = when (argument) {
                    is RuntimeDecisionArgument.Literal -> PureValue(
                        checkNotNull(runtimeRequirementLiteral(argument.term, kernel.environment)), argument.term)
                    is RuntimeDecisionArgument.Observation -> {
                        if (observations == null) {
                            throw LogicDiagnostic(span, "call to '${callee.name}' needs checked entry heap observations")
                        }
                        project(worker[firstObservation + argument.position], argument.projections)
                    }
                    is RuntimeDecisionArgument.Parameter -> project(worker[argument.position], argument.projections)
                }
                value to scope().bindings.size
            }
            val entered = scope()
            val projected = entered.bindings.size - local.bindings.size
            val decisionOperands = evaluated.map { (value, depth) -> value.weakenOperand(entered.bindings.size - depth) }
            val decisionStatics = staticArguments.map { it.weaken(projected) }
            val decisionTerm = (decisionStatics + decisionOperands.map(PureValue::term))
                .fold(decisionHead as LymTerm, LymTerm::App)
            val decisionPremise = premise.weaken(projected)
            kernel.checkTerm(entered.context, decisionTerm, decisionType(decisionPremise))
            val decision = PureValue(SirValue.Call(decisionHead.name, decisionHead.levels, decisionStatics,
                decisionOperands.map(PureValue::sir)), decisionTerm)
            val guardedActuals = preceding.weakenOperands(projected)
            val failureArguments = workerArguments(guardedActuals, reached, entered.bindings.size)
            return guard.select(ProgramRuntimeGuard(decision, binding.failure, failureArguments, span, site)) { witness ->
                val child = scope()
                val added = child.bindings.size - entered.bindings.size
                kernel.checkTerm(child.context, witness, decisionPremise.weaken(added))
                val accepted = guardedActuals.weakenOperands(added)
                establish(index + 1, accepted + PureValue(SirValue.Proof(witness), witness), reached, guarded = true)
            }
        }
        return establish(0, arguments, emptyMap(), guarded = false)
    }

    fun callbackResultProjection(packet: EffectValueRefinement, span: SourceSpan): ResolvedProjection {
        val key = EffectValueRefinement.family.child("value")
        return ResolvedProjection(checkedAccessor(key) ?: throw LogicPendingDeclaration(key, span),
            packet.constructor.levels, listOf(packet.data, packet.predicate))
    }

    fun effectArgumentAccessor(projection: LName, span: SourceSpan): LName =
        checkedAccessor(projection)?.accessor
            ?: throw LogicDiagnostic(span, "effectful call needs the checked '$projection' projection")

    private fun requirementArguments(
        function: String,
        requirements: List<CallRequirement>,
        using: List<RequireArgument>,
        scope: LogicScope,
        span: SourceSpan,
        permitsRuntimeGuard: Boolean = false,
        scopeOf: () -> LogicScope = { scope },
    ): List<LogicArgument> {
        val proofsByPosition = requirementProofPositions(requirements, using)
        return requirements.mapIndexed { position, requirement ->
            val explicit = proofsByPosition[position]
            LogicArgument(explicit?.span ?: span) { goal ->
                if (goal == null && explicit == null) {
                    throw LogicUnsolved(span, "unresolved precondition ${requirement.displayName(position)} of '$function'")
                }
                requirementProof(explicit, scopeOf(), goal)
                    ?: missingRequirement(function, requirement, position, span, permitsRuntimeGuard)
            }
        }
    }

    private fun requirementProofPositions(requirements: List<CallRequirement>, using: List<RequireArgument>): Map<Int, Expr> {
        if (requirements.isEmpty()) {
            rejectUsing(using)
            return emptyMap()
        }
        val proofsByPosition = mutableMapOf<Int, Expr>()
        for ((name, proof) in using) {
            val position = if (name == null) {
                if (requirements.size != 1 || using.size != 1) {
                    throw LogicDiagnostic(proof.span, "unnamed using requires exactly one precondition")
                }
                0
            } else requirements.indexOfFirst { it.name == name }.takeIf { it >= 0 }
                ?: throw LogicDiagnostic(proof.span, "unknown precondition '$name' in using")
            if (proofsByPosition.putIfAbsent(position, proof) != null) {
                throw LogicDiagnostic(proof.span, "duplicate using proof for precondition ${position + 1}")
            }
        }
        return proofsByPosition
    }

    private fun requirementProof(explicit: Expr?, scope: LogicScope, goal: LymTerm?): LymTerm? {
        if (explicit == null) return goal?.let { implicitEvidence(scope, it) }
        val proof = expr(explicit, scope, goal)
        if (goal != null) {
            try {
                kernel.checkTerm(scope.context, proof, goal)
            } catch (failure: CoreKernelException) {
                throw LogicDiagnostic(explicit.span, "invalid using proof: ${failure.message}")
            }
        }
        return proof
    }

    fun implicitEvidence(scope: LogicScope, goal: LymTerm): LymTerm? = proofs.assumption(scope, goal) ?: canonicalEvidence(scope, goal)

    fun decreaseEvidence(scope: LogicScope, goal: LymTerm): LymTerm? {
        implicitEvidence(scope, goal)?.let { return it }
        val (head, arguments) = familyApplication(goal)
        if (head?.name != EffectLoopOperands.less || arguments.size != 2) return null
        return naturalReflexivity(scope, goal, arguments.first())
    }

    fun naturalReflexivity(scope: LogicScope, goal: LymTerm, value: LymTerm): LymTerm? {
        val reflexive = EffectRecursionOrder.Relation.AT_MOST.goal(value, value)
        if (!kernel.isDefEq(scope.context, prop(), goal, reflexive)) return null
        return LymTerm.App(LymTerm.Const(EffectRecursionOrder.reflexive), value)
    }

    private fun CallRequirement.displayName(position: Int): String = name?.let { "'$it'" } ?: "#${position + 1}"

    private fun missingRequirement(
        function: String, requirement: CallRequirement, position: Int, span: SourceSpan, permitsRuntimeGuard: Boolean,
    ): Nothing {
        val name = requirement.displayName(position)
        val message = if (permitsRuntimeGuard && !requirement.isStatic) {
            "runtime check for precondition $name of '$function' is not available in this program fragment"
        } else "missing static evidence for precondition $name of '$function'"
        throw LogicDiagnostic(span, message)
    }

    /** Compose checked result equalities in evaluation order. No application is evaluated for proof search. */
    fun returnEvidence(scope: LogicScope, result: PureValue, goal: LymTerm): LymTerm? {
        implicitEvidence(scope, goal)?.let { return it }
        val context = scope.context
        val known = result.postconditionProof?.let { kernel.resultFacts(scope, it) }.orEmpty()
        fun solve(claim: LymTerm, outer: Boolean): LymTerm? {
            if (!outer) implicitEvidence(scope, claim)?.let { return it }
            for (fact in known) {
                val actual = kernel.infer(context, fact)
                if (kernel.isTypeDefEq(context, actual, claim)) return fact
                returnEquality(scope, result, claim, actual, fact)?.let { return it }
            }
            val parts = ContractConjunction.parts(if (outer) kernel.whnf(context, claim) else claim)
            if (parts.isEmpty()) return null
            return ContractConjunction(parts).introduce(parts.map { solve(it, false) ?: return null })
        }
        return solve(goal, true)
    }

    private fun returnEquality(
        scope: LogicScope, result: PureValue, goal: LymTerm, actual: LymTerm, factProof: LymTerm,
    ): LymTerm? {
        val context = scope.context
        var proof = factProof
        val target = Equality.read(kernel.whnf(context, goal)) ?: return null
        val equality = Equality.read(kernel.whnf(context, actual)) ?: return null
        if (!kernel.isTypeDefEq(context, target.carrier, equality.carrier) ||
            !kernel.isDefEq(context, target.carrier, target.left, equality.left)) return null
        var right = equality.right
        for (fact in result.argumentFacts.asReversed().asSequence() + scope.localFacts()) {
            val link = Equality.read(kernel.whnf(context, kernel.infer(context, fact))) ?: continue
            if (!kernel.isTypeDefEq(context, target.carrier, link.carrier) ||
                !kernel.isDefEq(context, target.carrier, right, link.left)) continue
            val trans: LymTerm = LymTerm.Const(preludeName("lym.core.eqTrans"), listOf(target.level))
            proof = listOf(target.carrier, target.left, right, link.right, proof, fact).fold(trans, LymTerm::App)
            right = link.right
            if (kernel.isDefEq(context, target.carrier, right, target.right)) return proof
        }
        return null
    }

    private fun canonicalEvidence(scope: LogicScope, goal: LymTerm): LymTerm? {
        val reduced = kernel.whnf(scope.context, goal)
        val truth = LName("lym.core.True")
        if (reduced == LymTerm.Const(truth) && canAccessConstructor(truth.child("intro"))) {
            return LymTerm.Const(truth.child("intro"))
        }
        val equality = Equality.read(reduced) ?: return nominalLayoutEvidence(scope.context, reduced)
        if (!kernel.isDefEq(scope.context, equality.carrier, equality.left, equality.right)) return null
        return CorePrelude.eqRefl(equality.carrier, equality.left, equality.level)
    }

    private fun applyObservedMember(
        callee: HeapObservationSyntax, args: List<LogicArgument>, scope: LogicScope, span: SourceSpan, labels: List<String?>,
        using: List<RequireArgument> = emptyList(),
    ): LymTerm? {
        val observations = scope.heapObservation ?: return null
        if (callee.member() == null) return null
        val value = observations.resolve(callee, scope, null) ?: return null
        if (kernel.whnf(scope.context, kernel.infer(scope.context, value)) !is LymTerm.Pi) return null
        rejectNamedArguments(labels, span)
        if (using.isNotEmpty()) throw LogicDiagnostic(span, "logical observations take ordinary arguments")
        return withinCall { applyChecked(kernel, scope.context, value, args) }
    }

    private fun typeApplication(ast: TypeAst.App, scope: LogicScope, expected: LymTerm?): LymTerm {
        val args = ast.args.map { sourceType(it, scope) }
        if (ast.isValueApplication && ast.universeArgs == null && scope.heapObservation != null) {
            applyObservedMember(HeapObservationSyntax.TypeArgument(ast.callee), args, scope, ast.span, ast.argumentNames)?.let { return it }
        }
        // A named call solves its levels, type arguments, and first value argument group together.
        val genericPrefix = (ast.callee as? TypeAst.App)?.takeIf { ast.isValueApplication && !it.isValueApplication }
        val head = genericPrefix?.callee ?: ast.callee
        val levelPrefix = (head as? TypeAst.App)?.takeIf { it.universeArgs != null && it.args.isEmpty() }
        val callee = levelPrefix?.callee ?: head
        val levels = ast.universeArgs ?: genericPrefix?.universeArgs ?: levelPrefix?.universeArgs
        val generics = genericPrefix?.args?.map { sourceType(it, scope) } ?: if (ast.isValueApplication) emptyList() else args
        val operands = if (ast.isValueApplication) args else emptyList()
        return when {
            callee is TypeAst.Name -> application(callee.parts.joinToString("."), levels, generics, operands,
                scope, ast.span, expected, valueCall = ast.isValueApplication, labels = ast.argumentNames)
            callee is TypeAst.Field && ast.isValueApplication -> {
                val receiver = LogicArgument(callee.target.span) { typeTerm(callee.target, scope, it) }
                logicalMemberCall(receiver, callee.name, levels, generics, operands, scope, ast.span, expected, labels = ast.argumentNames)
            }
            else -> {
                rejectNamedArguments(ast.argumentNames, ast.span)
                if (ast.universeArgs != null) throw LogicDiagnostic(ast.span, "universe arguments require a named declaration")
                withinCall {
                    val function = typeTerm(ast.callee, scope)
                    val groups = if (ast.isValueApplication) remainingGroups(function, scope, scope.bindings.size) else null
                    val proofs = if (groups == null) emptyList()
                        else returnedRequirements(function, scope, args.size, ast.span, groups)
                    val callable = if (groups?.totalContract?.hasPostcondition == true)
                        logicalCallable(scope, function, ast.span, groups) else function
                    applyChecked(kernel, scope.context, callable, args + proofs)
                }
            }
        }
    }

    fun typeAnnotation(ast: TypeAst, scope: LogicScope): LymTerm = coerceType(rawTypeTerm(ast, scope, null), scope, ast.span)

    /** Initializers use an annotation as an expected type before the let binding is checked. */
    fun localTypeAnnotation(ast: TypeAst, scope: LogicScope): LymTerm {
        val type = typeAnnotation(ast, scope)
        val actual = kernel.infer(scope.context, type)
        if (kernel.whnf(scope.context, actual) !is LymTerm.Sort) {
            throw LogicDiagnostic(ast.span, "local annotation must be a type, found a value of ${actual.renderDiagnostic()}")
        }
        return type
    }

    fun typeTerm(ast: TypeAst, scope: LogicScope, expected: LymTerm? = null): LymTerm {
        val term = rawTypeTerm(ast, scope, expected)
        recordView(scope, term, expected, ast.span)?.let { return it.term }
        if (expected == null || scope.activatedCoercions(CoercionRole.TYPE).isEmpty()) return term
        val sort = kernel.whnf(scope.context, expected) as? LymTerm.Sort ?: return term
        return coerceType(term, scope, ast.span, sort)
    }

    private fun rawTypeTerm(ast: TypeAst, scope: LogicScope, expected: LymTerm?): LymTerm =
        scope.heapObservation?.resolve(HeapObservationSyntax.TypeArgument(ast), scope, expected) ?: ordinaryTypeTerm(ast, scope, expected)

    // Expose the operator tree to the same expected-type and overload rules as a term.
    // Keep typed leaves intact: they can contain dependent binders and explicit universe arguments.
    private fun TypeAst.operatorExpression(): Expr = when (this) {
        is TypeAst.Operator -> if (left == null) Expr.Unary(op, right.operatorExpression(), span, postfix)
            else Expr.Binary(left.operatorExpression(), op, right.operatorExpression(), span)
        is TypeAst.Equality -> Expr.Binary(left.operatorExpression(), "==", right.operatorExpression(), span)
        is TypeAst.Literal -> Expr.IntLiteral(value, span)
        is TypeAst.Hole -> Expr.Hole(span)
        else -> Expr.TypeOperand(this)
    }

    private fun ordinaryTypeTerm(ast: TypeAst, scope: LogicScope, expected: LymTerm?): LymTerm = when (ast) {
        is TypeAst.Sort -> {
            val u = ast.level?.let(::levelTerm) ?: level(0)
            when (ast.name) {
                SortName.TYPE -> type(u)
                SortName.SORT -> sort(u)
                SortName.PROP -> prop()
            }
        }
        is TypeAst.Name -> {
            when (ast.parts.singleOrNull()) {
                "unit" -> unit(ast.span)
                "true" -> LymTerm.Const(trueConstructor)
                "false" -> LymTerm.Const(falseConstructor)
                else -> application(ast.parts.joinToString("."), null, emptyList(), emptyList(), scope, ast.span, expected)
            }
        }
        is TypeAst.App -> typeApplication(ast, scope, expected)
        is TypeAst.Field -> logicalRead(LogicArgument(ast.target.span) { typeTerm(ast.target, scope, it) }, ast.name, scope, ast.span, expected)
        is TypeAst.Hole -> throw LogicUnsolved(ast.span, "unresolved type placeholder")
        is TypeAst.Pi -> {
            val domain = typeAnnotation(ast.domain, scope)
            val body = scope.extend(ast.paramName, domain,
                parameterGroups = totalParameterGroups(ast.domain, domain))
            val type = LymTerm.Pi(ast.paramName, domain, typeAnnotation(ast.codomain, body))
            if (ast.isGhost && !kernel.isTypeBinding(scope.context, domain) && !isProofType(scope, domain) &&
                !kernel.isTypeBinding(scope.context, type) && !isProofType(scope, type)) {
                throw LogicDiagnostic(ast.span, "data-valued ghost parameters in executable function types are not supported")
            }
            type
        }
        is TypeAst.Callable -> if (ast.isTotal) totalCallbackType(ast, scope, kernel) else effectCallableType(ast, scope)
        is TypeAst.Equality -> expr(ast.operatorExpression(), scope, expected ?: prop())
        is TypeAst.Operator -> {
            val hint = expected ?: prop().takeIf {
                !ast.postfix && (ast.op in logicalOperatorTokens || ast.op in orderOperators)
            }
            expr(ast.operatorExpression(), scope, hint)
        }
        is TypeAst.Literal -> integer(ast.value, ast.span, scope, expected).term
        is TypeAst.Lambda -> {
            val body = bind(scope, emptyList(), ast.params)
            body.bindings.drop(scope.bindings.size).foldRight(typeTerm(ast.body, body)) { p, term ->
                LymTerm.Lam(p.nameHint, p.type, term)
            }
        }
        else -> throw LogicDiagnostic(ast.span, "unsupported type in logical declaration")
    }

    private fun effectCallableType(ast: TypeAst.Callable, scope: LogicScope): LymTerm {
        if (ast.modifiers.any { it != FunModifier.TERMINATING } ||
            ast.params.any { it.isGhost || it.isContext }) {
            throw LogicDiagnostic(ast.span, "this effect callable type needs ordinary data parameters and supported guarantees")
        }
        if (kernel.environment.lookupInductive(closureHandle) == null) {
            throw LogicPendingDeclaration(closureHandle, ast.span)
        }
        val authored = bind(scope, emptyList(), ast.params)
        val parameters = authored.bindings.drop(scope.bindings.size)
        // Preserve the next packet under this result binder. A transparent callable
        // alias would otherwise hide the next application from the closure proof.
        val declared = typeAnnotation(ast.result, authored)
        val result = kernel.whnf(authored.context, declared).takeIf { head(it)?.name == closureHandle } ?: declared
        fun rank(context: CoreContext, type: LymTerm, span: SourceSpan): CoreLevel {
            val sort = kernel.whnf(context, kernel.infer(context, type)) as? LymTerm.Sort
                ?: throw LogicDiagnostic(span, "an effect callable parameter or result needs a supported payload type")
            return effectPayloadUniverse(sort.level)
        }
        var prefix = scope.context
        val ranks = parameters.mapIndexed { index, parameter ->
            if (kernel.isTypeBinding(prefix, parameter.type)) {
                throw LogicDiagnostic(ast.params[index].span, "an effect callable parameter needs a runtime value type")
            }
            rank(prefix, parameter.type, ast.params[index].span).also {
                prefix = prefix.extend(parameter.nameHint, parameter.type)
            }
        }
        val resultRank = rank(authored.context, result, ast.result.span)

        val entryPlan = planDeclarationHeapObservations(ast.requirements.map { it.expr }, authored,
            scope.bindings.size until authored.bindings.size, this, kernel, { at, receiver, member ->
                resolveNominalField(at.context, kernel.whnf(at.context, kernel.infer(at.context, receiver)), member, nominalField)
            }, SirHeapPhase.ENTRY)
        val decisions = ArrayDeque<LymTerm>()
        val checked = bindRequirements(ast.requirements, entryPlan.scope, parameters.size, ghost = false,
            runtimeFailure = { clause, prefix ->
                runtimeRequirementFailure(clause, prefix, this, kernel, nominalAllocation, exceptionClass)
            }, entryObservationCount = entryPlan.observations.size,
            recordDecision = { _, _, applied, _ -> decisions.addLast(applied) })
        val closed = entryPlan.closeEntryRequirements(checked, kernel)
        val entry = closed.requirements
        val observations = closed.observations
        // Rebase the decision and the proposition together after unused
        // observation binders have been removed from the entry telescope.
        val guards = mutableListOf<LymTerm>()
        var decisionScope = observations.fold(authored) { at, path -> at.extend(null, path.type, isGhost = true) }
        val requirements = entry.clauses.mapIndexed { index, clause ->
            clause.declaration.runtime?.let { runtime ->
                val decision = closed.compactDecision(decisions.removeFirst(), index)
                guards += callbackGuard(kernel, scope.bindings.size, decisionScope, clause.proposition, decision, runtime)
            }
            decisionScope = decisionScope.extend(clause.declaration.name, clause.proposition)
            EffectRequirement(clause.declaration.name, clause.proposition)
        }
        val evidenceCount = requirements.size + observations.size

        val bound = if (ast.noThrow) LymTerm.Const(CorePrelude.NOTHING) else {
            val errors = declaredExceptions(ast.throwsTypes, authored, exceptionClass).filter {
                exceptionClass(it) != ExceptionAncestry.RUNTIME_EXCEPTION
            }
            EffectCallbackType.errorBound(errors.filter { name -> exceptionLineage(name).drop(1).none { it in errors } })
        }
        if (ast.noThrow && ast.exceptional != null) {
            throw LogicDiagnostic(ast.exceptional.span, "#nothrow cannot declare #ensures throws")
        }
        val clauses = ast.ensures + listOfNotNull(ast.exceptional)
        val outcome = CallbackOutcome.forBound(bound, contracted = clauses.isNotEmpty())
        val reply = outcome?.packet(result, resultRank) ?: result
        val returned = result.weaken(evidenceCount)
        val observationsByClause = clauses.map { clause ->
            val exception = if (clause !is ExceptionalEnsures) null else {
                checkNotNull(outcome).errors.fold(EffectCallbackType.runtimeError) { prior, name ->
                    joinFailureCarriers(prior, LymTerm.Const(name), { exceptionLineage(it.name) }, clause.span)
                }
            }
            val exit = if (exception == null) entry.scope.extend("result", returned) else entry.scope.extend("error", exception)
            val plan = planDeclarationHeapObservations(listOf(clause.expr), exit, 0 until authored.bindings.size,
                this, kernel, { at, receiver, member ->
                    resolveNominalField(at.context, kernel.whnf(at.context, kernel.infer(at.context, receiver)), member, nominalField)
                }, SirHeapPhase.EXIT, exitBinding = exit.bindings.lastIndex, observeResult = outcome == null)
            val goal = proposition(clause.expr, plan.scope)
            kernel.checkTerm(plan.scope.context, goal, prop())
            val (observations, predicate) = plan.close(goal)
            val condition = outcome?.post(clause.span, predicate, observations.size, returned, resultRank, exception) { source, target ->
                nominalUpcast(entry.scope.context, source, target)
            } ?: predicate
            if (observations.isEmpty()) return@map false to condition
            val observed = observations.foldRightIndexed(LymTerm.App(LymTerm.Const(CallbackHeapContract.fact), condition) as LymTerm) {
                    index, item, tail ->
                val receiver = when (val origin = item.receiver) {
                    is SirHeapReceiver.Observed -> throw LogicDiagnostic(clause.span, "callback observations require direct receivers")
                    is SirHeapReceiver.Parameter -> exit.valueAt(origin.index)
                    SirHeapReceiver.Result -> bound(0)
                }
                val domain = kernel.infer(exit.context, receiver)
                val field = (item.projection as SirHeapProjection.Field).field
                CallbackHeapContract.observe(rank(exit.context, domain, clause.span), domain.weaken(index), receiver.weaken(index),
                    field, item.phase, plan.domain(item).weaken(index), tail)
            }
            true to observed
        }
        // Carry stable claims in the ordinary return type. A heap observation
        // stays in the exit law and never becomes timeless packet evidence.
        val stable = observationsByClause.filterNot { it.first }.map { it.second }
        val carried = if (ast.noThrow && resultRank == level(0) &&
            observationsByClause.none { (heap, clause) -> heap && clause.usesOuterBinder(0) }) {
            stableReply(result, evidenceCount, stable)
        } else null
        val packetScope = entry.scope.extend("result", (carried?.type ?: reply).weaken(evidenceCount))
        val posts = observationsByClause.foldRight(bound) { (heap, condition), rest ->
            when {
                heap -> CallbackHeapContract.withPost(rest, packetScope.pi(condition, scope.bindings.size))
                carried != null -> rest
                else -> EffectCallbackType.withPost(rest, packetScope.pi(condition, scope.bindings.size))
            }
        }
        val postIndex = if (carried == null) posts else LymTerm.App(LymTerm.Const(EffectCallbackType.certified), posts)
        val guarded = guards.foldRight(postIndex) { guard, rest ->
            LymTerm.App(LymTerm.App(LymTerm.Const(CallbackGuards.family), rest), guard)
        }
        val contract = CallbackGuards.withInputs(guarded, observations)
        val terminating = FunModifier.TERMINATING in ast.modifiers
        val access = ast.accessBounds(authored, this, kernel) { place, keyword ->
            declaredAccessPaths(place, keyword, authored, authored.bindings.indices, kernel, nominalField, nominalArraySlot, this)
        }
        val index = if (access.reads == null && access.modifies == null && !terminating && ast.noEscape.isEmpty()) contract else {
            fun location(path: SirAccessPath, write: Boolean, tail: LymTerm): LymTerm {
                val receiver = authored.valueAt(path.parameter)
                val domain = kernel.infer(authored.context, receiver)
                return CallbackBounds.place(rank(authored.context, domain, ast.span), domain, receiver, write, path, tail) {
                    val value = authored.valueAt(it)
                    kernel.infer(authored.context, value) to value
                }
            }
            val writes = access.modifies.orEmpty().foldRight(CallbackBounds.end as LymTerm) { path, tail ->
                location(path, true, tail)
            }
            val places = access.reads.orEmpty().foldRight(writes) { path, tail -> location(path, false, tail) }
            val protected = ast.noEscape.foldRight(places) { clause, tail ->
                val receiver = authored.local(clause.parameter)
                    ?.takeIf { authored.localPosition(it) != null && !authored.isGhostLocal(clause.parameter) }
                    ?: throw LogicDiagnostic(clause.span, "#noescape needs a stable object binding or callback parameter")
                val domain = kernel.infer(authored.context, receiver)
                if (nominalExpectedType(authored, domain) == null) {
                    throw LogicDiagnostic(clause.span, "#noescape needs an object at '${clause.parameter}'")
                }
                CallbackBounds.protect(rank(authored.context, domain, clause.span), domain, receiver, tail)
            }
            val bounds = CallbackBounds.encode(access.reads != null, access.modifies != null, terminating, protected)
            CallbackBounds.withBounds(contract, authored.pi(bounds, scope.bindings.size))
        }
        return EffectCallbackType.callable(parameters.zip(ranks), carried?.type ?: reply, resultRank, index, requirements, observations) {
            effectArgumentAccessor(it, ast.span)
        }
    }

    fun callbackExceptionType(error: LName, span: SourceSpan): TypeAst {
        val spelling = lexicalNames.keys.firstOrNull { spelling ->
            lexicalNames.getValue(spelling).any { layer -> layer.any { it.name == error } } &&
                lexicalCandidates(spelling, span).singleOrNull()?.name == error
        } ?: throw LogicDiagnostic(span, "the exception type '$error' of this callback is not visible")
        return TypeAst.Name(spelling.split('.'), span)
    }

    fun declaredExceptions(
        errors: List<TypeAst>, parameters: LogicScope, classify: (LName) -> ExceptionAncestry?,
    ): List<LName> = errors.map { declared ->
        val nominal = kernel.whnf(parameters.context, typeTerm(declared, parameters)) as? LymTerm.Const
        if (nominal == null || nominal.levels.isNotEmpty() || classify(nominal.name) == null) {
            throw LogicDiagnostic(declared.span, "#throws expects a checked nominal Exception type")
        }
        nominal.name
    }.distinct()

    fun isEffectCallbackType(type: LymTerm, scope: LogicScope): Boolean =
        head(kernel.whnf(scope.context, type))?.name == closureHandle

    fun oldOperand(expression: Expr, scope: LogicScope, recordLookup: Boolean = false): Expr? =
        (HeapObservationSyntax.Expression(expression).oldArgument(this, scope, recordLookup) as? HeapObservationSyntax.Expression)?.source

    internal fun isImplicitOld(function: Expr.Name, scope: LogicScope, recordLookup: Boolean): Boolean {
        if (function.value == "\$contractOld" && function.resolution == null) return true
        if (function.value != "old" || function.resolution != null || scope.local("old") != null ||
            scope.heapValue("old") != null || scope.heapFact("old") != null ||
            lexicalCandidates("old", function.span).isNotEmpty()) return false
        if (recordLookup) onLookup(function.value, function.span, emptyList())
        return true
    }

    data class NominalConstructorReference(val owner: LName, val spelling: String, val type: TypeAst)

    fun nominalConstructorReference(expression: Expr, scope: LogicScope): NominalConstructorReference? {
        val call = expression as? Expr.Call ?: return null
        val applied = call.callee as? Expr.TypeApply
        val callee = applied?.callee ?: call.callee
        val (spelling, name) = directCallee(callee, scope) ?: return null
        if (kernel.environment.lookup(name) == null) throw LogicPendingDeclaration(name, callee.span)
        if (!isNominalClass(name)) return null
        val base = TypeAst.Name(spelling.split('.'), callee.span)
        val type = if (applied == null) base else TypeAst.App(base, applied.args, applied.span, applied.universeArgs)
        return NominalConstructorReference(name, spelling, type)
    }

    fun nominalAllocation(
        constructor: NominalConstructorReference, scope: LogicScope, lookup: (CoreContext, LymTerm) -> NominalAllocationOperand?,
    ): NominalAllocationOperand {
        val instance = typeTerm(constructor.type, scope)
        return lookup(scope.context, instance)
            ?: throw LogicDiagnostic(constructor.type.span, "no checked nominal allocation for '${constructor.spelling}' at this class instance")
    }

    fun nominalConstructor(
        expression: Expr, scope: LogicScope, lookup: (CoreContext, LymTerm) -> NominalAllocationOperand?,
    ): NominalAllocationOperand? = nominalConstructorReference(expression, scope)?.let { nominalAllocation(it, scope, lookup) }

    fun isClassSuperCall(field: Expr.Field): Boolean = superMethod != null && (field.target as? Expr.Name)?.value == "super"

    /** Only an enclosing class supplies this lookup. An explicit super call never selects an extension. */
    fun superCall(field: Expr.Field, scope: LogicScope): NominalSuperMethod? {
        if (!isClassSuperCall(field)) return null
        val lookup = checkNotNull(superMethod)
        val receiver = scope.local("this") ?: throw LogicDiagnostic(field.span, "super needs the current class receiver")
        val type = kernel.whnf(scope.context, kernel.infer(scope.context, receiver))
        val selected = lookup(scope.context, type, field.name)
            ?: throw LogicDiagnostic(field.span, "no visible superclass method '${field.name}'")
        val name = when (selected) {
            is NominalSuperMethod.Pure -> selected.method.name
            is NominalSuperMethod.Effect -> selected.signature.name
        }
        onLookup(field.name, field.span, listOf(name))
        return selected
    }

    private fun pureSuperCall(field: Expr.Field, scope: LogicScope): NominalSuperMethod.Pure? {
        val selected = superCall(field, scope) ?: return null
        return selected as? NominalSuperMethod.Pure
            ?: throw LogicDiagnostic(field.span, "super.${field.name} needs an effectful method body")
    }

    fun virtualEffectMember(field: Expr.Field, receiverType: LymTerm, scope: CoreContext): VirtualEffectCall? {
        val type = kernel.whnf(scope, receiverType)
        val owner = nominalTypeHead(type)?.name ?: return null
        if (!knowsNominalClass(owner)) return null
        return virtualEffectCall(type, field.name)?.also { onLookup(field.name, field.span, listOf(it.target)) }
    }

    fun effectGetter(
        field: Expr.Field, receiverType: LymTerm, scope: CoreContext, pending: Set<LName>,
    ): EffectCallSignature? {
        if (!hasGetter(field.name) || virtualEffectMember(field, receiverType, scope) != null) return null
        return nominalEffectMember(field, receiverType, scope, pending)?.takeIf { isGetter(it.name) }
    }

    fun nominalEffectMember(
        field: Expr.Field, receiverType: LymTerm, scope: CoreContext, pending: Set<LName>,
    ): EffectCallSignature? = nominalEffectMember(field.name, field.span, receiverType, scope, pending)

    internal fun nominalEffectMember(
        member: String, span: SourceSpan, receiverType: LymTerm, scope: CoreContext, pending: Set<LName>,
    ): EffectCallSignature? {
        val owner = nominalTypeHead(kernel.whnf(scope, receiverType))?.name ?: return null
        if (!knowsNominalClass(owner)) return null
        checkNominalCall(owner, member, span)
        val name = owner.child(member)
        if (name in pending && kernel.environment.lookup(name) == null) throw LogicPendingDeclaration(name, span)
        val signature = effectNominalMember(owner, member) ?: return null
        onLookup(member, span, listOf(signature.name))
        return signature
    }

    private fun directCallee(callee: Expr, scope: LogicScope): Pair<String, LName>? {
        val head = logicName(callee)?.let { lexicalCallHead(it, scope, callee.span) } ?: return null
        // A failed attempt can become usable when a missing or ambiguous
        // instance is resolved. Record the choices before requiring uniqueness.
        if (!head.shadowed) reads?.lookup(BindingQuery.Direct(head.spelling), head.candidates.map { it.name })
        val target = head.directTarget() ?: return null
        return head.spelling to target
    }

    private fun isSameRef(call: Expr.Call, scope: LogicScope): Boolean {
        val name = ((call.callee as? Expr.TypeApply)?.callee ?: call.callee) as? Expr.Name ?: return false
        if (name.value != "sameRef" || name.resolution != null) return false
        val head = lexicalCallHead(name.value, scope, name.span)
        if (head.shadowed || head.candidates.isNotEmpty()) return false
        onLookup(name.value, name.span, emptyList())
        return true
    }

    private fun sameRefOperands(call: Expr.Call): Pair<Expr, Expr> {
        if (call.args.size != 2 || call.callee is Expr.TypeApply || call.using.isNotEmpty() || call.gives != null ||
            call.argumentNames.any { it != null }) {
            throw LogicDiagnostic(call.span, "sameRef expects two positional object references")
        }
        return call.args[0] to call.args[1]
    }

    private fun sameRefTerm(scope: LogicScope, left: LymTerm, right: LymTerm, span: SourceSpan): LymTerm {
        val leftType = kernel.infer(scope.context, left)
        val rightType = kernel.infer(scope.context, right)
        val comparison = referenceIdentity(scope.context, leftType, rightType)
            ?: throw LogicDiagnostic(span, "sameRef requires compatible checked object references")
        if (kernel.environment.lookup(ReferenceIdentity.comparison) == null) {
            throw LogicPendingDeclaration(ReferenceIdentity.comparison, span)
        }
        return comparison.compare(left, right)
    }

    private fun programSameRef(
        call: Expr.Call, entry: LogicScope, generics: Int, evaluation: ProgramCallEvaluation?,
    ): PureValue {
        val (left, right) = sameRefOperands(call)
        fun scope() = evaluation?.scope?.invoke() ?: entry
        fun evaluate(operand: Expr): PureValue = evaluation?.evaluate?.invoke(operand, null)
            ?: programValue(operand, entry, null, generics)
        val first = evaluate(left)
        val depth = scope().bindings.size
        val second = evaluate(right)
        val current = scope()
        return PureValue(SirValue.SameRef(first.sir, second.sir),
            sameRefTerm(current, first.term.weaken(current.bindings.size - depth), second.term, call.span))
    }

    fun <T : Any> effectCallCandidates(
        call: Expr.Call, scope: LogicScope, pending: Set<LName>, prepared: Set<LName>,
        select: (LName, Expr?) -> T?,
    ): List<T> {
        val callee = (call.callee as? Expr.TypeApply)?.callee ?: call.callee
        val head = logicName(callee)?.let { lexicalCallHead(it, scope, callee.span) }
        val receiver = (callee as? Expr.Field)?.target?.takeIf { head?.isQualified != true }
        val visible = head?.candidates.orEmpty()
        if (receiver == null && visible.size > 1 && visible.any { it.member == null } && !visible.isOrdinaryOverloadFamily()) {
            resolveLogicName(requireNotNull(head).spelling, callee.span, visible, onLookup)
        }
        val candidates = if (receiver != null) receiverCandidates(callee.name, call.args.size, false)
            else visible.map { it.name }.distinct()
        val selected = candidates.mapNotNull { target ->
            if (target !in prepared && target in pending && kernel.environment.lookup(target) == null) {
                throw LogicPendingDeclaration(target, callee.span)
            }
            select(target, receiver)
        }
        if (selected.isNotEmpty()) onLookup(head?.spelling ?: (callee as Expr.Field).name, callee.span, candidates)
        return selected
    }

    fun stageOrdinaryCandidate(
        call: Expr.Call, target: LName, receiver: Expr?, scope: LogicScope, expected: LymTerm?, evaluation: ProgramCallEvaluation,
    ): ContextOverload<() -> PureValue>? {
        if (checkedCallable(target)?.phase != CallPhase.PROGRAM) return null
        val operands = listOfNotNull(receiver) + call.args
        val labels = if (receiver == null) call.argumentNames else call.argumentNames.withReceiver()
        val trial = CallTrial(target)
        val staged = stageEffectCall {
            val previous = callTrial
            callTrial = trial
            try {
                val value = programNamedApplication(target, target.value, call.callee as? Expr.TypeApply,
                    operands.map { programOperand(it, scope, EffectCore.ambientBinders) }, call.span, scope, expected,
                    explicitCall = true, using = call.using, labels = labels,
                    ordered = OrderedCall(evaluation, operands))
                val finish: () -> PureValue = { value }
                finish
            } catch (continuation: SelectedCallContinuation) {
                { continuation.finish() as PureValue }
            } finally {
                callTrial = previous
            }
        }
        return ContextOverload({ staged.commitUsage(); staged.value() }, staged.exactExplicit, trial.context)
    }

    fun isTotalCallbackReference(name: LName): Boolean = checkedCallable(name)?.let { signature ->
        !signature.isValue && signature.phase == CallPhase.PROGRAM && signature.requirements.all { it.isStatic }
    } == true

    fun <T : Any> directEffectReference(
        reference: Expr, scope: LogicScope, pending: Set<LName>, prepared: Set<LName>, select: (LName) -> T?,
    ): T? {
        val source = (reference as? Expr.TypeApply)?.callee ?: reference
        val (spelling, target) = directCallee(source, scope) ?: return null
        if (target in virtualMembers) rejectVirtualCall(target, reference.span)
        if (target !in prepared && target in pending && kernel.environment.lookup(target) == null) {
            throw LogicPendingDeclaration(target, reference.span)
        }
        val selected = select(target) ?: return null
        onLookup(spelling, reference.span, listOf(target))
        return selected
    }

    fun namedCallSlots(
        target: LName, call: Expr.Call, arguments: List<Expr>, arity: Int, contextSlots: Set<Int>, typeCount: Int,
    ): List<Int> {
        val labels = if (arguments.size == call.args.size) call.argumentNames else call.argumentNames.withReceiver()
        return namedCallSlots(target, call.span, labels, arguments.map { it.span }, arity, contextSlots, typeCount)
    }

    private fun namedCallSlots(
        target: LName, span: SourceSpan, labels: List<String?>, spans: List<SourceSpan>,
        arity: Int, contextSlots: Set<Int>, typeCount: Int,
    ): List<Int> {
        require(labels.size == spans.size)
        val parameters = sourceBindings[target]?.parameterNames
            ?: throw LogicDiagnostic(span, "'$target' has no named source parameters")
        if (parameters.size != typeCount + arity) {
            throw LogicDiagnostic(span, "named source parameters of '$target' differ from its checked declaration")
        }
        return bindAuthoredArgumentSlots(target, parameters.drop(typeCount), 0, labels.zip(spans), contextSlots = contextSlots)
    }

    private fun call(head: Expr, args: List<LogicArgument>, scope: LogicScope, span: SourceSpan,
                     expected: LymTerm?, valueCall: Boolean, using: List<RequireArgument> = emptyList(),
                     labels: List<String?> = emptyList()): LymTerm {
        val applied = head as? Expr.TypeApply
        val base = applied?.callee ?: head
        val target = logicName(base)
        val generics = applied?.args.orEmpty().map { sourceType(it, scope) }
        if (base is Expr.Field && !qualifiedField(target, scope, base.span)) {
            if (valueCall && applied == null && scope.heapObservation != null) {
                applyObservedMember(HeapObservationSyntax.Expression(base), args, scope, span, labels, using)?.let { return it }
            }
            if (valueCall && base.name == "ensures") {
                val owner = logicName(base.target)?.let { lexicalCallHead(it, scope, base.target.span) }
                if (owner != null && !owner.shadowed && owner.candidates.isNotEmpty()) {
                    return namedCall(owner, args.size, span) {
                        namedApplication(it, checkNotNull(target), applied?.universeArgs, generics, args, scope,
                            span, expected, valueCall = true, using, labels, postcondition = true)
                    }
                }
            }
            if (!valueCall) rejectNamedArguments(labels, span)
            val parent = pureSuperCall(base, scope)
            if (!valueCall && parent != null && !isGetter(parent.method.name)) {
                throw LogicDiagnostic(span, "super.${base.name} needs a direct method call")
            }
            val receiver = if (parent == null) operand(base.target, scope) else LogicArgument(base.target.span) {
                val self = checkNotNull(scope.local("this"))
                checkNotNull(parentView(scope, self, parent.receiverType)).term
            }
            return if (valueCall) logicalMemberCall(receiver, base.name, applied?.universeArgs, generics, args, scope, span,
                expected, using, labels)
            else logicalRead(receiver, base.name, scope, span, expected, applied?.universeArgs, generics)
        }
        if (target != null) return application(target, applied?.universeArgs, generics, args, scope, span, expected,
            valueCall, using, labels)
        rejectNamedArguments(labels, span)
        if (applied != null) throw LogicDiagnostic(span, "type arguments require a named logical function")
        return withinCall {
            val function = expr(head, scope)
            val groups = expressionGroups(head, scope)
            val proofs = returnedRequirements(function, scope, args.size, span, groups, using)
            val term = applyChecked(kernel, scope.context, logicalCallable(scope, function, span, groups), args + proofs)
            conditionApplications?.let { applications ->
                applications[function]?.let { arguments -> applications[term] = arguments + args + proofs }
            }
            term
        }
    }

    /** A top-level val can also denote a purely logical term. Only a phase boundary permits
     * rechecking its initializer as such. Pending declarations and typing errors propagate. */
    fun valueInitializer(ast: Expr, scope: LogicScope, expected: LymTerm?): PureValue? {
        if (ast is Expr.Sort || ast is Expr.Pi || ast is Expr.TypeOperand || ast is Expr.Binary && ast.op == "->") return null
        val before = elaborationUsage()
        return try {
            programValue(ast, scope, expected, genericCount = 0)
        } catch (_: StaticValueRequired) {
            restoreUsage(before)
            null
        }
    }

    fun programValue(
        ast: Expr,
        scope: LogicScope,
        expected: LymTerm?,
        genericCount: Int,
        tailPosition: Boolean = false,
        callEvaluation: ProgramCallEvaluation? = null,
    ): PureValue {
        grouping.check(ast, scope)
        fun staticExpression() =
            if (tailPosition) logicalTail(ast, scope, expected) else expr(ast, scope, expected)

        if (expected != null) {
            if (kernel.isTypeBinding(scope.context, expected)) {
                val type = staticExpression()
                return PureValue(SirValue.TypeValue(type), type)
            }
            if (isProofType(scope, expected)) {
                val evidence = staticExpression()
                return PureValue(SirValue.Proof(evidence), evidence)
            }
            val target = grouping.expectedFunction(ast)
            if (target?.totalContract?.hasPostcondition == true && ast is Expr.Call && ast.gives == null) {
                var reference: Expr = ast
                var supplied = 0
                while (reference is Expr.Call) {
                    reference = reference.callee
                    supplied++
                }
                val name = directCallee((reference as? Expr.TypeApply)?.callee ?: reference, scope)?.second
                val groups = name?.let(parameterGroups::get)
                if (groups != null && !groups.effectWorker && groups.sizes.size == supplied + 1) {
                    // Evaluate the prefix at closure creation. Its theorem quantifies over
                    // the remaining argument group, including the erased proof slots.
                    val packet = checkNotNull(target.totalContract?.refinement(kernel, scope, expected, ast.span))
                    val partial = if (ast.callee is Expr.Call) programApply(ast, scope, genericCount, callEvaluation) else
                        programApplication(ast.callee, ast.args, ast.span, scope, packet.data, genericCount,
                            explicitCall = true, using = ast.using, labels = ast.argumentNames, callEvaluation = callEvaluation)
                    val law = partial.postconditionProof?.takeIf {
                        kernel.isTypeDefEq(scope.context, kernel.infer(scope.context, it), packet.goal(partial.term))
                    } ?: throw LogicDiagnostic(ast.span, "the partial application does not establish the callback postcondition")
                    return packet.certified(partial, law)
                }
            }
            if (target?.totalContract != null && (ast is Expr.Name || ast is Expr.TypeApply || ast is Expr.Field)) {
                val reference = (ast as? Expr.TypeApply)?.callee ?: ast
                val declaration = directCallee(reference, scope)?.second?.let(checkedCallable)
                if (declaration?.phase == CallPhase.PROGRAM && !declaration.isValue) {
                    val literal = callbackForwarder(ast, target.parameters.size)
                    grouping.expect(literal, target)
                    return programLambda(literal, scope, expected, genericCount)
                }
            }
        }

        val value = when (ast) {
            is Expr.Check -> staticExpression().let { PureValue(SirValue.Proof(it), it) }
            is Expr.Name -> {
                val local = scope.runtimeLocal(ast.value, ast.span)
                val position = local?.let(scope::localPosition)
                if (local != null && position != null) {
                    val operand = localValue(scope, position, ast.value, ast.span, genericCount)
                    scope.pendingPostconditions[position]?.use(operand, local, scope.bindings.size - position)
                        ?: PureValue(operand, local)
                } else if (local == null) programApplication(ast, emptyList(), ast.span, scope, expected, genericCount)
                else {
                    val match = scope.matchedSubject(ast.value)
                        ?: throw LogicDiagnostic(ast.span, "refined index has no runtime value source")
                    PureValue(SirValue.MatchedValue(match), local)
                }
            }
            is Expr.BoolLiteral -> {
                val term = boolean(ast)
                PureValue(SirValue.Constructor(CorePrelude.BOOL, term.name), term)
            }
            is Expr.UnitLiteral -> PureValue(SirValue.Constructor(CorePrelude.UNIT, unitConstructor), unit(ast.span))
            is Expr.CharLiteral -> characterLiteral(ast, scope, expected, callEvaluation)
            is Expr.StringLiteral -> compactTextLiteral(ast, scope, expected)?.let { term ->
                PureValue(SirValue.Text(ast.value), term)
            } ?: programConstructorLiteral(textConstructor, "string literal", listOf(ast.units()), ast.span,
                scope, expected, genericCount, callEvaluation)
            is Expr.PairLiteral -> programPair(ast, scope, expected, genericCount, callEvaluation)
            is Expr.ListLiteral -> programList(ast, scope, expected, callEvaluation?.scope ?: { scope },
                callEvaluation?.declaredResult) { element, type ->
                callEvaluation?.evaluateField?.invoke(element, type) ?: programValue(element, scope, type, genericCount)
            }
            is Expr.IntLiteral -> integer(ast.value, ast.span, scope, expected, callEvaluation)
            is Expr.Unary -> ast.shortCircuitConditional()?.let {
                programConditional(it, scope, CorePrelude.boolType(), genericCount, tailPosition, negation = true)
            } ?: integerLiteral(ast)?.let { builtInInteger(it, ast.span, scope, expected) }
                ?: programOperator(ast.op, listOf(ast.expr), ast.span, scope, expected, genericCount, callEvaluation, ast.postfix)
            is Expr.Binary -> ast.shortCircuitConditional()?.let conditionalValue@{ conditional ->
                val bool = CorePrelude.boolType()
                val subject = programValue(conditional.condition, scope, bool, genericCount)
                if (ast.op == "!=") subject.negatedComparison(scope, kernel)?.let { return@conditionalValue it }
                elimination.programConditional(conditional, scope, bool, subject,
                    localOperand = { position -> caseOperand(scope, position, ast.span, genericCount) },
                ) { branch, caseScope, result -> programValue(branch, caseScope, result, genericCount, tailPosition) }
            } ?: programOperator(ast.op, listOf(ast.left, ast.right), ast.span, scope, expected, genericCount, callEvaluation)
            is Expr.Index -> return programValue(ast.getCall(), scope, expected, genericCount, tailPosition, callEvaluation)
            is Expr.Call -> {
                if (isSameRef(ast, scope)) programSameRef(ast, scope, genericCount, callEvaluation)
                else {
                    if (ast.gives != null) {
                        throw LogicDiagnostic(ast.span, "this call does not support a gives assertion")
                    }
                    val callee = (ast.callee as? Expr.TypeApply)?.callee ?: ast.callee
                    val spelling = logicName(callee)
                    if (callee is Expr.Field || spelling != null && scope.local(spelling.substringBefore('.')) == null) {
                        programApplication(ast.callee, ast.args, ast.span, scope, expected, genericCount,
                            explicitCall = true, using = ast.using, labels = ast.argumentNames, callEvaluation = callEvaluation)
                    } else {
                        rejectNamedArguments(ast.argumentNames, ast.span)
                        withinCall { programApply(ast, scope, genericCount, callEvaluation) }
                    }
                }
            }
            is Expr.TypeApply -> programApplication(ast, emptyList(), ast.span, scope, expected, genericCount)
            is Expr.Block -> programBlock(ast, scope, expected, genericCount, tailPosition)
            is Expr.WithContext -> contextBlock(ast, scope, expected, tailPosition, PureValue::term, ::programLet,
                logical = false) { value, local, type, isTail -> programValue(value, local, type, genericCount, isTail) }
            is Expr.If -> programConditional(ast, scope, expected, genericCount, tailPosition)
            is Expr.When -> elimination.programMatch(ast, scope, expected,
                subject = programValue(ast.subject, scope, null, genericCount),
                localOperand = { position -> caseOperand(scope, position, ast.span, genericCount) },
                elaborateGuard = { guard, matched -> programValue(guard, matched, CorePrelude.boolType(), genericCount) },
            ) { branch, caseScope, result -> programValue(branch, caseScope, result, genericCount, tailPosition) }
            is Expr.Lambda -> programLambda(ast, scope, expected, genericCount)
            is Expr.Field -> {
                val spelling = logicName(ast)
                if (isClassSuperCall(ast) || spelling != null && qualifiedField(spelling, scope, ast.span)) {
                    programApplication(ast, emptyList(), ast.span, scope, expected, genericCount)
                } else programRead(ast, null, scope, expected, genericCount)
            }
            else -> throw LogicDiagnostic(ast.span, "expression is outside the pure program fragment")
        }
        if (callEvaluation != null) return value
        programView(scope, value, expected, ast.span)?.let { return it }
        val convert = lexicalValueCoercion(scope, value.term, expected, ast.span, runtime = true) ?: return value
        return applyProgramCoercion(scope, convert, value, ast.span, genericCount)
    }

    private fun programConditional(
        ast: Expr.If, scope: LogicScope, expected: LymTerm?, genericCount: Int, tailPosition: Boolean,
        negation: Boolean = false,
    ): PureValue {
        val guard = pureCondition(ast.condition, scope, genericCount)
        if (negation && !guard.isDecision) guard.subject.negatedComparison(scope, kernel)?.let { return it }
        return selectPureCondition(guard, ast.condition.span, ast.span, expected, genericCount, ast) { positive, local, result ->
            programValue(if (positive) ast.thenBranch else ast.elseBranch, local, result, genericCount, tailPosition)
        }
    }

    internal fun pureCondition(ast: Expr, scope: LogicScope, genericCount: Int): PureCondition {
        val decision = programDecisionCondition(ast, scope, genericCount)
        return if (decision == null) PureCondition(scope, programValue(ast, scope, CorePrelude.boolType(), genericCount), false)
        else PureCondition(decision.scope, decision.subject, true, decision.initializers)
    }

    internal fun selectPureCondition(
        condition: PureCondition, conditionSpan: SourceSpan, span: SourceSpan, expected: LymTerm?, genericCount: Int,
        expression: Expr.If? = null,
        branch: (Boolean, LogicScope, LymTerm) -> PureValue,
    ): PureValue {
        val local = condition.subject.postconditionProof?.let { condition.scope.withFact(it) } ?: condition.scope
        val selected = elimination.programGuarded(conditionSpan, span, expression, local, expected?.weaken(condition.initializers.size),
            condition.subject, condition.isDecision, { position -> caseOperand(local, position, span, genericCount) }, branch)
        return condition.initializers.foldRight(selected, ::programLet)
    }

    fun programDecisionCondition(
        ast: Expr, scope: LogicScope, genericCount: Int, materializeOrderedOperands: Boolean = true,
    ): ProgramDecision? {
        val proposition = conditionProposition(ast, scope, retainOperands = true) ?: return null
        val selected = decideProgramCondition(proposition, scope, ast.span, genericCount, materializeOrderedOperands)
        if (selected == null && !(ast is Expr.Binary && ast.op == "!=")) {
            throw LogicDiagnostic(ast.span, "missing executable Decidable for proposition condition")
        }
        // Value equality may have a checked reflection theorem without a default Decidable instance.
        return selected
    }

    private fun decideProgramCondition(
        proposition: PropositionCondition, scope: LogicScope, span: SourceSpan, genericCount: Int,
        materializeOrderedOperands: Boolean,
    ): ProgramDecision? {
        val target = decisionType(proposition.term)
        val lexical = lexicalDecision(target, scope, span)
        if (lexical != null) {
            val value = PureValue(caseOperand(scope, lexical, span, genericCount), bound(scope.bindings.lastIndex - lexical))
            return ProgramDecision(scope, value)
        }
        proposition.negatedOperand?.let { operand ->
            val positive = decideProgramCondition(operand, scope, span, genericCount, materializeOrderedOperands) ?: return null
            val position = positive.scope.bindings.size
            val depth = position - scope.bindings.size
            val term = operand.term.weaken(depth)
            val retained = BlockBinding(null, decisionType(term), positive.subject)
            val local = positive.scope.extend(null, retained.type)
            val weakened = term.weaken(1)
            val subject = PureValue(
                SirValue.Call(decisionNegation, emptyList(), emptyList(), listOf(SirValue.TypeValue(weakened), SirValue.Local(position))),
                negateDecision(weakened, bound(0), span),
            )
            kernel.checkTerm(local.context, subject.term, target.weaken(depth + 1))
            return ProgramDecision(local, subject, positive.initializers + retained)
        }
        memberDecision(proposition.term, target, scope, span)?.let { decision ->
            return memberProgramDecision(decision, proposition, target, scope, span, genericCount, !materializeOrderedOperands)
        }
        val decision = findDefaultDecision(proposition.term, target, scope, span) ?: return null
        return programDecision(decision, proposition, target, scope, span, genericCount, materializeOrderedOperands)
    }

    private fun memberProgramDecision(
        decision: MemberDecision, condition: PropositionCondition, expected: LymTerm, scope: LogicScope,
        span: SourceSpan, genericCount: Int, inEffectRegion: Boolean,
    ): ProgramDecision {
        val count = decision.inputs.size
        val expressions = condition.operands.takeLast(count)
        if (expressions.size != count) throw LogicDiagnostic(span, "decision member needs executable operands")
        val initializers = mutableListOf<BlockBinding<PureValue>>()
        var local = scope
        fun depth() = initializers.size
        fun retain(value: PureValue): PureValue {
            if (!inEffectRegion || value.sir is SirValue.Local) return value
            val type = kernel.infer(local.context, value.term)
            val position = local.bindings.size
            initializers.add(BlockBinding(null, type, value))
            local = local.extend(null, type)
            return PureValue(SirValue.Local(position), bound(0))
        }
        val receiver = decision.receiver.materialize(::depth, ::retain)
        val function = decision.field?.let { field ->
            val projection = ResolvedProjection(field, decision.owner.levels, decision.parameters).weaken(depth())
            retain(projection.programValue(receiver))
        }
        val functionDepth = depth()
        val inputs = decision.inputs.mapIndexed { i, term ->
            val source = expressions[i] ?: throw LogicDiagnostic(span, "decision member needs an executable operand")
            val type = kernel.infer(scope.context, term).weaken(depth())
            val actual = condition.evaluated?.get(i)?.weakenOperand(depth())
                ?: programValue(source, local, type, genericCount)
            if (!kernel.isDefEq(local.context, type, actual.term, term.weaken(depth())))
                throw LogicDiagnostic(source.span, "decision operand differs from the checked relation operand")
            retain(actual) to depth()
        }
        val actual = inputs.map { (value, at) -> value.weakenOperand(depth() - at) }
        val values = actual.map { it.sir }
        val head: LymTerm
        val value = if (function != null) {
            head = function.term.weaken(depth() - functionDepth)
            SirValue.Apply(function.sir, values)
        } else {
            val static = decision.parameters.map { it.weaken(depth()) }
            head = (static + receiver.term.weaken(depth() - functionDepth)).fold(decision.function as LymTerm, LymTerm::App)
            SirValue.Call(decision.member, decision.owner.levels, static, listOf(receiver.sir) + values)
        }
        val term = actual.fold(head) { result, input -> LymTerm.App(result, input.term) }
        if (!inEffectRegion) kernel.checkTerm(local.context, term, expected)
        val subject = retain(PureValue(value, term))
        return ProgramDecision(local, subject, initializers)
    }

    private fun programDecision(
        decision: DefaultDecision, condition: PropositionCondition, expected: LymTerm, scope: LogicScope, span: SourceSpan, genericCount: Int,
        materializeOrderedOperands: Boolean,
    ): ProgramDecision {
        val (binding, call, staticCount) = decision
        val ordinary = call.arguments.drop(staticCount)
        val types = ordinary.map { kernel.infer(scope.context, it) }
        val erased = types.map { type -> kernel.isTypeBinding(scope.context, type) || isProofType(scope, type) }
        val sources = binding.parameterPositions.drop(staticCount).mapIndexed { index, position ->
            if (erased[index]) null else condition.operands.getOrNull(position)
                ?: throw LogicDiagnostic(span, "default decision '${binding.program}' needs an executable source argument")
        }
        val retained = ordinary.indices.filter { sources[it] != null }
        val evaluationOrder = retained.sortedBy { checkNotNull(sources[it]).span.start.offset }
        val slots = mutableMapOf<Int, Int>()
        var local = scope
        fun depth() = local.bindings.size - scope.bindings.size
        fun written(index: Int): PureValue {
            val source = checkNotNull(sources[index])
            val type = types[index].weaken(depth())
            val value = programValue(source, local, type, genericCount)
            if (!kernel.isDefEq(local.context, type, value.term, ordinary[index].weaken(depth()))) {
                throw LogicDiagnostic(source.span, "executable operand differs from the checked proposition operand")
            }
            return value
        }
        // Named arguments may bind in a different order than they are evaluated.
        val initializers = if (evaluationOrder == retained || !materializeOrderedOperands) emptyList() else evaluationOrder.map { index ->
            val value = written(index)
            val type = types[index].weaken(depth())
            val initializer = BlockBinding(null, type, value)
            slots[index] = local.bindings.size
            local = local.extend(null, type)
            initializer
        }
        val inputs = ordinary.mapIndexed { index, term ->
            val slot = slots[index]
            when {
                slot != null -> {
                    val initializer = initializers[slot - scope.bindings.size]
                    val localTerm = ProgramLocalDefinition(initializer.type, initializer.initializer.term)
                        .use(local.bindings.lastIndex - slot)
                    PureValue(SirValue.Local(slot), localTerm)
                }
                sources[index] != null -> written(index)
                else -> {
                    val value = term.weaken(depth())
                    val sir = if (kernel.isTypeBinding(scope.context, types[index])) SirValue.TypeValue(value) else SirValue.Proof(value)
                    PureValue(sir, value)
                }
            }
        }
        if (!materializeOrderedOperands && evaluationOrder != retained && retained.any { index ->
                when (val input = inputs[index].sir) {
                    is SirValue.Local, is SirValue.Natural, is SirValue.Text -> false
                    is SirValue.Constructor -> input.family != CorePrelude.BOOL || input.fields.isNotEmpty()
                    else -> true
                }
            }) {
            throw LogicDiagnostic(span, "named decision operands in this effect region need evaluated values")
        }
        val static = call.arguments.take(staticCount).map { it.weaken(depth()) }
        val subject = PureValue(SirValue.Call(call.callee.name, call.callee.levels, static, inputs.map { it.sir }),
            (static + inputs.map { it.term }).fold(call.callee as LymTerm, LymTerm::App))
        kernel.checkTerm(local.context, subject.term, expected.weaken(depth()))
        return ProgramDecision(local, subject, initializers)
    }

    fun isProofType(scope: LogicScope, type: LymTerm): Boolean {
        val sort = kernel.whnf(scope.context, kernel.infer(scope.context, type)) as? LymTerm.Sort
        return sort?.level?.equivalentTo(PROP_SORT_LEVEL) == true
    }

    private fun localValue(scope: LogicScope, position: Int, name: String, span: SourceSpan, genericCount: Int): SirValue {
        if (scope.isGhostBinding(position)) throw StaticValueRequired(span, "ghost binding '$name' cannot be used as a runtime value")
        if (position >= genericCount) return SirValue.Local(position)
        val point = span.start
        return SirValue.IndexUse(position, name, SirSourcePoint(point.sourcePath, point.line, point.column))
    }

    internal fun caseOperand(scope: LogicScope, position: Int, span: SourceSpan, genericCount: Int): SirValue {
        val name = scope.bindings[position].nameHint
        val term = bound(scope.bindings.lastIndex - position, name)
        val type = kernel.infer(scope.context, term)
        return when {
            kernel.isTypeBinding(scope.context, type) -> SirValue.TypeValue(term)
            isProofType(scope, type) -> SirValue.Proof(term)
            else -> localValue(scope, position, name ?: (position + 1).toString(), span, genericCount)
        }
    }

    private fun programOperand(ast: Expr, scope: LogicScope, genericCount: Int): ProgramOperand =
        ProgramOperand(ast.span, { expr(ast, scope, it) }, ast) { programValue(ast, scope, it, genericCount) }

    fun programPair(
        ast: Expr.PairLiteral, scope: LogicScope, expected: LymTerm?, genericCount: Int, evaluation: ProgramCallEvaluation?,
    ): PureValue = programConstructorLiteral(pairConstructor, "pair literal", listOf(ast.first, ast.second), ast.span,
        scope, expected, genericCount, evaluation)

    private fun programConstructorLiteral(
        constructor: LName, spelling: String, fields: List<Expr>, span: SourceSpan,
        scope: LogicScope, expected: LymTerm?, genericCount: Int, evaluation: ProgramCallEvaluation?,
    ): PureValue {
        val operands = fields.map { programOperand(it, scope, genericCount) }
        return programNamedApplication(constructor, spelling, null, operands, span, scope, expected,
            explicitCall = true, ordered = evaluation?.let { OrderedCall(it, fields) })
    }

    fun programList(
        ast: Expr.ListLiteral, scope: LogicScope, expected: LymTerm?, currentScope: () -> LogicScope,
        declaredResult: ((Expr) -> LymTerm?)? = null,
        evaluate: (Expr, LymTerm) -> PureValue,
    ): PureValue = listLiteral(ast, scope, expected, declaredResult, { elementType ->
        val evaluated = ast.elements.map { element ->
            val type = elementType.weaken(currentScope().bindings.size - scope.bindings.size)
            evaluate(element, type) to currentScope().bindings.size
        }
        val depth = currentScope().bindings.size
        evaluated.map { (value, at) -> value.weakenCore(depth - at) }
    }) { constructor, fields, type ->
        val finalScope = currentScope()
        val operands = fields.map { field -> ProgramOperand(field.span, { field.value.term }) { field.value } }
        val result = type.weaken(finalScope.bindings.size - scope.bindings.size)
        programNamedApplication(constructor, "list literal", null, operands, ast.span, finalScope, result, explicitCall = true)
    }

    private fun programBlock(
        ast: Expr.Block,
        scope: LogicScope,
        expected: LymTerm?,
        genericCount: Int,
        tailPosition: Boolean,
    ): PureValue = pureBlock(ast, scope, expected, genericCount, tailPosition).value

    internal fun pureBlock(
        ast: Expr.Block,
        scope: LogicScope,
        expected: LymTerm?,
        genericCount: Int,
        tailPosition: Boolean,
        imperative: PureLoopElaboration? = null,
        finish: ((LogicScope) -> PureValue)? = null,
        provePostcondition: ((BlockFrame<PureValue>, PureValue) -> LymTerm)? = null,
    ): PureProgramBody {
        val frame = pureBlockFrame(scope)
        val statements = imperative ?: ast.statements.takeIf { list ->
            list.any { it is VarStmt || it is AssignStmt || it is WhileStmt }
        }?.let { PureLoopElaboration(kernel, this, genericCount) }
        val (value, proof) = block(ast, frame, expected, tailPosition, PureValue::term,
            { value, local, type, isTail -> programValue(value, local, type, genericCount, isTail) },
            { PureValue(SirValue.Proof(it), it) },
            { PureValue(SirValue.Ghost(it), it) },
            { member, receiver, position -> member.programValue(PureValue(SirValue.Local(position), receiver)) },
            let = ::programLet,
            statementExtension = statements?.let { extensions -> { statement -> extensions.statement(frame, statement) } },
            finish = finish,
            callProof = PureValue::completedPostcondition,
            provePostcondition = provePostcondition,
        )
        return PureProgramBody(value, proof)
    }

    internal fun pureBlockFrame(scope: LogicScope): BlockFrame<PureValue> = BlockFrame(scope) { local, binding ->
        val name = binding.name
        val bound = when {
            binding.initializer.sir is SirValue.Ghost ->
                local.bindProgramLocal(checkNotNull(name), binding.type, binding.initializer.term, isGhost = true,
                    parameterGroups = binding.parameterGroups)
            name != null && !kernel.isTypeBinding(local.context, binding.type) && !isProofType(local, binding.type) ->
                local.bindProgramLocal(name, binding.type, binding.initializer.term, parameterGroups = binding.parameterGroups)
            else -> local.extend(name, binding.type, parameterGroups = binding.parameterGroups)
        }
        val saved = bound.withPendingPostcondition(binding.initializer)
        val known = binding.initializer.argumentFacts.fold(saved) { local, fact -> local.withFact(fact.weaken(1)) }
        binding.initializer.completedPostcondition?.let {
            kernel.resultFacts(local, it).fold(known) { scope, proof -> scope.withFact(proof.weaken(1)) }
        } ?: known
    }

    internal fun programLet(binding: BlockBinding<PureValue>, body: PureValue): PureValue =
        PureValue(SirValue.Let(binding.type, binding.initializer.sir, body.sir, binding.loop),
            LymTerm.Let(binding.name, binding.type, binding.initializer.term, body.term),
            body.postconditionProof?.let { LymTerm.Let(binding.name, binding.type, binding.initializer.term, it) },
            argumentFacts = body.argumentFacts.map { LymTerm.Let(binding.name, binding.type, binding.initializer.term, it) },
            remainingPostGroups = body.remainingPostGroups)

    internal fun bindGhostAlias(scope: LogicScope, name: String, term: LymTerm, type: LymTerm): LogicScope {
        val bound = scope.withAlias(name, term, isGhost = true)
        return if (isProofType(scope, type)) bound.withFact(term) else bound
    }

    /** Name only the checked certificate of this call. An annotation cannot be proved from unrelated facts. */
    internal fun bindCallEvidence(
        scope: LogicScope, gives: EnsuresBinding, binding: String?, result: LymTerm, proof: LymTerm?,
    ): LogicScope {
        if (binding == gives.name) throw LogicDiagnostic(gives.span, "gives needs a different name from the returned value")
        if (proof == null) throw LogicDiagnostic(gives.span, "gives requires a completed call with a checked value postcondition")
        val type = kernel.infer(scope.context, proof)
        if (!isProofType(scope, type)) throw LogicDiagnostic(gives.span, "gives requires a value postcondition")
        gives.proposition?.let { written ->
            val aliases = if (binding == null) scope else scope.withAlias(binding, result)
            val goal = proposition(written, aliases.withAlias("result", result))
            if (!kernel.isDefEq(scope.context, prop(), type, goal)) {
                throw LogicDiagnostic(written.span, "gives annotation does not match the call's postcondition")
            }
        }
        return scope.withAlias(gives.name, proof, isGhost = true)
    }

    internal fun checkedGhostInitializer(value: Expr, scope: LogicScope, annotation: LymTerm?): Pair<LymTerm, LymTerm> {
        val term = expr(value, scope, annotation ?: localLiteralType(value, scope))
        return term to localInitializerType(term, scope, annotation, value.span)
    }

    internal fun localInitializerType(term: LymTerm, scope: LogicScope, annotation: LymTerm?, span: SourceSpan): LymTerm = try {
        if (annotation == null) kernel.infer(scope.context, term)
        else annotation.also { kernel.checkTerm(scope.context, term, it) }
    } catch (e: CoreKernelException) {
        throw LogicDiagnostic(span, e.message ?: "local initializer has the wrong type")
    }

    private fun <T> contextBlock(
        ast: Expr.WithContext, scope: LogicScope, expected: LymTerm?, tailPosition: Boolean,
        termOf: (T) -> LymTerm, let: (BlockBinding<T>, T) -> T, logical: Boolean = true,
        elaborate: (Expr, LogicScope, LymTerm?, Boolean) -> T,
    ): T {
        var local = scope.enterContextFrame()
        val bindings = mutableListOf<BlockBinding<T>>()
        for (entry in ast.entries) {
            if (entry.rule != null) {
                local = activateContextRule(local, entry)
                continue
            }
            val name = contextEntryName(entry)
            val existing = (entry.value as? Expr.Name)?.takeIf { it.resolution == null }
                ?.let { if (logical) local.local(it.value) else local.runtimeLocal(it.value, it.span) }?.let(local::localPosition)
            if (existing != null) {
                val term = bound(local.bindings.lastIndex - existing)
                checkContextEntryType(local, kernel.infer(local.context, term), kernel, entry.span)
                local = local.withContextAlias(name, existing)
                continue
            }
            val initializer = elaborate(entry.value, local, null, false)
            val term = termOf(initializer)
            val type = kernel.infer(local.context, term)
            checkContextEntryType(local, type, kernel, entry.span)
            val groups = expressionGroups(entry.value, local)
            bindings.add(BlockBinding(name, type, initializer, parameterGroups = groups))
            local = local.bindProgramLocal(name, type, term, isContext = true, parameterGroups = groups)
        }
        return bindings.foldRight(elaborate(ast.body, local, expected?.weaken(bindings.size), tailPosition), let)
    }

    private fun <T> block(
        ast: Expr.Block,
        frame: BlockFrame<T>,
        expected: LymTerm?,
        tailPosition: Boolean,
        termOf: (T) -> LymTerm,
        elaborate: (Expr, LogicScope, LymTerm?, Boolean) -> T,
        proofValue: (LymTerm) -> T,
        ghostValue: (LymTerm) -> T,
        project: (ResolvedProjection, LymTerm, Int) -> T,
        let: (BlockBinding<T>, T) -> T,
        statementExtension: ((Stmt) -> Boolean)? = null,
        finish: ((LogicScope) -> T)? = null,
        callProof: ((T) -> LymTerm?)? = null,
        provePostcondition: ((BlockFrame<T>, T) -> LymTerm)? = null,
    ): Pair<T, LymTerm?> {
        val body = ast.checkAsStatementIf {
            finish != null || expected != null && kernel.whnf(frame.scope.context, expected) == CorePrelude.unitType()
        }
        var tail = body.result ?: (body.statements.lastOrNull() as? ReturnStmt)?.value ?: Expr.UnitLiteral(ast.span)
        val ghosts = GhostAssignments(this)
        for ((index, statement) in body.statements.withIndex()) {
            val updated = ghosts.statement(statement, frame.scope) { condition ->
                val type = CorePrelude.boolType()
                val guard = elaborate(condition, frame.scope, type, false)
                if (condition is Expr.Name) frame.scope to termOf(guard) else {
                    frame.append(null, type, guard)
                    frame.scope to bound(0)
                }
            }
            if (updated != null) {
                frame.scope = updated
                continue
            }
            if (statementExtension?.invoke(statement) == true) continue
            val local = frame.scope
            val name: String?
            val annotation: LymTerm?
            val value: Expr
            val ghost: Boolean
            when (statement) {
                is ValStmt -> {
                    name = statement.name
                    annotation = statement.type?.let { localTypeAnnotation(it, local) }
                    value = statement.value
                    ghost = statement.isGhost
                }
                is DestructureValStmt -> {
                    if (statement.isGhost) throw LogicDiagnostic(statement.span, "ghost binding requires ghost elaboration")
                    val product = elaborate(statement.value, local, localLiteralType(statement.value, local), false)
                    val producer = termOf(product)
                    val type = kernel.infer(local.context, producer)
                    val fields = pairBindings(local, statement, type)
                    val position = local.bindings.size
                    val definition = ProgramLocalDefinition(type, producer)
                    frame.append(null, type, product)
                    for ((name, projection) in fields) {
                        val local = frame.scope
                        val depth = local.bindings.size - position
                        val field = project(projection.weaken(depth), definition.use(depth - 1), position)
                        frame.append(name, kernel.infer(local.context, termOf(field)), field)
                    }
                    continue
                }
                is ExprStmt -> {
                    // In a tail block, only the false branch of a returning guard reaches
                    // the suffix. Keep it in that branch so it sees the negative evidence.
                    val guard = statement.expr as? Expr.If
                    val accepted = guard?.thenBranch as? Expr.Block
                    if (tailPosition && finish == null && statementExtension == null &&
                        guard?.elseBranch is Expr.UnitLiteral && accepted != null &&
                        accepted.result == null && accepted.statements.lastOrNull() is ReturnStmt) {
                        val remaining = body.statements.subList(index + 1, body.statements.size)
                        val start = remaining.firstOrNull()?.span?.start ?: body.result?.span?.start ?: guard.span.end
                        val suffix = Expr.Block(remaining, body.result, SourceSpan(start, body.span.end))
                        tail = guard.copy(elseBranch = suffix, span = SourceSpan(guard.span.start, body.span.end))
                        break
                    }
                    name = null
                    annotation = null
                    value = statement.expr
                    ghost = false
                }
                is ReturnStmt -> {
                    if (!tailPosition || index != body.statements.lastIndex || body.result != null) {
                        throw LogicDiagnostic(statement.span, "this fragment supports return only in a function's tail position")
                    }
                    break
                }
                else -> throw LogicDiagnostic(statement.span, "statement is outside the immutable block fragment")
            }
            val groups = initializerGroups(value, local, (statement as? ValStmt)?.type)
            if (value is Expr.Check) {
                val goal = checkGoal(value, local, annotation)
                val proof = checkLocalProof(value, local, goal)
                frame.bindings.add(BlockBinding(name, goal, proofValue(proof)))
                // An anonymous check supplies a fact, not a new variable for
                // subsequent match motives. Refine the checked witness itself.
                val evidence = if (name == null && ghosts.hasVariables) proof.weaken(1) else bound(0)
                frame.scope = local.extend(name, goal, isGhost = ghost, parameterGroups = groups).withFact(evidence)
            } else if (ghost) {
                val (term, type) = checkedGhostInitializer(value, local, annotation)
                frame.append(name, type, ghostValue(term), parameterGroups = groups)
            } else {
                val call = (value as? Expr.Call)?.takeIf { it.gives != null && callProof != null }
                val input = call?.copy(gives = null) ?: value
                val initializer = elaborate(input, local, annotation ?: localLiteralType(input, local), false)
                frame.append(name, localInitializerType(termOf(initializer), local, annotation, value.span), initializer,
                    parameterGroups = groups)
                call?.gives?.let { gives ->
                    frame.scope = bindCallEvidence(frame.scope, gives, name, termOf(initializer).weaken(1),
                        callProof?.invoke(initializer)?.weaken(1))
                }
            }
        }
        val local = frame.scope
        val result = elaborate(tail, local, expected?.weaken(frame.bindings.size), tailPosition)
        val proof = provePostcondition?.invoke(frame, result)?.let { frame.closeTerm(it, termOf) }
        val value = if (finish == null) result else {
            if (body.result != null) frame.append(null, kernel.infer(local.context, termOf(result)), result)
            finish(frame.scope)
        }
        return frame.bindings.foldRight(value, let) to proof
    }

    private fun logicalBlock(ast: Expr.Block, scope: LogicScope, expected: LymTerm?, tailPosition: Boolean = false): LymTerm =
        block(ast, BlockFrame(scope, ::bindLogicalBlockLocal), expected, tailPosition, { it },
            { value, local, type, isTail -> if (isTail) logicalTail(value, local, type) else expr(value, local, type) },
            { it },
            { it },
            { member, receiver, _ -> member.apply(receiver) },
            let = ::logicalLet,
        ).first

    private fun bindLogicalBlockLocal(local: LogicScope, binding: BlockBinding<LymTerm>): LogicScope {
        if (binding.name != null && binding.parameterGroups != null) {
            return local.bindProgramLocal(binding.name, binding.type, binding.initializer, parameterGroups = binding.parameterGroups)
        }
        val extended = local.extend(binding.name, binding.type)
        val name = binding.name ?: return extended
        val use = LymTerm.Let(name, binding.type, binding.initializer, bound(0))
        return extended.withAlias(name, use.weaken(1))
    }

    private fun logicalLet(binding: BlockBinding<LymTerm>, body: LymTerm): LymTerm =
        LymTerm.Let(binding.name, binding.type, binding.initializer, body)

    private fun logicalContext(ast: Expr.WithContext, scope: LogicScope, expected: LymTerm?, tailPosition: Boolean = false): LymTerm =
        contextBlock(ast, scope, expected, tailPosition, { it }, ::logicalLet) { value, local, type, isTail ->
            if (isTail) logicalTail(value, local, type) else expr(value, local, type)
        }

    private fun logicalTail(ast: Expr, scope: LogicScope, expected: LymTerm?): LymTerm = when (ast) {
        is Expr.Block -> logicalBlock(ast, scope, expected, tailPosition = true)
        is Expr.WithContext -> logicalContext(ast, scope, expected, tailPosition = true)
        is Expr.If -> logicalConditional(ast, scope, expected, ::logicalTail)
        is Expr.When -> elimination.match(ast, scope, expected, ::logicalTail)
        else -> expr(ast, scope, expected)
    }

    internal fun logicalConditional(
        ast: Expr.If, scope: LogicScope, expected: LymTerm?, elaborateCase: (Expr, LogicScope, LymTerm?) -> LymTerm,
    ): LymTerm {
        val proposition = conditionProposition(ast.condition, scope)
            ?: return elimination.conditional(ast, scope, expected, elaborateCase)
        val decided = decideLogicalCondition(proposition, scope, ast.condition.span)
        return elimination.decisionConditional(ast, scope, expected, decided, elaborateCase)
    }

    private fun decideLogicalCondition(proposition: PropositionCondition, scope: LogicScope, span: SourceSpan): LymTerm {
        val target = decisionType(proposition.term)
        val lexical = lexicalDecision(target, scope, span)
        if (lexical != null) return bound(scope.bindings.lastIndex - lexical)
        proposition.negatedOperand?.let { operand ->
            return negateDecision(operand.term, decideLogicalCondition(operand, scope, span), span)
        }
        memberDecision(proposition.term, target, scope, span)?.let { return it.term }
        return defaultDecision(proposition.term, target, scope, span).call.term()
    }

    fun checkGoal(check: Expr.Check, scope: LogicScope, annotation: LymTerm? = null): LymTerm {
        val goal = proposition(check.proposition, scope)
        if (annotation != null && !kernel.isTypeDefEq(scope.context, goal, annotation)) {
            throw LogicDiagnostic(check.span, "check proposition differs from the declared evidence type")
        }
        return goal
    }

    fun checkLocalProof(statement: Expr.Check, scope: LogicScope, goal: LymTerm): LymTerm = try {
        kernel.checkTerm(scope.context, goal, prop())
        val proof = statement.proof?.let { prove(it, scope, goal) } ?: run {
            observeGoal(statement.span, scope, goal)
            proofs.assumption(scope, goal)
                ?: Equality.read(kernel.whnf(scope.context, goal))?.let { CorePrelude.eqRefl(it.carrier, it.left, it.level) }
                ?: throw LogicDiagnostic(statement.span, "no local proof for check")
        }
        try {
            kernel.checkTerm(scope.context, proof, goal)
            proof
        } catch (original: CoreKernelException) {
            val actual by lazy(LazyThreadSafetyMode.NONE) { kernel.infer(scope.context, proof) }
            scope.constructorEquations().firstNotNullOfOrNull { path ->
                val equality = Equality.read(kernel.infer(scope.context, path)) ?: return@firstNotNullOfOrNull null
                val binder = equality.left as? LymTerm.BVar ?: return@firstNotNullOfOrNull null
                if (!goal.usesOuterBinder(binder.index)) return@firstNotNullOfOrNull null
                val rewritten = rewriteEqualityGoal(kernel, scope.context, goal, equality, path, RewriteDirection.FORWARD)
                    ?: return@firstNotNullOfOrNull null
                if (!kernel.isTypeDefEq(scope.context, actual, rewritten.goal)) return@firstNotNullOfOrNull null
                LymTerm.App(rewritten.transport, proof).also { kernel.checkTerm(scope.context, it, goal) }
            } ?: throw original
        }
    } catch (error: CoreKernelException) {
        throw LogicDiagnostic(statement.span, "check failed: ${error.message}")
    }

    private fun programRead(
        field: Expr.Field, applied: Expr.TypeApply?, scope: LogicScope, expected: LymTerm?,
        genericCount: Int,
    ): PureValue {
        val operand = programOperand(field.target, scope, genericCount)
        val receiver = synthesize { operand.build(null) }
        if (receiver != null) {
            val receiverType = kernel.whnf(scope.context, kernel.infer(scope.context, receiver.term))
            if (applied == null) {
                programDeclaredProperty(scope, field, receiver, receiverType, receiver, expected)?.let { return it.first }
            } else {
                val path = inheritance.member(scope, receiver.term, receiverType, field.name, field.span)
                if (path?.derived != null) return programDerived(scope, path, receiver, field.span, expected, applied)
            }
            nominalTypeHead(receiverType)?.let { checkNominalCall(it.name, field.name, field.span) }
        }
        val argument = if (receiver == null) operand else ProgramOperand(operand.span) { type ->
            programView(scope, receiver, type, field.target.span) ?: receiver
        }
        return checkNotNull(programExtensionProperty(field, applied, scope, expected, argument))
    }

    /** The receiver has already been evaluated at the effect program point. */
    fun programEvaluatedRead(
        field: Expr.Field, receiver: PureValue, receiverType: LymTerm, logicalReceiver: PureValue,
        scope: LogicScope, expected: LymTerm?, evaluation: ProgramCallEvaluation,
    ): Pair<PureValue, LymTerm?>? {
        programDeclaredProperty(scope, field, receiver, receiverType, logicalReceiver, expected, evaluation)?.let { return it }
        val argument = ProgramOperand(field.target.span) { type ->
            val view = programView(scope, receiver, type, field.target.span, evaluation)
            if (view == null) logicalReceiver else evaluation.retain(view, field.target.span)
        }
        val ordered = OrderedCall(evaluation, listOf(field.target), mapOf(0 to receiverType))
        return programExtensionProperty(field, null, scope, expected, argument, ordered, fallback = { null })?.let { it to null }
    }

    private fun programDeclaredProperty(
        scope: LogicScope, field: Expr.Field, receiver: PureValue, receiverType: LymTerm, logicalReceiver: PureValue,
        expected: LymTerm?, evaluation: ProgramCallEvaluation? = null,
    ): Pair<PureValue, LymTerm?>? {
        programRecordField(scope, logicalReceiver, receiverType, field, expected, evaluation)?.let { return it to null }
        programStableField(scope, receiver, receiverType, field)?.let { return it }
        val getter = pureGetter(scope, receiverType, field) ?: return null
        onLookup(field.name, field.span, listOf(getter.name))
        val argument = ProgramOperand(field.target.span) { type ->
            val view = programView(scope, receiver, type, field.target.span, evaluation)
            if (view == null) logicalReceiver else evaluation?.retain?.invoke(view, field.target.span) ?: view
        }
        return withinCall {
            programNamedApplication(getter.name, field.name, null, listOf(argument), field.span, scope, expected,
                explicitCall = true, inferredOwnerArguments = getter.ownerParameterCount)
        } to null
    }

    private fun programExtensionProperty(
        field: Expr.Field, applied: Expr.TypeApply?, scope: LogicScope, expected: LymTerm?, argument: ProgramOperand,
        ordered: OrderedCall? = null, fallback: ((LogicDiagnostic) -> PureValue?)? = null,
    ): PureValue? {
        val candidates = receiverCandidates(field.name, 0, property = true)
        onLookup(field.name, field.span, candidates)
        return overload(field.name, field.span, candidates, evaluation = ordered?.evaluation, fallback = fallback) {
            programNamedApplication(it, field.name, applied, listOf(argument), field.span, scope, expected,
                explicitCall = true, ordered = ordered)
        }
    }

    private fun programApply(
        ast: Expr.Call,
        scope: LogicScope,
        genericCount: Int,
        evaluation: ProgramCallEvaluation?,
    ): PureValue {
        if (ast.args.isEmpty()) throw LogicDiagnostic(ast.span, "application of a function value needs an argument")
        if (evaluation == null) {
            if (ast.callee is Expr.Call) directDynamicCall(ast, genericCount, scope, null)?.let { return it }
            val function = programValue(ast.callee, scope, null, genericCount)
            val callable = programCallable(scope, function, ast.callee.span, genericCount)
            return applyProgram(callable, ast.args.map { programOperand(it, scope, genericCount) }, scope,
                alias = expressionGroups(ast.callee, scope), using = ast.using)
        }
        return applyEvaluatedFunction(ast, orderedArgument(evaluation, ast.callee, null), genericCount, evaluation)
    }

    /** Resolve the first group in isolation. Later arguments cannot disambiguate its overloads. */
    fun directDynamicCall(
        call: Expr.Call, genericCount: Int, scope: LogicScope, evaluation: ProgramCallEvaluation?,
    ): PureValue? {
        if (parameterGroups.isEmpty() || call.callee !is Expr.Call) return null
        val following = mutableListOf<Expr.Call>()
        var first = call
        while (true) {
            val previous = first.callee as? Expr.Call ?: break
            following.add(first)
            first = previous
        }
        val base = (first.callee as? Expr.TypeApply)?.callee ?: first.callee
        val head = logicName(base)?.let { lexicalCallHead(it, scope, base.span) } ?: return null
        if (head.shadowed && first.callee is Expr.Name && evaluation != null) {
            val slot = scope.runtimeLocal(head.spelling, base.span)?.let(scope::localPosition) ?: return null
            val prefix = scope.dynamicGroupCalls[slot] ?: return null
            if (prefix.next + following.size >= prefix.groups.sizes.size) return null
            val saved = orderedArgument(evaluation, base, null)
            if ((saved.sir as? SirValue.Local)?.index != slot) return null
            return withinCall {
                applyDynamicGroups(prefix, listOf(first) + following.asReversed(), scope, genericCount, evaluation, saved)
            }
        }
        if (!head.isQualified) return null
        for (binding in head.candidates) {
            val groups = parameterGroups[binding.name] ?: return null
            if (groups.sizes.size <= following.size) return null
            // In a pure body the arguments of a stored prefix must still run at its creation.
            if (evaluation == null && groups.sizes.size != following.size + 1) return null
            val signature = checkedCallable(binding.name) ?: return null
            if (signature.phase != CallPhase.PROGRAM || signature.requirements.none { it.runtime != null }) return null
        }
        if (first.gives != null) throw LogicDiagnostic(first.span, "this call does not support a gives assertion")
        val operands = first.args.map { programOperand(it, scope, genericCount) }
        val ordered = evaluation?.let { OrderedCall(it, first.args) }
        return namedCall(head, operands.size, first.span, evaluation) { target ->
            programNamedApplication(target, head.spelling, first.callee as? Expr.TypeApply, operands, first.span, scope,
                expected = null, explicitCall = true, using = first.using, labels = first.argumentNames, ordered = ordered) { prefix ->
                applyDynamicGroups(prefix, following.asReversed(), scope, genericCount, evaluation)
            }
        }
    }

    private fun groupOperands(
        ast: Expr.Call, scope: LogicScope, genericCount: Int, evaluation: ProgramCallEvaluation?,
    ): List<ProgramOperand> {
        rejectNamedArguments(ast.argumentNames, ast.span)
        if (ast.gives != null) throw LogicDiagnostic(ast.span, "this call does not support a gives assertion")
        if (ast.args.isEmpty()) throw LogicDiagnostic(ast.span, "application of a function value needs an argument")
        if (evaluation == null) return ast.args.map { programOperand(it, scope, genericCount) }
        return ast.args.map { argument ->
            ProgramOperand(argument.span, { expr(argument, evaluation.scope(), it) }, argument) { type ->
                orderedArgument(evaluation, argument, type)
            }
        }
    }

    private fun dynamicGroupValue(prefix: DynamicGroupCall, scope: LogicScope, span: SourceSpan): PureValue {
        val count = prefix.signature.explicitParameterCount + prefix.signature.requirements.size
        return programFunctionValue(prefix.declaration, prefix.checked, count - prefix.checked.arguments.size, scope, span,
            captured = prefix.inputs).copy(dynamicGroup = prefix)
    }

    /** Arguments still run a group at a time. Only an escaping prefix needs a runtime function value. */
    private fun applyDynamicGroups(
        start: DynamicGroupCall, calls: List<Expr.Call>, scope: LogicScope, genericCount: Int,
        evaluation: ProgramCallEvaluation?, saved: PureValue? = null,
    ): PureValue {
        val name = start.declaration.name.sourceDeclarationSpelling()
        val current = evaluation?.scope ?: { scope }
        var prefix = start
        for (ast in calls) {
            val operands = groupOperands(ast, current(), genericCount, evaluation)
            checkGroup(name, prefix.groups, operands.size, ast.span, prefix.next)
            val final = prefix.next == prefix.groups.sizes.lastIndex
            if (!final) rejectUsing(ast.using)
            val function = if (prefix === start && saved != null) saved.term else prefix.checked.term()
            val (term, arguments) = applyOperands(function, operands, current(), evaluation?.scope)
            prefix = prefix.advance(term, arguments, current())
            if (final) {
                val proofs = requirementProofPositions(prefix.signature.requirements, ast.using)
                return programCallWithGuards(prefix.declaration, prefix.checked, prefix.signature, prefix.inputs,
                    proofs, current, evaluation, ast.span)
            }
            if (saved != null && calls.size == 1) {
                return PureValue(SirValue.Apply(saved.sir, arguments), term, dynamicGroup = prefix)
            }
        }
        return dynamicGroupValue(prefix, current(), calls.last().span)
    }

    fun applyEvaluatedFunction(
        ast: Expr.Call, function: PureValue, genericCount: Int, evaluation: ProgramCallEvaluation,
    ): PureValue {
        val callable = programCallable(evaluation.scope(), function, ast.callee.span, genericCount, evaluation)
        val functionScope = evaluation.scope()
        val prefix = (callable.sir as? SirValue.Local)?.let { functionScope.dynamicGroupCalls[it.index] }
        if (prefix != null) return applyDynamicGroups(prefix, listOf(ast), functionScope, genericCount, evaluation, callable)
        return applyProgram(callable, groupOperands(ast, functionScope, genericCount, evaluation), functionScope, evaluation.scope,
            expressionGroups(ast.callee, functionScope), ast.using)
    }

    private fun programCallable(
        scope: LogicScope, function: PureValue, span: SourceSpan, genericCount: Int, evaluation: ProgramCallEvaluation? = null,
    ): PureValue {
        val selected = callableCoercion(scope, function.term, span, runtime = true) ?: return function
        val converted = applyProgramCoercion(scope, selected, function, span, genericCount)
        return evaluation?.retain?.invoke(converted, span) ?: converted
    }

    private fun applyProgram(
        function: PureValue,
        operands: List<ProgramOperand>,
        scope: LogicScope,
        currentScope: (() -> LogicScope)? = null,
        alias: ApplicationGroups? = null,
        using: List<RequireArgument> = emptyList(),
    ): PureValue {
        if (operands.isEmpty()) return function
        val span = operands.first().span
        val contract = alias?.totalContract
        val packet = if (contract?.hasPostcondition == true)
            contract.refinement(kernel, scope, kernel.infer(scope.context, function.term), span) else null
        val selected = if (packet == null) function else callbackResultProjection(packet, span).programValue(function)
        val evidence = when {
            contract != null -> CallbackEvidence(scope, currentScope, packet?.property(function.term) { effectArgumentAccessor(it, span) })
            function.remainingPostGroups > 0 -> CallbackEvidence(scope, currentScope, function.postconditionProof)
            else -> null
        }
        val proofs = returnedRequirements(selected.term, scope, operands.size, span, alias, using,
            if (evidence == null) currentScope else evidence::atEntry)
        if (function.sir is SirValue.Proof) {
            val arguments = operands.map { LogicArgument(it.span, it::logicalTerm) } + proofs
            val term = applyChecked(kernel, scope.context, function.term, arguments)
            if (!isProofType(scope, kernel.infer(scope.context, term))) {
                throw LogicDiagnostic(operands.last().span, "a proof application must produce evidence")
            }
            return PureValue(SirValue.Proof(term), term)
        }
        val inputs = if (proofs.isEmpty()) operands else operands + proofs.map { proof ->
            ProgramOperand(proof.span) { goal ->
                val term = checkNotNull(proof.build)(goal)
                PureValue(SirValue.Proof(term), term)
            }
        }
        val (term, arguments) = applyOperands(selected.term, inputs, scope, currentScope, evidence)
        return PureValue(SirValue.Apply(selected.sir, arguments), term, evidence?.postcondition,
            argumentFacts = evidence?.operandFacts().orEmpty(),
            remainingPostGroups = (function.remainingPostGroups - 1).coerceAtLeast(0))
    }

    /** A partial application still owes the later inputs of its theorem. */
    private inline fun PureValue.forEachArgumentFact(scope: LogicScope, added: Int, emit: (LymTerm) -> Unit) {
        argumentFacts.forEach { emit(it.weaken(added)) }
        if (remainingPostGroups == 0 && postconditionProof != null) {
            kernel.resultFacts(scope, postconditionProof.weaken(added)).forEach(emit)
        }
    }

    /** Facts are scoped to this application. Each operand is evaluated once, before
     * the erased proof slots; its term also instantiates the selected function's law. */
    private inner class CallbackEvidence(
        private val initial: LogicScope, private val current: (() -> LogicScope)?, var postcondition: LymTerm?,
    ) {
        private val facts = mutableListOf<Pair<Int, LymTerm>>()
        fun accept(argument: PureValue, added: Int, depth: Int) {
            argument.forEachArgumentFact(current?.invoke() ?: initial, 0) { facts.add(depth to it) }
            postcondition = postcondition?.let { LymTerm.App(it.weaken(added), argument.term) }
        }

        fun operandFacts(entry: LogicScope = current?.invoke() ?: initial): List<LymTerm> =
            facts.map { (depth, proof) -> proof.weaken(entry.bindings.size - depth) }

        fun atEntry(): LogicScope {
            val entry = current?.invoke() ?: initial
            return operandFacts(entry).fold(entry) { local, proof -> local.withFact(proof) }
        }
    }

    private fun applyProgram(
        function: LymTerm,
        operands: List<ProgramOperand>,
        scope: LogicScope,
        currentScope: (() -> LogicScope)? = null,
        applied: (List<SirValue>) -> SirValue,
    ): PureValue {
        val (term, arguments) = applyOperands(function, operands, scope, currentScope)
        return PureValue(applied(arguments), term)
    }

    private fun applyOperands(
        function: LymTerm, operands: List<ProgramOperand>, scope: LogicScope, currentScope: (() -> LogicScope)?,
        evidence: CallbackEvidence? = null,
    ): Pair<LymTerm, List<SirValue>> {
        if (operands.isEmpty()) return function to emptyList()
        var term = function
        var context = scope.context
        var signature = kernel.infer(context, term)
        val depths = currentScope?.let { IntArray(operands.size) }
        val arguments = operands.mapIndexed { i, operand ->
            val binder = kernel.whnf(context, signature) as? LymTerm.Pi
                ?: throw LogicDiagnostic(operand.span, "program application needs a function value")
            val argument = operand.build(binder.domain)
            val extended = currentScope?.invoke()?.context ?: context
            val added = extended.size - context.size
            val currentBinder = binder.weaken(added) as LymTerm.Pi
            term = term.weaken(added)
            context = extended
            kernel.checkArgument(context, argument.term, currentBinder.domain, operand.span)
            evidence?.accept(argument, added, context.size)
            term = LymTerm.App(term, argument.term)
            signature = currentBinder.codomain.instantiateArguments(listOf(argument.term))
            depths?.set(i, context.size)
            argument.sir
        }
        val scopedArguments = if (depths == null) arguments else arguments.mapIndexed { i, argument ->
            weakenStaticOperand(argument, context.size - depths[i])
        }
        return term to scopedArguments
    }

    private fun programApplication(
        callee: Expr,
        arguments: List<Expr>,
        span: SourceSpan,
        scope: LogicScope,
        expected: LymTerm?,
        genericCount: Int,
        explicitCall: Boolean = false,
        using: List<RequireArgument> = emptyList(),
        labels: List<String?> = emptyList(),
        callEvaluation: ProgramCallEvaluation? = null,
    ): PureValue {
        val applied = callee as? Expr.TypeApply
        val base = applied?.callee ?: callee
        if (base is Expr.Name && scope.interfaceReceiver != null && scope.local(base.value) == null &&
            inheritance.implicitMember(scope, base.value, base.span) != null) {
            val member = Expr.Field(Expr.Name("this", base.span), base.value, base.span)
            return programApplication(applied?.copy(callee = member) ?: member, arguments, span, scope, expected,
                genericCount, explicitCall, using, labels, callEvaluation)
        }
        val head = logicName(base)?.let { lexicalCallHead(it, scope, base.span) }
        val operands = arguments.map { programOperand(it, scope, genericCount) }
        if (base is Expr.Field && head?.isQualified != true) {
            if (!explicitCall) rejectNamedArguments(labels, span)
            val parent = pureSuperCall(base, scope)
            if (!explicitCall) {
                if (parent == null) return programRead(base, applied, scope, expected, genericCount)
                if (!isGetter(parent.method.name)) throw LogicDiagnostic(span, "super.${base.name} needs a direct method call")
            }
            val target = if (parent == null) base.target else Expr.Name("this", base.target.span)
            val argument = programOperand(target, scope, genericCount)
            val ordered = callEvaluation?.let { OrderedCall(it, listOf(target) + arguments) }
            val nominal = if (parent != null) argument.build(parent.receiverType) to parent.method
            else declaredReceiver(scope, base.name, span, { argument.build(null) }, PureValue::term) { value, path ->
                if (path.derived != null) {
                    return programDerived(scope, path, value, span, expected, applied, operands, using, labels,
                        read = false, ordered = ordered)
                }
                rejectNamedArguments(labels, span)
                rejectUsing(using)
                if (applied != null) throw LogicDiagnostic(span, "record field '${base.name}' has no explicit type arguments")
                checkRuntimeField(path.steps.last().field, span)
                if (callEvaluation != null && operands.isNotEmpty()) {
                    return programApply(Expr.Call(base, arguments, span), scope, genericCount, callEvaluation)
                }
                val function = programCallable(scope, path.programValue(value), base.span, genericCount)
                return applyProgram(function, operands, scope)
            }
            val method = nominal?.second ?: callEvaluation?.declaredResult?.invoke(target)?.let { type ->
                lookupPureNominalMember(scope, type, base.name, span)
            }
            if (method != null) {
                rejectNamedArguments(labels, span)
                if (explicitCall && isGetter(method.name)) {
                    rejectUsing(using)
                    if (operands.isEmpty()) throw LogicDiagnostic(span, "read computed property '${base.name}' without parentheses")
                    return programApply(Expr.Call(callee, arguments, span), scope, genericCount, callEvaluation)
                }
                onLookup(base.name, span, listOf(method.name))
                val receiver = nominal?.first?.let { value ->
                    ProgramOperand(argument.span, source = target) { type -> programView(scope, value, type, argument.span) ?: value }
                } ?: argument
                return withinCall {
                    programNamedApplication(method.name, base.name, applied, listOf(receiver) + operands, span, scope, expected,
                        explicitCall = true, using = using, inferredOwnerArguments = method.ownerParameterCount, ordered = ordered,
                        ownerArguments = parent?.let { familyApplication(it.receiverType).second })
                }
            }
            val candidates = receiverCandidates(base.name, arguments.size, property = false)
            onLookup(base.name, span, candidates)
            val typedReceiver = if (callEvaluation == null && candidates.size > 1) synthesize { argument.build(null) } else null
            val receiver = if (typedReceiver == null) argument else ProgramOperand(argument.span, source = base.target) { type ->
                programView(scope, typedReceiver, type, argument.span) ?: typedReceiver
            }
            return overload(base.name, span, candidates, evaluation = callEvaluation, fallback = { failure ->
                if (applied != null || operands.isEmpty() || using.isNotEmpty() || labels.isNotEmpty()) throw failure
                // A function-valued field must be evaluated before the written operands, like a local closure.
                if (callEvaluation != null) {
                    return@overload programApply(Expr.Call(base, arguments, span), scope, genericCount, callEvaluation)
                }
                val callable = try {
                    programRead(base, null, scope, null, genericCount)
                } catch (pending: LogicPendingDeclaration) {
                    throw pending
                } catch (problem: LogicDiagnostic) {
                    throw if (candidates.isEmpty() || problem is AmbiguousInheritance || problem is IncompleteInstanceSearch) problem else failure
                }
                applyProgram(programCallable(scope, callable, base.span, genericCount), operands, scope)
            }) {
                programNamedApplication(it, base.name, applied, listOf(receiver) + operands, span, scope, expected,
                    explicitCall = true, using = using, labels = labels.withReceiver(), ordered = ordered)
            }
        }
        if (head == null) throw LogicDiagnostic(span, "expected a named constructor or total program function")
        val spelling = head.spelling
        if (head.shadowed) {
            throw LogicDiagnostic(span, "local function calls require closure lowering")
        }
        if (!explicitCall) {
            val resolved = resolveLogicName(spelling, span, head.candidates, onLookup)
            return withinCall {
                programNamedApplication(resolved, spelling, applied, operands, span, scope, expected, explicitCall = false)
            }
        }
        return namedCall(head, operands.size, span, callEvaluation) { target ->
            val recursor = kernel.environment.lookupRecursorByName(target)
            if (recursor == null) programNamedApplication(target, spelling, applied, operands, span, scope, expected,
                explicitCall = true, using = using, labels = labels,
                ordered = callEvaluation?.let { OrderedCall(it, arguments) },
                allowPartial = callEvaluation == null && head.candidates.distinctBy { it.name }.size == 1)
            else {
                rejectNamedArguments(labels, span)
                rejectUsing(using)
                programRecursorCall(recursor, applied, arguments, span, scope, expected, genericCount)
            }
        }
    }

    private fun programRecursorCall(
        recursor: CoreRecursor,
        applied: Expr.TypeApply?,
        arguments: List<Expr>,
        span: SourceSpan,
        scope: LogicScope,
        expected: LymTerm?,
        genericCount: Int,
    ): PureValue {
        if (kernel.environment.lookupInductive(recursor.inductiveName)?.nestedRecursor === recursor) {
            throw LogicDiagnostic(span, "nested elimination requires a logical position")
        }
        if (recursor.constructorCases.any { ghostParametersOf(it.constructorName).isNotEmpty() }) {
            throw LogicDiagnostic(span, "explicit elimination of ghost fields requires a logical position")
        }
        val types = applied?.args.orEmpty()
        val fixed = recursor.fixedArgumentCount
        if (types.size > fixed || arguments.size < fixed - types.size) {
            throw LogicDiagnostic(span, "eliminator '${recursor.recursorName}' needs all $fixed operands")
        }
        val major = arguments.getOrNull(recursor.targetArgumentOffset - types.size) as? Expr.Name
        val erased = if (major != null && scope.isGhostLocal(major.value)) {
            recursor.erasedIndexRecursion(kernel.environment)
                ?: throw LogicDiagnostic(major.span, "this eliminator cannot erase its ghost major premise")
        } else null
        val values = arrayOfNulls<SirValue>(fixed)
        // The formal telescope identifies motives and type parameters before level inference.
        val typeBindings = typeBindings(recursor.declaration.type, fixed)
        val operands = List(fixed) { index ->
            val typeBinding = typeBindings[index]
            if (index < types.size) {
                val ast = types[index]
                if (!typeBinding) throw LogicDiagnostic(ast.span, "this eliminator operand requires a value argument")
                LogicArgument(ast.span) { domain ->
                    typeTerm(ast, scope, domain).also { values[index] = SirValue.TypeValue(it) }
                }
            } else {
                val ast = arguments[index - types.size]
                val input = programOperand(ast, scope, genericCount)
                LogicArgument(input.span) { domain ->
                    val value = when {
                        typeBinding -> input.typeValue(domain)
                        erased == null -> input.build(domain)
                        index < recursor.caseArgumentOffset || index == recursor.targetArgumentOffset -> input.ghostValue(domain)
                        index == recursor.caseArgumentOffset -> {
                            val case = recursor.constructorCases.single()
                            val minor = ast as? Expr.Lambda
                            if (minor == null || minor.params.size != case.fieldCount + case.recursiveFields.size) {
                                throw LogicDiagnostic(ast.span, "an eliminator with a ghost major premise needs an inline case with all its binders")
                            }
                            programLambda(minor, scope, domain, genericCount, ghostParameter = erased.recursiveField)
                        }
                        else -> input.build(domain)
                    }
                    values[index] = value.sir
                    value.term
                }
            }
        }
        val remaining = arguments.drop(fixed - types.size)
        val resolved = LogicApplication(kernel, universeParams, scope.context, recursor.declaration, applied?.universeArgs?.map(::levelTerm),
            operands, span).solveSaturated(expected.takeIf { remaining.isEmpty() })
        val initial = values.map(::checkNotNull)
        val rest = remaining.map { programOperand(it, scope, genericCount) }
        if (erased != null) {
            val eliminated = SirValue.RecursorCall(resolved.callee.name, resolved.callee.levels, initial)
            return applyProgram(PureValue(eliminated, resolved.term()), rest, scope)
        }
        return applyProgram(resolved.term(), rest, scope) { arguments ->
            SirValue.RecursorCall(resolved.callee.name, resolved.callee.levels, initial + arguments)
        }
    }

    private fun typeBindings(signature: LymTerm, count: Int): List<Boolean> {
        var context = CoreContext.empty
        var type = signature
        return List(count) {
            val binder = type as LymTerm.Pi
            val isType = kernel.isTypeBinding(context, binder.domain)
            context = context.extend(binder.nameHint, binder.domain)
            type = binder.codomain
            isType
        }
    }

    private fun programNamedApplication(
        resolved: LName,
        spelling: String,
        applied: Expr.TypeApply?,
        arguments: List<ProgramOperand>,
        span: SourceSpan,
        scope: LogicScope,
        expected: LymTerm?,
        explicitCall: Boolean,
        using: List<RequireArgument> = emptyList(),
        labels: List<String?> = emptyList(),
        inferredOwnerArguments: Int = 0,
        ownerArguments: List<LymTerm>? = null,
        ordered: OrderedCall? = null,
        operatorProjection: CallableSignature? = null,
        allowPartial: Boolean = false,
        continueDynamic: ((DynamicGroupCall) -> PureValue)? = null,
    ): PureValue {
        if (resolved in virtualMembers) rejectVirtualCall(resolved, span)
        val trial = takeCallTrial(resolved)
        val field = checkedAccessor(resolved)
        field?.let { checkRuntimeField(it, span) }
        val target = field?.accessor ?: if (explicitCall) valueCallee(resolved, spelling, span) else resolved
        val recursor = kernel.environment.lookupRecursorByName(target)
        if (recursor != null && kernel.environment.lookupInductive(recursor.inductiveName)?.nestedRecursor === recursor) {
            throw LogicDiagnostic(span, "nested elimination requires a logical position")
        }
        val self = totalDefinition
        if (target == self?.name) {
            rejectNamedArguments(labels, span)
            if (!explicitCall) throw LogicDiagnostic(span, "a structural recursive reference requires a call on a smaller field")
            val requirements = requirementArguments(spelling, self.requirements, using, scope, span,
                permitsRuntimeGuard = span.permitsLanguageExceptions).map { argument ->
                ProgramOperand(argument.span) { type ->
                    val proof = checkNotNull(argument.build)(type)
                    PureValue(SirValue.Proof(proof), proof)
                }
            }
            val generics = applied?.args.orEmpty().map { sourceType(it, scope) }
            val recursion = recursiveCall(scope, self, arguments.size + requirements.size, generics, applied?.universeArgs, span)
            if (recursion is WellFoundedCall) {
                val call = recursion.reference(scope, kernel, span, ::caseOperand)
                val edge = recursion.edge(this, scope, span) { arguments[it].span }
                val proof = ProgramOperand(edge.span) { type ->
                    val term = checkNotNull(edge.build)(type)
                    PureValue(SirValue.Proof(term), term)
                }
                return applyProgram(call.term, arguments + requirements + proof, scope) { SirValue.Apply(call.sir, it) }
            }
            check(recursion is StructuralCall)
            if (recursion.subjectOperand !in arguments.indices) {
                throw LogicDiagnostic(span, "structural recursion requires a smaller value argument")
            }
            val smaller = arguments[recursion.subjectOperand]
            val descent = recursion.descent(kernel, scope, smaller.build(null).term, generics, smaller.span)
            if (descent.arguments.isNotEmpty()) {
                throw LogicDiagnostic(smaller.span, "recursion through a function field requires a logical position")
            }
            val others = arguments.filterIndexed { index, _ -> index != recursion.subjectOperand }
            return applyProgram(descent.hypothesis, others + requirements, scope) { appliedArguments ->
                SirValue.RecursiveCall(recursion.match, descent.field, appliedArguments)
            }
        }
        val callable = if (field == null) checkedCallable(target) else operatorProjection
        if (callable?.phase == CallPhase.EFFECTFUL) {
            throw StaticValueRequired(span, "effectful function '$spelling' needs a checked computation call")
        }
        val declaration = kernel.environment.lookup(target) ?: throw LogicPendingDeclaration(target, span)
        val projectionParameters = field?.let {
            val family = kernel.environment.lookupInductive(it.family) as? LRecordClass
                ?: throw LogicDiagnostic(span, "'${it.projection}' has no checked record family")
            family.parameterCount
        }
        var result = declaration.type
        var telescopeSize = 0
        while (result is LymTerm.Pi) {
            telescopeSize++
            result = result.codomain
        }
        val family = constructorFamily(declaration, result)
        val signature = callable.takeIf { family == null }
        val theorem = declaration.kind.theorem
        val logicalCall = theorem || signature?.phase == CallPhase.LOGIC_ONLY
        if (labels.isNotEmpty() && family !is LRecordClass && !logicalCall && signature?.phase != CallPhase.PROGRAM) {
            throw LogicDiagnostic(span, "named arguments require a checked function call")
        }
        if (!explicitCall) {
            if (projectionParameters != null) {
                return programReference(declaration, projectionParameters, 1, applied, scope, expected, span, field)
            }
            if (!logicalCall && signature != null && !signature.isValue) {
                if (signature.ghostParameters.isNotEmpty()) {
                    throw LogicDiagnostic(span, "'${declaration.name}' needs a direct call to bind its ghost parameters")
                }
                if (signature.requirements.isNotEmpty()) {
                    throw LogicDiagnostic(span, "'${declaration.name}' needs a fully applied call to establish its preconditions")
                }
                val valueCount = signature.explicitParameterCount - signature.genericParameterCount
                return programReference(declaration, signature.genericParameterCount, valueCount, applied, scope, expected, span)
            }
        }
        val (arity, staticCount) = when {
            projectionParameters != null -> (projectionParameters + 1) to projectionParameters
            family != null -> telescopeSize to (implicitParameters[target] ?: family.parameterCount)
            logicalCall -> (signature?.authoredParameterCount ?: telescopeSize) to
                (signature?.genericParameterCount ?: implicitParameters[target] ?: 0)
            else -> {
                if (signature == null) {
                    if (declaration.kind.definition) {
                        throw StaticValueRequired(span, "compile-time value '$spelling' cannot be used as a runtime value")
                    }
                    throw StaticValueRequired(span, "'$spelling' is not a constructor, field access or checked total program call")
                }
                signature.authoredParameterCount to signature.genericParameterCount
            }
        }
        val explicit = applied?.args.orEmpty()
        val guarded = parameterGroups[target]?.takeIf {
            it.sizes.size > 1 && signature?.phase == CallPhase.PROGRAM && signature.requirements.any { it.runtime != null }
        }
        if (guarded != null) {
            rejectUsing(using)
            val worker = checkNotNull(signature)
            if (guarded.sizes.sum() != worker.authoredParameterCount - staticCount ||
                worker.observedFields.isNotEmpty() || worker.contextParameters.isNotEmpty() || worker.ghostParameters.isNotEmpty()) {
                throw LogicDiagnostic(span, "a grouped runtime precondition requires ordinary arguments without heap observations")
            }
        }
        val directCount = guarded?.sizes?.first() ?: (arity - staticCount)
        val ghosts = if (family == null) signature?.ghostParameters.orEmpty().toSet() else ghostParametersOf(target)
        if (family != null && !explicitCall && directCount > 0) {
            if (ghosts.isNotEmpty()) {
                throw StaticValueRequired(span, "constructor '$spelling' needs a direct call to bind its ghost fields")
            }
            return programReference(declaration, staticCount, directCount, applied, scope, expected, span,
                constructorFamily = family.name)
        }
        val partial = allowPartial && labels.isEmpty() && signature?.phase == CallPhase.PROGRAM &&
            signature.requirements.isEmpty() && signature.contextParameters.isEmpty() && signature.ghostParameters.isEmpty() &&
            arguments.size in 1 until directCount
        var writtenSlots: List<Int>? = null
        val contextPlan = when {
            labels.isEmpty() -> signature?.let { contextArgumentPlan(it, arguments.size, span) }
            logicalCall -> null
            family is LRecordClass -> {
                val record = recordArguments(family, labels, arguments.map { it.span }, span)
                writtenSlots = record.writtenSlots
                record.byField
            }
            else -> {
                val contexts = checkNotNull(signature).contextParameters.mapTo(mutableSetOf()) { it - staticCount }
                val slots = namedCallSlots(target, span, labels, arguments.map { it.span }, directCount, contexts, staticCount)
                writtenSlots = slots
                val plan = MutableList<Int?>(directCount) { null }
                slots.forEachIndexed { index, slot -> plan[slot] = index }
                if (plan.indices.any { plan[it] == null && it !in contexts }) {
                    throw LogicDiagnostic(span, "missing argument for '$spelling'")
                }
                plan
            }
        }
        val callOperands = contextPlan?.map { position -> position?.let(arguments::get) } ?: arguments
        val boundMethod = partial && sourceBindings[target]?.member?.derived == true
        if (explicitCall && !boundMethod) parameterGroups[target]?.let { checkGroup(spelling, it, callOperands.size, span) }
        val mayApplyResult = field != null || signature?.phase == CallPhase.PROGRAM
        if (family != null && callOperands.size < directCount) {
            // Partially applied constructors can denote logical functions.
            throw StaticValueRequired(span, "wrong number of arguments for '$spelling'")
        }
        val wrongValueArity = (callOperands.size < directCount && !partial) ||
            (!mayApplyResult && callOperands.size > directCount)
        if (explicit.size + inferredOwnerArguments > staticCount || (labels.isEmpty() && !theorem && wrongValueArity)) {
            throw LogicDiagnostic(span, "wrong number of arguments for '$spelling'")
        }
        val levels = applied?.universeArgs?.map(::levelTerm)
        // Ghost field builders still close over the initial scope, so retain
        // their static path until those fields can use the live telescope.
        val supportsOrdered = signature?.phase == CallPhase.PROGRAM || (family != null && ghosts.isEmpty())
        val orderedCall = ordered?.takeIf { supportsOrdered && (callOperands.size == directCount || operatorProjection != null) }
        fun currentScope() = orderedCall?.evaluation?.scope?.invoke() ?: scope
        val writtenGenerics = List(inferredOwnerArguments) { index ->
            if (ownerArguments == null) LogicArgument(span, null)
            else LogicArgument(span) { ownerArguments[index].weaken(currentScope().bindings.size - scope.bindings.size) }
        } + explicit.map { type ->
            if (type is TypeAst.Hole) LogicArgument(type.span, null)
            else LogicArgument(type.span) { expectedType -> typeTerm(type, currentScope(), expectedType) }
        }
        val generics = writtenGenerics + List(staticCount - writtenGenerics.size) { LogicArgument(span, null) }
        val declaredRequirements = if (guarded == null) signature?.requirements.orEmpty() else emptyList()
        val observedFields = signature?.observedFields.orEmpty()
        val deferContracts = trial != null && (declaredRequirements.isNotEmpty() || using.isNotEmpty())
        val runtimeProofs = if (!deferContracts && orderedCall?.evaluation?.guard != null && span.permitsLanguageExceptions &&
            declaredRequirements.any { it.runtime != null }) {
            val explicitProofs = requirementProofPositions(declaredRequirements, using)
            explicitProofs.takeIf { proofs ->
                declaredRequirements.indices.any { index -> declaredRequirements[index].runtime != null && index !in proofs }
            }
        } else null
        val values = arrayOfNulls<PureValue>(callOperands.size)
        val valueDepths = orderedCall?.let { IntArray(callOperands.size) }
        fun argumentFacts(entry: LogicScope): List<LymTerm> = buildList {
            for (index in 0 until directCount) {
                val value = values[index] ?: continue
                val added = valueDepths?.let { entry.bindings.size - it[index] } ?: 0
                value.forEachArgumentFact(entry, added) { add(it) }
            }
        }
        fun callEntry(): LogicScope {
            val entry = currentScope()
            return argumentFacts(entry).fold(entry) { local, fact -> local.withFact(fact) }
        }
        val requirements = if (runtimeProofs != null || deferContracts || observedFields.isNotEmpty()) emptyList() else
            requirementArguments(spelling, declaredRequirements, using, scope, span,
                permitsRuntimeGuard = !logicalCall && span.permitsLanguageExceptions, scopeOf = ::callEntry)
        var inputGroups: FunctionGrouping.Inputs? = null
        fun resolveGroups(operands: () -> List<Expr?>) {
            inputGroups = resolvedInputs(target, signature?.contextParameters.orEmpty(),
                List(inferredOwnerArguments) { null } + explicit, scope, resolved in primaryConstructors, operands)
        }
        if (logicalCall) {
            fun context(slot: Int) = contextArgument({ scope }, span, trial, slot in ghosts,
                { inputGroups }, slot - staticCount)
            val inputs = if (labels.isEmpty()) {
                generics + callOperands.mapIndexed { index, input ->
                    input?.let { LogicArgument(it.span, it.source, it::logicalTerm).withInputHints(it.source) { scope } }
                        ?: context(staticCount + index)
                }
            } else {
                val operands = arguments.map { LogicArgument(it.span, it.source, it::logicalTerm).withInputHints(it.source) { scope } }
                bindNamedArguments(declaration, sourceBindings[target]?.parameterNames, staticCount, writtenGenerics, operands, labels, span,
                    signature?.contextParameters.orEmpty().toSet(), ::context)
            }
            resolveGroups { inputs.drop(staticCount).map { it.source } }
            val application = LogicApplication(kernel, universeParams, scope.context, declaration, levels, inputs + requirements, span)
            fun proofValue(term: LymTerm): PureValue {
                if (!isProofType(scope, kernel.infer(scope.context, term))) {
                    throw StaticValueRequired(span, "compile-time function '$spelling' cannot be used as a runtime value")
                }
                return PureValue(SirValue.Proof(term), term)
            }
            if (deferContracts) {
                val prefix = application.resolvePrefix(expected, deferredBinders = declaredRequirements.size)
                throw SelectedCallContinuation {
                    proofValue(applyChecked(kernel, scope.context, prefix.term(),
                        requirementArguments(spelling, declaredRequirements, using, scope, span)))
                }
            }
            return proofValue(if (theorem) application.solve(expected) else application.solveSaturated(expected).term())
        }
        resolveGroups { callOperands.map { it?.source } }
        val callArgumentCount = arity + declaredRequirements.size
        val typeBindings by lazy {
            typeBindings(declaration.type, minOf(telescopeSize, callArgumentCount + callOperands.size - directCount))
        }
        val operands = callOperands.mapIndexed { i, input ->
            val binder = staticCount + i + if (i < directCount) 0 else declaredRequirements.size
            fun save(value: PureValue) {
                values[i] = value
                valueDepths?.set(i, currentScope().bindings.size)
            }
            if (input == null) return@mapIndexed contextArgument(::currentScope, span, trial, binder in ghosts,
                { inputGroups }, i, orderedCall?.evaluation, ::save)
            LogicArgument(input.span) { type ->
                val authoredIndex = if (contextPlan == null) i else contextPlan[i]
                val value = when {
                    binder in ghosts -> {
                        val authored = orderedCall?.arguments?.get(checkNotNull(authoredIndex))
                        val logical = if (authored == null) input else programOperand(authored, currentScope(), 0)
                        logical.ghostValue(type)
                    }
                    orderedCall != null && authoredIndex !in orderedCall.pretypedOperands -> {
                        val authored = orderedCall.arguments[checkNotNull(authoredIndex)]
                        if (type == null && typeBindings[binder]) {
                            programOperand(authored, currentScope(), 0).typeValue(null)
                        } else {
                            val evaluation = orderedCall.evaluation
                            val evaluate = if (family == null) evaluation.evaluate else evaluation.evaluateField
                            orderedArgument(evaluation, authored, type, evaluate)
                        }
                    }
                    type == null && typeBindings[binder] -> input.typeValue(null)
                    else -> input.build(type)
                }
                save(value)
                value.term
            }.withInputHints(input.source, { path, _ ->
                val original = checkNotNull(values[i])
                val projected = when {
                    binder in ghosts -> PureValue(SirValue.Ghost(path.term), path.term)
                    orderedCall == null -> path.programValue(original)
                    else -> path.evaluate(original, orderedCall.evaluation, input.span, retainLast = true)
                }
                save(projected)
                projected.term
            }, ::currentScope)
        }
        // The entire explicit telescope can constrain inference. The declared call
        // still executes before the operands applied to its returned function.
        val prefix = generics + operands.take(directCount)
        val application = LogicApplication(kernel, universeParams, scope.context, declaration, levels, if (deferContracts || observedFields.isNotEmpty()) prefix
            else prefix + requirements + operands.drop(directCount), span, fieldConflict)
        val deferred = if (runtimeProofs != null || deferContracts || observedFields.isNotEmpty())
            declaredRequirements.size + observedFields.size else 0
        val expectedResult = expected.takeIf { !deferContracts || callOperands.size == directCount }
        val checked = if (orderedCall == null) application.resolvePrefix(expectedResult, deferredBinders = deferred) else {
            val constraints = buildMap {
                for (slot in callOperands.indices) {
                    val i = if (contextPlan == null) slot else contextPlan[slot] ?: continue
                    val authored = orderedCall.arguments[i]
                    put(staticCount + slot) { type: LymTerm?, formal: LymTerm ->
                        val local = currentScope()
                        val actual = orderedCall.pretypedOperands[i]?.weaken(local.bindings.size - scope.bindings.size) ?:
                            orderedCall.evaluation.declaredResult(authored) ?: probeProgramOperand(authored, local, type, staticCount + slot in ghosts)
                        if (type != null || actual == null) actual
                        else inheritance.inputHint(local, formal, authored.span, actual) ?: actual
                    }
                }
            }
            val order = writtenSlots?.let { slots -> (0 until staticCount).toList() + slots.map { staticCount + it } }
            application.resolvePrefix(expectedResult, { currentScope().context }, constraints, deferredBinders = deferred,
                evaluationOrder = order)
        }
        val finalScope = currentScope()
        val inputs = values.take(directCount).mapIndexed { i, operand ->
            val added = valueDepths?.let { finalScope.bindings.size - it[i] } ?: 0
            weakenStaticOperand(checkNotNull(operand).sir, added)
        }
        if (guarded != null) {
            val worker = checkNotNull(signature)
            if (orderedCall != null || continueDynamic != null) {
                val prefix = DynamicGroupCall(declaration, worker, guarded, 1, checked, inputs, finalScope.bindings.size)
                if (continueDynamic != null) {
                    if (trial != null) throw SelectedCallContinuation { continueDynamic(prefix) }
                    return continueDynamic(prefix)
                }
                return dynamicGroupValue(prefix, finalScope, span)
            }
            val count = worker.explicitParameterCount + worker.requirements.size
            val reference = programFunctionValue(declaration, checked.copy(arguments = checked.arguments.take(staticCount)),
                count - staticCount, finalScope, span)
            if (inputs.isEmpty()) return reference
            return PureValue(SirValue.Apply(reference.sir, inputs),
                checked.arguments.drop(staticCount).fold(reference.term, LymTerm::App))
        }
        if (partial) {
            if (expected != null && !kernel.isTypeDefEq(scope.context, checked.resultType(declaration), expected)) {
                throw LogicDiagnostic(span, "partial application of '$spelling' has the wrong function type")
            }
            if (boundMethod && inputs.singleOrNull() is SirValue.Local) {
                return programFunctionValue(declaration, checked, directCount - 1, scope, span, captured = inputs)
            }
            val reference = programFunctionValue(declaration, checked.copy(arguments = checked.arguments.take(staticCount)),
                directCount, scope, span)
            // Ordinary application evaluates the prefix when the callable is created.
            return PureValue(SirValue.Apply(reference.sir, inputs),
                checked.arguments.drop(staticCount).fold(reference.term, LymTerm::App))
        }
        if (deferContracts) throw SelectedCallContinuation {
            val explicitProofs = requirementProofPositions(declaredRequirements, using)
            val selected = if (signature == null) {
                val constructor = requireNotNull(family)
                PureValue(SirValue.Constructor(constructor.name, target, checked.callee.levels,
                    checked.arguments.take(staticCount), inputs), checked.term())
            } else programCallWithGuards(declaration, checked, signature, inputs, explicitProofs,
                ::currentScope, orderedCall?.evaluation, span)
            applyProgram(selected, arguments.drop(directCount), currentScope())
        }
        if (runtimeProofs != null || observedFields.isNotEmpty()) {
            val selected = programCallWithGuards(declaration, checked, checkNotNull(signature), inputs,
                runtimeProofs ?: requirementProofPositions(declaredRequirements, using), ::currentScope, orderedCall?.evaluation, span)
            return applyProgram(selected, arguments.drop(directCount), currentScope())
        }
        check(checked.arguments.size >= callArgumentCount) { "a direct program call must consume the resolved signature" }
        val static = checked.arguments.take(staticCount)
        val actuals = if (callArgumentCount == arity) inputs else
            inputs + checked.arguments.subList(arity, callArgumentCount).map { SirValue.Proof(it) }
        val value = checked.directValue(static, actuals, field, family?.name)
        val checkedResultCount = checked.arguments.size - callArgumentCount
        val checkedResultArguments = values.slice(directCount until directCount + checkedResultCount).map { checkNotNull(it).sir }
        if (orderedCall != null && operatorProjection != null) {
            // An effect-region application consumes a local function. Project from the
            // chosen receiver once and keep the already evaluated operands in order.
            val function = PureValue(value, checked.copy(arguments = checked.arguments.take(arity)).term())
            val local = orderedCall.evaluation.retain(function, span)
            val added = currentScope().bindings.size - finalScope.bindings.size
            val applied = checked.arguments.drop(arity).fold(local.term) { head, term -> LymTerm.App(head, term.weaken(added)) }
            return PureValue(SirValue.Apply(local.sir, checkedResultArguments.map { weakenStaticOperand(it, added) }), applied)
        }
        val remaining = arguments.drop(directCount + checkedResultCount)
        if (value is SirValue.Call && checkedResultArguments.isEmpty() && remaining.isEmpty()) {
            val result = checkedPureCall(value, checked.arguments)
            return if (result.postconditionProof == null) result else result.copy(argumentFacts = argumentFacts(finalScope))
        }
        return applyProgram(checked.term(), remaining, finalScope) { additionalArguments ->
            val resultArguments = checkedResultArguments + additionalArguments
            if (resultArguments.isEmpty()) value else SirValue.Apply(value, resultArguments)
        }
    }

    private fun programCallWithGuards(
        declaration: LDeclaration, checked: ResolvedApplication, signature: CallableSignature, inputs: List<SirValue>,
        explicit: Map<Int, Expr>, scope: () -> LogicScope,
        evaluation: ProgramCallEvaluation?, span: SourceSpan,
    ): PureValue {
        val staticCount = signature.genericParameterCount
        check(checked.arguments.size == signature.authoredParameterCount && inputs.size == checked.arguments.size - staticCount)
        val authored = checked.arguments.mapIndexed { index, term ->
            PureValue(if (index < staticCount) SirValue.TypeValue(term) else inputs[index - staticCount], term)
        }
        val observed = signature.observedFields.map { path ->
            val field = path.field
            val operand = authored[staticCount + path.parameter]
            val local = operand.sir as? SirValue.Local
            val value = local?.let { evaluation?.fieldValue?.invoke(it, field) }
                ?: scope().entryField(operand.term, field)
                ?: throw LogicDiagnostic(span, "cannot prove requires ${declaration.name}: no current observation of '${field.spelling}'")
            PureValue(SirValue.Ghost(value), value)
        }
        val actuals = authored + observed
        var type = declaration.type
        repeat(signature.explicitParameterCount) { type = (type as LymTerm.Pi).codomain }
        val levels = declaration.universeParameters.zip(checked.callee.levels).toMap()
        val domains = List(signature.requirements.size) {
            val binder = type as? LymTerm.Pi
                ?: throw LogicDiagnostic(span, "missing checked precondition binder for '${declaration.name}'")
            type = binder.codomain
            binder.domain.instantiateLevels(levels)
        }
        val outer = scope()
        val guard = evaluation?.guard
        var facts: GuardedCallFacts? = null
        val selected = establishCallRequirements(RuntimeGuardCallee.Pure(checked.callee.name), signature.requirements,
            domains, actuals, explicit, span, scope, guard, universeSubstitution = levels) { arguments, guarded ->
            val static = arguments.take(staticCount).map(PureValue::term)
            val operands = arguments.drop(staticCount).map(PureValue::sir)
            val certificate = purePostcondition(checked.callee.name)
            // The guarded worker takes every group at once, even if all premises were proved statically.
            val value = checkedPureCall(SirValue.Call(checked.callee.name, checked.callee.levels, static, operands),
                arguments.map(PureValue::term), certificate, remainingGroups = 0)
            if (!guarded) return@establishCallRequirements value
            val head = LymTerm.Const(certificate ?: checked.callee.name, checked.callee.levels)
            val returned = GuardedCallFacts(kernel, outer, head, actuals.map(PureValue::term),
                domains.size, certificate != null)
            facts = returned
            returned.pack(value, arguments.drop(actuals.size).map(PureValue::term), scope, checkNotNull(guard), span)
        }
        return facts?.open(selected, scope(), { effectArgumentAccessor(it, span) }, checkNotNull(guard).remember)
            ?: selected
    }

    private fun checkedPureCall(
        call: SirValue.Call, arguments: List<LymTerm>, certificate: LName? = purePostcondition(call.name),
        remainingGroups: Int = parameterGroups[call.name]?.sizes?.lastIndex ?: 0,
    ): PureValue {
        val term = arguments.fold(LymTerm.Const(call.name, call.universes) as LymTerm, LymTerm::App)
        val proof = certificate?.let { arguments.fold<LymTerm, LymTerm>(LymTerm.Const(it, call.universes), LymTerm::App) }
        return PureValue(call, term, proof, remainingPostGroups = if (proof == null) 0 else remainingGroups)
    }

    private fun orderedArgument(
        evaluation: ProgramCallEvaluation, authored: Expr, type: LymTerm?,
        evaluate: (Expr, LymTerm?) -> PureValue = evaluation.evaluate,
    ): PureValue = programArgument(authored, evaluation.scope(), type) {
        val before = elaborationUsage()
        try {
            evaluate(authored, type)
        } catch (delayed: LogicUnsolved) {
            restoreUsage(before)
            throw delayed
        }
    }

    fun programArgument(authored: Expr, scope: LogicScope, type: LymTerm?, evaluate: () -> PureValue): PureValue {
        if (type != null && (kernel.isTypeBinding(scope.context, type) || isProofType(scope, type))) {
            return programValue(authored, scope, type, 0)
        }
        return evaluate()
    }

    private fun List<PureValue>.weakenOperands(added: Int): List<PureValue> =
        if (added == 0) this else map { it.weakenOperand(added) }

    fun probeProgramOperand(authored: Expr, scope: LogicScope, expected: LymTerm?, ghost: Boolean = false): LymTerm? {
        val before = elaborationUsage()
        return try {
            val term = if (ghost) expr(authored, scope, expected) else programValue(authored, scope, expected, 0).term
            kernel.infer(scope.context, term)
        } catch (pending: LogicPendingDeclaration) {
            throw pending
        } catch (_: LogicDiagnostic) {
            null // Checking the actual argument supplies its own diagnostics.
        } catch (_: CoreKernelException) {
            null
        } finally {
            restoreUsage(before)
        }
    }

    private fun ResolvedApplication.directValue(
        static: List<LymTerm>, inputs: List<SirValue>, field: RecordFieldBinding?, constructorFamily: LName?,
    ): SirValue = when {
        field != null -> SirValue.Projection(field, callee.levels, static, inputs.single())
        constructorFamily != null -> SirValue.Constructor(constructorFamily, callee.name, callee.levels, static, inputs)
        else -> SirValue.Call(callee.name, callee.levels, static, inputs)
    }

    private fun programReference(
        declaration: LDeclaration,
        genericCount: Int,
        valueCount: Int,
        applied: Expr.TypeApply?,
        scope: LogicScope,
        expected: LymTerm?,
        span: SourceSpan,
        field: RecordFieldBinding? = null,
        constructorFamily: LName? = null,
    ): PureValue {
        if (valueCount == 0) throw LogicDiagnostic(span, "nullary program function values are outside this fragment")
        val explicit = applied?.args.orEmpty()
        if (explicit.size > genericCount) {
            throw LogicDiagnostic(span, "wrong number of type arguments for '${declaration.name}'")
        }
        val generics = explicit.map { sourceType(it, scope) } +
            List(genericCount - explicit.size) { LogicArgument(span, null) }
        val resolved = LogicApplication(kernel, universeParams, scope.context, declaration, applied?.universeArgs?.map(::levelTerm),
            generics, span).resolvePrefix(expected)
        val reference = programFunctionValue(declaration, resolved, valueCount, scope, span, field, constructorFamily)
        if (expected != null) try {
            kernel.checkTerm(scope.context, reference.term, expected)
        } catch (failure: CoreKernelException) {
            throw LogicDiagnostic(span, failure.message ?: "function reference has the wrong type")
        }
        return reference
    }

    private fun programFunctionValue(
        declaration: LDeclaration, resolved: ResolvedApplication, valueCount: Int, scope: LogicScope, span: SourceSpan,
        field: RecordFieldBinding? = null, constructorFamily: LName? = null, captured: List<SirValue> = emptyList(),
    ): PureValue {
        val head = resolved.term()
        var local = scope
        var type = resolved.resultType(declaration)
        // The declared value arguments determine when the worker is called, even if it returns a function.
        repeat(valueCount) {
            val binder = kernel.whnf(local.context, type) as LymTerm.Pi
            local = local.extend(binder.nameHint, binder.domain)
            type = binder.codomain
        }
        val positions = scope.bindings.size until local.bindings.size
        val arguments = resolved.arguments.dropLast(captured.size).map { it.weaken(valueCount) }
        val operands = captured.map { weakenStaticOperand(it, valueCount) } +
            positions.map { caseOperand(local, it, span, scope.bindings.size) }
        val body = resolved.directValue(arguments, operands, field, constructorFamily)
        // A named reference retains its authored head in logic. Only a group carrying
        // already evaluated operands needs the explicit closure over that prefix.
        val term = if (captured.isEmpty()) head else {
            val application = positions.fold(head.weaken(valueCount)) { term, position ->
                LymTerm.App(term, bound(local.bindings.lastIndex - position))
            }
            local.lambda(application, scope.bindings.size)
        }
        return PureValue(SirValue.Lambda(positions.map { local.bindings[it].type }, body), term)
    }

    private fun checkRuntimeField(field: RecordFieldBinding, span: SourceSpan) {
        if (field.isGhost) throw StaticValueRequired(span, "ghost field '${field.projection}' cannot be used as a runtime value")
    }

    private fun boolean(ast: Expr.BoolLiteral): LymTerm.Const =
        LymTerm.Const(if (ast.value) trueConstructor else falseConstructor)

    private fun unit(span: SourceSpan): LymTerm.Const {
        if (kernel.environment.lookup(unitConstructor) == null) throw LogicPendingDeclaration(unitConstructor, span)
        return LymTerm.Const(unitConstructor)
    }

    private fun programLambda(
        ast: Expr.Lambda, scope: LogicScope, expected: LymTerm?, genericCount: Int, ghostParameter: Int? = null,
    ): PureValue {
        val contract = expected?.let { grouping.expectedFunction(ast)?.totalContract }
        val packet = contract?.refinement(kernel, scope, checkNotNull(expected), ast.span)
        val bound = bindLambda(ast, scope, packet?.data ?: expected, ghostParameter)
        val (bodyScope, result) = if (contract == null) bound
            else bound.first.openFinalRequirements(bound.second, contract.requirements, ast.span)
        val binders = bodyScope.bindings.drop(scope.bindings.size).map { it.type }
        if (binders.isEmpty()) throw LogicDiagnostic(ast.span, "a program lambda needs a parameter")
        val body = if (packet == null) {
            PureProgramBody(programValue(ast.body, bodyScope, result, genericCount, tailPosition = ast.isParameterGroup))
        } else {
            val block = ast.body as? Expr.Block ?: Expr.Block(emptyList(), ast.body, ast.body.span)
            pureBlock(block, bodyScope, result, genericCount, ast.isParameterGroup) { frame, returned ->
                totalCallbackEvidence(kernel, scope, bodyScope, frame, returned, packet, ast.span)
            }
        }
        val start = scope.bindings.size
        val lambda = PureValue(SirValue.Lambda(binders, body.value.sir), bodyScope.lambda(body.value.term, start))
        return if (packet == null) lambda else packet.certified(lambda, bodyScope.lambda(checkNotNull(body.postconditionProof), start))
    }

    private fun bindLambda(
        ast: Expr.Lambda, scope: LogicScope, expected: LymTerm?, ghostParameter: Int? = null,
    ): Pair<LogicScope, LymTerm?> {
        var body = scope
        var target = expected
        for ((index, parameter) in ast.params.withIndex()) {
            val pi = target?.let { kernel.whnf(body.context, it) as? LymTerm.Pi }
            val input = if (parameter.type is TypeAst.Hole) {
                pi?.domain ?: throw LogicUnsolved(parameter.span, "unresolved lambda parameter '${parameter.name}'")
            } else typeAnnotation(parameter.type, body)
            body = body.extend(parameter.name, input, isGhost = index == ghostParameter,
                parameterGroups = totalParameterGroups(parameter.type, input) ?: grouping.lambdaInput(ast, index).applicationGroups())
            target = pi?.codomain
        }
        if (ast.isParameterGroup && (ast.body as? Expr.Lambda)?.isParameterGroup != true) {
            val names = totalDefinition?.finalRequirementNames.orEmpty()
            if (names.isNotEmpty()) return body.openFinalRequirements(target, names, ast.span)
        }
        return body to target
    }

    fun logicalDefinition(body: Expr, scope: LogicScope, result: LymTerm, staticCount: Int, name: LName): LymTerm =
        elimination.structuralMatch(body, scope, result, staticCount)?.let { elimination.structuralDefinition(it, name, ::logicalTail) }
            ?: scope.lambda(logicalTail(body, scope, result))

    fun programDefinition(
        body: Expr,
        scope: LogicScope,
        result: LymTerm,
        staticCount: Int,
        name: LName,
        onImperativePostcondition: ((LogicScope, PureValue) -> LymTerm)? = null,
    ): PureProgramBody {
        if (body is Expr.Block) return pureBlock(body, scope, result, staticCount, tailPosition = true,
            provePostcondition = onImperativePostcondition?.let { prove -> { frame, value -> prove(frame.scope, value) } })
        // The structural recursor currently generalizes ordinary parameters as runtime lambda binders.
        if (scope.bindings.indices.any(scope::isGhostBinding)) {
            return PureProgramBody(programValue(body, scope, result, staticCount, tailPosition = true))
        }
        val root = elimination.structuralMatch(body, scope, result, staticCount)
            ?: return PureProgramBody(programValue(body, scope, result, staticCount, tailPosition = true))
        return PureProgramBody(elimination.structuralProgram(root, name,
            elaborateGuard = { guard, matched -> programValue(guard, matched, CorePrelude.boolType(), staticCount) },
        ) { branch, caseScope, expected ->
            programValue(branch, caseScope, expected, staticCount, tailPosition = true)
        })
    }

    private fun integer(
        value: BigInteger, span: SourceSpan, scope: LogicScope, expected: LymTerm?, evaluation: ProgramCallEvaluation? = null,
    ): PureValue {
        builtInInteger(value, span, scope, expected)?.let { return it }
        val target = appliedLiteralFamily(ofNatFamily, listOf(checkNotNull(expected), CorePrelude.natLiteral(value)), scope, span)
        val resolution = contextLookup(span).resolve(scope, target)
        resolution.ambiguity(target, span)?.let { throw it }
        val selected = resolution.requireCandidate(span) {
            "${target.renderDiagnostic()} (integer literals require a built-in integer type or an OfNat instance)"
        }
        // The literal introduces this Prelude accessor even if the source imports only
        // the provider of an instance, just as a destructuring introduces Pair.first.
        val accessor = checkedAccessor(ofNatValue)
            ?: throw LogicDiagnostic(span, "integer literal requires the checked OfNat.value field")
        val (family, arguments) = familyApplication(target)
        val projection = ResolvedProjection(accessor, checkNotNull(family).levels, arguments)
        observeProjection("value", span, projection)
        checkRuntimeField(projection.field, span)
        val instance = selected.evidence.valueAt(scope, span, evaluation)
        val current = evaluation?.scope?.invoke() ?: scope
        return projection.weaken(current.bindings.size - scope.bindings.size).programValue(instance)
    }

    // Fold the sign only for built-ins (including the minimum signed word). Other
    // types elaborate the prefix operator on the unsigned literal, including -0.
    private fun builtInInteger(value: BigInteger, span: SourceSpan, scope: LogicScope, expected: LymTerm?): PureValue? {
        if (expected == null) throw LogicUnsolved(span, "integer literal needs a supported expected type")
        val type = kernel.whnf(scope.context, expected)
        if (type == CorePrelude.intType()) return exactIntegerLiteral(value, span, scope)
        fixedWidthLiteralTypes[type]?.let { kind ->
            val limit = BigInteger.ONE.shiftLeft(if (kind.signed) kind.bits - 1 else kind.bits)
            val minimum = if (kind.signed) limit.negate() else BigInteger.ZERO
            if (value < minimum || value >= limit) {
                throw FixedWidthLiteralOutOfRange(span, kind)
            }
            val exact = exactIntegerLiteral(value, span, scope)
            return programNamedApplication(fixedWidthWrappingFunctions.getValue(kind), "integer literal", null,
                listOf(ProgramOperand(span) { exact }), span, scope, type, explicitCall = true)
        }
        if (type != LymTerm.Const(CorePrelude.NAT) && type != LymTerm.Const(sizeFamily)) return null
        if (value.signum() < 0) {
            throw LogicDiagnostic(span, "integer literals require Int, a fixed-width integer, or a non-negative Nat or Size")
        }
        val natural = SirValue.Natural(value)
        val term = CorePrelude.natLiteral(value)
        return if (type == LymTerm.Const(sizeFamily)) {
            PureValue(SirValue.Constructor(sizeFamily, sizeConstructor, fields = listOf(natural)),
                LymTerm.App(LymTerm.Const(sizeConstructor), term))
        } else PureValue(natural, term)
    }

    private fun exactIntegerLiteral(value: BigInteger, span: SourceSpan, scope: LogicScope): PureValue {
        val negative = value.signum() < 0
        val constructor = if (negative) negativeSuccessorInteger else nonNegativeInteger
        val magnitude = if (negative) value.negate() - BigInteger.ONE else value
        val argument = PureValue(SirValue.Natural(magnitude), CorePrelude.natLiteral(magnitude))
        return programNamedApplication(constructor, "integer literal", null, listOf(ProgramOperand(span) { argument }),
            span, scope, CorePrelude.intType(), explicitCall = true)
    }

    fun expr(ast: Expr, scope: LogicScope, expected: LymTerm? = null): LymTerm {
        grouping.check(ast, scope)
        if (expected != null && kernel.whnf(scope.context, expected) == prop()) return proposition(ast, scope)
        val value = valueExpression(ast, scope, expected)
        parentView(scope, value, expected)?.let { return it.term }
        recordView(scope, value, expected, ast.span)?.let { return it.term }
        val convert = lexicalValueCoercion(scope, value, expected, ast.span, runtime = false) ?: return value
        return applyLogicalCoercion(scope, convert, value, ast.span)
    }

    /** Use the public certificate, never the implementation of an imported comparison. */
    private fun orderProposition(ast: Expr.Binary, scope: LogicScope): LymTerm {
        val value = logicalOperator(ast.op, listOf(ast.left, ast.right), ast.span, scope, null)
        if (kernel.infer(scope.context, value) == prop()) return value
        val (head, inputs) = familyApplication(value)
        val certificate = head?.let { purePostcondition(it.name) }
            ?: throw LogicDiagnostic(ast.span, "comparison operator '${ast.op}' has no checked reflection certificate")
        val evidence = inputs.fold<LymTerm, LymTerm>(LymTerm.Const(certificate, head.levels), LymTerm::App)
        return reflectionRelation(kernel.infer(scope.context, evidence))
            ?: throw LogicDiagnostic(ast.span, "invalid comparison reflection certificate")
    }

    fun proposition(ast: Expr, scope: LogicScope): LymTerm = when {
        ast is Expr.Binary && ast.op in orderOperators -> orderProposition(ast, scope)
        ast is Expr.Binary && ast.op == "==" -> propositionEquality(ast, scope)
        ast is Expr.Binary && ast.op == "!=" -> logicalConnective("Not", listOf(ast.copy(op = "==")), ast.span, scope)
        ast is Expr.Binary && ast.op in setOf("&&", "∧", "||", "∨", "↔") -> {
            val name = when (ast.op) {
                "&&", "∧" -> "And"
                "||", "∨" -> "Or"
                else -> "Iff"
            }
            logicalConnective(name, listOf(ast.left, ast.right), ast.span, scope)
        }
        ast is Expr.Unary && ast.isNegation -> logicalConnective("Not", listOf(ast.expr), ast.span, scope)
        else -> {
            val hint = prop().takeUnless { ast is Expr.Binary || ast is Expr.Unary }
            val value = valueExpression(ast, scope, hint)
            if (kernel.whnf(scope.context, kernel.infer(scope.context, value)) == CorePrelude.boolType()) {
                equality(value, LymTerm.Const(trueConstructor), scope)
            } else value
        }
    }

    private fun logicalConnective(name: String, operands: List<Expr>, span: SourceSpan, scope: LogicScope): LymTerm {
        val arguments = operands.map { expr -> LogicArgument(expr.span) { proposition(expr, scope) } }
        return application(name, null, emptyList(), arguments, scope, span, prop())
    }

    private fun propositionEquality(ast: Expr.Binary, scope: LogicScope): LymTerm {
        fun nestedEquality(value: Expr) = value is Expr.Binary && value.op in setOf("==", "!=")
        fun operandType(value: Expr): LymTerm? =
            if (nestedEquality(value) || integerLiteral(value) != null) null else inferredType(value, scope)
        val leftType = operandType(ast.left)
        val hint = if (leftType == prop() && (ast.left is Expr.Binary || ast.left is Expr.Unary) &&
            operandType(ast.right) == CorePrelude.boolType()) CorePrelude.boolType()
        else leftType ?: operandType(ast.right)
            ?: prop().takeIf { nestedEquality(ast.left) || nestedEquality(ast.right) }
            ?: CorePrelude.intType().takeIf { integerLiteral(ast.left) != null && integerLiteral(ast.right) != null }
        val left = expr(ast.left, scope, hint)
        val right = expr(ast.right, scope, kernel.infer(scope.context, left))
        return equality(left, right, scope)
    }

    private fun valueExpression(ast: Expr, scope: LogicScope, expected: LymTerm?): LymTerm =
        scope.heapObservation?.resolve(HeapObservationSyntax.Expression(ast), scope, expected) ?: ordinaryValueExpression(ast, scope, expected)

    private fun ordinaryValueExpression(ast: Expr, scope: LogicScope, expected: LymTerm?): LymTerm = when (ast) {
        is Expr.BoolLiteral -> boolean(ast)
        is Expr.UnitLiteral -> unit(ast.span)
        is Expr.CharLiteral -> characterLiteral(ast, scope, expected).term
        is Expr.StringLiteral -> compactTextLiteral(ast, scope, expected)
            ?: logicalLiteralConstructor(textFamily, textConstructor, listOf(operand(ast.units(), scope)),
                ast.span, scope, expected)
        is Expr.PairLiteral -> logicalLiteralConstructor(
            pairFamily, pairConstructor, listOf(operand(ast.first, scope), operand(ast.second, scope)),
            ast.span, scope, expected,
        )
        is Expr.ListLiteral -> listLiteral(ast, scope, expected, elaborate = { type -> ast.elements.map { expr(it, scope, type) } }) { constructor, fields, type ->
            logicalLiteralConstructor(listFamily, constructor, fields.map { field -> LogicArgument(field.span) { field.value } },
                ast.span, scope, type)
        }
        is Expr.IntLiteral -> integer(ast.value, ast.span, scope, expected).term
        is Expr.Name -> application(ast.value, null, emptyList(), emptyList(), scope, ast.span, expected)
        is Expr.Field -> {
            val spelling = logicName(ast)
            if (isClassSuperCall(ast)) call(ast, emptyList(), scope, ast.span, expected, false)
            else if (spelling != null && qualifiedField(spelling, scope, ast.span)) {
                application(spelling, null, emptyList(), emptyList(), scope, ast.span, expected)
            } else logicalRead(operand(ast.target, scope), ast.name, scope, ast.span, expected)
        }
        is Expr.TypeApply -> call(ast, emptyList(), scope, ast.span, expected, false)
        is Expr.Block -> logicalBlock(ast, scope, expected)
        is Expr.WithContext -> logicalContext(ast, scope, expected)
        is Expr.Hole -> throw LogicUnsolved(ast.span, "unresolved term placeholder")
        is Expr.Check -> checkLocalProof(ast, scope, checkGoal(ast, scope))
        is Expr.Sort -> typeTerm(ast.sort, scope)
        is Expr.TypeOperand -> typeTerm(ast.type, scope, expected)
        is Expr.Unary -> ast.shortCircuitConditional()?.let { elimination.conditional(it, scope, CorePrelude.boolType()) }
            ?: integerLiteral(ast)?.let { builtInInteger(it, ast.span, scope, expected)?.term }
            ?: logicalOperator(ast.op, listOf(ast.expr), ast.span, scope, expected, ast.postfix)
        is Expr.Binary if ast.op == "->" -> {
            val domain = proposition(ast.left, scope)
            LymTerm.Pi(domain, proposition(ast.right, scope.extend(null, domain)))
        }
        is Expr.Binary -> ast.shortCircuitConditional()?.let { elimination.conditional(it, scope, CorePrelude.boolType()) }
            ?: logicalOperator(ast.op, listOf(ast.left, ast.right), ast.span, scope, expected)
        is Expr.Index -> valueExpression(ast.getCall(), scope, expected)
        is Expr.Call -> {
            if (isSameRef(ast, scope)) {
                val (left, right) = sameRefOperands(ast)
                sameRefTerm(scope, expr(left, scope), expr(right, scope), ast.span)
            } else {
                if (ast.gives != null) throw LogicDiagnostic(ast.span, "this call does not support a gives assertion")
                call(ast.callee, ast.args.map { operand(it, scope) }, scope, ast.span, expected, true, ast.using, ast.argumentNames)
            }
        }
        is Expr.Lambda -> {
            val (body, target) = bindLambda(ast, scope, expected)
            val term = if (ast.isParameterGroup) logicalTail(ast.body, body, target) else expr(ast.body, body, target)
            body.lambda(term, scope.bindings.size)
        }
        is Expr.Pi -> {
            val body = bind(scope, emptyList(), listOf(ast.param))
            LymTerm.Pi(ast.param.name, body.bindings.last().type, proposition(ast.body, body))
        }
        is Expr.If -> logicalConditional(ast, scope, expected, ::expr)
        is Expr.When -> elimination.match(ast, scope, expected)
        else -> throw LogicDiagnostic(ast.span, "unsupported expression in logical declaration")
    }
}
