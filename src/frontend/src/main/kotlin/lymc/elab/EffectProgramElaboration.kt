package lymc.elab

import java.math.BigInteger
import kotlinx.collections.immutable.PersistentList
import kotlinx.collections.immutable.PersistentMap
import kotlinx.collections.immutable.persistentHashMapOf
import kotlinx.collections.immutable.persistentListOf
import kotlinx.collections.immutable.persistentMapOf
import kotlinx.collections.immutable.plus
import kotlinx.collections.immutable.toPersistentList
import kotlinx.collections.immutable.toPersistentMap
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.dataUniverse
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.leq
import lymc.core.level
import lymc.core.max
import lymc.core.normalize
import lymc.core.prop
import lymc.core.render
import lymc.core.succ
import lymc.core.type
import lymc.core.universeParam
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutBinders
import lymc.core.withoutInnerBinders
import lymc.core.withoutUnusedLets
import lymc.frontend.SourceSpan
import lymc.frontend.ast.AssignStmt
import lymc.frontend.ast.BreakStmt
import lymc.frontend.ast.DestructureValStmt
import lymc.frontend.ast.ContinueStmt
import lymc.frontend.ast.DecreaseClause
import lymc.frontend.ast.Ensures
import lymc.frontend.ast.ExceptionalEnsures
import lymc.frontend.ast.Exits
import lymc.frontend.ast.Expr
import lymc.frontend.ast.ExprStmt
import lymc.frontend.ast.FieldAssignStmt
import lymc.frontend.ast.ForStmt
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Param
import lymc.frontend.ast.FunModifier
import lymc.frontend.ast.GhostStmt
import lymc.frontend.ast.Invariant
import lymc.frontend.ast.Pattern
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.Requires
import lymc.frontend.ast.ReturnStmt
import lymc.frontend.ast.Stmt
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.ValStmt
import lymc.frontend.ast.VarStmt
import lymc.frontend.ast.Visibility
import lymc.frontend.ast.WhenCase
import lymc.frontend.ast.WhileStmt
import lymc.signature.NominalFieldName
import lymc.signature.ParameterField
import lymc.signature.RuntimeRequirementArgument
import lymc.signature.RuntimeRequirementFailure
import lymc.signature.preludeMember
import lymc.signature.preludeName
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallOperands
import lymc.sir.EffectCallSignature
import lymc.sir.EffectCleanupBack
import lymc.sir.EffectCleanupExit
import lymc.sir.EffectCleanupOperands
import lymc.sir.EffectEvaluationObservation
import lymc.sir.EffectIterationResult
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectMeasure
import lymc.sir.EffectLoopBack
import lymc.sir.EffectPartialLoopOperands
import lymc.sir.EffectValueRefinement
import lymc.sir.EffectValuePacket
import lymc.sir.EffectPeerSignature
import lymc.sir.EffectRegionOutput
import lymc.sir.EffectRegionResult
import lymc.sir.EffectRequirement
import lymc.sir.ExceptionAncestry
import lymc.sir.NominalAllocationOperand
import lymc.sir.NominalConstructorCall
import lymc.sir.NominalSuperMethod
import lymc.sir.NominalUpcast
import lymc.sir.NominalExceptionView
import lymc.sir.IndexedObjectOperand
import lymc.sir.IndexedOperation
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.EffectLiteralWorkerCandidate
import lymc.sir.PartialLoopWorkerCandidate
import lymc.sir.AdaptedEffectCallback
import lymc.sir.ProgramLocalDefinition
import lymc.sir.RegisteredEffectCallback
import lymc.sir.RuntimeGuardCallee
import lymc.sir.RuntimeGuardObservation
import lymc.sir.RuntimeGuardSite
import lymc.sir.RuntimeFailureOperand
import lymc.sir.SirCleanupTransfers
import lymc.sir.EffectCore
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectCase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectJoin
import lymc.sir.SirEffectPost
import lymc.sir.SirEffectProofDirective
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFieldPost
import lymc.sir.SirFieldPostKind
import lymc.sir.SirHeapAssertionProof
import lymc.sir.ReachedFieldValue
import lymc.sir.ReachedFieldLookup
import lymc.sir.entryFields
import lymc.sir.reachingFieldValue
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapPredicate
import lymc.sir.SirHeapProjection
import lymc.sir.SirProofHeapInput
import lymc.sir.SirLocalStateLayout
import lymc.sir.SirLoopAccessibility
import lymc.sir.SirLoopControl
import lymc.sir.SirLoopCapture
import lymc.sir.SirLoopRefinement
import lymc.sir.SirNormalEdge
import lymc.sir.SirPartialLoopSignature
import lymc.sir.SirStateProjection
import lymc.sir.SirPreservedLocal
import lymc.sir.SirPostExit
import lymc.sir.SirValue
import lymc.sir.SirValuePost
import lymc.sir.SirVirtualBinding
import lymc.sir.VirtualEffectCall
import lymc.sir.effectBoundTargets
import lymc.sir.effectCallbackInstances
import lymc.sir.effectPartialLoops
import lymc.sir.effectRegionExitsAtCalls
import lymc.sir.effectCallInstances
import lymc.sir.effectPayloadUniverse
import lymc.sir.effectTerminators
import lymc.sir.isEffectCallableStaticDomain
import lymc.sir.nominalTypeHead
import lymc.sir.runtimeRequirementLiteral

private class EffectArgumentInference(
    private val solver: TelescopeInference,
    val written: List<TypeAst>,
    val writtenScope: LogicScope,
) {
    val checkedWritten = BooleanArray(written.size)
    private var depth = writtenScope.bindings.size

    /** A later operand can mention a value produced while evaluating an earlier operand. */
    fun at(scope: LogicScope): TelescopeInference {
        val added = scope.bindings.size - depth
        check(added >= 0) { "effect argument inference left its lexical scope" }
        if (added != 0) {
            for (slot in solver.arguments.indices) {
                solver.arguments[slot] = solver.arguments[slot]?.weaken(added)
            }
            depth = scope.bindings.size
        }
        return solver
    }
}

private data class CheckedLocal(
    val operand: SirValue.Local,
    val term: LymTerm,
    val definition: ProgramLocalDefinition? = null,
    val resultProof: LocalCallProof? = null,
) {
    fun value(): PureValue = PureValue(operand, term)

    fun pureArgument(): PureValue {
        val depth = (term as? LymTerm.BVar)?.index ?: return value()
        val argument = definition?.use(depth) ?: term
        return resultProof?.use(operand, argument, depth + 1) ?: PureValue(operand, argument)
    }
}

/** The equality added to the continuation of an already evaluated operand precedes
 * the directives at this point. Heap inputs are bound after the lexical context. */
private fun SirEffectProofDirective.underEvaluationEquality(): SirEffectProofDirective = when (this) {
    is SirEffectProofDirective.Freeze -> this // Receiver slots count from the start of the scope.
    is SirEffectProofDirective.StaticFact -> copy(proposition = proposition.weaken(1), proof = proof.weaken(1))
    is SirEffectProofDirective.Assert -> {
        fun lift(term: LymTerm) = term.weaken(1, under = predicate.inputs.size)
        val evidence = when (val script = proof) {
            is SirHeapAssertionProof.Explicit -> script.copy(term = lift(script.term), premises = script.premises.map(::lift))
            SirHeapAssertionProof.Search, SirHeapAssertionProof.Reflexivity -> script
        }
        copy(predicate = predicate.copy(proposition = lift(predicate.proposition)), proof = evidence)
    }
}

private data class CheckedConditionalGuard(val value: PureValue, val isDecision: Boolean, val local: CheckedLocal? = null)

private data class CheckedMatchSubject(
    val value: CheckedLocal, val type: LymTerm, val outerDepth: Int,
    val observation: CheckedEvaluation? = null,
    val sort: CoreLevel = level(1),
)

/** An observed Evaluate binds its runtime value followed by the ghost equality. */
private class CheckedEvaluation(private val operand: SirValue.Local, private val observation: EffectEvaluationObservation) {
    fun local(at: LogicScope) = CheckedLocal(operand, bound(at.bindings.lastIndex - operand.index))
    fun equality(at: LogicScope): LymTerm = bound(at.bindings.lastIndex - operand.index - 1)
    fun initializer(at: LogicScope): LymTerm = observation.initializer.weaken(at.bindings.size - operand.index)
    fun type(at: LogicScope): LymTerm = observation.result.weaken(at.bindings.size - operand.index)
}

private class RegionMatchEntry(
    val match: Expr.When,
    val headObservation: RegionValueObservation? = null,
    val resolve: (LogicScope, CheckedMatchSubject) -> ResolvedRegionMatch,
)

private class ResolvedRegionMatch(
    val match: Expr.When,
    val naturalCase: LName,
    val enterCase: ((EffectMatchCase, CheckedMatchSubject, CheckedEvaluation?) -> RegionMatchArm)? = null,
)

private class RegionMatchArm(
    val scope: LogicScope,
    val observations: List<RegionValueObservation> = emptyList(),
    val shadowed: Set<String> = emptySet(),
)

private class RegionValueObservation(
    val name: String,
    val expression: Expr,
    val type: LymTerm,
    val inputs: List<Pair<String, Expr>>,
    val establish: ((LogicScope, CheckedEvaluation) -> LogicScope)? = null,
)

private class LoopInvariantState(
    val refinement: SirLoopRefinement, val proofs: CheckedLoopInvariants,
)

private sealed interface LoopIteration {
    val expression: Expr

    data class Conditional(override val expression: Expr.If) : LoopIteration

    data class Match(val entry: RegionMatchEntry) : LoopIteration {
        override val expression: Expr.When get() = entry.match
    }
}

private fun Expr.effectConditional(): Expr.If? = this as? Expr.If ?: shortCircuitConditional()

private fun Expr.explicitlyLeavesRegion(): Boolean = when (this) {
    is Expr.Throw -> true
    is Expr.If -> thenBranch.explicitlyLeavesRegion() && elseBranch.explicitlyLeavesRegion()
    is Expr.Block -> statements.any { it is ReturnStmt || it is ExprStmt && it.expr.explicitlyLeavesRegion() } ||
        result?.explicitlyLeavesRegion() == true
    else -> false
}

private fun Expr.isEmptyStatement(): Boolean =
    this is Expr.UnitLiteral || this is Expr.Block && statements.isEmpty() && result == null

private fun Expr.hasBranchCheck(): Boolean = when (this) {
    is Expr.Check -> true
    is Expr.Block -> statements.any { it.hasBranchCheck() } || result?.hasBranchCheck() == true
    is Expr.If -> thenBranch.hasBranchCheck() || elseBranch.hasBranchCheck()
    is Expr.When -> cases.any { it.body.hasBranchCheck() }
    is Expr.Try -> body.hasBranchCheck() || handlers.any { it.body.hasBranchCheck() } || finalizer?.hasBranchCheck() == true
    is Expr.WithContext -> body.hasBranchCheck()
    else -> false
}

private fun Stmt.hasBranchCheck(): Boolean = when (this) {
    is ValStmt -> value.hasBranchCheck()
    is ExprStmt -> expr.hasBranchCheck()
    is GhostStmt -> statement.hasBranchCheck()
    is ForStmt -> body.hasBranchCheck()
    is WhileStmt -> body.hasBranchCheck()
    else -> false
}

private val iteratorLawWrappers = setOf(
    LName("lym.program.iteration.IteratorWithLaws"),
    LName("lym.program.iteration.TraversalWithLaws"),
)
private val finiteIteratorWrappers = setOf(
    LName("lym.program.iteration.Traversal"),
    LName("lym.program.iteration.TraversalWithLaws"),
)
private val iteratorWrappers = iteratorLawWrappers + finiteIteratorWrappers
private val rankedTraversalFamily = LName("lym.program.iteration.RankedTraversal")
private val specifiedPullFamily = LName("lym.program.iteration.SpecifiedPull")
private val effectTraversalViewFamily = LName("lym.program.iteration.EffectTraversalView")

private class EffectStep(
    val end: SirEffectTerminator,
    val replyType: LymTerm?,
    val ambientTypes: List<LymTerm>,
    val emit: () -> EffectStepCore,
    val continueWith: ((LymTerm) -> LymTerm.Lam)? = null,
    val failure: CapturedCallFailure? = null,
    val observedField: ReachedFieldValue? = null,
) {
    constructor(end: SirEffectTerminator, replyType: LymTerm?, ambientTypes: List<LymTerm>, action: LymTerm,
                continueWith: ((LymTerm) -> LymTerm.Lam)? = null, failure: CapturedCallFailure? = null) :
        this(end, replyType, ambientTypes, { EffectStepCore.Action(action) }, continueWith, failure)
}

private sealed interface EffectStepCore {
    data class Action(val action: LymTerm, val regionReply: EffectRegionResult? = null) : EffectStepCore

    fun interface WithContinuation : EffectStepCore {
        fun emit(result: LymTerm, successor: LymTerm): LymTerm
    }
}

private data class CapturedCallFailure(val type: LymTerm.Const, val state: List<CheckedLocal>)

/** A control operation and the Core builder at its source scope. A terminal operation has no local reply. */
private class CheckedControl(
    val end: SirEffectTerminator, val replyType: LymTerm?,
    val state: List<MutableLocal> = emptyList(),
    val changed: Set<MutableLocal> = state.toSet(),
    val replySort: CoreLevel = level(1),
    val completeTail: ((CompleteSelectedArm) -> CheckedSelectionBody)? = null,
    val core: (EffectRegionOutput) -> LymTerm,
)

private typealias CompleteSelectedArm = (CheckedEffectRegion, Int) -> CheckedEffectRegion

private class CheckedSelectionBody(
    val end: SirEffectTerminator,
    val core: (EffectRegionOutput, LymTerm?) -> LymTerm,
)

/** Standalone value blocks own their new mutable declarations. Control regions inherit ownership. */
private class LocalWriteScope

/** A declaration identity, independent of the slot holding its current value. */
private class MutableLocal(
    val name: String, private val type: LymTerm, val writeScope: LocalWriteScope, val loopControlled: Boolean = false,
    private val depth: Int = 0,
) {
    // Assignment changes the value slot, never the lexical binders in the declared type.
    fun typeAt(at: Int): LymTerm = if (type.maxLooseBVarIndex < 0) type else type.weaken(at - depth)
}

private data class LoopAccessibility(val cursor: MutableLocal, val relation: LymTerm, val initial: LymTerm)

private data class LoopState(
    val variables: List<MutableLocal>, val packet: LymTerm, val measure: LymTerm?, val outerDepth: Int,
    val invariant: LoopInvariantState? = null,
    val conclusion: CheckedLoopExits? = null,
    val accessibility: SirLoopAccessibility? = null,
    val refinement: EffectValueRefinement? = null,
    val rank: GhostLoopRank? = null,
) {
    fun originalValues(depth: Int): List<LymTerm> = variables.indices.map { bound(depth - 1 - outerDepth - it) }

    fun back(depth: Int): EffectLoopBack {
        val added = depth - outerDepth
        val refined = refinement?.weaken(added)
        val state = packet.weaken(added)
        if (measure == null) return EffectLoopBack(state, refined?.predicate)
        val raw = EffectCallOperands.pack(variables.map { it.typeAt(depth) }, originalValues(depth))
        val current = refined?.pack(raw, bound(added - variables.size - 1)) ?: raw
        val decrease = EffectLoopOperands.decreasing(refined?.type ?: state, measure.weaken(added), current)
        return EffectLoopBack(state, refined?.predicate, decrease)
    }

    fun backType(depth: Int, universe: CoreLevel): LymTerm = back(depth).atUniverse(universe).type
}

private class LoopExitEvidence(val conclusion: CheckedLoopExits, val packet: LymTerm, val proofSlot: Int) {
    fun expose(scope: LogicScope): LogicScope =
        conclusion.expose(scope, packet.weaken(scope.bindings.size - proofSlot), bound(scope.bindings.lastIndex - proofSlot))
}

private enum class LoopTransfer { BACK, EXIT, NATURAL_EXIT }

private enum class CaptureScope { DATA, MEASURED_INVARIANT, WORKER }

private enum class LoopBackProof { INVARIANT, DECREASE }

private enum class CleanupRoute { NORMAL, RETURN, FAILURE, BREAK, CONTINUE }

private data class LoopDestination(
    val iteration: LoopState, val locals: List<MutableLocal> = iteration.variables, val crossesCleanup: Boolean = false,
) {
    // A finalizer can capture locals declared inside the iteration, past its header.
    fun typesAt(depth: Int): List<LymTerm> = locals.map { it.typeAt(depth) }
    fun backType(depth: Int, universe: CoreLevel): LymTerm =
        if (crossesCleanup) EffectCallOperands.argumentType(typesAt(depth)) else iteration.backType(depth, universe)
    fun exitType(depth: Int): LymTerm =
        if (crossesCleanup) EffectCallOperands.argumentType(typesAt(depth))
        else iteration.conclusion?.refinementAt(depth)?.type ?: iteration.packet.weaken(depth - iteration.outerDepth)
}

private data class CheckedEffectRegion(
    val resultType: LymTerm?,
    val resultScope: Int,
    val blocks: List<SirEffectBlock>,
    private val emitCore: (EffectRegionOutput, LymTerm?) -> LymTerm,
    val normalLocals: Map<MutableLocal, Int> = emptyMap(),
    val assignments: Set<MutableLocal> = emptySet(),
    val carry: ((List<MutableLocal>, EffectCleanupBack?, EffectCleanupExit?, RegionReplyType?) -> CheckedEffectRegion)? = null,
) {
    fun core(output: EffectRegionOutput, cleanupGuard: LymTerm? = null): LymTerm = emitCore(output, cleanupGuard)

    fun resultAt(depth: Int, escaped: () -> Nothing): LymTerm? =
        resultType?.let { it.withoutInnerBinders(resultScope - depth) ?: escaped() }

    fun withState(
        state: List<MutableLocal>, back: EffectCleanupBack? = null, exit: EffectCleanupExit? = null,
        replyType: RegionReplyType? = null,
    ): CheckedEffectRegion = if (back == null && exit == null && (state.isEmpty() || resultType == null)) this
        else checkNotNull(carry)(state, back, exit, replyType)
}

private data class RegionReplyType(val type: LymTerm, val scope: Int, val sort: CoreLevel)

private data class LoopClauseSet(val values: List<LoopInvariantClause>, val heap: SirHeapPredicate? = null)

private sealed interface CallCandidate {
    val name: LName
}

private data class OrdinaryCall(override val name: LName, val receiver: Expr?) : CallCandidate

private val EffectCallSignature.sourceResult: LymTerm
    get() = if (contract?.guarantees?.certifiedResult == true) checkNotNull(EffectValueRefinement.read(returnType)).data
        else returnType

private sealed interface EffectInvocation : CallCandidate {
    val certifiedResult: Boolean get() = when (this) {
        is Named -> target.contract?.guarantees?.certifiedResult == true
        is Bound -> registered?.signature?.contract?.guarantees?.certifiedResult == true
        is Callback -> shape.certifiedResult
        is Peer, is Virtual -> false
    }
    val sourceResult: LymTerm get() = when (this) {
        is Named -> target.sourceResult
        is Bound -> registered?.signature?.sourceResult ?: returnType
        else -> returnType
    }
    val returnType: LymTerm
    val arguments: List<Expr>
    val telescope: EffectArgumentTelescope

    fun usesLogicalArgument(slot: Int): Boolean = telescope.requirements.isNotEmpty() ||
        this is Peer && target.measure?.uses(slot, telescope.workerDomains.size) == true ||
        this is Virtual && call.sourceArguments.requirements.isNotEmpty() ||
        (this is Named || this is Peer || this is Virtual || this is Bound && captured is LocalBoundEffectMethod.Virtual) &&
            (returnType.usesOuterBinder(telescope.parameterTypes.lastIndex - slot) ||
            telescope.parameterTypes.indices.any { index ->
                index > slot && telescope.parameterTypes[index].usesOuterBinder(index - 1 - slot)
            }) ||
        this is Callback && (shape.independentResult == null || shape.parameterTypes.indices.any { index ->
            index > slot && shape.parameterTypes[index].usesOuterBinder(index - 1 - slot)
        })

    data class Named(
        val target: EffectCallSignature, override val arguments: List<Expr>, val writtenSlots: List<Int>? = null,
        val registration: EffectCallSignature = target,
        val superMethod: NominalSuperMethod.Effect? = null,
        val checkedAt: Int? = null,
        val valueIndices: List<LymTerm> = emptyList(),
    ) : EffectInvocation {
        override val name: LName get() = target.name
        override val returnType: LymTerm get() = target.returnType
        override val telescope: EffectArgumentTelescope get() = target.arguments
    }

    data class Bound(
        val captured: LocalBoundEffectMethod, val handle: SirValue.Local, override val arguments: List<Expr>,
    ) : EffectInvocation {
        val registered: EffectBoundMethod? get() = (captured as? LocalBoundEffectMethod.Registered)?.method
        override val name: LName get() = when (captured) {
            is LocalBoundEffectMethod.Registered -> captured.method.signature.name
            is LocalBoundEffectMethod.Virtual -> captured.call.target
        }
        override val returnType: LymTerm get() = when (captured) {
            is LocalBoundEffectMethod.Registered -> captured.method.returnType
            is LocalBoundEffectMethod.Virtual -> captured.call.returnType
        }
        override val telescope: EffectArgumentTelescope get() = when (captured) {
            is LocalBoundEffectMethod.Registered -> captured.method.signature.arguments
            is LocalBoundEffectMethod.Virtual -> captured.call.arguments
        }
    }

    data class Callback(
        override val name: LName, val handle: SirValue.Local, val shape: EffectCallbackType.Shape, val scopeDepth: Int,
        override val arguments: List<Expr>,
    ) : EffectInvocation {
        override val returnType: LymTerm get() = shape.resultFamily.body
        override val telescope = shape.callArguments()

        fun shapeAt(scope: LogicScope): EffectCallbackType.Shape = shape.weaken(scope.bindings.size - scopeDepth)
    }

    data class Virtual(
        val call: VirtualEffectCall, val receiver: Expr, override val arguments: List<Expr>,
    ) : EffectInvocation {
        override val name: LName get() = call.target
        override val returnType: LymTerm get() = call.returnType
        override val telescope: EffectArgumentTelescope get() = call.arguments
    }

    data class Peer(val target: EffectPeerSignature, override val arguments: List<Expr>) : EffectInvocation {
        override val name: LName get() = target.name
        override val returnType: LymTerm get() = target.returnType
        override val telescope: EffectArgumentTelescope get() = target.arguments
    }
}

/** Entry evidence and values already belong to this region's incoming scope. */
private class EnteredCall(
    override val span: SourceSpan, val target: EffectInvocation.Named, val error: LymTerm.Const, val arguments: List<PureValue>,
) : EffectRegionBody

private data class WrittenEffectCall(
    val invocation: EffectInvocation, val error: LymTerm.Const?, val parameters: List<LymTerm>,
    val operands: List<PureValue?>, val receiver: PureValue?, val expected: LymTerm?,
    val inputGroups: FunctionGrouping.Inputs?, val lookups: Map<Int, ContextLookup>,
)

private data class EffectCallContexts(
    val arguments: Map<Int, LexicalContextResolution.Selected>, val rank: ContextOverloadRank,
    val resultCoercion: ResolvedCoercion?,
)

private class EncodedEffectCall(val signature: EffectCallSignature, val slot: Int, family: () -> LymTerm.Lam) {
    val resultFamily by lazy(LazyThreadSafetyMode.NONE, family)
    val argumentType: LymTerm get() = resultFamily.domain
}

private data class EncodedMethodFactory(val method: EffectBoundMethod, val slot: Int)
private data class EncodedCallbackFactory(val callback: RegisteredEffectCallback, val slot: Int)
private data class EncodedCallbackAdaptation(val adapter: AdaptedEffectCallback, val slot: Int)

private class EncodedPeerCall(val slot: Int, val resultFamily: LymTerm.Lam) {
    val argumentType: LymTerm get() = resultFamily.domain
}

private class EncodedPartialLoop(
    val slot: Int, val lexicalDepth: Int, resolve: () -> PartialLoopCore,
) {
    val core: PartialLoopCore by lazy(LazyThreadSafetyMode.NONE, resolve)
}

private data class PartialLoopCore(
    val iteration: LymTerm, val flow: EffectRegionResult, val signature: SirPartialLoopSignature,
    val operands: EffectPartialLoopOperands,
)

private enum class InvocationEscape { NEVER, RAISES, PEER_CARRIER }

/** Registrations, failure facts and proof identities shared by the retained regions of a worker. */
private data class EffectBodyEmission(
    val calls: PersistentMap<EffectCallInstance, EncodedEffectCall> = persistentHashMapOf(),
    val factories: PersistentMap<LName, EncodedMethodFactory> = persistentHashMapOf(),
    val callbacks: PersistentMap<EffectCallInstance, EncodedCallbackFactory> = persistentHashMapOf(),
    val callbackAdaptations: PersistentList<EncodedCallbackAdaptation> = persistentListOf(),
    val literalWorkers: PersistentList<EffectLiteralWorkerCandidate> = persistentListOf(),
    val nextLiteral: Int = 0,
    val peers: PersistentMap<LName, EncodedPeerCall> = persistentHashMapOf(),
    val loops: PersistentList<EncodedPartialLoop> = persistentListOf(),
    val escapes: PersistentMap<SirEffectTerminator.Invocation, InvocationEscape> = persistentHashMapOf(),
    val runtimeFailureLineages: PersistentMap<LName, List<LName>> = persistentHashMapOf(),
    val slots: Int = 0,
    val nextHeapSnapshot: Int = 0,
    val raisedError: LymTerm.Const? = null,
    val callCarrier: LymTerm.Const? = null,
    val requiredCarrier: LymTerm.Const?,
    val nominalError: LymTerm.Const?,
    val needsPeerFailureState: Boolean = false,
    val workUniverse: CoreLevel = level(0),
)

private data class RegionEmission(
    val scope: LogicScope,
    val mutable: PersistentMap<String, MutableLocal>,
    val versions: Map<MutableLocal, Int>,
    val writeScope: LocalWriteScope,
    val assignments: Set<MutableLocal>,
    val declaredHere: Set<MutableLocal>,
    val steps: PersistentList<EffectStep>,
    val proofDirectives: PersistentMap<Int, PersistentList<SirEffectProofDirective>>,
    val bodyEmission: EffectBodyEmission,
    val observedFailure: ObservedFailure?,
    val reachedExit: ReachedExit?,
    val checkedExits: Int,
)

/** Capture the actual final operation before checking the unreachable suffix. */
private class ReachedExit(
    val end: SirEffectTerminator,
    val core: (EffectRegionOutput) -> LymTerm,
    val depth: Int,
    val steps: Int,
    val proofDirectives: PersistentMap<Int, PersistentList<SirEffectProofDirective>>,
    val bodyEmission: EffectBodyEmission,
    val failure: ObservedFailure?,
    val assignments: Set<MutableLocal>,
)

internal fun joinFailureCarriers(
    previous: LymTerm.Const?, actual: LymTerm.Const, lineage: (LymTerm.Const) -> List<LName>, span: SourceSpan,
): LymTerm.Const {
    if (previous == null || previous == actual) return actual
    val actualLineage = lineage(actual)
    val common = lineage(previous).firstOrNull { it in actualLineage }
        ?: throw LogicDiagnostic(span, "exceptions '${previous.name}' and '${actual.name}' need a checked common parent")
    return LymTerm.Const(common)
}

private class ObservedFailure(val type: LymTerm.Const, val signed: RuntimeFailureOperand? = null)

/** The incoming exception type and any common signed source are determined by the protected exits. */
private class FailureLanding(
    private val fallback: LymTerm.Const, private val lineage: (LymTerm.Const) -> List<LName>,
    val callback: CallbackOutcome.ProtectedBody?,
) {
    var observed: ObservedFailure? = null
    private var resolved: ObservedFailure? = null
    val type: LymTerm.Const get() = checkNotNull(resolved) { "exception landing has not been resolved" }.type

    fun accept(actual: LymTerm.Const, span: SourceSpan, signed: RuntimeFailureOperand? = null) {
        check(resolved == null) { "exception landing is already resolved" }
        val previous = observed
        val joined = joinFailureCarriers(previous?.type, actual, lineage, span)
        val origin = signed?.takeIf { joined == actual &&
            (previous == null || previous.signed?.allocation?.nominalType == it.allocation.nominalType) }
        observed = ObservedFailure(joined, origin)
    }

    fun resolve(): ObservedFailure = (observed ?: ObservedFailure(fallback)).also { resolved = it }
}

private data class CatchClause(val name: String?, val type: LymTerm.Const?, val body: Expr, val span: SourceSpan)

private data class CheckedCatchArm(
    val type: LymTerm.Const, val view: NominalExceptionView?, val upcast: NominalUpcast?, val region: CheckedEffectRegion,
)

internal fun resolveNominalField(
    context: CoreContext, receiverType: LymTerm, name: String,
    lookup: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
): NominalFieldOperand? {
    val owner = nominalTypeHead(receiverType) ?: return null
    return lookup(context, NominalFieldName(owner.name, name), receiverType)
}

internal fun resolveNominalField(
    kernel: LymKernel, scope: LogicScope, receiver: LymTerm, name: String,
    lookup: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
): NominalFieldOperand? = resolveNominalField(scope.context,
    kernel.whnf(scope.context, kernel.infer(scope.context, receiver)), name, lookup)

internal class PreparedEffectSource(
    val declaration: FunDecl, val parameters: LogicScope, val contractParameters: LogicScope, val signature: EffectPeerSignature,
    val universeParameters: List<Int>, val declaredExceptions: List<LName>,
    val virtualEntryRequirements: List<EffectRequirement>,
)

/** A body's operations are fixed before its abstract error parameter is specialized. */
internal class ElaboratedEffectBody(
    val inferredError: LymTerm.Const?,
    val needsPeerFailureState: Boolean,
    private val emit: (LymTerm.Const?) -> DeclarationCandidate.EffectProgram,
) {
    fun close(error: LymTerm.Const?): DeclarationCandidate.EffectProgram {
        check(inferredError == null || inferredError == error)
        check(error == null || !needsPeerFailureState)
        return emit(error)
    }
}

internal fun prepareEffectSource(
    declaration: FunDecl,
    name: LName,
    terms: LogicTerms,
    parameters: LogicScope,
    result: LymTerm,
    kernel: LymKernel,
    exceptionClass: (LName) -> ExceptionAncestry?,
    nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    inheritedArguments: EffectArgumentTelescope? = null,
    virtual: Boolean = false,
    checksInheritedVirtualEntry: Boolean = false,
    inheritedUniverses: List<Int> = emptyList(),
    runtimeFailure: ((Requires, LogicScope) -> RuntimeRequirementFailure)? = null,
): PreparedEffectSource {
    val declaredExceptions = terms.declaredExceptions(declaration.throwsTypes.orEmpty(), parameters, exceptionClass)
    val typeParameters = parameters.bindings.take(declaration.typeParams.size)
    val valueParameters = parameters.bindings.drop(typeParameters.size)
    val clauses = declaration.contracts.filterIsInstance<Requires>()
    val (contractParameters, requirements, entryObservations) = if (inheritedArguments == null ||
        checksInheritedVirtualEntry && clauses.isNotEmpty()) {
        val plan = planDeclarationHeapObservations(clauses.map { it.expr }, parameters,
            typeParameters.size until parameters.bindings.size, terms, kernel.typeQueries(),
            { scope, receiver, member -> resolveNominalField(kernel, scope, receiver, member, nominalField) }, SirHeapPhase.ENTRY)
        val bound = terms.bindRequirements(declaration, plan.scope, runtimeFailure, entryObservationCount = plan.observations.size)
        val entry = plan.closeEntryRequirements(bound, kernel.typeQueries())
        Triple(entry.requirements.scope, entry.requirements.clauses.map { clause ->
            EffectRequirement(clause.declaration.name, clause.proposition, clause.declaration.runtime)
        }, entry.observations)
    } else {
        clauses.firstOrNull()?.let { requirement ->
            throw LogicDiagnostic(requirement.span, "a virtual override inherits the slot's checked preconditions")
        }
        val observed = inheritedArguments.entryObservations.fold(parameters) { scope, observation ->
            scope.extend(null, observation.type, isGhost = true)
        }
        val scope = inheritedArguments.requirements.fold(observed) { scope, requirement ->
            // Both a slot implementation and a callback receive proofs after their value parameters.
            val name = requirement.name?.takeUnless { scope.local(it) != null }
            scope.extend(name, requirement.proposition).withFact(bound(0))
        }
        Triple(scope, inheritedArguments.requirements, inheritedArguments.entryObservations)
    }
    var prefix = typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
    val parameterSorts = valueParameters.map { binder ->
        val sort = kernel.whnf(prefix, kernel.infer(prefix, binder.type)) as? LymTerm.Sort
            ?: throw LogicDiagnostic(declaration.span, "effect parameter '${binder.nameHint}' needs a value type")
        prefix = prefix.extend(binder.nameHint, binder.type)
        sort.level.normalize()
    }
    val ghosts = parameters.bindings.indices.filter { it >= typeParameters.size && parameters.isGhostBinding(it) }
    if (entryObservations.any { typeParameters.size + it.parameter in ghosts }) {
        throw LogicDiagnostic(declaration.span, "an entry observation needs an executable receiver")
    }
    fun telescope(premises: List<EffectRequirement>) = EffectArgumentTelescope(valueParameters.map { it.type }, premises,
        contextParameters = parameters.bindings.indices.filter { parameters.contextDepthOf(it) != null },
        typeParameters = typeParameters, parameterSorts = parameterSorts, entryObservations = entryObservations, ghostParameters = ghosts)
    val authored = telescope(requirements)
    val checkAtEntry = virtual && (checksInheritedVirtualEntry || authored.requiresVirtualReceiver())
    if (checkAtEntry && (entryObservations.isNotEmpty() || requirements.any { it.runtime != null })) {
        throw LogicDiagnostic(declaration.span, "a virtual implementation with receiver-dependent premises needs static entry proofs")
    }
    val workerArguments = if (checkAtEntry) telescope(emptyList()) else authored
    val workerScope = if (checkAtEntry) parameters else contractParameters
    val measure = when {
        !declaration.hasDecreaseClause -> null
        !declaration.requiresTermination -> throw LogicDiagnostic(declaration.span, "an effect #decreases needs #terminating")
        declaration.wellFoundedDecrease != null -> {
            val clause = declaration.wellFoundedDecrease
            if (virtual || typeParameters.isNotEmpty() || declaration.extensionMemberName != null) {
                throw LogicDiagnostic(clause.span, "an effect relation needs a monomorphic top-level function")
            }
            val parameter = parameters.lastNamedPosition(clause.parameter)
            if (parameter !in valueParameters.indices) {
                throw LogicDiagnostic(clause.span, "#decreases needs the name of a value parameter")
            }
            val carrier = valueParameters[parameter].type.withoutInnerBinders(parameter)
                ?: throw LogicDiagnostic(clause.span, "the decreasing parameter type must be fixed across recursive calls")
            val universe = parameterSorts[parameter].dataUniverse()
            if (universe == null || kernel.typeQueries().isTypeBinding(workerScope.context, carrier)) {
                throw LogicDiagnostic(clause.span, "the decreasing parameter must have a data type")
            }
            val witness = recursionWitness(terms, kernel.typeQueries(), workerScope, 0, clause, carrier, universe,
                workerScope.valueAt(parameter))
            EffectMeasure.Relational(parameter, witness.relation, witness.tree)
        }
        else -> {
            val clause = checkNotNull(declaration.decreases)
            val nat = LymTerm.Const(CorePrelude.NAT)
            val term = terms.expr(clause.expr, workerScope, nat)
            kernel.checkTerm(workerScope.context, term, nat)
            EffectMeasure.Natural(term)
        }
    }
    return PreparedEffectSource(declaration, parameters, workerScope, EffectPeerSignature(name, workerArguments, result, measure),
        (inheritedUniverses + terms.usedUniverses()).distinct().sorted(), declaredExceptions, requirements.takeIf { checkAtEntry }.orEmpty())
}

/** A statement may need the general exit proof (for instance after a loop).
 * In that case retain the original value result and check every clause there. */
internal class NeedsExitProof : RuntimeException(null, null, false, false)

internal fun elaborateEffectBody(
    prepared: PreparedEffectSource,
    terms: LogicTerms,
    kernel: LymKernel,
    nominalField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    nominalAllocation: (CoreContext, LymTerm) -> NominalAllocationOperand?,
    nominalArraySlot: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand?,
    runtimeFailure: (LName) -> RuntimeFailureOperand?,
    exceptionClass: (LName) -> ExceptionAncestry?,
    exceptionView: (LymTerm, LymTerm) -> NominalExceptionView?,
    exceptionUpcast: (LymTerm, LymTerm) -> NominalUpcast?,
    exceptionLineage: (LName) -> List<LName>,
    pendingCalls: Set<LName>,
    lookupCall: (LName) -> EffectCallSignature?,
    nominalConstructorCall: (LName) -> NominalConstructorCall?,
    peers: Map<LName, EffectPeerSignature>,
    knownCarrier: LymTerm.Const?,
    indexedObject: (CoreContext, LymTerm) -> IndexedObjectOperand? = { _, _ -> null },
    indexedOperation: IndexedOperation? = null,
    literalTerms: (() -> LogicTerms)? = null,
    bindGroup: ((LogicScope, Int) -> LogicScope)? = null,
    callbackBody: CallbackOutcome.ProtectedBody? = null,
    certifiedCallbackReturn: Boolean = false,
    tryCertifiedResult: Boolean = false,
): ElaboratedEffectBody {
    val declaration = prepared.declaration
    terms.grouping.definition(declaration)
    declaration.noThrowProof?.let {
        throw LogicDiagnostic(it.span, "an explicit #nothrow proof requires checked effect contract elaboration")
    }
    if ((declaration.modifiers - setOf(FunModifier.PURE, FunModifier.TERMINATING, FunModifier.EXTENSION)).isNotEmpty() ||
        declaration.params.any { it.isGhost && it.isContext || it.coercionRoles.isNotEmpty() } ||
        declaration.transparent ||
        (declaration.intrinsic != null && indexedOperation == null) ||
        declaration.decisionFor != null || declaration.tacticAnnotation != null ||
        declaration.coercionRoles.isNotEmpty() || declaration.mutualGroup != null && prepared.signature.name !in peers) {
        throw LogicDiagnostic(declaration.span, "unsupported annotation on this checked effect program")
    }

    val dataSort = type(0)
    val unit = CorePrelude.unitType()
    val unitValue = LymTerm.Const(CorePrelude.UNIT.child("unit"))
    val ambient = LogicScope().extend(null, dataSort).extend(null, dataSort)
    val sourceParameters = prepared.parameters
    val name = prepared.signature.name
    val sourceResult = prepared.signature.returnType
    val body = declaration.body ?: run {
        checkNotNull(indexedOperation)
        Expr.UnitLiteral(declaration.span)
    }
    val telescope = prepared.signature.arguments
    val parameterTypes = telescope.parameterTypes
    val requirements = telescope.requirements
    val contractResult = telescope.resultInWorkerScope(sourceResult)
    val typeCount = telescope.typeParameters.size
    val authoredTypeScope = telescope.typeParameters.fold(LogicScope()) { scope, binder ->
        if (!kernel.isEffectCallableStaticDomain(scope.context, binder.type)) {
            throw LogicDiagnostic(declaration.span, "erased effect parameters require a sort or an index type in the preceding parameter scope")
        }
        scope.extend(binder.nameHint, binder.type)
    }
    if (typeCount != 0 && declaration.mutualGroup != null) {
        throw LogicDiagnostic(declaration.span, "generic effect workers cannot yet participate in an effect group")
    }
    fun accessor(projection: LName) = terms.effectArgumentAccessor(projection, declaration.span)
    val closed = CoreContext.empty
    fun fixedSort(type: LymTerm, context: CoreContext): Int? {
        val sort = kernel.whnf(context, kernel.infer(context, type)) as? LymTerm.Sort
        return (sort?.level?.normalize() as? CoreLevel.Fixed)?.value
    }
    fun dataUniverse(type: LymTerm, context: CoreContext): Int? =
        fixedSort(type, context)?.takeIf { it > 0 }?.minus(1)
    fun requireClosedDataShape(type: LymTerm, span: SourceSpan) {
        if (type.maxLooseBVarIndex >= 0 || type.maxUniverseParameterId >= 0 || kernel.whnf(closed, type) is LymTerm.Sort) {
            throw LogicDiagnostic(span, "this field program fragment needs a closed data type")
        }
    }
    fun closedDataUniverse(type: LymTerm, span: SourceSpan): Int {
        requireClosedDataShape(type, span)
        return dataUniverse(type, closed) ?: throw LogicDiagnostic(span, "this field program fragment needs a closed data type")
    }
    fun requireClosedDataType(type: LymTerm, span: SourceSpan) {
        if (closedDataUniverse(type, span) != 0) {
            throw LogicDiagnostic(span, "this field program fragment needs closed data parameter and result types")
        }
    }
    fun payloadSort(type: LymTerm, context: CoreContext, span: SourceSpan): CoreLevel {
        if (type.maxLooseBVarIndex >= context.size || kernel.whnf(context, type) is LymTerm.Sort) {
            throw LogicDiagnostic(span, "effect payload needs a value type in its checked scope")
        }
        val sort = kernel.whnf(context, kernel.infer(context, type)) as? LymTerm.Sort
            ?: throw LogicDiagnostic(span, "effect payload needs a value type in its checked scope")
        return sort.level.normalize()
    }
    var valuePrefix = authoredTypeScope.context
    parameterTypes.forEachIndexed { index, type ->
        if (kernel.whnf(valuePrefix, type) is LymTerm.Sort) {
            throw LogicDiagnostic(declaration.params[index].span, "an effect value parameter needs a data type")
        }
        valuePrefix = valuePrefix.extend(null, type)
    }
    val functionResultSort = payloadSort(sourceResult, sourceParameters.context, declaration.span)
    val declaredUniverse = effectPayloadUniverse(telescope.argumentSort.max(functionResultSort))
    fun checkedField(scope: LogicScope, receiver: LymTerm, member: String): NominalFieldOperand? =
        resolveNominalField(kernel, scope, receiver, member, nominalField)

    val bounds = declaration.accessBounds(sourceParameters, terms, kernel.typeQueries()) { place, keyword ->
        declaredAccessPaths(place, keyword, sourceParameters, typeCount until typeCount + parameterTypes.size,
            kernel.typeQueries(), nominalField, nominalArraySlot, terms)
    }
    val reads = bounds.reads
    val modifies = bounds.modifies
    val protected = declaration.noEscape.map { clause ->
        val position = declaration.params.indexOfFirst { it.name == clause.parameter }
        if (position !in parameterTypes.indices) {
            throw LogicDiagnostic(clause.span, "#noescape needs an object or program callback parameter of this application")
        }
        position
    }.sorted()
    val access = if (reads == null && modifies == null && protected.isEmpty()) null else SirDeclaredAccess(reads, modifies, protected)
    val heapProof = EffectHeapProofElaborator(terms, kernel, ::checkedField, indexedObject,
        { context, type -> nominalArraySlot(context, null, type) }, pendingCalls)
    val exceptional = declaration.contracts.filterIsInstance<ExceptionalEnsures>()
    val invariantExit = declaration.span.takeIf { declaration.maintainsClassInvariant && !declaration.noThrow }
    val postCarrier = (exceptional.firstOrNull()?.span ?: invariantExit)?.let { span ->
        if (declaration.noThrow) throw LogicDiagnostic(span, "#nothrow cannot declare #ensures throws")
        val runtime = LymTerm.Const(LName("lym.core.RuntimeException"))
        prepared.declaredExceptions.fold(runtime) { carrier, error ->
            joinFailureCarriers(carrier, LymTerm.Const(error), { exceptionLineage(it.name) }, span)
        }.also { carrier ->
            if (knownCarrier != null && knownCarrier != carrier) {
                throw LogicDiagnostic(span, "#ensures throws needs the public exception carrier for the worker")
            }
        }
    }
    val normalScope = prepared.contractParameters.extend("result", contractResult)
    val clauses = declaration.contracts.filterNot { it is Requires }
    fun heapPost(expression: Expr, postScope: LogicScope, exit: SirPostExit): SirHeapPost =
        elaborateHeapPost(expression, postScope, typeCount until typeCount + parameterTypes.size,
            terms, kernel, ::checkedField, indexedObject, { context, type -> nominalArraySlot(context, null, type) },
            prepared.signature.name, indexedOperation, pendingCalls, exit)
    val posts = clauses.map { clause ->
        val exit = when (clause) {
            is Ensures -> SirPostExit.RETURNED
            is ExceptionalEnsures -> SirPostExit.RAISED
            else -> throw LogicDiagnostic(clause.span, "this checked effect program supports #ensures clauses")
        }
        val postScope = if (exit == SirPostExit.RETURNED) normalScope else
            prepared.contractParameters.extend("error", checkNotNull(postCarrier))
        fun mutableObservation(expression: Expr): Pair<ParameterField, LymTerm>? {
            val field = expression as? Expr.Field ?: return null
            val receiver = field.target as? Expr.Name ?: return null
            val reference = postScope.local(receiver.value) ?: return null
            val parameter = postScope.localPosition(reference)?.minus(typeCount) ?: return null
            if (parameter !in parameterTypes.indices) return null
            return checkedField(postScope, reference, field.name)?.let { ParameterField(parameter, it.field) to it.type }
        }
        val equality = (clause.expr as? Expr.Binary)?.takeIf { it.op == "==" }
        if (exit == SirPostExit.RETURNED && equality != null) {
            val left = mutableObservation(equality.left)
            val field = left ?: mutableObservation(equality.right)
            if (field != null) {
                val (place, fieldType) = field
                val peer = if (left != null) equality.right else equality.left
                if (peer is Expr.Name && peer.value == "result" && peer.resolution == null) {
                    if (!kernel.isTypeDefEq(postScope.context, fieldType, contractResult.weaken(1))) {
                        throw LogicDiagnostic(clause.span, "#ensures result type differs from the checked field type")
                    }
                    return@map SirFieldPost(place, SirFieldPostKind.RESULT)
                }
                val entry = terms.oldOperand(peer, postScope, recordLookup = true)?.let(::mutableObservation)
                if (entry?.first == place) return@map SirFieldPost(place, SirFieldPostKind.OLD)
            }
        }
        heapPost(clause.expr, postScope, exit)
    }
    val stable = posts.indices.filter { index ->
        val post = posts[index]
        post is SirHeapPost && post.observations.isEmpty() && post.exit == SirPostExit.RETURNED
    }
    val carried = if (tryCertifiedResult && declaration.noThrow && functionResultSort == level(1) &&
        requirements.isNotEmpty() && requirements.none { it.runtime != null } && telescope.entryObservations.isEmpty() &&
        clauses.none { it is Ensures && it.proof != null } && posts.indices.none { index ->
            when (val post = posts[index]) {
                is SirFieldPost -> post.kind == SirFieldPostKind.RESULT
                is SirHeapPost -> post.observesResult || index !in stable && post.proposition.usesOuterBinder(post.observations.size)
                else -> false
            }
        }) {
        stableReply(sourceResult, requirements.size, stable.map { (posts[it] as SirHeapPost).proposition })
    } else null
    val authoredResult = carried?.type ?: sourceResult
    val workerResult = telescope.resultInWorkerScope(authoredResult)
    val certifyReturn = certifiedCallbackReturn || carried != null
    val authoredClauses = if (carried == null) clauses else clauses.filterIndexed { index, _ -> index !in stable }
    val authoredPosts = if (carried == null) posts else posts.filterIndexed { index, _ -> index !in stable }
    val explicitValuePosts = authoredClauses.zip(authoredPosts).mapNotNull { (clause, post) ->
        val script = when (clause) {
            is Ensures -> clause.proof
            is ExceptionalEnsures -> clause.proof
            else -> null
        } ?: return@mapNotNull null
        if (clause !is Ensures || post !is SirHeapPost || post.observations.isNotEmpty()) {
            throw LogicDiagnostic(clause.span, "an explicit #ensures proof needs a postcondition on the normal value")
        }
        post.proposition to script
    }
    val requiredCarrier = postCarrier ?: knownCarrier
    var bodyEmission = EffectBodyEmission(requiredCarrier = requiredCarrier, nominalError = requiredCarrier, workUniverse = declaredUniverse)
    fun includePayload(sort: CoreLevel) {
        val bound = bodyEmission.workUniverse.max(effectPayloadUniverse(sort))
        if (bound != bodyEmission.workUniverse) bodyEmission = bodyEmission.copy(workUniverse = bound)
    }
    fun workerCarrier() = bodyEmission.requiredCarrier ?: bodyEmission.raisedError ?: bodyEmission.callCarrier
    val exceptionLineages = mutableMapOf<LName, List<LName>>()
    fun lineage(type: LymTerm.Const): List<LName> = bodyEmission.runtimeFailureLineages[type.name]
        ?: exceptionLineages.getOrPut(type.name) { exceptionLineage(type.name) }
    val exceptionUpcasts = mutableMapOf<Pair<LymTerm.Const, LymTerm.Const>, NominalUpcast>()
    fun parentView(source: LymTerm.Const, target: LymTerm.Const, span: SourceSpan,
                   signedFailure: RuntimeFailureOperand? = null): NominalUpcast {
        fun missing(): Nothing = throw LogicDiagnostic(span, "exception '${source.name}' needs a checked parent view of '${target.name}'")
        if (signedFailure != null && signedFailure.allocation.nominalType == source) {
            return signedFailure.parentView(target) ?: missing()
        }
        return exceptionUpcasts.getOrPut(source to target) { exceptionUpcast(source, target) ?: missing() }
    }
    fun checkedException(type: LymTerm, span: SourceSpan, signedOwner: LName? = null): LymTerm.Const {
        requireClosedDataType(type, span)
        val nominal = kernel.whnf(closed, type) as? LymTerm.Const
        if (nominal == null || (nominal.name != signedOwner && exceptionClass(nominal.name) == null)) {
            throw LogicDiagnostic(span, "expected a checked nominal Exception type")
        }
        return nominal
    }

    fun recordException(nominal: LymTerm.Const) {
        if (bodyEmission.nominalError == null) bodyEmission = bodyEmission.copy(nominalError = nominal)
    }
    fun checkRaisedCarrier(raised: LymTerm.Const, carrier: LymTerm.Const, span: SourceSpan) {
        if (raised != carrier && carrier.name !in lineage(raised)) {
            throw LogicDiagnostic(span, "exception '${raised.name}' cannot escape through required carrier '${carrier.name}'")
        }
    }
    fun recordRaisedException(nominal: LymTerm.Const, span: SourceSpan, landing: FailureLanding?,
                              signedFailure: RuntimeFailureOperand? = null) {
        recordException(nominal)
        if (landing != null) landing.accept(nominal, span, signedFailure) else {
            bodyEmission.requiredCarrier?.let { checkRaisedCarrier(nominal, it, span) }
            bodyEmission = bodyEmission.copy(raisedError = joinFailureCarriers(bodyEmission.raisedError, nominal, ::lineage, span))
        }
    }
    // Higher payloads are confined to regions whose Core operations are emitted after elaboration.
    var encodingUniverse = declaredUniverse
    var staticCalls = emptySet<LName>()
    fun coreCall(name: LName, args: List<LymTerm>): LymTerm =
        args.fold(LymTerm.Const(name, listOf(encodingUniverse)) as LymTerm, LymTerm::App)

    fun ambientArgs(scope: LogicScope) = listOf(bound(scope.bindings.lastIndex), bound(scope.bindings.lastIndex - 1))
    val typePrefixDepth = ambient.bindings.size + typeCount
    val sourceTypeSlots = ambient.bindings.size until typePrefixDepth
    fun callerTypesAt(scope: LogicScope): List<LymTerm> = sourceTypeSlots.map(scope::valueAt)
    fun loopAmbient(scope: LogicScope) = ambientArgs(scope) + callerTypesAt(scope)
    fun bindTypeParameters(base: LogicScope): LogicScope =
        telescope.typeParameters.foldIndexed(base) { index, scope, binding ->
            scope.extend(binding.nameHint, binding.type, isGhost = true, parameterGroups = sourceParameters.groupedParameters[index])
        }
    fun workerValuesAt(scope: LogicScope, valueStart: Int): List<LymTerm> =
        callerTypesAt(scope) + (valueStart until scope.bindings.size).map(scope::valueAt)
    fun bindWorkerValues(base: LogicScope): LogicScope {
        val extra = base.bindings.size - typePrefixDepth
        val values = sourceParameters.bindings.drop(typeCount).foldIndexed(base) { index, scope, binding ->
            val domain = binding.type.weaken(extra, under = index)
            val sourceSlot = typeCount + index
            scope.extend(binding.nameHint, domain, sourceParameters.contextDepthOf(sourceSlot) != null,
                isGhost = telescope.isGhostArgument(index), parameterGroups = sourceParameters.groupedParameters[sourceSlot])
        }
        val observed = telescope.entryObservations.foldIndexed(values) { index, scope, observation ->
            val domain = observation.type.weaken(extra, under = parameterTypes.size + index)
            scope.extend(null, domain, isGhost = true)
        }
        val firstProof = parameterTypes.size + telescope.entryObservations.size
        return requirements.foldIndexed(observed) { index, scope, requirement ->
            val domain = requirement.proposition.weaken(extra, under = firstProof + index)
            val name = prepared.contractParameters.bindings[typeCount + firstProof + index].nameHint
            scope.extend(name, domain).withFact(bound(0))
        }
    }

    fun EffectInvocation.Named.signatureAt(scope: LogicScope): EffectCallSignature =
        target.weakenAmbient(scope.bindings.size - (checkedAt ?: typePrefixDepth))

    fun RegisteredEffectCallback.at(scope: LogicScope): RegisteredEffectCallback = weakenAmbient(scope.bindings.size - typePrefixDepth)

    // An invocation records the selected declaration at its actual lexical scope. Its Core fragment
    // uses two outer slots until the implicit registered-code telescope is bound at the worker boundary.
    fun registeredCall(signature: EffectCallSignature): EncodedEffectCall = bodyEmission.calls[signature.instance]
        ?: EncodedEffectCall(signature, bodyEmission.slots) {
            signature.registeredResultFamily(::accessor, signature.outcomeCarrier(workerCarrier()), encodingUniverse)
        }.also {
            bodyEmission = bodyEmission.copy(calls = bodyEmission.calls.put(signature.instance, it), slots = bodyEmission.slots + 2)
        }

    fun boundFactory(method: EffectBoundMethod): EncodedMethodFactory {
        val target = method.signature.name
        val existing = bodyEmission.factories[target]
        if (existing != null) {
            if (existing.method.signature.instance != method.signature.instance) {
                throw LogicDiagnostic(declaration.span, "method '$target' needs separate registrations for distinct virtual instances")
            }
            return existing
        }
        return EncodedMethodFactory(method, bodyEmission.slots).also {
            bodyEmission = bodyEmission.copy(factories = bodyEmission.factories.put(target, it), slots = bodyEmission.slots + 1)
        }
    }
    val typePrefix = bindTypeParameters(ambient)
    val parameters = bindWorkerValues(typePrefix).let { bindGroup?.invoke(it, typePrefixDepth) ?: it }
    fun resultAt(depth: Int): LymTerm = workerResult.weaken(depth - parameters.bindings.size)
    val descent = prepared.signature.measure?.let {
        EffectDescent(terms, kernel.typeQueries(), it, name, peers.keys.toList(),
            typePrefixDepth until parameters.bindings.size, parameters.bindings.size)
    }

    fun elaborateRegion(
        regionBody: EffectRegionBody,
        incoming: LogicScope,
        expected: LymTerm?,
        functionBody: Boolean,
        inheritedWriteScope: LocalWriteScope,
        allowsReturn: Boolean = functionBody,
        loop: LoopState? = null,
        loopDestination: LoopDestination? = loop?.let { LoopDestination(it) },
        fallthrough: LoopTransfer = LoopTransfer.BACK,
        capturedMutable: Map<String, MutableLocal> = emptyMap(),
        capturedVersions: Map<MutableLocal, Int> = emptyMap(),
        normalLocals: List<MutableLocal> = capturedMutable.values.toList(),
        returnLocals: List<MutableLocal> = emptyList(),
        failureLocals: List<MutableLocal> = emptyList(),
        caughtFailure: FailureLanding? = null,
        matchEntry: RegionMatchEntry? = null,
        entryObservations: List<RegionValueObservation> = emptyList(),
        negativeFallthrough: LoopTransfer = fallthrough,
        indexedIntrinsic: IndexedOperation? = null,
        capturedFields: ReachedFieldLookup = { _, _ -> null },
    ): CheckedEffectRegion {
        var scope = incoming
        var mutable = capturedMutable.toPersistentMap()
        var versions = capturedVersions
        var writeScope = inheritedWriteScope
        var assignments = emptySet<MutableLocal>()
        var declaredHere = emptySet<MutableLocal>()
        fun returnPacketAt(depth: Int): LymTerm =
            EffectValuePacket(returnLocals.map { it.typeAt(depth) }).prepend(resultAt(depth), functionResultSort).type
        fun local(expression: Expr, expected: LymTerm? = null): CheckedLocal {
            if (expression !is Expr.Name || scope.local(expression.value) == null) {
                throw LogicDiagnostic(expression.span, "this field program fragment needs an evaluated local operand")
            }
            val value = terms.programValue(expression, scope, expected, EffectCore.ambientBinders)
            val operand = value.sir as? SirValue.Local
                ?: throw LogicDiagnostic(expression.span, "this field program fragment needs an ordinary value operand")
            val definition = scope.programLocalDefinition(operand.index)
            val actual = if (definition == null) value.term else bound(scope.bindings.lastIndex - operand.index)
            if (expected != null) kernel.checkTerm(scope.context, actual, expected)
            return CheckedLocal(operand, actual, definition, scope.pendingPostconditions[operand.index])
        }
        fun ambientArgs() = ambientArgs(scope)
        fun current(variable: MutableLocal): CheckedLocal {
            val slot = versions.getValue(variable)
            return CheckedLocal(SirValue.Local(slot), bound(scope.bindings.lastIndex - slot))
        }

        fun proveOnEdge(
            at: LogicScope, input: LymTerm, observed: List<CheckedLocal>,
            predicateUnderBinder: (LymTerm) -> LymTerm, initial: Boolean = false, prove: (LymTerm) -> LymTerm?,
        ): LymTerm? {
            val evaluations = observed.map(CheckedLocal::operand).distinct().sortedByDescending(SirValue.Local::index)
                .mapNotNull { operand -> at.evaluationObservation(operand.index)?.let { CheckedEvaluation(operand, it) } }
            if (evaluations.isEmpty()) return prove(input)
            if (!initial) prove(input)?.let { return it }
            fun solve(value: LymTerm, index: Int): LymTerm? {
                val evaluation = evaluations.getOrNull(index) ?: return prove(value)
                val actual = evaluation.local(at).term
                val body = value.abstractOccurrences(actual) ?: return solve(value, index + 1)
                val initializer = evaluation.initializer(at)
                val proof = solve(body.instantiateArguments(listOf(initializer)), index + 1) ?: return null
                val type = evaluation.type(at)
                val family = LymTerm.Lam(type, predicateUnderBinder(body))
                val subst = LymTerm.Const(LName("lym.core.subst"), listOf(level(1)))
                return listOf(type, family, initializer, actual, evaluation.equality(at), proof)
                    .fold(subst as LymTerm, LymTerm::App)
            }
            // Peel newer evaluations first, since their initializers can depend on earlier ones.
            return solve(input, 0)
        }

        fun proveLoopProgress(state: LoopState, span: SourceSpan, resumed: (Int) -> CheckedLocal): SirValue.Proof? {
            val accessibility = state.accessibility ?: return null
            val slot = accessibility.carriedSlot
            val depth = scope.bindings.size
            val relation = accessibility.relation.weaken(depth - state.outerDepth)
            val incoming = state.originalValues(depth)
            val proof = if (slot != null) {
                val goal = LymTerm.App(LymTerm.App(relation, resumed(slot).term), incoming[slot])
                terms.assumption(scope, goal)
                    ?: throw LogicDiagnostic(span, "loop back edge needs evidence for the actual next cursor")
            } else {
                val types = state.variables.map { it.typeAt(depth) }
                val observed = types.indices.map(resumed)
                val before = EffectCallOperands.pack(types, incoming)
                val after = EffectCallOperands.pack(types, observed.map { it.term })
                val rank = checkNotNull(state.rank)
                proveOnEdge(scope, after, observed, { value ->
                    LymTerm.App(LymTerm.App(relation.weaken(1), value), before.weaken(1))
                }) { actual -> rank.step(scope, before, actual) }
                    ?: throw LogicDiagnostic(span, "loop back edge needs the actual invariant and a strictly smaller ghost measure")
            }
            return SirValue.Proof(proof)
        }

        fun callMayEscape(site: SirEffectTerminator.Invocation): Boolean = when (bodyEmission.escapes.getValue(site)) {
            InvocationEscape.NEVER -> false
            InvocationEscape.RAISES -> true
            InvocationEscape.PEER_CARRIER -> workerCarrier() != null
        }
        val packetsFailure = caughtFailure != null || failureLocals.isNotEmpty()
        fun failurePacket(depth: Int, error: LymTerm): EffectValuePacket =
            EffectValuePacket(listOf(caughtFailure?.type ?: error) + failureLocals.map { it.typeAt(depth) })
        fun failureType(depth: Int, error: LymTerm, escapes: Boolean): LymTerm? =
            if (packetsFailure && escapes) failurePacket(depth, error).type
            else null

        fun emitFailure(output: EffectRegionOutput, ambient: List<LymTerm>, depth: Int, error: LymTerm, locals: List<LymTerm>,
                        sourceType: LymTerm.Const? = null, signedFailure: RuntimeFailureOperand? = null): LymTerm {
            val lexical = caughtFailure?.type
            val destination = lexical ?: workerCarrier()
            val payload = if (destination == null || sourceType == null || destination == sourceType) error
                else parentView(sourceType, destination, regionBody.span, signedFailure).apply(error)
            if (!packetsFailure) return coreCall(EffectCore.raise, ambient + output.type + payload)
            val saved = failurePacket(depth, ambient[1]).pack(listOf(payload) + locals)
            return coreCall(EffectCore.done, ambient + output.type + output.failure(saved))
        }

        fun leaveLoop(output: EffectRegionOutput, ambient: List<LymTerm>, depth: Int, packet: LymTerm): LymTerm =
            coreCall(EffectCore.done, ambient.map { it.weaken(depth) } + output.type.weaken(depth) + output.weaken(depth).leaveLoop(packet))

        fun routeLoopTransfers(
            flow: EffectRegionResult, depth: Int, value: LymTerm, output: EffectRegionOutput, ambient: List<LymTerm>,
            proceed: (EffectRegionResult, Int, LymTerm) -> LymTerm, resumeBack: ((Int) -> LymTerm)? = null,
            leave: (Int) -> LymTerm,
        ): LymTerm {
            fun goal(at: Int): LymTerm = coreCall(EffectCore.computation, ambient.map { it.weaken(at) } + output.type.weaken(at))
            fun afterBack(remaining: EffectRegionResult, at: Int, operand: LymTerm): LymTerm {
                val exiting = remaining.loopExit ?: return proceed(remaining, at, operand)
                return remaining.selectLoopExit(goal(at), LymTerm.Lam(remaining.withoutLoop.type,
                    proceed(remaining.withoutLoop.weaken(1), at + 1, bound(0))),
                    LymTerm.Lam(exiting, leave(at + 1)), operand)
            }
            val continuing = flow.loopBack ?: return afterBack(flow, depth, value)
            val remaining = flow.withoutLoopBack
            val outer = output.weaken(depth + 1)
            val resumed = resumeBack?.invoke(depth + 1) ?:
                coreCall(EffectCore.done, ambient.map { it.weaken(depth + 1) } + outer.type + outer.continueLoop(bound(0)))
            return flow.selectLoopBack(goal(depth), LymTerm.Lam(remaining.type, afterBack(remaining.weaken(1), depth + 1, bound(0))),
                LymTerm.Lam(continuing, resumed), value)
        }

        fun backType(reachesBack: Boolean, depth: Int): LymTerm? =
            if (reachesBack) checkNotNull(loopDestination).backType(depth, encodingUniverse) else null

        fun update(variable: MutableLocal, value: CheckedLocal) {
            versions = versions + (variable to value.operand.index)
            if (mutable[variable.name] === variable) scope = scope.withAlias(variable.name, value.term)
        }

        fun checkShadow(name: String, span: SourceSpan) {
            if (mutable[name] in declaredHere) throw LogicDiagnostic(span, "local value shadows a mutable local declared in this block")
        }

        fun enterState(
            incoming: LogicScope, state: List<MutableLocal>, visible: Map<String, MutableLocal>,
            preserved: Set<MutableLocal> = emptySet(),
        ): Pair<LogicScope, Map<MutableLocal, Int>> {
            var entered = state.fold(incoming) { current, variable -> current.extend(null, variable.typeAt(current.bindings.size)) }
            val carried = versions + state.withIndex().filter { it.value !in preserved }.associate { (index, variable) ->
                variable to incoming.bindings.size + index
            }
            for (variable in state) {
                if (visible[variable.name] === variable) {
                    entered = entered.withAlias(variable.name, bound(entered.bindings.lastIndex - carried.getValue(variable)))
                }
            }
            return entered to carried
        }

        fun packetLambda(types: List<LymTerm>, body: LymTerm): LymTerm.Lam {
            val inner = types.foldRightIndexed(body) { slot, type, tail -> LymTerm.Lam(type.weaken(slot), tail) }
            return EffectCallOperands.packetLambda(types, inner, ::accessor)
        }

        var steps = persistentListOf<EffectStep>()
        fun fieldValuesNow(): ReachedFieldLookup {
            val prefix = steps
            return { receiver, field -> reachingFieldValue(prefix.size, receiver, field,
                { prefix[it].end }, { prefix[it].observedField }, capturedFields) }
        }
        var proofDirectives = persistentHashMapOf<Int, PersistentList<SirEffectProofDirective>>()
        fun noteProofDirective(directive: SirEffectProofDirective) {
            val point = steps.size
            proofDirectives = proofDirectives.put(point, (proofDirectives[point] ?: persistentListOf()).add(directive))
        }
        fun proveReturn(value: PureValue) {
            if (explicitValuePosts.isEmpty()) return
            val depth = scope.bindings.size - parameters.bindings.size
            var proofScope = scope
            // The authored contract names keep their original parameters even if the body shadows them.
            for ((position, parameter) in prepared.contractParameters.bindings.withIndex()) {
                val spelling = parameter.nameHint ?: continue
                proofScope = proofScope.withAlias(spelling, scope.valueAt(ambient.bindings.size + position))
            }
            proofScope = proofScope.withAlias("result", value.term)
            value.postconditionProof?.let { proofScope = proofScope.withFact(it) }
            for ((proposition, script) in explicitValuePosts) {
                val goal = proposition.weaken(depth, under = 1).instantiateArguments(listOf(value.term))
                val evidence = try {
                    terms.prove(script, proofScope, goal)
                } catch (failure: LogicDiagnostic) {
                    // This assumption can be supplied by the checked completion at the actual return state.
                    val action = script.statements.singleOrNull() as? ProofStmt.Action
                    if (declaration.requiresTermination && action?.name == "assumption" && action.args.isEmpty() &&
                        action.body == null && action.caseBlock == null) continue
                    throw failure
                }
                noteProofDirective(SirEffectProofDirective.StaticFact(goal, evidence))
            }
        }
        fun freezeAtPoint(types: Map<SirProofHeapInput, LymTerm>): Map<SirProofHeapInput, LymTerm> {
            val captures = mutableMapOf<SirProofHeapInput.Reached, SirProofHeapInput.Frozen>()
            val selected = types.keys.filterIsInstance<SirProofHeapInput.Selected>().groupBy({ it.field }, { it.projections })
            fun freeze(input: SirProofHeapInput.Direct): SirProofHeapInput.Frozen = when (input) {
                is SirProofHeapInput.Frozen -> input
                is SirProofHeapInput.Reached -> captures.getOrPut(input) {
                    val id = bodyEmission.nextHeapSnapshot
                    bodyEmission = bodyEmission.copy(nextHeapSnapshot = id + 1)
                    noteProofDirective(SirEffectProofDirective.Freeze(id, input.observation, selected[input].orEmpty()))
                    SirProofHeapInput.Frozen(id)
                }
            }
            return types.mapKeys { (input, _) -> when (input) {
                is SirProofHeapInput.Direct -> freeze(input)
                is SirProofHeapInput.Selected -> input.copy(field = freeze(input.field))
            } }
        }
        fun reachedRead(input: SirProofHeapInput): LymTerm? {
            val observation = (input as? SirProofHeapInput.Reached)?.observation ?: return null
            val projection = observation.projection as? SirHeapProjection.Field ?: return null
            var depth = 0
            for (step in steps.asReversed()) {
                when (val end = step.end) {
                    is SirEffectTerminator.ReadField -> if (end.receiver == observation.receiver && end.field == projection.field) {
                        return bound(depth)
                    }
                    is SirEffectTerminator.Evaluate -> if (end.observesResult) depth++
                    is SirEffectTerminator.ReadArraySlot -> Unit
                    else -> return null
                }
                depth++
            }
            return null
        }
        fun reuseReachedReads(closed: PlannedHeapProof.ClosedValue): Pair<LymTerm, LymTerm>? {
            val replies = closed.observations.keys.map { reachedRead(it) ?: return null }
            for ((index, entry) in closed.observations.entries.withIndex()) {
                val (input, type) = entry
                val sort = kernel.whnf(scope.context, kernel.infer(scope.context, type)) as LymTerm.Sort
                val same = CorePrelude.eqType(type.weaken(1), bound(0), replies[index].weaken(1), sort.level)
                // The completion proof checks that the actual read still agrees with this snapshot.
                noteProofDirective(SirEffectProofDirective.Assert(SirHeapPredicate(listOf(input), same)))
            }
            val arguments = scope.bindings.indices.reversed().map(::bound) + replies
            return closed.term.instantiateArguments(arguments) to closed.type.instantiateArguments(arguments)
        }
        var reachedExit: ReachedExit? = null
        // A nested block with no result has Unit only if it can complete normally.
        var checkedExits = 0
        fun fieldRequest(
            receiver: CheckedLocal, member: NominalFieldOperand, value: PureValue?, binding: String? = null,
            observation: RuntimeGuardObservation? = null,
        ) {
            val edge = SirNormalEdge(steps.size + 1)
            val systemAndError = ambientArgs()
            val arguments = listOf(systemAndError.first(), member.type, LymTerm.App(member.addressAccessor, receiver.term), member.key)
            val reply = if (value == null) member.type else unit
            includePayload(payloadSort(member.type, scope.context, body.span).max(member.storageUniverse.succ()))
            val end = if (value == null) SirEffectTerminator.ReadField(member.field, receiver.operand, edge, observation = observation)
            else SirEffectTerminator.WriteField(member.field, receiver.operand, value.sir, edge)
            val observed = if (value == null) ReachedFieldValue(bound(0), scope.bindings.size + 1)
                else ReachedFieldValue(value.term, scope.bindings.size)
            steps += EffectStep(end, reply, systemAndError, observedField = observed, emit = {
                val operation = if (value == null) coreCall(EffectCore.readField, arguments)
                else coreCall(EffectCore.writeField, arguments + value.term)
                EffectStepCore.Action(operation)
            })
            scope = scope.extend(binding, reply)
        }

        fun reply(): CheckedLocal = CheckedLocal(SirValue.Local(scope.bindings.lastIndex), bound(0))

        fun sourceOperand(operand: SirValue, span: SourceSpan): SirValue = when (operand) {
            is SirValue.Constructor -> SirValue.Constructor(operand.family, operand.name, operand.universes,
                operand.genericArguments, operand.fields.map { sourceOperand(it, span) })
            is SirValue.SameRef -> SirValue.SameRef(sourceOperand(operand.left, span), sourceOperand(operand.right, span))
            is SirValue.Local, is SirValue.Natural, is SirValue.Text, is SirValue.Proof, is SirValue.TypeValue, is SirValue.Ghost -> operand
            else -> throw LogicDiagnostic(span, "this total call needs already evaluated or literal operands")
        }

        fun sourceCall(call: SirValue.Call, span: SourceSpan): SirValue.Call =
            SirValue.Call(call.name, call.universes, call.genericArguments, call.arguments.map { sourceOperand(it, span) })

        // The extra operand is the receiver in object.property(args) and super.property(args).
        // A qualified Owner.property(object) names the worker and supplies its receiver explicitly.
        fun appliesGetter(method: EffectInvocation.Named, call: Expr.Call): Boolean =
            method.arguments.size == call.args.size + 1 && terms.isGetter(method.name)

        fun declaredResult(expression: Expr, candidates: (Expr) -> List<CallCandidate>): LymTerm? = when (expression) {
            is Expr.Name -> if (scope.effectGroup(expression.value) != null) null else
                scope.local(expression.value)?.let { kernel.infer(scope.context, it) }
            is Expr.Index -> declaredResult(expression.getCall(), candidates)
            is Expr.Call -> candidates(expression).let { calls ->
                if (calls.any { it !is EffectInvocation || it.telescope.typeParameters.isNotEmpty() ||
                        it is EffectInvocation.Named && (it.target.universeParameters.isNotEmpty() ||
                            appliesGetter(it, expression)) }) null
                else calls.filterIsInstance<EffectInvocation>().map {
                    when (it) {
                        is EffectInvocation.Callback -> it.shapeAt(scope).let { shape ->
                            shape.independentResult?.let { reply ->
                                if (shape.certifiedResult) checkedResultRefinement(kernel.typeQueries(), scope, reply, expression.span).data
                                else CallbackOutcome.forBound(shape.errorType)?.valueType(reply, expression.span) ?: reply
                            }
                        }
                        else -> it.sourceResult.takeIf { result -> result.maxLooseBVarIndex < 0 }
                    }
                }.distinct().singleOrNull()
            }
            is Expr.Field -> declaredResult(expression.target, candidates)?.let { receiver ->
                val type = kernel.whnf(scope.context, receiver)
                resolveNominalField(scope.context, type, expression.name, nominalField)?.type
                    ?: terms.stableFieldType(scope, type, expression.name)
            }
            else -> null
        }

        fun effectMember(call: Expr.Call, member: Expr.Field, receiver: LymTerm): EffectInvocation? =
            terms.virtualEffectMember(member, receiver, scope.context)?.let {
                EffectInvocation.Virtual(it, member.target, call.args)
            } ?: terms.nominalEffectMember(member, receiver, scope.context, pendingCalls)?.let {
                EffectInvocation.Named(it, listOf(member.target) + call.args)
            }

        fun callCandidates(expression: Expr): List<CallCandidate> {
            val call = expression as? Expr.Call ?: return emptyList()
            val callee = (call.callee as? Expr.TypeApply)?.callee ?: call.callee
            if (callee is Expr.Name && scope.effectGroup(callee.value) != null) return emptyList()
            val local = (callee as? Expr.Name)?.let { scope.runtimeLocal(it.value, it.span)?.let(scope::localPosition) }
            if (local != null && call.callee is Expr.Name) {
                scope.boundMethodAt(local)?.let { return listOf(EffectInvocation.Bound(it, SirValue.Local(local), call.args)) }
                val type = kernel.whnf(scope.context, kernel.infer(scope.context, scope.valueAt(local)))
                EffectCallbackType.shape(type)?.takeIf { it.hasSupportedBound }?.let { shape ->
                    return listOf(EffectInvocation.Callback(LName(call.callee.value), SirValue.Local(local), shape,
                        scope.bindings.size, call.args))
                }
            }
            val member = callee as? Expr.Field
            if (member != null) when (val parent = terms.superCall(member, scope)) {
                is NominalSuperMethod.Effect -> return listOf(EffectInvocation.Named(parent.signature,
                    listOf(Expr.Name("this", member.target.span)) + call.args, superMethod = parent))
                is NominalSuperMethod.Pure -> return emptyList()
                null -> Unit
            }
            if (member != null && !terms.isQualifiedValue(member, scope)) {
                val receiver = declaredResult(member.target, ::callCandidates)
                if (receiver != null) {
                    effectMember(call, member, receiver)?.let { return listOf(it) }
                    if (terms.hasOrdinaryNominalMember(member, receiver, scope)) return emptyList()
                }
            }
            return terms.effectCallCandidates<CallCandidate>(call, scope, pendingCalls, peers.keys) { target, receiver ->
                val arguments = if (receiver == null) call.args else listOf(receiver) + call.args
                peers[target]?.let { EffectInvocation.Peer(it, arguments) }
                    ?: lookupCall(target)?.let { EffectInvocation.Named(it, arguments) }
                    ?: OrdinaryCall(target, receiver)
            }
        }

        fun emission() = RegionEmission(scope, mutable, versions, writeScope, assignments, declaredHere,
            steps, proofDirectives, bodyEmission, caughtFailure?.observed, reachedExit, checkedExits)

        fun installEmission(emitted: RegionEmission) {
            scope = emitted.scope
            mutable = emitted.mutable
            versions = emitted.versions
            writeScope = emitted.writeScope
            assignments = emitted.assignments
            declaredHere = emitted.declaredHere
            steps = emitted.steps
            proofDirectives = emitted.proofDirectives
            bodyEmission = emitted.bodyEmission
            caughtFailure?.observed = emitted.observedFailure
            reachedExit = emitted.reachedExit
            checkedExits = emitted.checkedExits
        }

        // A trial owns its emitted state. Queries still reach the declaration dependency recorder,
        // since a change to a rejected candidate can change the next overload decision.
        val callTrials = object : CallEvaluationTrials {
            override fun <T> stage(build: () -> T): StagedCallEvaluation<T> {
                val before = emission()
                return try {
                    val value = build()
                    val after = emission()
                    StagedCallEvaluation(value) {
                        check(emission() == before) { "call trial belongs to another region state" }
                        installEmission(after)
                    }
                } finally {
                    installEmission(before)
                }
            }
        }

        fun <T> attemptOperand(check: () -> T): T {
            val saved = emission()
            return try {
                check()
            } catch (delayed: LogicUnsolved) {
                installEmission(saved)
                throw delayed
            }
        }

        fun <T> inStandaloneValueBlock(expression: Expr, check: () -> T): T {
            if (expression !is Expr.Block && expression !is Expr.WithContext) return check()
            val outer = writeScope
            writeScope = LocalWriteScope()
            try {
                return check()
            } finally {
                writeScope = outer
            }
        }

        lateinit var evaluateOperand: (Expr, LymTerm?) -> CheckedLocal
        fun valueOperand(
            expression: Expr, expected: LymTerm?, retained: (CheckedLocal) -> PureValue = CheckedLocal::value,
        ): PureValue {
            if (expression is Expr.IntLiteral && expected == LymTerm.Const(CorePrelude.NAT)) {
                return terms.programValue(expression, scope, expected, EffectCore.ambientBinders)
            }
            return attemptOperand {
                val value = evaluateOperand(expression, expected)
                if (scope.boundMethodAt(value.operand.index) != null) {
                    throw LogicDiagnostic(expression.span, "a bound effect method may only be copied or invoked locally")
                }
                retained(value)
            }
        }

        var ghosts = GhostAssignments(terms, loop?.invariant?.proofs?.ghosts?.variables.orEmpty())
        fun <T> inValueScope(body: () -> T): T {
            val outer = scope
            val outerGhosts = ghosts
            ghosts = GhostAssignments(terms)
            val outerMutable = mutable
            val outerVersions = versions
            val outerDeclarations = declaredHere
            var outgoingVersions = outerVersions
            declaredHere = emptySet()
            try {
                val value = body()
                val reached = outerMutable.values.associateWith(::current)
                scope = scope.leaveValueBlock(outer)
                mutable = outerMutable
                versions = outerVersions
                for ((variable, slot) in reached) update(variable, slot)
                outgoingVersions = versions
                return value
            } finally {
                mutable = outerMutable
                versions = outgoingVersions
                ghosts = outerGhosts
                declaredHere = outerDeclarations
            }
        }

        fun <T> withContextEntries(expression: Expr.WithContext, body: (Int) -> T): T {
            val depth = scope.bindings.size
            return inValueScope {
                scope = scope.enterContextFrame()
                for (entry in expression.entries) {
                    if (entry.rule != null) {
                        scope = terms.activateContextRule(scope, entry)
                        continue
                    }
                    val value = valueOperand(entry.value, null)
                    val position = (value.sir as SirValue.Local).index
                    checkContextEntryType(scope, kernel.infer(scope.context, value.term), kernel.typeQueries(), entry.span)
                    val name = contextEntryName(entry)
                    val groups = terms.initializerGroups(entry.value, scope, null)
                    scope = scope.withContextAlias(name, position, groups ?: scope.groupedParameters[position])
                    mutable = mutable.remove(name)
                }
                body(scope.bindings.size - depth)
            }
        }

        lateinit var evaluateField: (Expr, LymTerm?) -> PureValue
        lateinit var guardCall: (ProgramRuntimeGuard, (LymTerm) -> PureValue) -> PureValue

        fun emitEvaluation(value: PureValue, result: LymTerm, span: SourceSpan, binding: String?): CheckedLocal {
            val sort = payloadSort(result, scope.context, span)
            val operand = when (val input = value.sir) {
                is SirValue.Call -> sourceCall(input, span)
                is SirValue.Lambda -> input
                is SirValue.Apply -> {
                    val function = input.function as? SirValue.Local
                        ?: throw LogicDiagnostic(span, "effect region application requires an evaluated total function value")
                    SirValue.Apply(function, input.arguments.map { sourceOperand(it, span) })
                }
                is SirValue.StableField -> {
                    check(input.receiver is SirValue.Local) { "stable field read needs an evaluated receiver" }
                    input
                }
                is SirValue.Projection -> {
                    check(input.receiver is SirValue.Local) { "record projection needs an evaluated receiver" }
                    input
                }
                is SirValue.NominalUpcast -> {
                    check(input.receiver is SirValue.Local) { "nominal upcast needs an evaluated receiver" }
                    input
                }
                else -> sourceOperand(input, span)
            }
            // The theorem uses the actual evaluated operands, including
            // any earlier field reads. It stays in that lexical context:
            // a later store cannot change the inputs of this value call.
            val post = value.completedPostcondition
            if (post != null) {
                for (fact in kernel.typeQueries().resultFacts(scope, post)) scope = scope.withFact(fact)
                if (authoredPosts.isNotEmpty()) {
                    noteProofDirective(SirEffectProofDirective.StaticFact(kernel.infer(scope.context, post), post))
                }
            }
            includePayload(sort)
            val types = ambientArgs()
            val end = SirEffectTerminator.Evaluate(operand, result, SirNormalEdge(steps.size + 1))
            steps += EffectStep(end, result, types, emit = {
                EffectStepCore.Action(coreCall(EffectCore.done, types + result + value.term))
            })
            val prefix = value.dynamicGroup ?: (value.sir as? SirValue.Local)?.let { scope.dynamicGroupCalls[it.index] }
            scope = scope.extend(binding, result).withPendingPostcondition(value)
            if (prefix != null) {
                scope = scope.copy(dynamicGroupCalls = scope.dynamicGroupCalls.put(scope.bindings.lastIndex, prefix))
            }
            val proof = if (post == null) scope.pendingPostconditions[scope.bindings.lastIndex] else LocalCallProof(post, 0)
            return reply().copy(definition = ProgramLocalDefinition(result, value.term), resultProof = proof)
        }

        fun recordEvaluation(value: PureValue, result: LymTerm, span: SourceSpan, binding: String? = null): CheckedLocal {
            kernel.checkTerm(scope.context, value.term, result)
            return emitEvaluation(value, result, span, binding)
        }

        fun emitIndexedRequest(
            operation: IndexedOperation, arguments: List<CheckedLocal>, result: LymTerm, span: SourceSpan,
        ): CheckedLocal {
            check(arguments.size == operation.arity) { "checked indexed operation changes its authored arguments" }
            val receiver = arguments.first()
            val context = scope.context
            val receiverType = kernel.infer(context, receiver.term)
            val layout = indexedObject(context, receiverType)
                ?: throw LogicDiagnostic(span, "${operation.intrinsic} needs a checked indexed receiver")
            val edge = SirNormalEdge(steps.size + 1)
            val ambient = ambientArgs()
            val action: Triple<LymTerm, SirEffectTerminator.IndexedRequest, () -> LymTerm> = when (operation) {
                IndexedOperation.SNAPSHOT -> Triple(layout.arrayType, SirEffectTerminator.SnapshotIndexed(receiver.operand, edge)) {
                    coreCall(EffectCore.inspect, layout.snapshotOperands(context, encodingUniverse, ambient.first(), receiver.term))
                }
                IndexedOperation.READ, IndexedOperation.WRITE -> {
                    val slot = checkNotNull(nominalArraySlot(context, null, receiverType))
                    val index = arguments[1]
                    fun operands() = slot.requestOperands(context, encodingUniverse, ambient.first(), receiver.term, index.term)
                    if (operation == IndexedOperation.READ) {
                        Triple(slot.elementType, SirEffectTerminator.ReadIndexedSlot(receiver.operand, index.operand, edge)) {
                            coreCall(EffectCore.inspect, operands())
                        }
                    } else {
                        val value = arguments[2]
                        Triple(unit, SirEffectTerminator.WriteIndexedSlot(receiver.operand, index.operand, value.operand, edge)) {
                            coreCall(EffectCore.update, operands() + value.term)
                        }
                    }
                }
            }
            val (type, end, request) = action
            if (!kernel.isTypeDefEq(context, type, result)) {
                throw LogicDiagnostic(span, "${operation.intrinsic} result must match the checked indexed operation")
            }
            includePayload(layout.storageUniverse.succ())
            steps += EffectStep(end, result, ambient, emit = { EffectStepCore.Action(request()) })
            scope = scope.extend(null, result)
            return reply()
        }

        fun arraySlotRequest(expression: Expr.Call, assignment: Expr.Field? = null, binding: String? = null): CheckedLocal? {
            val method = expression.callee as? Expr.Field ?: return null
            val backing = method.target as? Expr.Field ?: return null
            val name = backing.target as? Expr.Name ?: return null
            val writing = assignment != null
            val accessor = if (writing) "updatedIndexed" else "getIndexed"
            if (method.name != accessor || expression.args.size != if (writing) 2 else 1) return null
            if (expression.using.isNotEmpty() || expression.gives != null || expression.argumentNames.any { it != null }) return null
            if (scope.local(name.value) == null) return null
            if (assignment != null) {
                val target = assignment.target as? Expr.Name ?: return null
                if (target.value != name.value || backing.name != assignment.name) return null
                if (expression.args[1] !is Expr.Name && expression.args[1] !is Expr.IntLiteral) return null
            }
            val receiver = local(name)
            val member = checkedField(scope, receiver.term, backing.name) ?: return null
            val owner = kernel.infer(scope.context, receiver.term)
            val slot = nominalArraySlot(scope.context, member.field, owner) ?: return null
            val entryDepth = scope.bindings.size
            val start = steps.size
            val exit = reachedExit
            val staged = callTrials.stage {
                val index = evaluateOperand(expression.args.first(), slot.indexType)
                val indexDepth = scope.bindings.size
                val value = expression.args.getOrNull(1)?.let {
                    valueOperand(it, slot.elementType.weaken(scope.bindings.size - entryDepth))
                }
                // The indexed request replaces a backing-field access. An effectful operand could change that backing.
                if (steps.subList(start, steps.size).any { it.end !is SirEffectTerminator.Evaluate } || reachedExit !== exit) {
                    return@stage null
                }
                val added = scope.bindings.size - entryDepth
                val indexTerm = index.term.weaken(scope.bindings.size - indexDepth)
                val result = if (writing) unit else slot.elementType.weaken(added)

                // Check the selected operation without performing a separate read of the backing field.
                val arrayName = "\$slotBacking"
                val indexName = "\$slotIndex"
                val valueName = "\$slotValue"
                var checkedScope = scope.extend(arrayName, member.type.weaken(added))
                    .withAlias(indexName, indexTerm.weaken(1))
                if (value?.sir is SirValue.Local) checkedScope = checkedScope.withAlias(valueName, value.term.weaken(1))
                val checkedCall = expression.copy(callee = method.copy(target = Expr.Name(arrayName, backing.span)),
                    args = expression.args.mapIndexed { position, argument ->
                        when {
                            position == 0 -> Expr.Name(indexName, argument.span)
                            value?.sir is SirValue.Local -> Expr.Name(valueName, argument.span)
                            else -> argument
                        }
                    })
                val expected = (if (writing) member.type else slot.elementType).weaken(added + 1)
                val checked = terms.programValue(checkedCall, checkedScope, expected, EffectCore.ambientBinders)
                val operation = (if (writing) slot.writeBacking else slot.readBacking).weaken(added + 1)
                var body = operation
                while (body is LymTerm.Lam) body = body.body
                if ((checked.sir as? SirValue.Call)?.name != nominalTypeHead(body)?.name) return@stage null
                val operands = listOf(bound(0), indexTerm.weaken(1)) + listOfNotNull(value?.term?.weaken(1))
                if (!kernel.isDefEq(checkedScope.context, expected, checked.term, operands.fold(operation, LymTerm::App))) {
                    return@stage null
                }

                val edge = SirNormalEdge(steps.size + 1)
                val ambient = ambientArgs()
                val requestScope = scope.context
                val receiverTerm = receiver.term.weaken(added)
                includePayload(slot.storageUniverse.succ())
                val end = if (value == null) SirEffectTerminator.ReadArraySlot(member.field, receiver.operand, index.operand, edge)
                else SirEffectTerminator.WriteArraySlot(member.field, receiver.operand, index.operand, value.sir, edge)
                steps += EffectStep(end, result, ambient, emit = {
                    val arguments = slot.requestOperands(requestScope, encodingUniverse, ambient.first(), receiverTerm, indexTerm)
                    val operation = if (value == null) coreCall(EffectCore.inspect, arguments)
                    else coreCall(EffectCore.update, arguments + value.term)
                    EffectStepCore.Action(operation)
                })
                scope = scope.extend(binding, result)
                reply()
            }
            val request = staged.value ?: return null
            staged.commit()
            return request
        }

        fun adaptCallback(value: CheckedLocal, expected: LymTerm, span: SourceSpan, binding: String?): CheckedLocal? {
            val expectedType = kernel.whnf(scope.context, expected)
            if (nominalTypeHead(expectedType)?.name != EffectCallbackType.handle) return null
            val handle = bound(scope.bindings.lastIndex - value.operand.index)
            val actualType = kernel.whnf(scope.context, kernel.infer(scope.context, handle))
            if (nominalTypeHead(actualType)?.name != EffectCallbackType.handle) return null

            val added = scope.bindings.size - typePrefixDepth
            val sourceType = actualType.withoutInnerBinders(added)
            val targetType = expectedType.withoutInnerBinders(added)
            if (sourceType == null || targetType == null) {
                throw LogicDiagnostic(span, "a callback packet adapter needs signatures independent of local runtime values")
            }
            val source = EffectCallbackType.shape(sourceType) ?: return null
            val target = EffectCallbackType.shape(targetType) ?: return null
            val ordinal = bodyEmission.callbackAdaptations.size
            val adapter = AdaptedEffectCallback.resolve(name, ordinal, source, target,
                kernel.typeQueries(), typePrefix.context, ::accessor) ?: return null

            val slot = bodyEmission.slots
            bodyEmission = bodyEmission.copy(callbackAdaptations = bodyEmission.callbackAdaptations.add(EncodedCallbackAdaptation(adapter, slot)),
                slots = slot + 1)
            includePayload(source.payloadUniverse.max(target.payloadUniverse).succ())
            val end = SirEffectTerminator.AdaptCallback(ordinal, value.operand, sourceType, targetType, SirNormalEdge(steps.size + 1))
            val types = ambientArgs()
            val ticket = bound(scope.bindings.size + slot)
            val local = adapter.weaken(added)
            steps += EffectStep(end, expectedType, types, emit = {
                EffectStepCore.Action(local.bind(encodingUniverse, types[0], types[1], ticket, handle))
            })
            scope = scope.extend(binding, expectedType)
            return reply()
        }

        fun convertValue(
            value: CheckedLocal, selected: ResolvedCoercion, expected: LymTerm, span: SourceSpan, binding: String?,
            weakening: Int = 0,
        ): CheckedLocal {
            val depth = scope.bindings.size
            val converter = (selected as? ResolvedCoercion.Projected)?.let {
                val convert = terms.programCoercionFunction(scope, it, span, EffectCore.ambientBinders, weakening)
                emitEvaluation(convert, kernel.infer(scope.context, convert.term), span, null).value()
            }
            val added = scope.bindings.size - depth
            val coerced = terms.applyProgramCoercion(scope, selected, value.value().weakenCore(added),
                span, EffectCore.ambientBinders, weakening + added, converter)
            return recordEvaluation(coerced, expected.weaken(added), span, binding)
        }

        fun matchesBoundMethodAnnotation(value: CheckedLocal, expected: LymTerm, binding: String?): Boolean {
            // An annotated local retains the receiver and its selected slot. Materializing a standalone callback needs an adapter.
            if (binding == null || scope.local(binding)?.let(scope::localPosition) != value.operand.index) return false
            val method = scope.boundMethodAt(value.operand.index) ?: return false
            val callback = EffectCallbackType.shape(kernel.whnf(scope.context, expected)) ?: return false
            if (callback.errorType != LymTerm.Const(CorePrelude.NOTHING)) return false
            val (arguments, result) = when (method) {
                is LocalBoundEffectMethod.Virtual -> method.call.arguments to method.call.returnType
                is LocalBoundEffectMethod.Registered -> {
                    val signature = method.method.signature
                    if (!signature.noThrow) return false
                    method.method.arguments(method.receiverValue(scope).term) to signature.returnType
                }
            }
            val parameters = arguments.parameterTypes
            if (callback.requirements.isNotEmpty() || arguments.requirements.isNotEmpty() || arguments.entryObservations.isNotEmpty() ||
                parameters.size != callback.parameterTypes.size) return false
            var context = scope.context
            for ((declared, annotated) in parameters.zip(callback.parameterTypes)) {
                if (!kernel.isTypeDefEq(context, declared, annotated)) return false
                context = context.extend(null, declared)
            }
            val formals = parameters.indices.reversed().map(::bound)
            return kernel.isTypeDefEq(context, result, callback.weaken(formals.size).resultFor(formals))
        }

        fun observeEvaluation(value: CheckedLocal): CheckedEvaluation? {
            val definition = value.definition ?: return null
            val step = steps.lastOrNull() ?: return null
            val evaluation = step.end as? SirEffectTerminator.Evaluate ?: return null
            if (value.operand.index != scope.bindings.lastIndex) return null
            val observation = EffectEvaluationObservation(evaluation.result, definition.initializer)
            val packet = observation.pack()
            val projections = observation.projections(::accessor)
            steps = steps.set(steps.lastIndex, EffectStep(evaluation.copy(observesResult = true), evaluation.result, step.ambientTypes,
                emit = { EffectStepCore.Action(coreCall(EffectCore.done, step.ambientTypes + observation.reply + packet)) },
                continueWith = { suffix ->
                    val continuation = LymTerm.Lam(observation.result, LymTerm.Lam(observation.equality, suffix))
                    LymTerm.Lam(observation.reply, projections.fold(continuation.weaken(1), LymTerm::App))
                }))
            proofDirectives[steps.size]?.let { pending ->
                proofDirectives = proofDirectives.put(steps.size, pending.map { it.underEvaluationEquality() }.toPersistentList())
            }
            scope = scope.extend(null, observation.equality, isGhost = true).withFact(bound(0))
                .withEvaluationObservation(value.operand.index, observation)
            return CheckedEvaluation(value.operand, observation)
        }

        val guardEvaluation = ProgramGuardEvaluation<PureValue>(
            retain = { value, type, span -> recordEvaluation(value, type, span).pureArgument() },
            select = { guard, success -> guardCall(guard, success) },
            remember = { scope = scope.withFact(it) },
        )
        val callEvaluation = ProgramCallEvaluation(
            scope = { scope },
            declaredResult = { declaredResult(it, ::callCandidates) },
            evaluate = { expression, expected -> valueOperand(expression, expected, CheckedLocal::pureArgument) },
            evaluateField = { expression, expected -> evaluateField(expression, expected) },
            retain = { value, span -> recordEvaluation(value, kernel.infer(scope.context, value.term), span).value() },
            trials = callTrials,
            guard = guardEvaluation,
            fieldValue = { receiver, field ->
                fieldValuesNow()(receiver, field)?.at(scope.bindings.size)
            },
        )

        fun checkedView(value: CheckedLocal, expected: LymTerm, span: SourceSpan, binding: String? = null): CheckedLocal {
            val before = scope.bindings.size
            val view = terms.programView(scope, value.value(), expected, span, callEvaluation)
            if (view != null) return recordEvaluation(view, expected.weaken(scope.bindings.size - before), span, binding)
            return try {
                kernel.checkTerm(scope.context, value.term, expected)
                value
            } catch (failure: CoreKernelException) {
                adaptCallback(value, expected, span, binding)?.let { return it }
                if (matchesBoundMethodAnnotation(value, expected, binding)) return value
                if (!scope.hasContextBindings()) throw failure
                val actual = kernel.infer(scope.context, value.term)
                val convert = terms.resolveValueCoercion(scope, actual, expected, span, runtime = true, operand = value.term)
                    ?: throw failure
                convertValue(value, convert, expected, span, binding)
            }
        }

        fun recordComputed(value: PureValue, expected: LymTerm?, depth: Int, span: SourceSpan, binding: String?): CheckedLocal {
            val hint = expected?.weaken(scope.bindings.size - depth)
            if (hint == null || terms.nominalExpectedType(scope, hint) != null) {
                val actual = kernel.infer(scope.context, value.term)
                val result = hint?.takeIf { kernel.isTypeDefEq(scope.context, actual, it) } ?: actual
                return emitEvaluation(value, result, span, binding)
            }
            try {
                kernel.checkTerm(scope.context, value.term, hint)
            } catch (failure: CoreKernelException) {
                val before = scope.bindings.size
                terms.programView(scope, value, hint, span, callEvaluation)?.let {
                    return recordEvaluation(it, hint.weaken(scope.bindings.size - before), span, binding)
                }
                if (!scope.hasContextBindings()) throw failure
                val actual = kernel.infer(scope.context, value.term)
                val conversion = terms.resolveValueCoercion(scope, actual, hint, span, runtime = true, operand = value.term)
                    ?: throw failure
                return convertValue(emitEvaluation(value, actual, span, null), conversion, hint.weaken(1), span, binding, weakening = 1)
            }
            return emitEvaluation(value, hint, span, binding)
        }

        fun compute(expression: Expr, expected: LymTerm? = null, binding: String? = null): CheckedLocal {
            val depth = scope.bindings.size
            val value = terms.programValue(expression, scope, expected, EffectCore.ambientBinders, callEvaluation = callEvaluation)
            return recordComputed(value, expected, depth, expression.span, binding)
        }

        fun writtenArgumentOperands(
            expressions: List<Expr>, parameterCount: Int, authoredSlots: List<Int>?,
            prefix: List<PureValue> = emptyList(),
            evaluate: (Expr, Int, (Int) -> PureValue?) -> PureValue,
        ): List<PureValue?> {
            val evaluated = arrayOfNulls<Pair<PureValue, Int>>(parameterCount)
            for ((slot, value) in prefix.withIndex()) evaluated[slot] = value to scope.bindings.size
            fun valueAt(slot: Int): PureValue? = evaluated[slot]?.let { (value, binders) ->
                value.weakenOperand(scope.bindings.size - binders)
            }
            for ((index, expression) in expressions.withIndex()) {
                val slot = authoredSlots?.get(index) ?: index
                val value = evaluate(expression, slot, ::valueAt)
                evaluated[slot] = value to scope.bindings.size
            }
            return evaluated.indices.map(::valueAt)
        }

        fun allocateChecked(allocation: NominalAllocationOperand, arguments: List<PureValue>, binding: String?): CheckedLocal {
            val sourceType = allocation.nominalType
            val sourceArguments = arguments.map(PureValue::term)
            val storageUniverse = allocation.storageUniverse
            includePayload(storageUniverse.succ())
            val instance = allocation.instantiate(sourceArguments)
            val systemAndError = ambientArgs()
            fun referenceType(system: LymTerm, cell: LymTerm, rank: CoreLevel): LymTerm {
                val reference = LymTerm.Const(EffectCore.reference, listOf(level(0), rank))
                return LymTerm.App(LymTerm.App(reference, system), cell)
            }
            val content = LymTerm.App(LymTerm.Const(EffectCore.objectValue, listOf(storageUniverse)), instance.descriptor)
            val reply = referenceType(systemAndError.first(), content, storageUniverse)
            val inputDepth = scope.bindings.size
            val factories = allocation.virtualSlots.map { slot ->
                val method = slot.factory
                val factory = boundFactory(method)
                factory to slot.capture(instance.metadata)
            }
            val end = SirEffectTerminator.AllocateObject(sourceType, arguments.map(PureValue::sir), SirNormalEdge(steps.size + 1),
                virtualFactories = factories.map { (factory, _) -> factory.method.signature.name })
            val emit = EffectStepCore.WithContinuation { result, successor ->
                val count = factories.size
                val (system, error) = systemAndError.map { it.weaken(count) }
                val allocated = if (count == 0 && encodingUniverse == storageUniverse) instance else
                    allocation.weaken(count).instantiate(sourceArguments.map { it.weaken(count) }, encodingUniverse)
                val descriptor = if (count == 0) allocated.descriptor else
                    allocated.withVirtualSlots(system, factories.indices.reversed().map(::bound), ::accessor)
                // Inserting factory replies outside both allocation binders keeps source locals at their original indices.
                val body = if (count == 0) successor else {
                    val lifted = LymTerm.Lam(reply, LymTerm.Lam(sourceType.weaken(1), successor)).weaken(count) as LymTerm.Lam
                    (lifted.body as LymTerm.Lam).body
                }
                val allocationStep = allocated.bindReply(system, error, sourceType.weaken(count), result.weaken(count), body,
                    allocation.replyAddressAt(encodingUniverse), encodingUniverse, descriptor)
                factories.indices.reversed().fold(allocationStep) { next, index ->
                    val (factory, stored) = factories[index]
                    val types = systemAndError.map { it.weaken(index) }
                    val capture = stored.weaken(index)
                    val handleType = factory.method.handleType(types[0], capture, ::accessor)
                    val ticket = bound(inputDepth + factory.slot + index)
                    val create = factory.method.create(types[0], types[1], ticket, capture, ::accessor)
                    coreCall(EffectCore.bind, types + listOf(handleType, result.weaken(index), create, LymTerm.Lam(handleType, next)))
                }
            }
            steps += EffectStep(end, sourceType, systemAndError, { emit })
            scope = scope.extend(null, reply).extend(binding, sourceType.weaken(1))
            return CheckedLocal(SirValue.Local(scope.bindings.lastIndex), bound(0))
        }

        fun constructorSlots(call: Expr.Call, owner: LName, names: List<String>): List<Int>? =
            if (call.argumentNames.isEmpty()) null else bindAuthoredArgumentSlots(
                owner, names, 0, call.argumentNames.zip(call.args.map { it.span }))

        fun allocate(call: Expr.Call, allocation: NominalAllocationOperand, binding: String? = null): CheckedLocal {
            val slots = constructorSlots(call, allocation.owner, allocation.parameters.map { it.spelling })
            if (call.args.size != allocation.argumentTypes.size) {
                throw LogicDiagnostic(call.span, "nominal allocation needs all arguments for the checked primary constructor")
            }
            val depth = scope.bindings.size
            val arguments = writtenArgumentOperands(call.args, allocation.argumentTypes.size, slots) { expression, slot, _ ->
                valueOperand(expression, allocation.argumentTypes[slot].weaken(scope.bindings.size - depth))
            }.map(::checkNotNull)
            return allocateChecked(allocation.weaken(scope.bindings.size - depth), arguments, binding)
        }

        fun join(
            expected: LymTerm?,
            regions: List<CheckedEffectRegion>,
            span: SourceSpan,
            mismatch: String,
        ): LymTerm? {
            val normalTypes = regions.mapNotNull { region ->
                region.resultAt(scope.bindings.size) { throw LogicDiagnostic(span, mismatch) }
            }
            val joined = normalTypes.firstOrNull()?.let { expected ?: it } ?: return null
            for (normal in normalTypes) {
                if (!kernel.isTypeDefEq(scope.context, joined, normal)) throw LogicDiagnostic(span, mismatch)
            }
            return joined
        }

        fun withCleanup(
            expression: Expr.Try, finalizer: Expr.Block, expected: LymTerm?, allowsReturn: Boolean,
        ): CheckedControl {
            val state = (mutable.values + returnLocals + failureLocals + loopDestination?.locals.orEmpty()).distinct()
            val lexicalDepth = scope.bindings.size
            val stateTypes = state.map { it.typeAt(lexicalDepth) }
            val statePacket = EffectValuePacket(stateTypes)
            val returnState = EffectValuePacket(returnLocals.map { it.typeAt(lexicalDepth) })
            fun cleanupReply(region: CheckedEffectRegion): RegionReplyType? {
                val exposed = region.resultAt(lexicalDepth) {
                    throw LogicDiagnostic(expression.span, "cleanup result uses a binder local to its region")
                } ?: return null
                return RegionReplyType(exposed, lexicalDepth, payloadSort(exposed, scope.context, expression.span))
            }
            val preserved = state.filterTo(linkedSetOf(), MutableLocal::loopControlled)
            val original = state.mapIndexedNotNull { slot, variable ->
                if (variable in preserved) slot to current(variable) else null
            }.toMap()
            val availableMutable = if (state.isEmpty()) emptyMap() else mutable
            val (cleanupScope, cleanupVersions) = enterState(scope, state, availableMutable, preserved)
            // Check whether cleanup can resume before giving the protected body a result type.
            // A trailing check proves a fact about the cleaned state. Its evidence
            // stays in this scope and does not become the result of the try expression.
            val cleanupBody = finalizer.checkAsStatementIf { true }
            val finalizerRegion = elaborateRegion(EffectRegionBody.Source(cleanupBody), cleanupScope, null, functionBody = false, allowsReturn = allowsReturn,
                capturedMutable = availableMutable, capturedVersions = cleanupVersions, normalLocals = state,
                inheritedWriteScope = writeScope,
                returnLocals = returnLocals, failureLocals = failureLocals, caughtFailure = caughtFailure,
                loopDestination = loopDestination)
            val first = if (expression.handlers.isEmpty()) expression.body else expression.copy(finalizer = null)
            fun protectedRegion(hint: LymTerm?) =
                elaborateRegion(EffectRegionBody.Source(first), scope, hint, functionBody = false, allowsReturn = allowsReturn,
                    capturedMutable = availableMutable, capturedVersions = versions, normalLocals = state,
                    inheritedWriteScope = writeScope,
                    returnLocals = state, failureLocals = state, caughtFailure = caughtFailure,
                    loopDestination = loopDestination?.copy(locals = state, crossesCleanup = true))
            val rawProtected = if (finalizerRegion.resultType == null && expected != null) {
                try {
                    attemptOperand { protectedRegion(null) }
                } catch (_: LogicUnsolved) {
                    protectedRegion(expected)
                }
            } else protectedRegion(expected)
            val firstReply = cleanupReply(rawProtected)
            val finalizerReply = cleanupReply(finalizerRegion)
            val protected = rawProtected.withState(state, replyType = firstReply)
            check((protected.assignments + finalizerRegion.assignments).none { it in preserved }) {
                "an enclosed region writes a compiler-controlled loop slot"
            }
            val protectedExits = effectRegionExitsAtCalls(protected.blocks, ::callMayEscape)
            val breakDestination = if (protectedExits.breaks && finalizerReply != null) checkNotNull(loopDestination) else null
            val outerLoop = breakDestination?.locals?.map(state::indexOf).orEmpty()
            val restoresContinue = protectedExits.continues && finalizerReply != null
            val backDestination = if (restoresContinue) checkNotNull(loopDestination) else null
            val outerBack = backDestination?.locals?.map(state::indexOf).orEmpty()
            val restoredBack = backDestination?.takeUnless { it.crossesCleanup }
            val backProgress = restoredBack?.let { destination ->
                proveLoopProgress(destination.iteration, expression.span) { slot ->
                    original[outerBack[slot]] ?: throw LogicDiagnostic(expression.span,
                        "cleanup must preserve the state used to prove the loop decrease")
                }
            }
            val backCertificate = restoredBack?.let { destination ->
                val depth = scope.bindings.size
                val loop = destination.iteration
                loop.back(depth).takeIf(EffectLoopBack::requiresProof)?.let { back ->
                    EffectCleanupBack(checkNotNull(finalizerReply).type, stateTypes, destination.typesAt(depth), outerBack,
                        back,
                        preserved = if (backProgress == null) emptyMap() else original.mapValues { (_, value) -> value.term })
                }
            }
            val exitCertificate = breakDestination?.takeUnless { it.crossesCleanup }?.iteration?.conclusion?.refinementAt(lexicalDepth)?.let {
                EffectCleanupExit(checkNotNull(finalizerReply).type, stateTypes, it, outerLoop, backCertificate,
                    original.mapValues { (_, value) -> value.term })
            }
            val cleanup = finalizerRegion.withState(state, backCertificate?.weaken(state.size), exitCertificate?.weaken(state.size),
                replyType = finalizerReply)
            val cleanupExits = effectRegionExitsAtCalls(cleanup.blocks, ::callMayEscape)
            assignments = assignments + protected.assignments + cleanup.assignments
            val capturesFailure = (caughtFailure != null || state.isNotEmpty()) && protectedExits.mayEscape
            val resumes = finalizerReply != null
            val reply = firstReply.takeIf { resumes }
            val outerProjection = if (protectedExits.returns && resumes)
                returnLocals.map(state::indexOf) else emptyList()
            val outerFailure = if (capturesFailure && resumes) failureLocals.map(state::indexOf) else emptyList()
            val transfers = SirCleanupTransfers(
                outerReturn = outerProjection,
                failure = if (capturesFailure) SirStateProjection(outerFailure) else null,
                loopExit = if (protectedExits.breaks) SirStateProjection(outerLoop) else null,
                loopBack = if (protectedExits.continues) SirStateProjection(outerBack) else null,
                preserved = original.map { (slot, value) -> SirPreservedLocal(slot, value.operand) },
                loopBackProgress = backProgress,
            )
            val localState = stateTypes.takeIf { it.isNotEmpty() }?.let(::SirLocalStateLayout)
            val end = SirEffectTerminator.Cleanup(SirEffectRegion(protected.blocks), SirEffectRegion(cleanup.blocks),
                firstReply?.type, finalizerReply?.type, reply?.let { SirNormalEdge(steps.size + 1) }, localState, transfers)
            // An unchanged declaration can still use its dominating slot and its existing facts.
            val changed = if (reply == null) emptySet() else state.filterTo(linkedSetOf()) { variable ->
                protected.normalLocals.getValue(variable) != versions.getValue(variable) ||
                    cleanup.normalLocals.getValue(variable) != cleanupVersions.getValue(variable)
            }
            val ambient = ambientArgs()
            val cleanupExitType = loopDestination?.exitType(lexicalDepth).takeIf { cleanupExits.breaks }
            val returnedType = resultAt(lexicalDepth)
            val cleanupReturn = if (cleanupExits.returns) returnPacketAt(lexicalDepth) else null
            return CheckedControl(end, reply?.type, state, changed, replySort = reply?.sort ?: level(1)) { output ->
                val ordinary = statePacket.prepend(firstReply?.type ?: output.normal, firstReply?.sort ?: encodingUniverse.succ())
                val returned = statePacket.prepend(returnedType, functionResultSort)
                val failedPacket = statePacket.prepend(caughtFailure?.type ?: ambient[1], level(1))
                val completedPacket = finalizerReply?.let { statePacket.prepend(it.type, it.sort) }
                val protectedOutput = EffectRegionResult(ordinary.type,
                    returned.type.takeIf { protectedExits.returns }, failedPacket.type.takeIf { capturesFailure },
                    statePacket.type.takeIf { protectedExits.breaks }, statePacket.type.takeIf { protectedExits.continues }, encodingUniverse)
                val cleanedType = backCertificate?.type(::accessor) ?: completedPacket?.type ?: output.normal
                val ordinaryCleanup = EffectRegionResult(cleanedType,
                    cleanupReturn, failureType(lexicalDepth, ambient[1], cleanupExits.mayEscape),
                    cleanupExitType, backType(cleanupExits.continues, lexicalDepth), encodingUniverse)
                val protectedType = protectedOutput.type
                val pending = EffectCleanupOperands.exitType(ambient[1], protectedType, encodingUniverse)
                fun breakGuard(depth: Int, saved: LymTerm): LymTerm =
                    EffectCleanupOperands.isBreak(ambient[1].weaken(depth), protectedOutput.weaken(depth), saved)
                fun cleanupOutputAt(depth: Int, saved: LymTerm): EffectRegionResult {
                    val flow = ordinaryCleanup.weaken(depth)
                    val certificate = exitCertificate?.weaken(depth) ?: return flow
                    return flow.copy(normal = certificate.refinement(breakGuard(depth, saved), ::accessor).type)
                }
                fun finish(value: LymTerm, depth: Int, transfer: Boolean = false): LymTerm {
                    val target = output.weaken(depth)
                    return coreCall(EffectCore.done, ambient.map { it.weaken(depth) } + target.type +
                        if (transfer) target.transfer(value) else target.normal(value))
                }
                fun cleanedLocals(depth: Int, completed: LymTerm): List<LymTerm> =
                    checkNotNull(completedPacket).unpack(completed, ::accessor, depth)
                        .drop(1).mapIndexed { index, value -> original[index]?.term?.weaken(depth) ?: value }
                fun resumeValue(at: Int, payload: LymTerm, locals: List<LymTerm>, transferred: Boolean = false): LymTerm {
                    val retained = (if (transferred) returned else ordinary).unpack(payload, ::accessor, at).first()
                    val packet = when {
                        transferred -> returnState.prepend(returnedType, functionResultSort).pack(listOf(retained) + outerProjection.map(locals::get), at)
                        firstReply != null -> ordinary.pack(listOf(retained) + locals, at)
                        else -> retained
                    }
                    return finish(packet, at, transfer = transferred)
                }
                fun resumeFailure(at: Int, payload: LymTerm, locals: List<LymTerm>): LymTerm {
                    val types = ambient.map { it.weaken(at) }
                    val error = failedPacket.unpack(payload, ::accessor, at).first()
                    return emitFailure(output.weaken(at), types, lexicalDepth + at, error, outerFailure.map(locals::get))
                }
                fun resumeContinue(at: Int, cleaned: LymTerm, locals: List<LymTerm>): LymTerm {
                    val packet = backCertificate?.weaken(at)?.resume(cleaned, ::accessor, encodingUniverse)
                        ?: EffectCallOperands.pack(checkNotNull(backDestination).typesAt(lexicalDepth + at), outerBack.map(locals::get))
                    val resumed = output.weaken(at)
                    return coreCall(EffectCore.done, ambient.map { it.weaken(at) } + resumed.type + resumed.continueLoop(packet))
                }
                fun restore(depth: Int, saved: LymTerm, cleaned: LymTerm): LymTerm {
                    val target = output.weaken(depth)
                    val source = protectedOutput.weaken(depth)
                    val types = ambient.map { it.weaken(depth) }
                    if (state.isEmpty() && source == target) return coreCall(EffectCore.restoreCallValue, types + target.type + saved)
                    val completed = backCertificate?.weaken(depth)?.completed(cleaned, ::accessor) ?: cleaned
                    val actualLocals = cleanedLocals(depth, completed)
                    fun localsAt(at: Int) = actualLocals.map { it.weaken(at - depth) }
                    fun resumeSuccess(flow: EffectRegionResult, at: Int, payload: LymTerm): LymTerm {
                        val outward = flow.outward ?: return resumeValue(at, payload, localsAt(at))
                        val computation = coreCall(EffectCore.computation, ambient.map { it.weaken(at) } + output.type.weaken(at))
                        return EffectRegionResult.elimination(flow, computation,
                            LymTerm.Lam(flow.normal, resumeValue(at + 1, bound(0), localsAt(at + 1))),
                            LymTerm.Lam(outward, resumeValue(at + 1, bound(0), localsAt(at + 1), transferred = true)), payload)
                    }
                    fun resumeProtected(flow: EffectRegionResult, at: Int, value: LymTerm): LymTerm {
                        val exceptional = flow.exceptional ?: return resumeSuccess(flow, at, value)
                        val computation = coreCall(EffectCore.computation, ambient.map { it.weaken(at) } + output.type.weaken(at))
                        return flow.selectFailure(computation,
                            LymTerm.Lam(flow.successful.type, resumeSuccess(flow.successful.weaken(1), at + 1, bound(0))),
                            LymTerm.Lam(exceptional, resumeFailure(at + 1, bound(0), localsAt(at + 1))), value)
                    }
                    val ok = routeLoopTransfers(source.weaken(1), depth + 1, bound(0), output, ambient, ::resumeProtected,
                        resumeBack = { at -> resumeContinue(at, cleaned.weaken(at - depth), localsAt(at)) }) { at ->
                        val cleanedSlots = outerLoop.map(localsAt(at)::get)
                        val packet = EffectCallOperands.pack(checkNotNull(loopDestination).typesAt(lexicalDepth + at), cleanedSlots)
                        leaveLoop(output, ambient, at, packet)
                    }
                    val failed = coreCall(EffectCore.raise, types.map { it.weaken(1) } + target.type.weaken(1) + bound(0))
                    return EffectCleanupOperands.selectExit(types[1], source.type, coreCall(EffectCore.computation, types + target.type),
                        LymTerm.Lam(source.type, ok), LymTerm.Lam(types[1], failed), saved, encodingUniverse)
                }
                fun restoreIndexed(depth: Int, saved: LymTerm, cleaned: LymTerm, certificate: EffectCleanupExit): LymTerm {
                    fun normalReply(at: Int, pending: LymTerm): LymTerm =
                        certificate.weaken(at).refinement(breakGuard(at, pending), ::accessor).type
                    fun continuation(at: Int, pending: LymTerm): LymTerm = LymTerm.Pi(normalReply(at, pending),
                        coreCall(EffectCore.computation, ambient.map { it.weaken(at + 1) } + output.type.weaken(at + 1)))
                    fun wrapped(at: Int, payload: LymTerm, failed: Boolean = false): LymTerm =
                        coreCall(EffectCore.exit.child(if (failed) "failed" else "ok"),
                            listOf(ambient[1].weaken(at), protectedType.weaken(at), payload))
                    fun arm(
                        at: Int, domain: LymTerm, reconstruct: (Int, LymTerm) -> LymTerm,
                        emit: (Int, LymTerm, LymTerm, LymTerm) -> LymTerm,
                    ): LymTerm.Lam {
                        val pending = reconstruct(at + 1, bound(0))
                        return LymTerm.Lam(domain, LymTerm.Lam(normalReply(at + 1, pending),
                            emit(at + 2, bound(1), pending.weaken(1), bound(0))))
                    }
                    fun leaf(route: CleanupRoute, at: Int, payload: LymTerm, pending: LymTerm, certified: LymTerm): LymTerm {
                        val refinement = certificate.weaken(at)
                        val guard = breakGuard(at, pending)
                        fun locals() = cleanedLocals(at, refinement.raw(guard, certified, ::accessor))
                        return when (route) {
                            CleanupRoute.NORMAL -> resumeValue(at, payload, locals())
                            CleanupRoute.RETURN -> resumeValue(at, payload, locals(), transferred = true)
                            CleanupRoute.FAILURE -> resumeFailure(at, payload, locals())
                            CleanupRoute.CONTINUE -> resumeContinue(at, refinement.completed(guard, certified, ::accessor), locals())
                            CleanupRoute.BREAK -> leaveLoop(output, ambient, at, refinement.resumeBreak(guard, certified, ::accessor))
                        }
                    }
                    fun dispatch(
                        flow: EffectRegionResult, at: Int, value: LymTerm, result: LymTerm,
                        reconstruct: (Int, LymTerm) -> LymTerm,
                    ): LymTerm {
                        val (rest, transfer, route) = when {
                            flow.loopBack != null -> Triple(flow.withoutLoopBack, flow.loopBack, CleanupRoute.CONTINUE)
                            flow.loopExit != null -> Triple(flow.withoutLoop, flow.loopExit, CleanupRoute.BREAK)
                            flow.exceptional != null -> Triple(flow.successful, flow.exceptional, CleanupRoute.FAILURE)
                            flow.outward != null -> Triple(flow.successful.copy(outward = null), flow.outward, CleanupRoute.RETURN)
                            else -> return leaf(CleanupRoute.NORMAL, at, value, reconstruct(at, value), result)
                        }
                        val split = flow.split(rest.type, checkNotNull(transfer))
                        val motive = LymTerm.Lam(split.type, continuation(at + 1, reconstruct(at + 1, bound(0))))
                        fun next(inner: Int, payload: LymTerm): LymTerm = reconstruct(inner, split.weaken(inner - at).normal(payload))
                        fun exits(inner: Int, payload: LymTerm): LymTerm = reconstruct(inner, split.weaken(inner - at).transfer(payload))
                        val normal = arm(at, rest.type, ::next) { inner, payload, _, completed ->
                            dispatch(rest.weaken(inner - at), inner, payload, completed, ::next)
                        }
                        val other = arm(at, transfer, ::exits) { inner, payload, pending, completed ->
                            leaf(route, inner, payload, pending, completed)
                        }
                        return LymTerm.App(EffectRegionResult.eliminate(split, motive, normal, other, value), result)
                    }
                    val source = protectedOutput.weaken(depth)
                    val error = ambient[1].weaken(depth)
                    val actual = LymTerm.Lam(pending.weaken(depth), continuation(depth + 1, bound(0)))
                    fun ok(at: Int, payload: LymTerm) = wrapped(at, payload)
                    val normal = arm(depth, source.type, ::ok) { at, payload, _, completed ->
                        dispatch(protectedOutput.weaken(at), at, payload, completed, ::ok)
                    }
                    val failed = arm(depth, error, { at, payload -> wrapped(at, payload, failed = true) }) { at, payload, _, _ ->
                        coreCall(EffectCore.raise, ambient.map { it.weaken(at) } + output.type.weaken(at) + payload)
                    }
                    return LymTerm.App(EffectCleanupOperands.eliminateExit(error, source.type, actual, normal, failed,
                        saved, encodingUniverse), cleaned)
                }
                fun resumed(depth: Int, saved: LymTerm, cleaned: LymTerm): LymTerm =
                    if (!resumes) finish(cleaned, depth)
                    else if (exitCertificate == null) restore(depth, saved, cleaned)
                    else restoreIndexed(depth, saved, cleaned, exitCertificate)
                fun cleanupSucceeded(flow: EffectRegionResult, depth: Int, saved: LymTerm, value: LymTerm): LymTerm {
                    val outward = flow.outward ?: return resumed(depth, saved, value)
                    val computation = coreCall(EffectCore.computation, ambient.map { it.weaken(depth) } + output.type.weaken(depth))
                    return EffectRegionResult.elimination(flow, computation,
                        LymTerm.Lam(flow.normal, resumed(depth + 1, saved.weaken(1), bound(0))),
                        LymTerm.Lam(outward, finish(bound(0), depth + 1, transfer = true)), value)
                }
                fun cleanupCompleted(flow: EffectRegionResult, depth: Int, value: LymTerm): LymTerm {
                    val failed = flow.exceptional ?: return cleanupSucceeded(flow, depth, bound(depth - 1), value)
                    val types = ambient.map { it.weaken(depth) } + output.type.weaken(depth)
                    val propagated = coreCall(EffectCore.done, types.map { it.weaken(1) } + output.weaken(depth + 1).failure(bound(0)))
                    return flow.selectFailure(coreCall(EffectCore.computation, types),
                        LymTerm.Lam(flow.successful.type,
                            cleanupSucceeded(flow.successful.weaken(1), depth + 1, bound(depth), bound(0))),
                        LymTerm.Lam(failed, propagated), value)
                }
                val cleanupFlow = cleanupOutputAt(2, bound(1))
                val resumed = routeLoopTransfers(cleanupFlow, 2, bound(0), output, ambient, ::cleanupCompleted) { at ->
                    leaveLoop(output, ambient, at, bound(0))
                }
                val cleanupFamily = LymTerm.Lam(pending, cleanupOutputAt(1, bound(0)).type)
                val resume = LymTerm.Lam(pending, LymTerm.Lam(cleanupFamily.body, resumed))
                // Reserve the binder beyond the lexical values and linked calls. Abstract it outside the state lambda.
                val pendingSlot = bound(lexicalDepth + bodyEmission.slots)
                val cleanupGuard = exitCertificate?.let { breakGuard(0, pendingSlot).weaken(state.size) }
                val cleanupBody = cleanup.core(cleanupOutputAt(0, pendingSlot).weaken(state.size), cleanupGuard)
                val body = if (state.isEmpty()) cleanupBody else packetLambda(stateTypes, cleanupBody)
                val abstracted = if (exitCertificate == null) null else
                    LymTerm.Lam(pending, checkNotNull(body.abstractOccurrences(pendingSlot)))
                fun bodyAt(depth: Int, saved: LymTerm): LymTerm = if (abstracted == null) body.weaken(depth) else
                    (abstracted.weaken(depth) as LymTerm.Lam).body.instantiateArguments(listOf(saved))
                val callback = if (state.isEmpty()) bodyAt(1, bound(0)) else {
                    val types = ambient.map { it.weaken(1) }
                    val supplied = EffectCleanupOperands.savedState(protectedOutput.weaken(2), ordinary,
                        returned, statePacket, bound(0), ::accessor, failedPacket, addedBinders = 2)
                    val normal = LymTerm.Lam(protectedType.weaken(1),
                        LymTerm.App(bodyAt(2, bound(1)), supplied))
                    val failed = LymTerm.Lam(types[1], coreCall(EffectCore.raise,
                        types.map { it.weaken(1) } + cleanupOutputAt(2, bound(1)).type + bound(0)))
                    EffectCleanupOperands.selectExit(types[1], protectedType.weaken(1),
                        coreCall(EffectCore.computation, types + cleanupFamily.body), normal, failed, bound(0), encodingUniverse)
                }
                val cleanupContinuation = LymTerm.Lam(pending, callback)
                val (rule, cleanupType) = if (exitCertificate == null) EffectCore.continueAfterCleanupWith to ordinaryCleanup.type
                    else EffectCore.continueAfterCleanupIndexed to cleanupFamily
                coreCall(rule, ambient + listOf(protectedType, cleanupType, output.type,
                    protected.core(protectedOutput), cleanupContinuation, resume))
            }
        }

        fun handleRegion(
            body: EffectRegionBody, handlers: List<WhenCase>, expected: LymTerm?, allowsReturn: Boolean,
        ): CheckedControl {
            val clauses = handlers.map { handler ->
                fun unsupported(): Nothing =
                    throw LogicDiagnostic(handler.span, "catch requires a binding or wildcard pattern")
                if (handler.guard != null || handler.alternatives.isNotEmpty()) unsupported()
                when (val pattern = handler.pattern) {
                    is Pattern.Wildcard -> CatchClause(null, null, handler.body, pattern.span)
                    is Pattern.Binding -> CatchClause(pattern.name,
                        pattern.type?.let { checkedException(terms.typeTerm(it, scope), pattern.span) }, handler.body, pattern.span)
                    else -> unsupported()
                }
            }
            val first = clauses.firstOrNull() ?: throw LogicDiagnostic(body.span, "catch requires at least one handler")
            // Only the synthetic outer catch may finish the callback. A source catch
            // shadows it even when its protected body contains the same call.
            val landing = FailureLanding(first.type ?: LymTerm.Const(LName("lym.core.RuntimeException")), ::lineage,
                callbackBody?.takeIf { it.expression.handlers === handlers })
            val state = (mutable.values + returnLocals + failureLocals).distinct()
            val lexicalDepth = scope.bindings.size
            val stateTypes = state.map { it.typeAt(lexicalDepth) }
            val layout = stateTypes.takeIf { it.isNotEmpty() }?.let(::SirLocalStateLayout)
            fun handlerResult(region: CheckedEffectRegion): LymTerm? =
                region.resultAt(lexicalDepth) {
                    throw LogicDiagnostic(body.span, "try result uses a binder local to the protected body or handler")
                }
            val firstRegion = elaborateRegion(body, scope, expected, functionBody = false, allowsReturn = allowsReturn,
                capturedMutable = mutable, capturedVersions = versions, normalLocals = state,
                inheritedWriteScope = writeScope,
                returnLocals = returnLocals, failureLocals = state, caughtFailure = landing,
                loopDestination = loopDestination)
            val protectedExits = effectRegionExitsAtCalls(firstRegion.blocks, ::callMayEscape)
            val canRecover = protectedExits.mayEscape
            val reachedFailure = landing.resolve()
            val incoming = reachedFailure.type
            recordException(incoming)
            val subject = SirValue.Local(scope.bindings.size)
            val (landed, recoveryVersions) = enterState(scope.extend(null, incoming), state, mutable)
            val source = bound(landed.bindings.lastIndex - subject.index)
            val arms = mutableListOf<CheckedCatchArm>()
            fun disjoint(caught: LymTerm.Const, ancestors: List<LName>): Boolean {
                if (ancestors.isEmpty() || incoming.name in ancestors) return false
                val sourceLineage = lineage(incoming)
                return sourceLineage.isNotEmpty() && caught.name !in sourceLineage
            }
            var exhaustive = false
            var resultHint = expected ?: handlerResult(firstRegion)
            for (clause in clauses) {
                val caught = clause.type ?: incoming
                val reachable = !exhaustive && (caught == incoming || run {
                    val ancestors = lineage(caught)
                    arms.none { it.type == caught || it.type.name in ancestors } && !disjoint(caught, ancestors)
                })
                val changesType = reachable && caught != incoming
                val upcast = if (changesType && caught.name in lineage(incoming)) {
                    parentView(incoming, caught, clause.span, reachedFailure.signed)
                } else null
                val view = if (!changesType || upcast != null) null else exceptionView(incoming, caught)
                    ?: throw LogicDiagnostic(clause.span, "catch type '${caught.name}' needs a checked subtype view of '${incoming.name}'")
                val recoveryScope = when {
                    caught != incoming -> landed.extend(clause.name, caught)
                    clause.name != null -> landed.withAlias(clause.name, source)
                    else -> landed
                }
                val recoveryMutable = clause.name?.let { mutable - it } ?: mutable
                val previousBodyEmission = if (reachable) null else bodyEmission
                val previousFailure = caughtFailure?.observed
                val recovery = elaborateRegion(EffectRegionBody.Source(clause.body), recoveryScope,
                    resultHint?.weaken(recoveryScope.bindings.size - lexicalDepth), functionBody = false, allowsReturn = allowsReturn,
                    capturedMutable = recoveryMutable, capturedVersions = recoveryVersions, normalLocals = state,
                    inheritedWriteScope = writeScope,
                    returnLocals = returnLocals, failureLocals = failureLocals.takeIf { canRecover }.orEmpty(),
                    caughtFailure = caughtFailure, loopDestination = loopDestination)
                if (previousBodyEmission != null) {
                    bodyEmission = previousBodyEmission
                    caughtFailure?.observed = previousFailure
                } else {
                    arms.add(CheckedCatchArm(caught, view, upcast, recovery))
                    exhaustive = view == null
                    resultHint = resultHint ?: handlerResult(recovery)
                }
            }
            if (!exhaustive) {
                recordRaisedException(incoming, body.span, caughtFailure, reachedFailure.signed)
            }
            val recoveryRegions = arms.map(CheckedCatchArm::region)
            val joined = join(expected, listOf(firstRegion) + recoveryRegions, body.span,
                "protected body and catch handlers have incompatible result types")
            val reply = joined?.let { RegionReplyType(it, lexicalDepth, payloadSort(it, scope.context, body.span)) }
            reply?.let { includePayload(it.sort) }
            val protected = firstRegion.withState(state, replyType = reply)
            val checkedArms = arms.map { it.copy(region = it.region.withState(state, replyType = reply)) }
            val recoveries = checkedArms.map(CheckedCatchArm::region)
            assignments = assignments + protected.assignments + recoveries.flatMap { it.assignments }.takeIf { canRecover }.orEmpty()
            // A handler can resume with an assignment reached only on the protected failure path.
            val changed = if (joined == null) emptySet() else state.filterTo(linkedSetOf()) { variable ->
                protected.normalLocals[variable]?.let { it != versions.getValue(variable) } == true ||
                    (canRecover && recoveries.any { recovery -> recovery.resultType != null && (variable in protected.assignments ||
                        recovery.normalLocals.getValue(variable) != recoveryVersions.getValue(variable)) })
            }
            val ambientTypes = ambientArgs()
            val protectedBody = SirEffectRegion(protected.blocks)
            val recoveryTypes = listOf(incoming) + stateTypes
            val failureSlots = failureLocals.map { SirValue.Local(recoveryVersions.getValue(it)) }
            val fallback = checkedArms.lastOrNull().takeIf { exhaustive }
            val filters = if (exhaustive) checkedArms.dropLast(1) else checkedArms
            val missed = fallback?.let { arm ->
                val body = SirEffectRegion(arm.region.blocks)
                if (arm.upcast == null) body else SirEffectRegion(listOf(SirEffectBlock(null,
                    SirEffectTerminator.UpcastException(subject, incoming, arm.type, body))))
            }
                ?: SirEffectRegion(listOf(SirEffectBlock(null, SirEffectTerminator.Raise(subject, failureSlots))))
            val handlerBody = filters.asReversed().foldIndexed(missed) { index, unmatched, arm ->
                val match = SirEffectTerminator.MatchException(subject, incoming, arm.type, SirEffectRegion(arm.region.blocks),
                    unmatched, unmatchedIsHandler = exhaustive && index == 0)
                SirEffectRegion(listOf(SirEffectBlock(null, match)))
            }
            val end = if (joined == null) SirEffectTerminator.TerminalHandle(protectedBody, handlerBody, layout, incoming)
                else SirEffectTerminator.Handle(protectedBody, handlerBody, joined, SirNormalEdge(steps.size + 1), layout, incoming)
            val protectedReturn = if (protectedExits.returns) returnPacketAt(scope.bindings.size) else null
            val protectedExitType = loopDestination?.exitType(scope.bindings.size).takeIf { protectedExits.breaks }
            return CheckedControl(end, joined, state, changed, replySort = reply?.sort ?: level(1)) { resultType ->
                val protectedFlow = EffectRegionResult(resultType.normal, protectedReturn,
                    EffectCallOperands.argumentType(recoveryTypes), protectedExitType,
                    backType(protectedExits.continues, lexicalDepth), encodingUniverse)
                val depth = recoveryTypes.size
                val handled = resultType.weaken(depth)
                val types = ambientTypes.map { it.weaken(depth) }
                val otherwise = when {
                    fallback == null -> emitFailure(handled, types, lexicalDepth + depth, source,
                        failureSlots.map { bound(landed.bindings.lastIndex - it.index) }, incoming, reachedFailure.signed)
                    fallback.upcast == null -> fallback.region.core(handled)
                    else -> LymTerm.Let(fallback.type, fallback.upcast.apply(source), fallback.region.core(handled.weaken(1)))
                }
                val recoveryBody = filters.asReversed().fold(otherwise) { unmatched, arm ->
                    val view = checkNotNull(arm.view)
                    val replyType = view.replyType(encodingUniverse)
                    val handler = LymTerm.Lam(arm.type, arm.region.core(handled.weaken(1))).weaken(2) as LymTerm.Lam
                    val narrow = LymTerm.Let(arm.type, view.narrow(source.weaken(2), bound(0)), handler.body)
                    val success = LymTerm.Lam(view.metadataType, narrow)
                    val motive = LymTerm.Lam(replyType,
                        coreCall(EffectCore.computation, types.map { it.weaken(2) } + handled.type.weaken(2)))
                    val selected = listOf(view.metadataType, motive, unmatched.weaken(1), success, bound(0)).fold(
                        LymTerm.Const(LName("lym.core.Option.rec"), listOf(encodingUniverse, encodingUniverse.succ().succ())) as LymTerm,
                        LymTerm::App)
                    coreCall(EffectCore.perform, types + listOf(replyType, handled.type, view.operation(types[0], source, encodingUniverse),
                        LymTerm.Lam(replyType, selected)))
                }
                val recovered = packetLambda(recoveryTypes, recoveryBody)
                fun complete(depth: Int, transferred: Boolean = false): LymTerm {
                    val output = resultType.weaken(depth)
                    val value = if (transferred) output.transfer(bound(0)) else output.normal(bound(0))
                    return coreCall(EffectCore.done, ambientTypes.map { it.weaken(depth) } + output.type + value)
                }
                fun handleFailure(flow: EffectRegionResult, depth: Int, value: LymTerm): LymTerm {
                    val success = flow.successful
                    val succeeded = if (success.outward == null) complete(depth + 1) else {
                        val returned = success.weaken(1)
                        val computation = coreCall(EffectCore.computation,
                            ambientTypes.map { it.weaken(depth + 1) } + resultType.type.weaken(depth + 1))
                        EffectRegionResult.elimination(returned, computation, LymTerm.Lam(returned.normal, complete(depth + 2)),
                            LymTerm.Lam(checkNotNull(returned.outward), complete(depth + 2, transferred = true)), bound(0))
                    }
                    val computation = coreCall(EffectCore.computation, ambientTypes.map { it.weaken(depth) } + resultType.type.weaken(depth))
                    return flow.selectFailure(computation, LymTerm.Lam(success.type, succeeded),
                        recovered.weaken(depth) as LymTerm.Lam, value)
                }
                val resumed = routeLoopTransfers(protectedFlow.weaken(1), 1, bound(0), resultType, ambientTypes, ::handleFailure) { at ->
                    leaveLoop(resultType, ambientTypes, at, bound(0))
                }
                val continued = LymTerm.Lam(protectedFlow.type, resumed)
                coreCall(EffectCore.bind, ambientTypes + listOf(protectedFlow.type, resultType.type, protected.core(protectedFlow), continued))
            }
        }

        fun handle(expression: Expr.Try, expected: LymTerm?, allowsReturn: Boolean = false): CheckedControl {
            expression.finalizer?.let { return withCleanup(expression, it, expected, allowsReturn) }
            return handleRegion(EffectRegionBody.Source(expression.body), expression.handlers, expected, allowsReturn)
        }

        fun registrationArgument(target: LName, actual: LymTerm, span: SourceSpan): LymTerm {
            val added = scope.bindings.size - typePrefixDepth
            val canonical = actual.withoutInnerBinders(added) ?: actual.withoutUnusedLets().withoutInnerBinders(added)
            if (canonical == null || canonical.maxLooseBVarIndex >= typeCount) {
                throw LogicDiagnostic(span, "call to '$target' needs an erased argument independent of the caller's runtime values")
            }
            return canonical
        }

        fun TelescopeInference.constrainEffectType(
            formal: LymTerm, actual: LymTerm, arity: Int, callback: EffectCallbackType.Shape? = null,
            sort: LevelRelation = LevelRelation.AT_LEAST, source: Int = arity,
        ) {
            if (callback != null) {
                val type = kernel.whnf(scope.context, actual.withoutUnusedLets())
                val supplied = EffectCallbackType.shape(type) ?: return
                if (callback.parameterTypes.size != supplied.parameterTypes.size ||
                    callback.errorType != LymTerm.Const(CorePrelude.NOTHING) && callback.errorType != supplied.errorType) return
                // Encoded packet ranks do not constrain the universe of an authored type argument.
                for ((index, domain) in callback.parameterTypes.withIndex()) {
                    match(domain, supplied.parameterTypes[index], arity, depth = index, source = source)
                }
                val count = callback.parameterTypes.size
                if (callback.requirements.size == supplied.requirements.size) {
                    for ((index, requirement) in callback.requirements.withIndex()) {
                        match(requirement.proposition, supplied.requirements[index].proposition, arity,
                            depth = count + index, source = source)
                    }
                }
                val arguments = (count - 1 downTo 0).map(::bound)
                match(callback.weaken(count).resultFor(arguments), supplied.weaken(count).resultFor(arguments), arity,
                    depth = count, source = source)
                return
            }
            if (match(formal, actual, arity, sort = sort, source = source)) return
            val withoutLets = actual.withoutUnusedLets()
            if (withoutLets !== actual && match(formal, withoutLets, arity, sort = sort, source = source)) return
            val reduced = kernel.whnf(scope.context, withoutLets)
            if (reduced != withoutLets && reduced != actual) match(formal, reduced, arity, sort = sort, source = source)
        }

        fun effectDomain(target: EffectCallSignature, solver: TelescopeInference, domain: LymTerm, arity: Int): LymTerm? {
            if (domain.maxUniverseParameterId >= 0 && target.universeParameters.any { it !in solver.levels }) return null
            return solver.specialize(domain.instantiateLevels(solver.levels), arity)
        }

        fun inferEffectLevels(target: EffectCallSignature, solver: TelescopeInference) {
            if (target.universeParameters.all { it in solver.levels }) return
            for ((index, parameter) in target.arguments.typeParameters.withIndex()) {
                val actual = solver.arguments[index] ?: continue
                if (parameter.type is LymTerm.Sort) {
                    solver.match(parameter.type, kernel.whnf(scope.context, kernel.infer(scope.context, actual)), 0,
                        sort = LevelRelation.AT_LEAST, source = index)
                }
            }
        }

        fun resolveWrittenEffectArguments(target: EffectCallSignature, inference: EffectArgumentInference) {
            val solver = inference.at(scope)
            val written = inference.writtenScope
            val added = scope.bindings.size - written.bindings.size
            inferEffectLevels(target, solver)
            for ((index, syntax) in inference.written.withIndex()) {
                if (syntax is TypeAst.Hole || inference.checkedWritten[index]) continue
                val parameter = target.arguments.typeParameters[index]
                val hinted = effectDomain(target, solver, parameter.type, index)
                val writtenHint = hinted?.withoutInnerBinders(added)
                if (writtenHint == null && parameter.type !is LymTerm.Sort) continue
                val actual = terms.typeTerm(syntax, written, writtenHint).weaken(added)
                if (hinted == null) {
                    solver.match(parameter.type, kernel.whnf(scope.context, kernel.infer(scope.context, actual)), 0,
                        sort = LevelRelation.AT_LEAST, source = index)
                }
                val domain = effectDomain(target, solver, parameter.type, index)
                if (domain == null) {
                    if (solver.arguments[index] == null) solver.arguments[index] = actual
                    continue
                }
                kernel.checkTerm(scope.context, actual, domain)
                val inferred = solver.arguments[index]
                if (inferred != null && !kernel.isDefEq(scope.context, domain, inferred, actual)) {
                    throw LogicDiagnostic(syntax.span, "explicit argument ${index + 1} of '${target.name}' conflicts with its inferred argument")
                }
                solver.arguments[index] = actual
                inference.checkedWritten[index] = true
            }
        }

        fun effectTypeInference(
            target: EffectCallSignature, written: List<TypeAst>, levels: List<CoreLevel>? = null, span: SourceSpan,
        ): EffectArgumentInference {
            val typeCount = target.arguments.typeParameters.size
            val solver = TelescopeInference(target.arguments.callSignature.explicitParameterCount, target.universeParameters,
                environment = kernel.environment) { it < typeCount }
            if (levels != null) {
                if (levels.size != target.universeParameters.size) {
                    throw LogicDiagnostic(span, "wrong number of universe arguments for '${target.name}'")
                }
                solver.levels.putAll(target.universeParameters.zip(levels))
            }
            return EffectArgumentInference(solver, written, scope).also { resolveWrittenEffectArguments(target, it) }
        }

        fun effectArguments(
            target: EffectCallSignature, inference: EffectArgumentInference, span: SourceSpan,
        ): Pair<List<LymTerm>, List<CoreLevel>> {
            resolveWrittenEffectArguments(target, inference)
            val solver = inference.at(scope)
            if (solver.inferArgumentSorts()) resolveWrittenEffectArguments(target, inference)
            fun unresolved() = LogicUnsolved(span, solver.unresolvedUniverse(target.name.sourceDeclarationSpelling(),
                { id -> terms.universeParams.getOrNull(id)?.name ?: "u$id" }))
            val arguments = target.arguments.typeParameters.mapIndexed { index, parameter ->
                val actual = solver.arguments[index] ?: throw LogicUnsolved(span,
                    "unresolved erased argument ${index + 1} of '${target.name}'")
                if (!inference.checkedWritten.getOrElse(index) { false }) {
                    val domain = effectDomain(target, solver, parameter.type, index)
                        ?: throw unresolved()
                    kernel.checkTerm(scope.context, actual, domain)
                }
                actual
            }
            val universes = target.universeParameters.map {
                solver.levels[it] ?: throw unresolved()
            }
            return arguments to universes
        }

        fun instantiateNamedCall(
            invocation: EffectInvocation.Named, inference: EffectArgumentInference, span: SourceSpan,
        ): EffectInvocation.Named {
            val target = invocation.target
            val (arguments, universes) = effectArguments(target, inference, span)
            val indices = target.valueIndexPositions
            val staticArguments = arguments.filterIndexed { position, _ -> position !in indices }
                .map { registrationArgument(target.name, it, span) }
            val registration = if (indices.isEmpty()) target.instantiate(staticArguments, universes)
                else target.packetize(universes, staticArguments)
            val selected = if (indices.isEmpty()) registration.weakenAmbient(scope.bindings.size - typePrefixDepth)
                else target.instantiate(arguments, universes)
            return invocation.copy(target = selected, registration = registration,
                checkedAt = scope.bindings.size, valueIndices = indices.map(arguments::get))
        }

        fun emitCheckedInvocation(
            span: SourceSpan, invocation: EffectInvocation, concreteError: LymTerm.Const?, established: List<PureValue>,
            guarded: Boolean = false,
        ): PureValue {
            val named = invocation as? EffectInvocation.Named
            val callback = (invocation as? EffectInvocation.Callback)?.shapeAt(scope)
            val selected = named?.signatureAt(scope)
            // A runtime guard is bound to the exact registered invocation by independent replay.
            // Static entry proofs can instead be fed to the installed worker's checked constructor.
            selected?.indexedCall?.takeUnless { guarded }?.let { indexed ->
                check(concreteError == null && selected.noThrow) { "checked indexed operation may propagate a failure" }
                val entered = scope.bindings.size
                val supplied = established.take(selected.parameterTypes.size)
                val inputs = if (!indexed.packsIndex) supplied else {
                    val (slot, term) = selected.packIndex(established.map(PureValue::sir), established.map(PureValue::term))
                    supplied.toMutableList().apply { set(1, PureValue(slot, term)) }
                }
                val evaluated = inputs.map { argument ->
                    val actual = argument.weakenCore(scope.bindings.size - entered)
                    val local = actual.sir as? SirValue.Local
                    val value = if (local != null) CheckedLocal(local, actual.term)
                    else emitEvaluation(actual, kernel.infer(scope.context, actual.term), span, binding = null)
                    value to scope.bindings.size
                }
                val operands = evaluated.map { (value, depth) -> value.copy(term = value.term.weaken(scope.bindings.size - depth)) }
                val result = selected.resultFor(supplied.map(PureValue::term)).weaken(scope.bindings.size - entered)
                return emitIndexedRequest(indexed.operation, operands, result, span).value()
            }
            val telescope = selected?.arguments ?: invocation.telescope
            val firstOperand = if (invocation is EffectInvocation.Bound || invocation is EffectInvocation.Virtual) 1 else 0
            // The handle itself lives in Type 0. Forwarding it also transports
            // a receipt over the whole invocation packet and its indexed reply.
            for (position in telescope.parameterTypes.indices) {
                telescope.callbackParameter(position)?.let { includePayload(it.payloadUniverse.succ()) }
            }
            val packetArguments = established.drop(firstOperand).map(PureValue::term)
            val callbackPacket = callback?.pack(packetArguments)
            val packetTelescope = (invocation as? EffectInvocation.Bound)?.registered?.arguments(established.first().term)
                ?: telescope
            fun pack() = packetTelescope.pack(packetArguments, ::accessor)
            val types = ambientArgs()
            val callError = if (invocation is EffectInvocation.Peer) workerCarrier() else concreteError
            if (callError != null) {
                if (invocation !is EffectInvocation.Peer) {
                    recordRaisedException(callError, span, caughtFailure)
                    // A registered call can deliver its exceptional reply to a lexical handler
                    // without specializing the public carrier of a callback adapter.
                    if (callbackBody == null || named == null || caughtFailure == null) {
                        bodyEmission = bodyEmission.copy(callCarrier = joinFailureCarriers(bodyEmission.callCarrier, callError, ::lineage, span))
                    }
                } else caughtFailure?.accept(callError, span)
            }
            if (invocation is EffectInvocation.Peer && requiredCarrier == null && packetsFailure) {
                bodyEmission = bodyEmission.copy(needsPeerFailureState = true)
            }
            val failure = if (callError != null && packetsFailure) CapturedCallFailure(callError, failureLocals.map(::current)) else null
            val edge = SirNormalEdge(steps.size + 1)
            val operands = established.subList(firstOperand, firstOperand + packetTelescope.parameterTypes.size).map(PureValue::sir)
            val failureState = failure?.state.orEmpty().map { it.operand }
            val (end, action) = when (invocation) {
                is EffectInvocation.Named -> {
                    val target = if (invocation.superMethod?.checksEntryRequirements == true)
                        invocation.registration.virtualWorkerSignature() else invocation.registration
                    val linked = registeredCall(target)
                    val outer = scope.bindings.size + linked.slot
                    val added = scope.bindings.size - typePrefixDepth
                    val registered = target.weakenAmbient(added).arguments
                    val valueIndices = invocation.valueIndices.map { it.weaken(scope.bindings.size - checkNotNull(invocation.checkedAt)) }
                    val argument = registered.pack(valueIndices + packetArguments, ::accessor)
                    includePayload(registered.argumentSort)
                    SirEffectTerminator.Invoke(invocation.name, operands, edge, failureState, failure != null,
                        typeArguments = target.instance.typeArguments,
                        universeArguments = target.instance.universeArguments,
                        valueIndices = valueIndices, packsValueIndices = target.instance.packsValueIndices) to {
                        if (target.name in staticCalls) {
                            (types + packetArguments).fold(LymTerm.Const(target.name) as LymTerm, LymTerm::App)
                        } else {
                            coreCall(EffectCore.callRegistered, types + linked.argumentType.weaken(added) +
                                linked.resultFamily.weaken(added) + bound(outer) + bound(outer + 1) + argument)
                        }
                    }
                }
                is EffectInvocation.Bound -> {
                    val handle = bound(scope.bindings.lastIndex - invocation.handle.index)
                    val receiver = established.first().term
                    val packed = pack()
                    val action = when (val captured = invocation.captured) {
                        is LocalBoundEffectMethod.Registered ->
                            captured.method.invoke(types[0], types[1], handle, receiver, packed, ::accessor)
                        is LocalBoundEffectMethod.Virtual ->
                            captured.call.invokeBound(types[0], types[1], handle, receiver, packed, ::accessor)
                    }
                    SirEffectTerminator.InvokeBound(invocation.name, invocation.handle, operands, edge, failureState, failure != null) to { action }
                }
                is EffectInvocation.Callback -> {
                    val handle = bound(scope.bindings.lastIndex - invocation.handle.index)
                    includePayload(checkNotNull(callback).payloadUniverse.succ())
                    SirEffectTerminator.InvokeCallback(invocation.handle, operands, edge) to {
                        callback.invoke(encodingUniverse, types[0], types[1], handle, checkNotNull(callbackPacket))
                    }
                }
                is EffectInvocation.Virtual -> {
                    val receiver = established.first()
                    val call = invocation.call
                    SirEffectTerminator.InvokeVirtual(call.target, call.slot, receiver.sir as SirValue.Local, operands, edge,
                        call.receiverType) to { call.invoke(types[0], types[1], receiver.term, pack(), ::accessor) }
                }
                is EffectInvocation.Peer -> {
                    if (carried != null) throw NeedsExitProof()
                    val decrease = invocation.target.measure?.let { measure ->
                        val callerMeasure = checkNotNull(prepared.signature.measure)
                        val callerArguments = callerTypesAt(scope) +
                            prepared.signature.arguments.workerDomains.indices.map { scope.valueAt(typePrefixDepth + it) }
                        val current = callerMeasure.at(callerArguments)
                        val child = measure.at(packetArguments)
                        checkNotNull(descent).proof(scope, invocation.name, child, current, span)
                    }
                    val linked = bodyEmission.peers[invocation.name] ?: EncodedPeerCall(bodyEmission.slots, invocation.target.resultFamily(::accessor)).also {
                        bodyEmission = bodyEmission.copy(peers = bodyEmission.peers.put(invocation.name, it), slots = bodyEmission.slots + 1)
                    }
                    val handle = bound(scope.bindings.size + linked.slot)
                    SirEffectTerminator.Invoke(invocation.name, operands, edge, failureState, failure != null, decrease = decrease) to {
                        coreCall(EffectCore.invoke, types + linked.argumentType + linked.resultFamily + handle + pack())
                    }
                }
            }
            if (end is SirEffectTerminator.Invocation) {
                val escape = when {
                    invocation is EffectInvocation.Peer -> InvocationEscape.PEER_CARRIER
                    callError == null -> InvocationEscape.NEVER
                    else -> InvocationEscape.RAISES
                }
                bodyEmission = bodyEmission.copy(escapes = bodyEmission.escapes.put(end, escape))
            }
            val values = packetArguments.take(telescope.parameterTypes.size)
            val result = selected?.resultFor(values) ?: callbackPacket?.let { checkNotNull(callback).resultAt(it) }
                ?: invocation.returnType.instantiateArguments(values)
            includePayload(payloadSort(result, scope.context, span))
            EffectCallbackType.shape(kernel.whnf(scope.context, result))?.let { includePayload(it.payloadUniverse.succ()) }
            steps += EffectStep(end, result, types, emit = { EffectStepCore.Action(action()) }, failure = failure)
            scope = scope.extend(null, result)
            return reply().value()
        }

        fun writtenCall(
            call: Expr.Call, invocation: EffectInvocation, expected: LymTerm?, prefix: List<PureValue>? = null,
        ): WrittenEffectCall {
            val depth = scope.bindings.size
            val telescope = invocation.telescope
            val typeCount = telescope.typeParameters.size
            val applied = call.callee as? Expr.TypeApply
            val named = invocation as? EffectInvocation.Named
            if (prefix == null && named != null && terms.effectWorkerGroups(named.name) != null) {
                throw LogicDiagnostic(call.span, "a contracted function requires separate parameter groups")
            }
            if (invocation is EffectInvocation.Peer && terms.effectWorkerGroups(invocation.name) != null) {
                throw LogicDiagnostic(call.span, "a recursive call cannot bypass a contracted parameter group")
            }
            // The installed receiver is Owner<A,...> under the combined telescope.
            // In receiver syntax the written arguments start after the owner's prefix.
            val ownerCount = if (named?.target?.nominalOwner != null && invocation.arguments.size > call.args.size) {
                generateSequence(telescope.parameterTypes.first()) { (it as? LymTerm.App)?.function }.count { it is LymTerm.App }
            } else 0
            val explicitTypes = if (applied == null || applied.args.isEmpty()) emptyList() else
                List(ownerCount) { TypeAst.Hole(call.span) } + applied.args
            val universeParameters = named?.target?.universeParameters.orEmpty()
            val explicitLevels = applied?.universeArgs?.map(terms::levelTerm)
            if (typeCount != 0 && named == null || applied != null && (named == null ||
                    explicitTypes.size > typeCount || explicitTypes.isEmpty() && explicitLevels == null ||
                    explicitLevels != null && explicitLevels.size != universeParameters.size)) {
                throw LogicDiagnostic(call.span, "wrong type arguments for effectful call to '${invocation.name}'")
            }
            val boundArguments = (invocation as? EffectInvocation.Bound)?.let { method ->
                method.registered?.arguments(method.captured.receiverValue(scope).term)
            }
            val captured = if (boundArguments == null) 0 else 1
            val parameterTypes = boundArguments?.parameterTypes ?: telescope.parameterTypes
            val hasLabels = call.argumentNames.isNotEmpty()
            val concreteError = when (invocation) {
                is EffectInvocation.Named, is EffectInvocation.Peer -> {
                    val target = named?.target
                    if (hasLabels && target?.nominalOwner != null) {
                        throw LogicDiagnostic(call.span, "an effect method needs its authored positional arguments")
                    }
                    if (call.gives != null) {
                        throw LogicDiagnostic(call.span, "effectful call needs the authored arguments")
                    }
                    target?.takeUnless { it.noThrow }?.errorBound
                }
                is EffectInvocation.Bound -> {
                    if (call.gives != null || hasLabels) {
                        throw LogicDiagnostic(call.span, "a bound effect method needs its authored positional arguments")
                    }
                    invocation.registered?.outcomeCarrier
                }
                is EffectInvocation.Callback -> {
                    if (call.gives != null || hasLabels) {
                        throw LogicDiagnostic(call.span, "an effect callback needs its authored positional arguments")
                    }
                    null
                }
                is EffectInvocation.Virtual -> {
                    if (call.gives != null || hasLabels) {
                        throw LogicDiagnostic(call.span, "a virtual effect method needs its authored positional arguments")
                    }
                    null
                }
            }
            val signature = telescope.callSignature
            val slots = if (prefix != null) {
                invocation.arguments.indices.map { prefix.size + it }
            } else if (hasLabels) {
                val contexts = signature.contextParameters.mapTo(mutableSetOf()) { it - typeCount }
                val labeled = named?.writtenSlots ?: terms.namedCallSlots(invocation.name, call, invocation.arguments,
                    parameterTypes.size, contexts, typeCount)
                if (labeled.size + contexts.count { it !in labeled } != parameterTypes.size) {
                    throw LogicDiagnostic(call.span, "effectful call needs the authored arguments")
                }
                labeled
            } else {
                contextArgumentPlan(signature, invocation.arguments.size, call.span, capturedValues = captured)
                    ?.mapIndexedNotNull { slot, authored -> slot.takeIf { authored != null } }
            }
            if (slots == null && invocation.arguments.size != parameterTypes.size) {
                if (invocation is EffectInvocation.Bound) {
                    throw LogicDiagnostic(call.span, "a bound effect method needs its authored positional arguments")
                }
                if (invocation is EffectInvocation.Callback) {
                    throw LogicDiagnostic(call.span, "an effect callback needs its authored positional arguments")
                }
                throw LogicDiagnostic(call.span, "effectful call needs the authored arguments")
            }
            val receiverOffset = if (invocation is EffectInvocation.Bound || invocation is EffectInvocation.Virtual) 1 else 0
            val inputGroups = if (prefix != null || invocation is EffectInvocation.Callback) null else
                terms.resolvedInputs(invocation.name, signature.contextParameters, explicitTypes, scope) {
                    val ordered = MutableList<Expr?>(parameterTypes.size + receiverOffset) { null }
                    if (invocation is EffectInvocation.Virtual) ordered[0] = invocation.receiver
                    invocation.arguments.forEachIndexed { index, argument ->
                        ordered[receiverOffset + (slots?.get(index) ?: index)] = argument
                    }
                    ordered
                }
            val inference = if (typeCount == 0 && universeParameters.isEmpty()) null else
                effectTypeInference(checkNotNull(named).target, explicitTypes, explicitLevels, call.span)
            val lookups = if (slots == null || prefix != null) emptyMap() else
                parameterTypes.indices.filterNot { it in slots }.associateWith { terms.contextLookup(call.span) }
            val contextPatterns by lazy(LazyThreadSafetyMode.NONE) {
                val prefixScopes = (telescope.typeParameters.map { it.type } + parameterTypes)
                    .runningFold(CoreContext.empty) { prior, type -> prior.extend(null, type) }
                lookups.keys.associateWith { kernel.whnf(prefixScopes[typeCount + it], parameterTypes[it]) }
            }
            val inferOutputs = inference != null && lookups.values.any { it.hasOutputs }
            fun inferContexts(final: Boolean) {
                if (inferOutputs) checkNotNull(inference).at(scope)
                    .collectContextOutputs(lookups, contextPatterns, scope, typeCount, final)
            }
            val callback = invocation as? EffectInvocation.Callback
            fun ordinaryDomain(slot: Int, prior: (Int) -> PureValue?): LymTerm? {
                val type = callback?.shapeAt(scope)?.parameterTypes?.get(slot)
                    ?: parameterTypes[slot].weaken(scope.bindings.size - depth, under = slot)
                return type.specializeTelescope(slot, { prior(it)?.term })
            }
            fun argumentType(slot: Int): LymTerm? = when {
                inference != null -> {
                    val target = checkNotNull(named).target
                    resolveWrittenEffectArguments(target, inference)
                    effectDomain(target, inference.at(scope), parameterTypes[slot], typeCount + slot)
                }
                else -> ordinaryDomain(slot) { null }
            }
            if (expected != null) inference?.at(scope)?.constrainEffectType(
                invocation.sourceResult, expected, signature.explicitParameterCount, sort = LevelRelation.AT_MOST)
            val virtualReceiver = (invocation as? EffectInvocation.Virtual)?.let {
                val receiver = valueOperand(it.receiver, it.call.receiverType)
                receiver to scope.bindings.size
            }
            data class InferredOperand(val slot: Int, val type: LymTerm, val depth: Int, val span: SourceSpan)
            val delayedChecks = mutableListOf<InferredOperand>()
            val count = if (prefix == null) parameterTypes.size else prefix.size + invocation.arguments.size
            val operands = writtenArgumentOperands(invocation.arguments, count, slots, prefix.orEmpty()) { expression, slot, prior ->
                val usedInSignature = invocation.usesLogicalArgument(slot)
                val retained = if (usedInSignature) CheckedLocal::pureArgument else CheckedLocal::value
                fun evaluate(domain: LymTerm?): PureValue {
                    val value = if (telescope.isGhostArgument(slot)) {
                        val (term, _) = terms.checkedGhostInitializer(expression, scope, domain)
                        PureValue(SirValue.Ghost(term), term)
                    } else terms.programArgument(expression, scope, domain) {
                        valueOperand(expression, domain, retained)
                    }
                    // A later operand can be indexed by this actual reply, including in a polymorphic call.
                    if (usedInSignature) inference?.at(scope)?.arguments?.set(typeCount + slot, value.term)
                    return value
                }
                if (inference == null) {
                    val domain = ordinaryDomain(slot, prior)
                    val value = evaluate(domain)
                    if (domain == null) {
                        delayedChecks += InferredOperand(slot, kernel.infer(scope.context, value.term), scope.bindings.size, expression.span)
                    }
                    return@writtenArgumentOperands value
                }
                argumentType(slot)?.let { return@writtenArgumentOperands evaluate(it) }
                if (inferOutputs) {
                    inferContexts(final = false)
                    argumentType(slot)?.let { return@writtenArgumentOperands evaluate(it) }
                }
                val callInference = checkNotNull(inference)
                val template = telescope.callbackParameter(slot)
                if (template != null) {
                    declaredResult(expression, ::callCandidates)?.let { callInference.at(scope).constrainEffectType(parameterTypes[slot], it, typeCount + slot, template) }
                    argumentType(slot)?.let { return@writtenArgumentOperands evaluate(it) }
                }
                val value = try {
                    // A generic superclass can rearrange or fix the child's parameters. Match its concrete view.
                    evaluate(if (slot == 0) named?.superMethod?.receiverType else null)
                } catch (delayed: LogicUnsolved) {
                    // A later written argument can supply its type without advancing the current program point.
                    for ((source, later) in invocation.arguments.withIndex()) {
                        val laterSlot = slots?.get(source) ?: source
                        if (laterSlot == slot || argumentType(laterSlot) != null) continue
                        val hint = declaredResult(later, ::callCandidates) ?: terms.probeProgramOperand(later, scope, null)
                        if (hint == null) continue
                        callInference.at(scope).constrainEffectType(parameterTypes[laterSlot], hint, typeCount + laterSlot, telescope.callbackParameter(laterSlot))
                        argumentType(slot)?.let { return@writtenArgumentOperands evaluate(it) }
                    }
                    if (inferOutputs) {
                        inferContexts(final = false)
                        argumentType(slot)?.let { return@writtenArgumentOperands evaluate(it) }
                    }
                    // A callback literal may need the sort of a written type argument.
                    // Give later family instances priority over this principal sort.
                    if (callInference.at(scope).inferArgumentSorts()) {
                        argumentType(slot)?.let { return@writtenArgumentOperands evaluate(it) }
                    }
                    throw delayed
                }
                val type = kernel.infer(scope.context, value.term)
                callInference.at(scope).constrainEffectType(parameterTypes[slot], type, typeCount + slot, template)
                delayedChecks.add(InferredOperand(slot, type, scope.bindings.size, expression.span))
                value
            }
            val selected = if (inference == null) invocation else {
                inferContexts(final = true)
                instantiateNamedCall(checkNotNull(named), inference, call.span)
            }
            val specialized = (selected as? EffectInvocation.Named)?.takeIf { selected !== invocation }?.signatureAt(scope)
            var selectedParameters = operands.indices.map { slot ->
                val type = if (specialized == null) ordinaryDomain(slot, operands::get)
                    else specialized.parameterTypes[slot].specializeTelescope(slot, { operands[it]?.term })
                type ?: throw LogicUnsolved(call.span, "parameter ${slot + 1} of '${invocation.name}' needs its preceding value arguments")
            }
            var selectedOperands = operands
            for ((slot, type, depth, span) in delayedChecks) {
                val actual = type.weaken(scope.bindings.size - depth)
                val expectedType = selectedParameters[slot]
                if (!kernel.isTypeDefEq(scope.context, actual, expectedType)) {
                    val operand = checkNotNull(selectedOperands[slot])
                    val local = operand.sir as? SirValue.Local
                    val before = scope.bindings.size
                    val adapted = local?.let { adaptCallback(CheckedLocal(it, operand.term), expectedType, span, null) }
                        ?: throw LogicDiagnostic(span, "type mismatch: inferred ${actual.render()}, expected ${expectedType.render()}")
                    val added = scope.bindings.size - before
                    selectedOperands = selectedOperands.mapIndexed { index, value ->
                        if (slot == index) adapted.value() else value?.weakenOperand(added)
                    }
                    selectedParameters = selectedParameters.map { it.weaken(added) }
                }
            }
            val receiver = virtualReceiver?.let { (value, binders) ->
                value.weakenCore(scope.bindings.size - binders)
            }
            return WrittenEffectCall(selected, concreteError, selectedParameters, selectedOperands, receiver,
                expected?.weaken(scope.bindings.size - depth), inputGroups, lookups)
        }

        fun invocationContexts(written: WrittenEffectCall, span: SourceSpan): EffectCallContexts {
            var rank = ContextOverloadRank()
            val contexts = buildMap {
                for ((slot, actual) in written.operands.withIndex()) {
                    if (actual != null) continue
                    val type = written.parameters[slot]
                    val context = written.lookups.getValue(slot).resolve(scope, type)
                    val selected = context.requireCandidate(type, span)
                    val receiver = written.invocation is EffectInvocation.Bound || written.invocation is EffectInvocation.Virtual
                    written.inputGroups?.context(if (receiver) slot + 1 else slot, selected.evidence.shape, span)
                    rank = rank.withContext(selected, context.ambiguity(type, span))
                    put(slot, selected)
                }
            }
            val coercion = written.expected?.let { expected ->
                val invocation = written.invocation
                fun actuals() = written.operands.mapIndexed { slot, actual ->
                    actual?.term ?: contexts.getValue(slot).evidence.term
                }
                val result = when (invocation) {
                    is EffectInvocation.Named -> invocation.signatureAt(scope).let { signature ->
                        val source = signature.sourceResult
                        if (source.maxLooseBVarIndex >= 0) source.instantiateArguments(actuals()) else source
                    }
                    is EffectInvocation.Callback -> invocation.shapeAt(scope).let { shape ->
                        val reply = shape.resultFor(actuals())
                        if (shape.certifiedResult) checkedResultRefinement(kernel.typeQueries(), scope, reply, span).data
                        else CallbackOutcome.forBound(shape.errorType)?.valueType(reply, span) ?: reply
                    }
                    is EffectInvocation.Peer -> invocation.target.resultFor(actuals())
                    else -> invocation.sourceResult.instantiateArguments(actuals())
                }
                if (!kernel.isTypeDefEq(scope.context, result, expected) &&
                    !terms.canProjectResult(scope, result, expected, span)) {
                    terms.resolveValueCoercion(scope, result, expected, span, runtime = true)
                        ?: throw LogicDiagnostic(span, "type mismatch: effectful call to '${invocation.name}' does not return ${expected.render()}")
                } else null
            }
            return EffectCallContexts(contexts, rank, coercion)
        }

        fun bindControlResult(control: CheckedControl, binding: String? = null): CheckedLocal {
            val replyType = checkNotNull(control.replyType)
            val types = listOf(replyType) + control.state.map { it.typeAt(scope.bindings.size) }
            val ambient = ambientArgs()
            val exits = effectRegionExitsAtCalls(control.end, ::callMayEscape)
            val packet = EffectValuePacket(types, listOf(control.replySort) + List(control.state.size) { level(1) })
            val depth = scope.bindings.size
            val returned = if (exits.returns) returnPacketAt(scope.bindings.size) else null
            val loopExit = loopDestination?.exitType(scope.bindings.size).takeIf { exits.breaks }
            val unpack: ((LymTerm) -> LymTerm.Lam)? =
                if (control.state.isEmpty()) null else { tail ->
                    val inner = types.indices.reversed().fold(tail) { body, index -> LymTerm.Lam(types[index].weaken(index), body) }
                    packet.bind(inner, ::accessor)
                }
            steps += EffectStep(control.end, replyType, ambient, emit = {
                val failure = failureType(depth, ambient[1], exits.mayEscape)
                val reply = EffectRegionResult(packet.type, returned, failure, loopExit,
                    backType(exits.continues, depth), encodingUniverse)
                EffectStepCore.Action(control.core(reply), reply)
            }, continueWith = unpack)
            scope = scope.extend(binding, replyType)
            val slot = scope.bindings.lastIndex
            for (variable in control.state) {
                scope = scope.extend(null, variable.typeAt(scope.bindings.size))
                if (variable in control.changed) update(variable, reply())
            }
            return CheckedLocal(SirValue.Local(slot), bound(control.state.size))
        }

        fun finishInvocation(
            call: Expr.Call, written: WrittenEffectCall, contexts: EffectCallContexts, binding: String?,
        ): CheckedLocal {
            val invocation = written.invocation
            val trialDepth = scope.bindings.size
            val supplied = written.operands.mapIndexed { slot, actual ->
                if (actual != null) return@mapIndexed actual to trialDepth
                val evidence = contexts.arguments.getValue(slot).evidence
                val argument = evidence.materialize({ scope.bindings.size - trialDepth }) { value ->
                    val evaluated = recordEvaluation(value, kernel.infer(scope.context, value.term), call.span)
                    if (invocation.usesLogicalArgument(slot)) evaluated.pureArgument() else evaluated.value()
                }
                argument to scope.bindings.size
            }
            val operands = supplied.map { (value, depth) -> value.weakenOperand(scope.bindings.size - depth) }
            val arguments = when (invocation) {
                is EffectInvocation.Bound -> listOf(invocation.captured.receiverValue(scope)) + operands
                is EffectInvocation.Virtual -> {
                    val receiver = checkNotNull(written.receiver)
                    listOf(receiver.weakenCore(scope.bindings.size - trialDepth)) + operands
                }
                else -> operands
            }
            val named = invocation as? EffectInvocation.Named
            val virtual = when (invocation) {
                is EffectInvocation.Virtual -> invocation.call
                is EffectInvocation.Bound -> (invocation.captured as? LocalBoundEffectMethod.Virtual)?.call
                else -> null
            }
            // Evaluating earlier operands can extend the scope of an open callback signature.
            val telescope = virtual?.sourceArguments ?: named?.signatureAt(scope)?.arguments
                ?: (invocation as? EffectInvocation.Callback)?.shapeAt(scope)?.callArguments() ?: invocation.telescope
            val requirements = telescope.requirements
            val checkVirtualEntry = virtual?.checksEntryRequirements == true || named?.superMethod?.checksEntryRequirements == true
            val publicArguments = if (virtual?.checksEntryRequirements != true) arguments else {
                listOf(arguments.first().copy(term = checkNotNull(virtual).entryReceiver(arguments.first().term))) + arguments.drop(1)
            }
            val instance = named?.registration?.instance ?: EffectCallInstance(virtual?.slot ?: invocation.name)
            val observations = telescope.entryObservations.takeIf { it.isNotEmpty() }?.let { paths ->
                fun availableField(position: Int): LymTerm? {
                    val path = paths[position]
                    val field = (path.projection as? SirHeapProjection.Field)?.field ?: return null
                    val operand = arguments[path.parameter].sir as? SirValue.Local ?: return null
                    return fieldValuesNow()(operand, field)?.at(scope.bindings.size)
                }
                CallEntryObservationEvaluation(paths.size, telescope::observationPositionsForRequirement, ::availableField) { guard, position ->
                    val path = paths[position]
                    val field = (path.projection as? SirHeapProjection.Field)?.field
                        ?: throw LogicDiagnostic(call.span, "entry heap observation needs a checked public field")
                    val operand = arguments[path.parameter].sir as? SirValue.Local
                        ?: throw LogicDiagnostic(call.span, "entry heap observation needs its evaluated receiver")
                    // The heap read targets the already evaluated register.
                    // A pure initializer is available for proofs only.
                    val receiver = CheckedLocal(operand, bound(scope.bindings.lastIndex - operand.index))
                    val receiverType = kernel.whnf(scope.context, kernel.infer(scope.context, receiver.term))
                    val member = nominalField(scope.context, field, receiverType)
                        ?: terms.guardProjection(scope.context, field, receiverType)
                        ?: throw LogicDiagnostic(call.span, "entry heap observation needs checked field '${field.spelling}' of '${field.owner}'")
                    fieldRequest(receiver, member, null, observation = RuntimeGuardObservation(guard, position))
                    reply().value()
                }
            }
            val callee = if (invocation is EffectInvocation.Callback) RuntimeGuardCallee.Callback(invocation.handle)
                else RuntimeGuardCallee.Effect(instance)
            val value = terms.withinCall {
                terms.establishCallRequirements(callee, requirements.map { it.callRequirement },
                    requirements.map { it.proposition }, publicArguments, call, { scope },
                    guard = guardEvaluation, observations = observations) { established, guarded ->
                    val workerArguments = if (!checkVirtualEntry) established else {
                        for ((index, requirement) in requirements.withIndex()) {
                            val slot = publicArguments.size + index
                            val proposition = requirement.proposition.instantiateArguments(established.take(slot).map(PureValue::term))
                            noteProofDirective(SirEffectProofDirective.StaticFact(proposition, established[slot].term))
                        }
                        arguments
                    }
                    // A decision failure belongs to the caller. Catch a checked body failure
                    // only after the last guard, before joining it with the decision's error.
                    val error = written.error
                    val handler = if (named != null && error != null && requirements.any { it.runtime != null } &&
                        mutable.isEmpty() && returnLocals.isEmpty() && failureLocals.isEmpty()) {
                        caughtFailure?.callback?.workerFailure(error.name, lineage(error))
                    } else null
                    if (handler == null) {
                        emitCheckedInvocation(call.span, invocation, error, workerArguments,
                            guarded && named?.target?.indexedCall?.packsIndex == true)
                    } else {
                        val entered = EnteredCall(call.span, checkNotNull(named), checkNotNull(error), workerArguments)
                        bindControlResult(handleRegion(entered, listOf(handler), null, allowsReturn = true)).value()
                    }
                }
            }
            val reply = CheckedLocal(value.sir as SirValue.Local, value.term)
            val outcome = (invocation as? EffectInvocation.Callback)?.let { CallbackOutcome.forBound(it.shape.errorType) }
            val result = if (invocation.certifiedResult) {
                val packet = checkedResultRefinement(kernel.typeQueries(), scope, kernel.infer(scope.context, reply.term), call.span)
                val valueProjection = terms.callbackResultProjection(packet, call.span).programValue(reply.value())
                val evidence = packet.property(reply.term, ::accessor)
                val local = recordEvaluation(valueProjection, packet.data, call.span)
                val observed = checkNotNull(observeEvaluation(local))
                val selected = observed.local(scope)
                val proof = listOf(observed.type(scope), packet.predicate.weaken(2), observed.initializer(scope),
                    selected.term, observed.equality(scope), evidence.weaken(2))
                    .fold(LymTerm.Const(LName("lym.core.subst"), listOf(level(1))) as LymTerm, LymTerm::App)
                for (fact in kernel.typeQueries().resultFacts(scope, proof)) {
                    scope = scope.withFact(fact)
                    noteProofDirective(SirEffectProofDirective.StaticFact(kernel.infer(scope.context, fact), fact))
                }
                selected
            } else if (outcome == null) reply else inValueScope {
                val slot = Expr.Name("\$callbackReply${reply.operand.index}", call.span)
                val type = outcome.valueType(kernel.infer(scope.context, reply.term), call.span)
                scope = scope.withAlias(slot.value, reply.term)
                evaluateOperand(outcome.resume(slot), type)
            }
            contexts.resultCoercion?.let { coercion ->
                val added = scope.bindings.size - trialDepth
                return convertValue(result, coercion, checkNotNull(written.expected).weaken(added), call.span, binding, added)
            }
            if (binding != null) scope = scope.withAlias(binding, result.term)
            return result
        }

        fun selectInvocation(call: Expr.Call, candidates: List<CallCandidate>, expected: LymTerm?, binding: String?): () -> CheckedLocal {
            val single = candidates.singleOrNull() as? EffectInvocation
            if (single != null) {
                val written = writtenCall(call, single, expected)
                val contexts = invocationContexts(written, call.span)
                contexts.rank.ambiguity?.let { throw it }
                return { finishInvocation(call, written, contexts, binding) }
            }
            val callee = (call.callee as? Expr.TypeApply)?.callee ?: call.callee
            val spelling = when (callee) {
                is Expr.Name -> callee.value
                is Expr.Field -> callee.name
                else -> candidates.first().name.value
            }
            var failure: LogicDiagnostic? = null
            val applicable = buildList<ContextOverload<() -> CheckedLocal>> {
                for (invocation in candidates) {
                    try {
                        val staged = callTrials.stage {
                            when (invocation) {
                                is OrdinaryCall -> {
                                    val depth = scope.bindings.size
                                    val trial = terms.stageOrdinaryCandidate(call, invocation.name, invocation.receiver,
                                        scope, expected, callEvaluation) ?: return@stage null
                                    ContextOverload({ recordComputed(terms.withinCall { trial.value() }, expected, depth, call.span, binding) },
                                        trial.exactExplicit, trial.context)
                                }
                                is EffectInvocation -> {
                                    val trial = terms.stageEffectCall { writtenCall(call, invocation, expected) }
                                    val contexts = invocationContexts(trial.value, call.span)
                                    ContextOverload({
                                        trial.commitUsage()
                                        finishInvocation(call, trial.value, contexts, binding)
                                    }, trial.exactExplicit, contexts.rank)
                                }
                            }
                        }
                        val candidate = staged.value ?: continue
                        add(candidate.copy(value = { staged.commit(); candidate.value() }))
                    } catch (pending: LogicPendingDeclaration) {
                        throw pending
                    } catch (problem: LogicDiagnostic) {
                        if (problem is IncompleteInstanceSearch) throw problem
                        if (failure == null) failure = problem
                    } catch (problem: CoreKernelException) {
                        if (failure == null) failure = LogicDiagnostic(call.span, problem.message.orEmpty())
                    }
                }
            }
            val chosen = selectContextOverload(spelling, call.span, applicable)
                ?: throw LogicDiagnostic(call.span, "no applicable declaration for '$spelling'${failure?.message?.let { ": $it" }.orEmpty()}")
            return chosen
        }

        // A conversion of this result belongs to the enclosing operand, after this call's usage is scoped.
        fun invoke(call: Expr.Call, candidates: List<CallCandidate>, expected: LymTerm?, binding: String?): CheckedLocal =
            terms.withinCall { selectInvocation(call, candidates, expected, binding) }()

        fun methodPrefix(target: EffectCallSignature, receiver: PureValue, span: SourceSpan): EffectGroupPrefix {
            if (target.arguments.callSignature.contextParameters.isNotEmpty()) {
                throw LogicDiagnostic(span, "a method callback needs explicit ordinary parameters")
            }
            // Only the evaluated receiver is captured. Preconditions and
            // dependent result evidence belong to the subsequent application.
            val groups = ApplicationGroups(listOf(1, target.parameterTypes.size - 1))
            return EffectGroupPrefix(target, target, emptyList(), listOf(receiver),
                groups, 1, scope.bindings.size, span)
        }

        // The receiver was evaluated before dispatch. A stable local lets the ordinary call checker
        // infer its type arguments and apply its contract without evaluating the source expression again.
        fun evaluatedMember(selection: Expr.Field, receiver: CheckedLocal): Expr.Field {
            val alias = Expr.Name("\$memberReceiver${receiver.operand.index}", selection.target.span)
            scope = scope.withAlias(alias.value, receiver.term)
            return selection.copy(target = alias)
        }

        fun selectMember(
            selection: Expr.Field, expected: LymTerm?, binding: String?,
            bindReceiver: (EffectGroupPrefix, LymTerm, String?, SourceSpan) -> CheckedLocal,
        ): CheckedLocal {
            when (val parent = terms.superCall(selection, scope)) {
                is NominalSuperMethod.Effect -> {
                    if (!terms.isGetter(parent.signature.name)) {
                        throw LogicDiagnostic(selection.span, "super.${selection.name} needs a direct method call")
                    }
                    val read = Expr.Call(selection, emptyList(), selection.span)
                    val owner = Expr.Name("this", selection.target.span)
                    val getter = EffectInvocation.Named(parent.signature, listOf(owner), superMethod = parent)
                    return invoke(read, listOf(getter), expected, binding)
                }
                is NominalSuperMethod.Pure -> return compute(selection, expected, binding)
                null -> Unit
            }
            val depth = scope.bindings.size
            val receiver = evaluateOperand(selection.target, null)
            val receiverType = kernel.whnf(scope.context, kernel.infer(scope.context, receiver.term))
            val field = resolveNominalField(scope.context, receiverType, selection.name, nominalField)
            if (field != null) {
                fieldRequest(receiver, field, null, binding)
                return reply()
            }
            val hinted = expected?.weaken(scope.bindings.size - depth)
            terms.effectGetter(selection, receiverType, scope.context, pendingCalls)?.let { getter ->
                val selected = evaluatedMember(selection, receiver)
                val read = Expr.Call(selected, emptyList(), selection.span)
                return invoke(read, listOf(EffectInvocation.Named(getter, listOf(selected.target))), hinted, binding)
            }
            val receiverContext = scope.context
            val property = terms.programEvaluatedRead(
                selection, receiver.value(), receiverType, receiver.pureArgument(), scope, hinted, callEvaluation,
            )
            if (property != null) {
                val (value, type) = property
                if (value.sir is SirValue.Projection && payloadSort(receiverType, receiverContext, selection.target.span) == level(0)) {
                    throw LogicDiagnostic(selection.target.span, "record projection needs a data receiver")
                }
                return recordEvaluation(value, type ?: kernel.infer(scope.context, value.term), selection.span, binding)
            }
            fun bindMethod(
                name: LName, captured: LocalBoundEffectMethod, types: List<LymTerm>, handle: LymTerm, select: LymTerm,
                virtual: SirVirtualBinding? = null,
            ): CheckedLocal {
                val end = SirEffectTerminator.BindMethod(name, captured.receiver, SirNormalEdge(steps.size + 1), virtual)
                steps += EffectStep(end, handle, types, select)
                scope = scope.bindMethod(binding, handle, captured)
                return reply()
            }
            terms.virtualEffectMember(selection, receiverType, scope.context)?.let { call ->
                if (call.checksEntryRequirements && call.sourceArguments.requirements.isNotEmpty()) {
                    throw LogicDiagnostic(selection.span, "binding virtual slot '${call.target}' needs a function type carrying its preconditions")
                }
                val captured = LocalBoundEffectMethod.Virtual(call, receiver.operand)
                val receiverTerm = captured.receiverValue(scope).term
                val types = ambientArgs()
                return bindMethod(call.target, captured, types, call.handleType(types[0], ::accessor),
                    call.select(types[0], receiverTerm, ::accessor), SirVirtualBinding(call.slot, call.receiverType))
            }
            val target = terms.nominalEffectMember(selection, receiverType, scope.context, pendingCalls)
                ?: throw LogicDiagnostic(selection.span, "no checked nominal field '${selection.name}' on the receiver type")
            val method = EffectBoundMethod.resolve(target)
            if (method == null && (target.arguments.typeParameters.isNotEmpty() || target.parameterTypes.isEmpty())) {
                throw LogicDiagnostic(selection.span, "effect method '${selection.name}' cannot be bound as a local value")
            }
            val owner = checkedView(receiver, target.parameterTypes.first(), selection.target.span)
            if (expected != null && literalTerms != null) {
                val type = expected.weaken(scope.bindings.size - depth)
                val view = EffectCallbackType.shape(kernel.whnf(scope.context, type))
                // A plain local can keep its direct method handle until it actually escapes.
                if (view != null && (binding == null || method == null || !target.noThrow || target.arguments.requirements.isNotEmpty() ||
                        view.requirements.isNotEmpty() || view.errorType != LymTerm.Const(CorePrelude.NOTHING))) {
                    return bindReceiver(methodPrefix(target, owner.value(), selection.span), type, binding, selection.span)
                }
            }
            if (method == null) throw LogicDiagnostic(selection.span, "effect method '${selection.name}' cannot be bound as a local value")
            val captured = LocalBoundEffectMethod.Registered(method, owner.operand)
            val receiverTerm = captured.receiverValue(scope).term
            val factory = boundFactory(method)
            val types = ambientArgs()
            val handle = method.handleType(types[0], receiverTerm, ::accessor)
            val ticket = bound(scope.bindings.size + factory.slot)
            val creation = method.create(types[0], types[1], ticket, receiverTerm, ::accessor)
            return bindMethod(target.name, captured, types, handle, creation)
        }

        fun bindResolvedCallback(
            callback: RegisteredEffectCallback, binding: String?, errorType: LymTerm, captures: List<SirValue.Local> = emptyList(),
        ): CheckedLocal {
            val signature = callback.signature
            val localCallback = callback.at(scope)
            val handle = localCallback.handleType(::accessor, errorType)
            val linked = registeredCall(signature)
            val factory = bodyEmission.callbacks[signature.instance] ?: EncodedCallbackFactory(callback, bodyEmission.slots).also {
                bodyEmission = bodyEmission.copy(callbacks = bodyEmission.callbacks.put(signature.instance, it), slots = bodyEmission.slots + 1)
            }
            val types = ambientArgs()
            val outer = scope.bindings.size + linked.slot
            val ticket = bound(scope.bindings.size + factory.slot)
            val end = SirEffectTerminator.BindFunction(signature.instance, SirNormalEdge(steps.size + 1), captures)
            val captured = captures.map { scope.valueAt(it.index) }
            includePayload(callback.payloadUniverse.succ())
            if (captures.isNotEmpty()) includePayload(signature.arguments.argumentSort)
            steps += EffectStep(end, handle, types, emit = {
                val creation = localCallback.atUniverse(encodingUniverse).bind(
                    types[0], types[1], bound(outer), bound(outer + 1), ticket, ::accessor, captured, errorType)
                EffectStepCore.Action(creation)
            })
            scope = scope.extend(binding, handle)
            return reply()
        }

        fun bindCallback(
            reference: Expr, expected: LymTerm, binding: String?,
            bindLiteral: (Expr.Lambda, LymTerm, String?) -> CheckedLocal,
        ): CheckedLocal? {
            val target = terms.directEffectReference(reference, scope, pendingCalls, peers.keys) { target ->
                if (target in peers) throw LogicDiagnostic(reference.span, "a recursive group member must be called directly within its group")
                lookupCall(target)
            } ?: return null
            if (target.arguments.callSignature.ghostParameters.isNotEmpty()) {
                throw LogicDiagnostic(reference.span, "a program with ghost parameters needs a direct call or a lambda supplying its ghost arguments")
            }
            val groups = terms.effectWorkerGroups(target.name)
            val view = EffectCallbackType.shape(kernel.whnf(scope.context, expected))?.takeIf { it.hasSupportedBound }
                ?: throw LogicDiagnostic(reference.span, "function reference needs a supported callback signature")
            val outcome = CallbackOutcome.forBound(view.errorType)
            if (groups != null) {
                // This application captures the first group. The result view must admit the
                // remaining groups and only the final one can enter the contracted worker.
                terms.checkGroup(target.name.value, groups, view.parameterTypes.size, reference.span)
            } else if (outcome != null && target.nominalOwner == null) {
                for (error in target.contract?.exceptions.orEmpty()) {
                    if (outcome.errors.none { it == error || it in exceptionLineage(error) }) {
                        throw LogicDiagnostic(reference.span, "exception '$error' is outside the callback's #throws bound")
                    }
                }
            }
            val needsEvidence = target.noThrow && (target.arguments.requirements.isNotEmpty() ||
                view.requirements.isNotEmpty() || EffectCallbackType.hasContract(view.errorType))
            if (groups != null || target.nominalOwner == null && (outcome != null || needsEvidence)) {
                return bindLiteral(callbackForwarder(reference, view.parameterTypes.size), expected, binding)
            }
            if (!target.noThrow || target.nominalOwner != null) {
                throw LogicDiagnostic(reference.span, "'${target.name}' needs a checked #nothrow signature to bind as a callback")
            }
            val applied = reference as? Expr.TypeApply
            val explicit = applied?.args.orEmpty()
            val explicitLevels = applied?.universeArgs?.map(terms::levelTerm)
            val typeCount = target.arguments.typeParameters.size
            if (applied != null && (explicit.size > typeCount || explicit.isEmpty() && explicitLevels == null ||
                    explicitLevels != null && explicitLevels.size != target.universeParameters.size)) {
                throw LogicDiagnostic(reference.span, "wrong type arguments for effectful reference to '${target.name}'")
            }
            val signature = if (typeCount == 0 && target.universeParameters.isEmpty()) target else {
                val inference = effectTypeInference(target, explicit, explicitLevels, reference.span)
                val solver = inference.at(scope)
                if (solver.arguments.take(typeCount).any { it == null } ||
                    target.universeParameters.any { it !in solver.levels }) {
                    val template = RegisteredEffectCallback.signatureTemplate(target, kernel.typeQueries(), ::accessor)
                    solver.constrainEffectType(template, expected, typeCount, EffectCallbackType.shape(template),
                        source = solver.arguments.size)
                }
                val (arguments, universes) = effectArguments(target, inference, reference.span)
                target.instantiate(arguments.map { registrationArgument(target.name, it, reference.span) }, universes)
            }
            val callback = RegisteredEffectCallback.resolve(signature, kernel.typeQueries(), typePrefix.context) ?: run {
                throw LogicDiagnostic(reference.span,
                    "'${signature.name}' needs a checked #nothrow signature with explicit data parameters to bind as a callback")
            }
            return bindResolvedCallback(callback, binding, view.errorType)
        }

        fun literalCaptures(
            expression: Expr.Lambda, contract: LymTerm, frozen: MutableMap<String, LymTerm>, proofOnly: MutableSet<Int>,
        ): List<Pair<String, Int>> {
            val names = linkedSetOf<String>()
            expression.visitHeapObservationSyntax { occurrence, shadowed ->
                occurrence.bindingName()?.takeIf { it !in shadowed }?.let(names::add)
            }
            val runtimeSlots = names.mapNotNullTo(mutableSetOf()) { scope.local(it)?.let(scope::localPosition) }
            // The body may preserve a receiver without ever loading it. Its identity
            // still belongs to the proof of the contract at this binding.
            for (slot in scope.bindings.indices) {
                if (slot !in sourceTypeSlots && contract.usesOuterBinder(scope.bindings.lastIndex - slot)) {
                    scope.bindings[slot].nameHint?.let(names::add)
                }
            }
            return names.mapNotNull { name ->
                val value = scope.local(name) ?: return@mapNotNull null
                val slot = scope.localPosition(value)
                if (slot != null && slot in sourceTypeSlots) return@mapNotNull null
                if (scope.isGhostLocal(name) && (slot == null || !scope.isGhostBinding(slot))) {
                    frozen[name] = value
                    return@mapNotNull null
                }
                if (slot == null) throw LogicDiagnostic(expression.span, "capture '$name' needs a local value")
                if (name in mutable || scope.boundMethodAt(slot) != null) {
                    throw LogicDiagnostic(expression.span, "effect capture '$name' needs an immutable runtime value")
                }
                if (slot !in runtimeSlots || scope.isGhostBinding(slot)) proofOnly.add(slot)
                name to slot
            }.sortedBy { it.second }
        }

        fun bindLiteral(
            expression: Expr.Lambda, expected: LymTerm, binding: String?, adapter: EffectGroupAdapter? = null,
        ): CheckedLocal {
            val childTerms = literalTerms?.invoke()
                ?: throw LogicDiagnostic(expression.span, "effect literals in this fragment need a top-level enclosing worker")
            val sourceShape = EffectCallbackType.shape(kernel.whnf(scope.context, expected))
                ?: throw LogicDiagnostic(expression.span, "effect literal needs a checked dependent callable type")
            if (!sourceShape.hasSupportedBound ||
                sourceShape.parameterTypes.size != expression.params.size) {
                throw LogicDiagnostic(expression.span, "effect literal needs the parameter telescope of its callback signature")
            }
            val frozen = linkedMapOf<String, LymTerm>()
            val proofOnly = mutableSetOf<Int>()
            val captures = adapter?.captures ?: literalCaptures(expression, sourceShape.errorType, frozen, proofOnly)
            var parameters = bindTypeParameters(LogicScope())
            val mapped = sourceTypeSlots.withIndex().associate { it.value to it.index }.toMutableMap()
            fun rebase(term: LymTerm, originalDepth: Int): LymTerm {
                val operands = List(originalDepth) { slot ->
                    val original = mapped[slot]
                    if (original != null) parameters.valueAt(original) else {
                        if (term.usesOuterBinder(originalDepth - 1 - slot)) {
                            throw LogicDiagnostic(expression.span, "effect literal signature depends on a value outside its capture telescope")
                        }
                        unitValue
                    }
                }
                return term.instantiateArguments(operands)
            }
            for ((spelling, slot) in captures) {
                val type = rebase(scope.bindings[slot].type, slot)
                mapped.putIfAbsent(slot, parameters.bindings.size)
                parameters = parameters.extend(spelling, type, isGhost = slot in proofOnly, parameterGroups = scope.localGroups(spelling))
            }
            val shape = EffectCallbackType.shape(kernel.whnf(parameters.context, rebase(expected, scope.bindings.size)))
                ?: throw LogicDiagnostic(expression.span, "captured types change the effect literal's callable type")
            for ((index, parameter) in expression.params.withIndex()) {
                val domain = shape.parameterTypes[index]
                if (parameter.type !is TypeAst.Hole &&
                    !kernel.isTypeDefEq(parameters.context, childTerms.typeTerm(parameter.type, parameters), domain)) {
                    throw LogicDiagnostic(parameter.span, "effect literal changes its expected parameter type")
                }
                parameters = parameters.extend(parameter.name, domain,
                    parameterGroups = childTerms.totalParameterGroups(parameter.type, domain)
                        ?: terms.grouping.lambdaInput(expression, index).applicationGroups())
            }
            val result = kernel.normalizeType(parameters.context,
                shape.weaken(expression.params.size).resultFor(expression.params.indices.reversed().map(::bound)))
            val worker = EffectLiteralWorkerCandidate.name(name, bodyEmission.nextLiteral)
            val captureParameters = captures.map { (spelling, slot) ->
                Param(spelling, TypeAst.Hole(expression.span), slot in proofOnly, expression.span)
            }
            val outcome = CallbackOutcome.forBound(shape.errorType)
            val protected = outcome?.protect(expression.body) { childTerms.callbackExceptionType(it, expression.span) }
            val body = protected?.expression ?: expression.body
            val bounds = shape.bounds
            val modifiers = if (bounds?.terminating == true) setOf(FunModifier.TERMINATING) else emptySet()
            val function = FunDecl(worker.value, modifiers, declaration.typeParams, captureParameters + expression.params,
                TypeAst.Hole(expression.span), emptyList(), body, expression.span, Visibility.PRIVATE, noThrow = true)
            // These parameters and the dependent reply came from the already elaborated outer telescope.
            val lifted = prepareEffectSource(function, worker, childTerms, parameters, result, kernel, exceptionClass, nominalField,
                inheritedArguments = shape.takeIf { it.workerRequirements.isNotEmpty() }?.let {
                    EffectArgumentTelescope(it.parameterTypes, it.workerRequirements,
                        entryObservations = it.entryObservations.map { path -> path.copy(parameter = captures.size + path.parameter) })
                },
                inheritedUniverses = prepared.universeParameters + terms.usedUniverses())
            // Rebase proof-only references through the existing environment.
            // A ghost alias cannot introduce another field into the closure.
            val bindings = adapter?.inLiteral(::rebase) ?: frozen.takeIf { it.isNotEmpty() }?.let {
                val aliases = it.mapValues { (_, value) -> rebase(value, scope.bindings.size) }
                val addAliases: (LogicScope, Int) -> LogicScope = { inner, prefix ->
                    val extra = inner.bindings.size - (prefix - typeCount) - parameters.bindings.size
                    aliases.entries.fold(inner) { at, (spelling, term) ->
                        at.withAlias(spelling, term.weaken(extra), isGhost = true)
                    }
                }
                addAliases
            }
            val region = elaborateEffectBody(lifted, childTerms, kernel, nominalField, nominalAllocation, nominalArraySlot,
                runtimeFailure, exceptionClass, exceptionView, exceptionUpcast, exceptionLineage,
                pendingCalls, lookupCall, nominalConstructorCall, emptyMap(), null, indexedObject, literalTerms = literalTerms,
                bindGroup = bindings, callbackBody = protected, certifiedCallbackReturn = shape.certifiedResult)
            if (region.inferredError != null) {
                if (outcome != null) {
                    throw LogicDiagnostic(expression.span, "a callback can raise an exception outside its declared #throws bound")
                }
                throw LogicDiagnostic(expression.span, "effect literal needs a checked nonthrowing worker even under a wider exception bound")
            }
            val definition = region.close(null)
            val prefix = captures.indices.reversed().map(::bound)
            val candidate = EffectLiteralWorkerCandidate(definition.sir, definition.definition, definition.loopWorkers,
                shape.contractPosts(prefix), bounds?.access(prefix), bounds?.terminating == true)
            val signature = candidate.callSignature(accessor(EffectCore.publishedCode.child("owner")))
                .instantiate(callerTypesAt(typePrefix), candidate.sir.universeParameters.map(::universeParam))
            val callback = RegisteredEffectCallback.resolve(signature, kernel.typeQueries(), typePrefix.context, captures.size)
                ?: throw LogicDiagnostic(expression.span, "effect literal's argument and reply types must be independent of its captured values")
            // Install dependencies before the worker that binds them. Its ordinal belongs to
            // this lexical scope only, so inner literals cannot renumber their parent's siblings.
            bodyEmission = bodyEmission.copy(
                literalWorkers = bodyEmission.literalWorkers.addAll(definition.literalWorkers).add(candidate),
                nextLiteral = bodyEmission.nextLiteral + 1,
            )
            return checkedView(bindResolvedCallback(callback, binding, sourceShape.errorType, captures.map { SirValue.Local(it.second) }),
                expected.weaken(1), expression.span, binding)
        }

        fun checkEvaluatedReceiver(call: Expr.Call): Pair<Expr.Call, EffectInvocation>? {
            val applied = call.callee as? Expr.TypeApply
            val member = (applied?.callee ?: call.callee) as? Expr.Field ?: return null
            if (terms.isClassSuperCall(member) || terms.isQualifiedValue(member, scope)) return null
            fun callbackField(receiverType: LymTerm): Pair<NominalFieldOperand, EffectCallbackType.Shape>? {
                if (applied != null) return null
                val type = kernel.whnf(scope.context, receiverType)
                val field = resolveNominalField(scope.context, type, member.name, nominalField) ?: return null
                val shape = EffectCallbackType.shape(kernel.whnf(scope.context, field.type)) ?: return null
                return (field to shape).takeIf { shape.errorType == LymTerm.Const(CorePrelude.NOTHING) }
            }
            val knownReceiver = declaredResult(member.target, ::callCandidates)
            if (knownReceiver != null && callbackField(knownReceiver) == null) return null
            val staged = try {
                callTrials.stage {
                    terms.stageEffectCall {
                        val receiver = evaluateOperand(member.target, null)
                        val type = kernel.infer(scope.context, receiver.term)
                        callbackField(type)?.let { (field, shape) ->
                            fieldRequest(receiver, field, null)
                            val invocation = EffectInvocation.Callback(LName(member.name), reply().operand,
                                shape.weaken(1), scope.bindings.size, call.args)
                            return@stageEffectCall call to invocation
                        }
                        val selected = evaluatedMember(member, receiver)
                        val rebound = call.copy(callee = applied?.copy(callee = selected) ?: selected)
                        val invocation = effectMember(rebound, selected, type) ?: return@stageEffectCall null
                        rebound to invocation
                    }
                }
            } catch (_: LogicUnsolved) {
                // A receiver that needs an expected type can still be checked by an ordinary candidate.
                return null
            }
            val selected = staged.value.value ?: return null
            staged.commit()
            staged.value.commitUsage()
            return selected
        }

        // A group fixes its own type arguments before any later group is considered.
        // Only finishInvocation may check the preconditions and enter the worker.
        fun writtenGroups(plan: EffectGroupPlan, expected: LymTerm?): WrittenEffectCall {
            val depth = scope.bindings.size
            val prefix = plan.prefix
            val added = if (prefix == null) 0 else depth - prefix.depth
            var operands = prefix?.arguments.orEmpty().map { it.weakenOperand(added) }
            var named = if (prefix == null) EffectInvocation.Named(plan.target, emptyList()) else
                EffectInvocation.Named(prefix.signature.weakenAmbient(added), emptyList(), registration = prefix.registration,
                    checkedAt = depth, valueIndices = prefix.valueIndices.map { it.weaken(added) })
            for ((index, call) in plan.calls.withIndex()) {
                val final = plan.start + index == plan.groups.sizes.lastIndex
                val hint = if (final) expected?.weaken(scope.bindings.size - depth) else null
                val written = writtenCall(call, named.copy(arguments = call.args), hint, operands)
                if (index == plan.calls.lastIndex) return written
                operands = written.operands.map(::checkNotNull)
                val selected = written.invocation as EffectInvocation.Named
                val extra = scope.bindings.size - (selected.checkedAt ?: typePrefixDepth)
                named = selected.copy(target = selected.signatureAt(scope), checkedAt = scope.bindings.size,
                    valueIndices = selected.valueIndices.map { it.weaken(extra) })
            }
            error("a grouped application requires a call")
        }

        fun evaluatePrefix(plan: EffectGroupPlan, span: SourceSpan): EffectGroupPrefix {
            val written = terms.withinCall { writtenGroups(plan, null) }
            val named = written.invocation as EffectInvocation.Named
            val depth = scope.bindings.size
            val added = depth - (named.checkedAt ?: typePrefixDepth)
            return EffectGroupPrefix(named.signatureAt(scope), named.registration, named.valueIndices.map { it.weaken(added) },
                written.operands.map(::checkNotNull), plan.groups, plan.start + plan.calls.size, depth, span)
        }

        fun dependentMethod(selection: Expr.Field): EffectGroupPrefix? {
            if (terms.isClassSuperCall(selection) || terms.isQualifiedValue(selection, scope)) return null
            fun target(type: LymTerm): EffectCallSignature? {
                if (terms.virtualEffectMember(selection, type, scope.context) != null) return null
                val signature = terms.nominalEffectMember(selection, type, scope.context, pendingCalls) ?: return null
                return signature.takeIf { !terms.isGetter(it.name) && it.returnType.maxLooseBVarIndex >= 0 &&
                    it.arguments.typeParameters.isEmpty() }
            }
            val known = declaredResult(selection.target, ::callCandidates)
            val selected = if (known == null) null else target(known) ?: return null
            val staged = try {
                callTrials.stage {
                    terms.stageEffectCall {
                        val receiver = evaluateOperand(selection.target, null)
                        val signature = selected ?: target(kernel.infer(scope.context, receiver.term)) ?: return@stageEffectCall null
                        val owner = checkedView(receiver, signature.parameterTypes.first(), selection.target.span)
                        methodPrefix(signature, owner.value(), selection.span)
                    }
                }
            } catch (_: LogicUnsolved) {
                return null
            }
            val prefix = staged.value.value ?: return null
            staged.commit()
            staged.value.commitUsage()
            return prefix
        }

        fun bindEffectGroup(statement: ValStmt): Boolean {
            // An annotated val requests a real handle. Keep an inferred prefix available for
            // direct calls, including ones that supply evidence only at the last application.
            if (statement.type != null) return false
            val source = statement.value
            val prefix = when (source) {
                is Expr.Name -> scope.effectGroup(source.value)
                is Expr.Field -> dependentMethod(source)
                is Expr.Call -> terms.effectGroupPlan(source, scope, peers.keys, lookupCall)
                    ?.takeUnless { it.complete }?.let { evaluatePrefix(it, source.span) }
                else -> null
            } ?: return false
            scope = scope.withEffectGroup(statement.name, prefix)
            return true
        }

        fun bindGroupCallback(prefix: EffectGroupPrefix, expected: LymTerm?, binding: String?, span: SourceSpan): CheckedLocal {
            val signature = prefix.registration
            val final = prefix.next == prefix.groups.sizes.lastIndex
            val view = if (expected == null) null else
                EffectCallbackType.shape(kernel.whnf(scope.context, expected))?.takeIf { it.hasSupportedBound }
                    ?: throw LogicDiagnostic(span, "a partial application needs a supported callback signature")
            val errorType = view?.errorType ?: LymTerm.Const(CorePrelude.NOTHING)
            val outcome = CallbackOutcome.forBound(errorType)
            // Only the last application can run the worker. Compare the public bounds,
            // even if this particular implementation has a narrower inferred carrier.
            if (final && !signature.noThrow) {
                val errors = signature.contract?.exceptions
                if (outcome == null || errors == null || errors.any { error ->
                        error !in outcome.errors && lineage(LymTerm.Const(error)).none { it in outcome.errors }
                    }) {
                    throw LogicDiagnostic(span, "callback type must cover the #throws bound of '${signature.name}'")
                }
            }
            val depth = scope.bindings.size
            fun capture(operand: PureValue): SirValue.Local {
                if (operand.sir is SirValue.Local) return operand.sir
                val value = operand.weakenOperand(scope.bindings.size - prefix.depth)
                return recordEvaluation(value, kernel.infer(scope.context, value.term), span).operand
            }
            // A closed literal can stay in the checked call. It consumes no runtime slot,
            // remains available for proofs and leaves a returned factory as the first step.
            val keepConstants = expected != null && literalTerms != null && prefix.arguments.any { it.isClosedNatural }
            if (keepConstants || !final || outcome != null || signature.nominalOwner != null || prefix.valueIndices.isNotEmpty() ||
                signature.arguments.requirements.isNotEmpty() || !view?.requirements.isNullOrEmpty()) {
                // Recheck the implementation's entry for every argument admitted by the view.
                if (expected == null) throw LogicUnsolved(span, "partial application needs a callback type")
                val slots = prefix.arguments.map { if (it.isClosedNatural) null else capture(it) }
                val adapter = EffectGroupAdapter(prefix, slots)
                return bindLiteral(adapter.expression(span), expected.weaken(scope.bindings.size - depth), binding, adapter)
            }
            val captures = prefix.arguments.map(::capture)
            val callback = RegisteredEffectCallback.resolve(signature, kernel.typeQueries(), typePrefix.context,
                prefix.arguments.size) ?: throw LogicDiagnostic(span, "callback type must be independent of its captures")
            return bindResolvedCallback(callback, binding, errorType, captures)
        }

        // An invoked getter and a preceding argument group both produce a value before
        // evaluating this group's operands. Use that exact reply, including its callback evidence.
        fun applyReply(
            call: Expr.Call, function: CheckedLocal, entered: Int, expected: LymTerm?, binding: String?,
        ): CheckedLocal {
            val type = kernel.whnf(scope.context, kernel.infer(scope.context, function.term))
            val shape = EffectCallbackType.shape(type)
            if (shape != null && shape.hasSupportedBound) {
                val callback = EffectInvocation.Callback(EffectCallbackType.handle, function.operand,
                    shape, scope.bindings.size, call.args)
                return invoke(call, listOf(callback), expected?.weaken(scope.bindings.size - entered), binding)
            }
            if (call.callee is Expr.Field && call.args.isEmpty()) {
                throw LogicDiagnostic(call.span, "read computed property '${call.callee.name}' without parentheses")
            }
            val value = terms.withinCall {
                terms.applyEvaluatedFunction(call, function.pureArgument(), EffectCore.ambientBinders, callEvaluation)
            }
            return recordComputed(value, expected, entered, call.span, binding)
        }

        fun atom(expression: Expr, expected: LymTerm? = null, binding: String? = null): CheckedLocal {
            if (expression is Expr.Index) return atom(expression.getCall(), expected, binding)
            if (expression is Expr.Name) scope.effectGroup(expression.value)?.let {
                return bindGroupCallback(it, expected, binding, expression.span)
            }
            if (expression is Expr.Lambda && expected != null && terms.isEffectCallbackType(expected, scope)) {
                return bindLiteral(expression, expected, binding)
            }
            if (expected != null && (expression is Expr.Name || expression is Expr.Field || expression is Expr.TypeApply) &&
                terms.isEffectCallbackType(expected, scope)) {
                if (expression is Expr.Name && literalTerms != null) {
                    val method = scope.runtimeLocal(expression.value, expression.span)
                        ?.let(scope::localPosition)?.let(scope::boundMethodAt)
                    if (method is LocalBoundEffectMethod.Registered) {
                        val prefix = methodPrefix(method.method.signature, method.receiverValue(scope), expression.span)
                        return bindGroupCallback(prefix, expected, binding, expression.span)
                    }
                }
                bindCallback(expression, expected, binding) { literal, type, slot -> bindLiteral(literal, type, slot) }
                    ?.let { return it }
                val view = EffectCallbackType.shape(kernel.whnf(scope.context, expected))
                if (view != null && !view.certifiedResult && expression is Expr.Name && literalTerms != null) {
                    val local = scope.runtimeLocal(expression.value, expression.span)
                    val source = local?.let { EffectCallbackType.shape(kernel.whnf(scope.context, kernel.infer(scope.context, it))) }
                    if (source?.certifiedResult == true &&
                        source.requirements.mapNotNull { it.runtime } == view.requirements.mapNotNull { it.runtime }) {
                        // Dropping a carried proof changes the reply packet. Use
                        // the normal checked projection once inside the adapter.
                        return bindLiteral(callbackForwarder(expression, view.parameterTypes.size), expected, binding)
                    }
                }
                if (view != null && terms.directEffectReference(expression, scope, pendingCalls, peers.keys) {
                        it.takeIf(terms::isTotalCallbackReference)
                    } != null) {
                    return bindLiteral(callbackForwarder(expression, view.parameterTypes.size), expected, binding)
                }
            }
            if (expression is Expr.Field && !terms.isQualifiedValue(expression, scope)) {
                return selectMember(expression, expected, binding, ::bindGroupCallback)
            }
            if (expression is Expr.Call) {
                arraySlotRequest(expression, binding = binding)?.let { return it }
                val entered = scope.bindings.size
                terms.effectGroupPlan(expression, scope, peers.keys, lookupCall)?.let { plan ->
                    if (!plan.complete) {
                        val prefix = evaluatePrefix(plan, expression.span)
                        return bindGroupCallback(prefix, expected?.weaken(scope.bindings.size - entered), binding, expression.span)
                    }
                    val written = terms.withinCall { writtenGroups(plan, expected) }
                    val contexts = invocationContexts(written, expression.span)
                    return finishInvocation(expression, written, contexts, binding)
                }
                if (expression.callee is Expr.Call) {
                    terms.directDynamicCall(expression, EffectCore.ambientBinders, scope, callEvaluation)?.let { value ->
                        return recordComputed(value, expected, entered, expression.span, binding)
                    }
                    return applyReply(expression, evaluateOperand(expression.callee, null), entered, expected, binding)
                }
                val selected = checkEvaluatedReceiver(expression)
                val call = selected?.first ?: expression
                val candidates = if (selected == null) callCandidates(call) else listOf(selected.second)
                val method = candidates.singleOrNull() as? EffectInvocation.Named
                if (method != null && appliesGetter(method, call)) {
                    val field = call.callee as? Expr.Field
                        ?: throw LogicDiagnostic(call.span, "computed properties have no explicit type arguments")
                    val read = Expr.Call(field, emptyList(), field.span)
                    val getter = method.copy(arguments = listOf(method.arguments.first()))
                    return applyReply(call, invoke(read, listOf(getter), null, null), entered, expected, binding)
                }
                if (candidates.any { it is EffectInvocation }) {
                    return invoke(call, candidates, expected?.weaken(scope.bindings.size - entered), binding)
                }
                val constructor = terms.nominalConstructorReference(expression, scope)
                if (constructor != null) {
                    if (expression.using.isNotEmpty() || expression.gives != null) {
                        throw LogicDiagnostic(expression.span, "nominal allocation does not take call evidence")
                    }
                    val published = nominalConstructorCall(constructor.owner)
                    if (published != null) {
                        val slots = constructorSlots(expression, constructor.owner, published.argumentNames)
                        val invocation = EffectInvocation.Named(published.signature, expression.args, slots)
                        return invoke(expression, listOf(invocation), expected, binding)
                    }
                    val layout = terms.nominalAllocation(constructor, scope, nominalAllocation)
                    return terms.withinCall { allocate(expression, layout, binding) }
                }
            }
            if (expression is Expr.Name && scope.local(expression.value) != null) {
                val value = local(expression)
                if (binding != null) scope = scope.withAlias(binding, value.term)
                return value
            }
            return compute(expression, expected, binding)
        }

        fun selectionState(regions: List<CheckedEffectRegion>, hasJoin: Boolean): List<MutableLocal> {
            for (region in regions) assignments = assignments + region.assignments
            if (!hasJoin) return emptyList()
            return mutable.values.filter { variable ->
                val before = versions.getValue(variable)
                regions.any { region -> region.normalLocals[variable]?.let { it != before } == true }
            }
        }

        fun checkedSelection(
            guard: PureValue, decision: Boolean, span: SourceSpan, expected: LymTerm?, loopTail: Boolean = false,
            runtimeGuard: RuntimeGuardSite? = null, tailContinuation: Boolean = false,
            positiveArm: (LogicScope) -> CheckedEffectRegion, negativeArm: (LogicScope) -> CheckedEffectRegion,
        ): CheckedControl {
            val subjectType = kernel.whnf(scope.context, kernel.infer(scope.context, guard.term))
            val family = if (decision) decisionFamily else CorePrelude.BOOL
            val (subject, parameters) = familyApplication(subjectType)
            if (subject?.name != family || parameters.size != if (decision) 1 else 0) {
                throw LogicDiagnostic(span, if (!decision) "conditional expression needs a Bool value"
                    else "proposition condition needs an executable Decidable value")
            }
            val proposition = parameters.singleOrNull()
            val trueName = family.child(if (proposition == null) "true" else "isTrue")
            val falseName = family.child(if (proposition == null) "false" else "isFalse")
            fun evidence(constructor: LName): LymTerm? = proposition?.let {
                val value = LymTerm.App(LymTerm.Const(constructor), it)
                val signature = kernel.whnf(scope.context, kernel.infer(scope.context, value)) as? LymTerm.Pi
                    ?: throw LogicDiagnostic(span, "checked decision case needs a proof field")
                signature.domain
            }
            fun armScope(evidence: LymTerm?): LogicScope =
                if (evidence == null) scope else scope.extend(null, evidence).withFact(bound(0))
            val positiveEvidence = evidence(trueName)
            val negativeEvidence = evidence(falseName)
            val positive = positiveArm(armScope(positiveEvidence))
            val negative = negativeArm(armScope(negativeEvidence))
            val regions = listOf(positive, negative)
            val mismatch = if (runtimeGuard == null) "conditional branches have incompatible result types"
                else "runtime precondition result escapes its continuation scope"
            val joined = if (loopTail) null else join(expected, regions, span, mismatch)
            val replySort = joined?.let { payloadSort(it, scope.context, span) } ?: level(1)
            includePayload(replySort)
            val reply = joined?.let { RegionReplyType(it, scope.bindings.size, replySort) }
            val state = selectionState(regions, joined != null)
            val stateLayout = state.takeIf { it.isNotEmpty() }?.let { SirLocalStateLayout(it.map { local -> local.typeAt(scope.bindings.size) }) }
            val recursor = kernel.environment.lookupInductive(family)?.recursor
                ?: throw LogicPendingDeclaration(family, span)
            val ambientTypes = ambientArgs()
            val next = SirNormalEdge(steps.size + 1)
            val operand = (guard.sir as? SirValue.Call)?.let { sourceCall(it, span) }
                ?: sourceOperand(guard.sir, span)
            fun selection(whenPositive: CheckedEffectRegion, whenNegative: CheckedEffectRegion, joinType: LymTerm?): CheckedSelectionBody {
                val whenTrue = SirEffectRegion(whenPositive.blocks)
                val whenFalse = SirEffectRegion(whenNegative.blocks)
                val end = when {
                    joinType == null && proposition == null -> SirEffectTerminator.TerminalBranch(operand, whenTrue, whenFalse)
                    joinType == null -> SirEffectTerminator.TerminalDecide(operand, checkNotNull(proposition), whenTrue, whenFalse)
                    proposition == null -> SirEffectTerminator.Branch(operand, joinType, whenTrue, whenFalse, next, stateLayout)
                    else -> SirEffectTerminator.Decide(operand, proposition, joinType, whenTrue, whenFalse, next, stateLayout, runtimeGuard)
                }
                return CheckedSelectionBody(end) { resultType, cleanupGuard ->
                    val motive = LymTerm.Lam(subjectType, coreCall(EffectCore.computation, ambientTypes + resultType.type).weaken(1))
                    fun arm(region: CheckedEffectRegion, evidence: LymTerm?): LymTerm {
                        if (evidence == null) return region.core(resultType, cleanupGuard)
                        return LymTerm.Lam(evidence, region.core(resultType.weaken(1), cleanupGuard?.weaken(1)))
                    }
                    val arms = recursor.constructorCases.map { case ->
                        when (case.constructorName) {
                            trueName -> arm(whenPositive, positiveEvidence)
                            falseName -> arm(whenNegative, negativeEvidence)
                            else -> throw LogicDiagnostic(span, "unexpected checked conditional case")
                        }
                    }
                    val head: LymTerm = LymTerm.Const(recursor.recursorName, listOf(encodingUniverse.succ().succ()))
                    (parameters + motive + arms + guard.term).fold(head, LymTerm::App)
                }
            }
            val selected = selection(positive.withState(state, replyType = reply), negative.withState(state, replyType = reply), joined)
            val completeTail: ((CompleteSelectedArm) -> CheckedSelectionBody)? =
                if (tailContinuation && regions.count { it.resultType != null } == 1) { complete ->
                    val binders = if (proposition == null) 0 else 1
                    selection(complete(positive, binders), complete(negative, binders), joinType = null)
                } else null
            return CheckedControl(selected.end, joined, state, replySort = replySort, completeTail = completeTail) { selected.core(it, null) }
        }

        fun conditionValue(condition: Expr, booleanOnly: Boolean): CheckedConditionalGuard {
            if (condition is Expr.WithContext) {
                return withContextEntries(condition) { conditionValue(condition.body, booleanOnly) }
            }
            val bool = CorePrelude.boolType()
            val nested = condition.effectConditional()
            val decision = if (booleanOnly || nested != null || condition is Expr.Try || condition is Expr.When ||
                condition is Expr.BoolLiteral) null
                else terms.programDecisionCondition(condition, scope, EffectCore.ambientBinders, materializeOrderedOperands = false)
            if (decision != null) {
                for (initializer in decision.initializers) {
                    emitEvaluation(initializer.initializer, initializer.type, condition.span, initializer.name)
                }
                return CheckedConditionalGuard(decision.subject, isDecision = true)
            }
            if (condition is Expr.BoolLiteral) {
                return CheckedConditionalGuard(terms.programValue(condition, scope, bool, EffectCore.ambientBinders), isDecision = false)
            }
            val local = evaluateOperand(condition, bool)
            return CheckedConditionalGuard(local.value(), isDecision = false, local)
        }

        fun checkedMatchSubject(expression: Expr.When): CheckedMatchSubject {
            val before = scope.bindings.size
            val subject = evaluateOperand(expression.subject, null)
            val subjectType = kernel.infer(scope.context, subject.term)
            val depth = scope.bindings.size
            val sort = payloadSort(subjectType, scope.context, expression.subject.span)
            includePayload(sort)
            val observation = if (expression.observesSubject()) observeEvaluation(subject) else null
            return CheckedMatchSubject(observation?.local(scope) ?: subject, subjectType.weaken(scope.bindings.size - depth),
                before, observation, sort)
        }

        fun selectCheckedMatch(
            plan: EffectMatchPlan, span: SourceSpan, expected: LymTerm?, loopTail: Boolean, allowsReturn: Boolean,
            checked: CheckedMatchSubject, enterCase: ((EffectMatchCase, CheckedMatchSubject) -> RegionMatchArm)? = null,
            naturalCase: LName? = null, terminal: Boolean = false, tailContinuation: Boolean = false,
        ): CheckedControl {
            val (subject, subjectType, before) = checked
            val depth = scope.bindings.size
            val hint = expected?.weaken(depth - before)
            val telescope = plan.telescope
            val dependent = if (terminal && !loopTail && enterCase == null && telescope.indexCount == 0) {
                hint?.abstractOccurrences(subject.term)
            } else null
            fun resultFor(case: EffectMatchCase): LymTerm? {
                val added = case.scope.bindings.size - depth
                return dependent?.weaken(added, under = 1)?.instantiateArguments(listOf(case.instance)) ?: hint?.weaken(added)
            }
            val subjectSort = checked.sort
            val fields = fieldValuesNow()
            val regions = plan.cases.map { case ->
                val entered = enterCase?.invoke(case, checked)
                val observations = entered?.observations.orEmpty()
                val shadowed = case.shadowed + entered?.shadowed.orEmpty() + observations.map { it.name }
                elaborateRegion(case.body, entered?.scope ?: case.scope, resultFor(case), functionBody = false,
                    inheritedWriteScope = writeScope, allowsReturn = allowsReturn, loop = loop.takeIf { loopTail },
                    loopDestination = loopDestination,
                    fallthrough = if (case.constructor == naturalCase) LoopTransfer.NATURAL_EXIT else fallthrough,
                    capturedMutable = mutable - shadowed,
                    capturedVersions = versions,
                    normalLocals = if (tailContinuation) (normalLocals + mutable.values).distinct() else mutable.values.toList(),
                    returnLocals = returnLocals, failureLocals = failureLocals, caughtFailure = caughtFailure, entryObservations = observations,
                    capturedFields = fields)
            }
            plan.finish()
            val joined = if (loopTail || dependent != null) null else
                join(hint, regions, span, "when branches have incompatible result types")
            val replySort = joined?.let { payloadSort(it, scope.context, span) } ?: level(1)
            includePayload(replySort)
            val reply = joined?.let { RegionReplyType(it, depth, replySort) }
            val state = selectionState(regions, joined != null)
            val stateLayout = state.takeIf { it.isNotEmpty() }?.let { SirLocalStateLayout(it.map { local -> local.typeAt(scope.bindings.size) }) }
            val next = joined?.let { SirEffectJoin(it, SirNormalEdge(steps.size + 1), stateLayout) }
            val ambientTypes = ambientArgs()
            fun selection(arms: List<CheckedEffectRegion>, join: SirEffectJoin?): CheckedSelectionBody {
                val cases = plan.cases.zip(arms).map { (case, region) ->
                    SirEffectCase(case.constructor, case.scope.bindings.subList(depth, depth + case.fields).map { it.type },
                        SirEffectRegion(region.blocks))
                }
                val end = SirEffectTerminator.Match(subject.operand, subjectType, cases, join, plan.observesSubject,
                    dependentResult = dependent != null)
                return CheckedSelectionBody(end) { resultType, cleanupGuard ->
                    val computation = coreCall(EffectCore.computation, ambientTypes + resultType.type)
                    val atSubject = if (dependent == null) computation.weaken(telescope.indexCount + 1) else
                        computation.abstractOccurrences(subject.term)
                            ?: throw LogicDiagnostic(span, "dependent match needs the selected result at its terminal exit")
                    val result = if (plan.observesSubject) {
                        val equality = CorePrelude.eqType(telescope.domain.weaken(1), subject.term.weaken(1), bound(0), subjectSort)
                        LymTerm.Pi(equality, atSubject.weaken(1))
                    } else atSubject
                    val motive = telescope.motive(result)
                    val proofs = plan.cases.zip(arms).map { (case, region) ->
                        val added = case.scope.bindings.size - depth
                        val output = if (dependent == null) resultType.weaken(added) else {
                            if (resultType !is EffectRegionResult || resultType.type != resultType.normal) {
                                throw LogicDiagnostic(span, "dependent match needs an ordinary terminal result")
                            }
                            EffectRegionResult(checkNotNull(resultFor(case)), workUniverse = encodingUniverse)
                        }
                        case.scope.lambda(region.core(output, cleanupGuard?.weaken(added)), depth)
                    }
                    val selected = plan.emit(motive, proofs, encodingUniverse.succ().succ())
                    if (plan.observesSubject) LymTerm.App(selected, CorePrelude.eqRefl(telescope.domain, subject.term, subjectSort)) else selected
                }
            }
            val selected = selection(regions.map { it.withState(state, replyType = reply) }, next)
            val completeTail: ((CompleteSelectedArm) -> CheckedSelectionBody)? =
                if (tailContinuation && regions.count { it.resultType != null } == 1) { complete ->
                    val completed = plan.cases.zip(regions).map { (case, region) ->
                        complete(region, case.scope.bindings.size - depth)
                    }
                    selection(completed, join = null)
                } else null
            return CheckedControl(selected.end, joined, state, replySort = replySort, completeTail = completeTail) { selected.core(it, null) }
        }

        fun selectCases(
            expression: Expr.When, expected: LymTerm?, loopTail: Boolean = false, allowsReturn: Boolean,
            checked: CheckedMatchSubject = checkedMatchSubject(expression),
            enterCase: ((EffectMatchCase, CheckedMatchSubject) -> RegionMatchArm)? = null,
            naturalCase: LName? = null, terminal: Boolean = false,
            observesSubject: Boolean = expression.observesSubject() || descent?.observes(scope, checked.value.operand.index) == true ||
                (expression.subject as? Expr.Name)?.value in mutable && expression.cases.any { it.body.hasBranchCheck() } ||
                steps.any { it.end is SirEffectTerminator.ReadField && it.observedField?.at(scope.bindings.size) == checked.value.term },
        ): CheckedControl {
            val plan = terms.effectMatch(expression, scope, checked.value.term, checked.type, checked.sort, observesSubject)
            return selectCheckedMatch(plan, expression.span, expected, loopTail, allowsReturn, checked, enterCase, naturalCase, terminal)
        }

        fun selectObservedBoolean(
            condition: CheckedConditionalGuard, span: SourceSpan, before: Int, expected: LymTerm?, loopTail: Boolean,
            allowsReturn: Boolean, positive: EffectRegionBody, negative: EffectRegionBody, naturalExit: Boolean = false,
            observeInitializer: Boolean = true, tailContinuation: Boolean = false,
        ): CheckedControl {
            val bool = CorePrelude.boolType()
            val local = condition.local ?: recordEvaluation(condition.value, bool, span)
            val observation = if (observeInitializer) {
                scope.evaluationObservation(local.operand.index)?.let { CheckedEvaluation(local.operand, it) } ?: observeEvaluation(local)
            } else null
            val subject = observation?.local(scope) ?: local
            val checked = CheckedMatchSubject(subject, bool, before, observation)
            val plan = terms.effectBooleanMatch(span, scope, subject.term, positive, negative)
            return selectCheckedMatch(plan, span, expected, loopTail, allowsReturn, checked,
                enterCase = { case, evaluated ->
                    val at = case.scope
                    val observed = evaluated.observation
                    if (observed == null) RegionMatchArm(at) else {
                        val transitivity: LymTerm = LymTerm.Const(preludeName("lym.core.eqTrans"), listOf(evaluated.sort))
                        val evidence = listOf(bool, observed.initializer(at), observed.local(at).term,
                            LymTerm.Const(case.constructor), observed.equality(at), bound(0)).fold(transitivity, LymTerm::App)
                        RegionMatchArm(at.withFact(evidence))
                    }
                }, naturalCase = CorePrelude.BOOL.child("false").takeIf { naturalExit }, tailContinuation = tailContinuation)
        }

        fun select(
            conditional: Expr.If, expected: LymTerm?, booleanOnly: Boolean = false,
            loopTail: Boolean = false, allowsReturn: Boolean = false,
            onFalse: LoopTransfer = fallthrough, observesGuardContinuation: Boolean = false,
        ): CheckedControl {
            val before = scope.bindings.size
            val evaluated = conditionValue(conditional.condition, booleanOnly)
            val (guard, isDecision, local) = evaluated
            val naturalExit = onFalse == LoopTransfer.NATURAL_EXIT
            val observesGuard = !isDecision && local != null && (descent?.observes(scope, local.operand.index) == true ||
                !booleanOnly && (observesGuardContinuation || conditional.thenBranch.hasBranchCheck() || conditional.elseBranch.hasBranchCheck()))
            if (!isDecision && (naturalExit || observesGuard)) {
                return selectObservedBoolean(evaluated, conditional.condition.span, before, expected, loopTail, allowsReturn,
                    EffectRegionBody.Source(conditional.thenBranch), EffectRegionBody.Source(conditional.elseBranch), naturalExit,
                    observeInitializer = observesGuard, tailContinuation = observesGuardContinuation && !functionBody)
            }
            val branchLoop = loop.takeIf { loopTail }
            val guardDepth = scope.bindings.size
            val hint = expected?.weaken(guardDepth - before)
            val fields = fieldValuesNow()
            val armLocals = if (observesGuardContinuation) (normalLocals + mutable.values).distinct() else mutable.values.toList()
            return checkedSelection(guard, isDecision, conditional.condition.span, hint, loopTail,
                tailContinuation = observesGuardContinuation && !functionBody,
                positiveArm = { arm ->
                    elaborateRegion(EffectRegionBody.Source(conditional.thenBranch), arm, hint?.weaken(arm.bindings.size - guardDepth), functionBody = false,
                        allowsReturn = allowsReturn, loop = branchLoop, loopDestination = loopDestination, fallthrough = fallthrough,
                        capturedMutable = mutable, capturedVersions = versions, inheritedWriteScope = writeScope, normalLocals = armLocals,
                        returnLocals = returnLocals, failureLocals = failureLocals, caughtFailure = caughtFailure, capturedFields = fields)
                }, negativeArm = { arm ->
                    elaborateRegion(EffectRegionBody.Source(conditional.elseBranch), arm, hint?.weaken(arm.bindings.size - guardDepth), functionBody = false,
                        allowsReturn = allowsReturn, loop = branchLoop, loopDestination = loopDestination,
                        fallthrough = onFalse,
                        capturedMutable = mutable, capturedVersions = versions, inheritedWriteScope = writeScope, normalLocals = armLocals,
                        returnLocals = returnLocals, failureLocals = failureLocals, caughtFailure = caughtFailure, capturedFields = fields)
                })
        }

        fun recordExit(end: SirEffectTerminator, core: (EffectRegionOutput) -> LymTerm) {
            if (reachedExit == null) reachedExit = ReachedExit(end, core, scope.bindings.size, steps.size, proofDirectives, bodyEmission,
                caughtFailure?.observed, assignments)
            checkedExits++
        }

        fun contextualType(expected: LymTerm?, span: SourceSpan): LymTerm =
            expected ?: throw LogicUnsolved(span, "an expression that always throws needs a contextual result type")

        fun unreachableReply(type: LymTerm, binding: String? = null): CheckedLocal {
            // Only later source checks use this binder. The recorded prefix ends before it.
            scope = scope.extend(binding, type)
            return reply()
        }

        fun controlValue(
            control: CheckedControl, expected: LymTerm?, span: SourceSpan, depth: Int, binding: String?,
        ): CheckedLocal {
            if (control.replyType != null) return bindControlResult(control, binding)
            val type = contextualType(expected, span).weaken(scope.bindings.size - depth)
            recordExit(control.end, control.core)
            return unreachableReply(type, binding)
        }

        fun raise(payload: CheckedLocal, span: SourceSpan, signedFailure: RuntimeFailureOperand? = null) {
            val actual = checkedException(kernel.infer(scope.context, payload.term), span, signedFailure?.allocation?.owner)
            if (signedFailure != null) {
                check(actual == signedFailure.allocation.nominalType)
                bodyEmission = bodyEmission.copy(runtimeFailureLineages =
                    bodyEmission.runtimeFailureLineages.put(actual.name, signedFailure.lineage))
            }
            recordRaisedException(actual, span, caughtFailure, signedFailure)
            val types = ambientArgs()
            val failure = failureLocals.map(::current)
            val depth = scope.bindings.size
            recordExit(SirEffectTerminator.Raise(payload.operand, failure.map { it.operand })) { resultType ->
                emitFailure(resultType, types, depth, payload.term, failure.map { it.term }, actual, signedFailure)
            }
        }

        fun raise(expression: Expr.Throw) = raise(evaluateOperand(expression.value, null), expression.value.span)

        lateinit var evaluateBlock: (Expr.Block, LymTerm?, String?, Boolean) -> CheckedLocal

        fun evaluated(expression: Expr, expected: LymTerm? = null, binding: String? = null,
                      inFunctionFlow: Boolean = false, statement: Boolean = false): CheckedLocal {
            val before = scope.bindings.size
            terms.grouping.check(expression, scope)
            val conditional = expression.effectConditional()
            val terminalType = expected ?: unit.takeIf { inFunctionFlow }
            val value = when {
                conditional != null -> controlValue(select(conditional, expected, booleanOnly = expression !is Expr.If,
                    allowsReturn = inFunctionFlow && expression is Expr.If),
                    terminalType, expression.span, before, binding)
                expression is Expr.When -> controlValue(selectCases(expression, expected, allowsReturn = inFunctionFlow),
                    terminalType, expression.span, before, binding)
                expression is Expr.Try -> controlValue(handle(expression, expected, allowsReturn = inFunctionFlow),
                    terminalType, expression.span, before, binding)
                expression is Expr.Block -> evaluateBlock(expression, expected, binding, inFunctionFlow)
                expression is Expr.WithContext -> withContextEntries(expression) { depth ->
                    evaluated(expression.body, expected?.weaken(depth), inFunctionFlow = inFunctionFlow)
                }.also { if (binding != null) scope = scope.withAlias(binding, it.term) }
                expression is Expr.Throw -> {
                    val type = contextualType(terminalType, expression.span)
                    raise(expression)
                    unreachableReply(type.weaken(scope.bindings.size - before), binding)
                }
                statement && expression is Expr.Call && expression.gives != null -> {
                    val gives = expression.gives
                    checkShadow(gives.name, gives.span)
                    val actual = atom(expression.copy(gives = null), expected, binding)
                    val returned = actual.pureArgument()
                    scope = terms.bindCallEvidence(scope, gives, binding, returned.term, returned.completedPostcondition)
                    mutable = mutable.remove(gives.name)
                    actual
                }
                else -> atom(expression, expected, binding)
            }
            return if (expected == null) value else
                checkedView(value, expected.weaken(scope.bindings.size - before), expression.span, binding)
        }
        fun evaluatedValue(expression: Expr, expected: LymTerm?, binding: String? = null): CheckedLocal =
            inStandaloneValueBlock(expression) { evaluated(expression, expected, binding) }

        fun localInitializer(expression: Expr, annotation: LymTerm?, binding: String? = null): CheckedLocal {
            val type = annotation ?: terms.localLiteralType(expression, scope, callEvaluation.declaredResult)
            return inStandaloneValueBlock(expression) { evaluated(expression, type, binding, statement = binding != null) }
        }

        evaluateOperand = { expression, expected -> evaluatedValue(expression, expected) }

        fun finishRegion(
            prefix: List<EffectStep>, scopeDepth: Int, end: SirEffectTerminator, actual: LymTerm?,
            reachedAssignments: Set<MutableLocal> = assignments,
            regionStart: Int = incoming.bindings.size,
            directives: Map<Int, List<SirEffectProofDirective>> = proofDirectives,
            terminal: (EffectRegionOutput, LymTerm?) -> LymTerm,
        ): CheckedEffectRegion {
            val blocks = prefix.mapIndexed { index, step ->
                SirEffectBlock(prefix.getOrNull(index - 1)?.replyType, step.end, directives[index].orEmpty())
            } + SirEffectBlock(prefix.lastOrNull()?.replyType, end, directives[prefix.size].orEmpty())
            val depth = scopeDepth - regionStart
            return CheckedEffectRegion(actual, scopeDepth, blocks, assignments = reachedAssignments, emitCore = { resultType, cleanupGuard ->
                prefix.foldRight(terminal(resultType.weaken(depth), cleanupGuard?.weaken(depth))) { step, continuation ->
                    val system = step.ambientTypes.first() as LymTerm.BVar
                    val stepDepth = system.index + 1
                    val codomain = resultType.weaken(stepDepth - regionStart)
                    val (action, regionReply) = when (val core = step.emit()) {
                        is EffectStepCore.Action -> core
                        is EffectStepCore.WithContinuation -> return@foldRight core.emit(codomain.type, continuation)
                    }
                    val local = step.continueWith?.invoke(continuation)
                        ?: LymTerm.Lam(checkNotNull(step.replyType), continuation)
                    fun continueSuccess(reply: EffectRegionResult): LymTerm.Lam {
                        val outward = reply.outward ?: return local
                        val output = codomain.weaken(1)
                        val types = step.ambientTypes.map { it.weaken(1) } + output.type
                        val transferred = coreCall(EffectCore.done, types.map { it.weaken(1) } + output.weaken(1).transfer(bound(0)))
                        return LymTerm.Lam(reply.type, EffectRegionResult.elimination(reply.weaken(1), coreCall(EffectCore.computation, types),
                            local.weaken(1) as LymTerm.Lam, LymTerm.Lam(outward.weaken(1), transferred), bound(0)))
                    }
                    fun continueNonLoop(reply: EffectRegionResult): LymTerm.Lam {
                        val success = continueSuccess(reply.successful)
                        val exceptional = reply.exceptional ?: return success
                        val types = step.ambientTypes.map { it.weaken(1) } + codomain.type.weaken(1)
                        val failed = coreCall(EffectCore.done, types.map { it.weaken(1) } + codomain.weaken(2).failure(bound(0)))
                        return LymTerm.Lam(reply.type, reply.weaken(1).selectFailure(coreCall(EffectCore.computation, types),
                            success.weaken(1) as LymTerm.Lam, LymTerm.Lam(exceptional.weaken(1), failed), bound(0)))
                    }
                    fun continueLoopTransfer(reply: EffectRegionResult, proceed: LymTerm.Lam, direction: LoopTransfer): LymTerm.Lam {
                        val back = direction == LoopTransfer.BACK
                        val packet = (if (back) reply.loopBack else reply.loopExit) ?: return proceed
                        val ambient = step.ambientTypes.map { it.weaken(1) }
                        val motive = coreCall(EffectCore.computation, ambient + codomain.type.weaken(1))
                        val output = codomain.weaken(2)
                        val payload = if (back) output.continueLoop(bound(0)) else output.leaveLoop(bound(0))
                        val transferred = coreCall(EffectCore.done, ambient.map { it.weaken(1) } + output.type + payload)
                        val scope = reply.weaken(1)
                        val normal = proceed.weaken(1) as LymTerm.Lam
                        val edge = LymTerm.Lam(packet.weaken(1), transferred)
                        val resumed = if (back) scope.selectLoopBack(motive, normal, edge, bound(0))
                            else scope.selectLoopExit(motive, normal, edge, bound(0))
                        return LymTerm.Lam(reply.type, resumed)
                    }
                    val successor = regionReply?.let { reply ->
                        val proceed = continueNonLoop(reply.withoutLoop)
                        val leaving = continueLoopTransfer(reply.withoutLoopBack, proceed, LoopTransfer.EXIT)
                        continueLoopTransfer(reply, leaving, LoopTransfer.BACK)
                    } ?: local
                    val adapted = when (val end = step.end) {
                        is SirEffectTerminator.Invoke -> bodyEmission.calls[end.instance]?.signature?.outcomeCarrier(workerCarrier())
                        is SirEffectTerminator.InvokeBound -> bodyEmission.factories[end.target]?.method?.outcomeCarrier
                        else -> null
                    }
                    if (step.failure != null || adapted != null) {
                        val (systemType, error) = step.ambientTypes
                        val payloadType = adapted ?: error
                        val reply = checkNotNull(step.replyType)
                        val pending = EffectCleanupOperands.exitType(payloadType, reply, encodingUniverse)
                        val resumed = coreCall(EffectCore.computation, step.ambientTypes.map { it.weaken(1) } + codomain.type.weaken(1))
                        val failed = emitFailure(codomain.weaken(2), step.ambientTypes.map { it.weaken(2) }, stepDepth + 2, bound(0),
                            step.failure?.state.orEmpty().map { it.term.weaken(2) }, adapted ?: step.failure?.type)
                        val next = LymTerm.Lam(pending, EffectCleanupOperands.selectExit(payloadType.weaken(1), reply.weaken(1), resumed,
                            successor.weaken(1) as LymTerm.Lam, LymTerm.Lam(payloadType.weaken(1), failed), bound(0), encodingUniverse))
                        val captured = if (adapted == null) coreCall(EffectCleanupOperands.captureCall, listOf(systemType, error, reply, action))
                            else action
                        return@foldRight coreCall(EffectCore.bind, step.ambientTypes + pending + codomain.type + captured + next)
                    }
                    val constructor = when (step.end) {
                        is SirEffectTerminator.Conditional, is SirEffectTerminator.Match,
                        is SirEffectTerminator.Handle, is SirEffectTerminator.Invocation,
                        is SirEffectTerminator.CallbackBinding, is SirEffectTerminator.InvokeCallback,
                        is SirEffectTerminator.Evaluate, is SirEffectTerminator.Loop,
                        is SirEffectTerminator.Cleanup -> EffectCore.bind
                        is SirEffectTerminator.BindMethod -> if (step.end.virtual == null) EffectCore.bind else EffectCore.perform
                        else -> EffectCore.perform
                    }
                    coreCall(constructor, step.ambientTypes + successor.domain + codomain.type + action + successor)
                }
            })
        }

        fun finishExit(exit: ReachedExit): CheckedEffectRegion {
            bodyEmission = exit.bodyEmission
            caughtFailure?.observed = exit.failure
            return finishRegion(steps.take(exit.steps), exit.depth, exit.end, null, exit.assignments,
                directives = exit.proofDirectives) { output, _ -> exit.core(output) }
        }

        fun guardedArm(arm: LogicScope, build: () -> CheckedLocal?): CheckedEffectRegion {
            // The authored arguments are already in the outer scope. Only the guard continuation needs new blocks.
            val outerScope = scope
            val outerSteps = steps
            val outerProofDirectives = proofDirectives
            val outerExit = reachedExit
            val outerCheckedExits = checkedExits
            scope = arm
            steps = persistentListOf()
            proofDirectives = persistentHashMapOf()
            reachedExit = null
            return try {
                val value = build()
                val exit = reachedExit
                val start = arm.bindings.size
                if (exit != null) {
                    finishRegion(steps.take(exit.steps), exit.depth, exit.end, null, exit.assignments,
                        regionStart = start, directives = exit.proofDirectives) { output, _ -> exit.core(output) }
                } else {
                    val successful = checkNotNull(value)
                    val type = kernel.infer(scope.context, successful.term)
                    val ambient = ambientArgs()
                    finishRegion(steps.toList(), scope.bindings.size, SirEffectTerminator.Return(successful.operand), type,
                        regionStart = start) { output, _ ->
                        coreCall(EffectCore.done, ambient + output.type + output.normal(successful.term))
                    }
                }
            } finally {
                scope = outerScope
                steps = outerSteps
                proofDirectives = outerProofDirectives
                reachedExit = outerExit
                checkedExits = outerCheckedExits
            }
        }

        guardCall = { guard, success ->
            val failure = runtimeFailure(LName(guard.failure.owner))
                ?: throw LogicDiagnostic(guard.span, "runtime precondition needs its checked failure constructor")
            val allocation = failure.allocation
            val argumentDepth = scope.bindings.size
            val control = checkedSelection(guard.decision, decision = true, guard.span, expected = null,
                runtimeGuard = guard.site,
                positiveArm = { arm ->
                    guardedArm(arm) {
                        val value = success(bound(0))
                        val type = kernel.infer(scope.context, value.term)
                        includePayload(payloadSort(type, scope.context, guard.span))
                        val local = value.sir as? SirValue.Local
                        if (local != null && value.term is LymTerm.BVar) CheckedLocal(local, value.term)
                        else recordEvaluation(value, type, guard.span)
                    }
                }, negativeArm = { arm ->
                    guardedArm(arm) {
                        val evaluated = guard.failure.arguments.mapIndexed { index, argument ->
                            when (argument) {
                                is RuntimeRequirementArgument.Parameter -> guard.actuals[argument.position] to argumentDepth
                                is RuntimeRequirementArgument.Literal -> {
                                    val value = checkNotNull(runtimeRequirementLiteral(argument.term, kernel.environment))
                                    PureValue(value, argument.term) to scope.bindings.size
                                }
                                is RuntimeRequirementArgument.SourceText -> {
                                    val literal = Expr.StringLiteral(argument.value, guard.span)
                                    val value = terms.programValue(literal, scope, allocation.argumentTypes[index],
                                        EffectCore.ambientBinders, callEvaluation = callEvaluation)
                                    val operand = if (value.sir is SirValue.Text) value else callEvaluation.retain(value, guard.span)
                                    operand to scope.bindings.size
                                }
                            }
                        }
                        val arguments = evaluated.map { (value, depth) ->
                            val local = value.sir as? SirValue.Local
                            if (local == null) value.weakenOperand(scope.bindings.size - depth)
                            else PureValue(local, bound(scope.bindings.lastIndex - local.index))
                        }
                        raise(allocateChecked(allocation, arguments, binding = null), guard.span, signedFailure = failure)
                        null
                    }
                })
            bindControlResult(control).value()
        }

        fun complete(
            end: SirEffectTerminator, actual: LymTerm?, terminal: (EffectRegionOutput) -> LymTerm,
        ): CheckedEffectRegion =
            reachedExit?.let(::finishExit) ?: finishRegion(steps.toList(), scope.bindings.size, end, actual) { output, _ -> terminal(output) }

        fun proveLoopExit(
            conclusion: CheckedLoopExits, at: LogicScope, packet: LymTerm, observed: List<CheckedLocal>, natural: Boolean = false,
        ): LymTerm? {
            val refinement = conclusion.refinementAt(at.bindings.size)
            return proveOnEdge(at, packet, observed, { refinement.weaken(1).goal(it) }) { value ->
                val frame = at.ghostLoop
                if (frame == null) conclusion.prove(terms, at, value, natural) else {
                    val opened = frame.open(at)
                    val proof = conclusion.prove(terms, opened, value.weaken(frame.width), natural) ?: return@proveOnEdge null
                    frame.close(opened, refinement.goal(value), proof)
                }
            }
        }

        fun proveLoopBack(
            loop: LoopState, back: EffectLoopBack, at: LogicScope, value: LymTerm, observed: List<CheckedLocal>,
            missing: (LoopBackProof) -> Nothing,
        ): LymTerm {
            var failure = LoopBackProof.INVARIANT
            // The rank can depend on the invariant witness. Prove and transport the dependent pair together.
            val frame = at.ghostLoop
            val opened = frame?.open(at) ?: at
            val width = frame?.width ?: 0
            val checked = back.weaken(width)
            return proveOnEdge(at, value, observed, { back.weaken(1).goal(it) }) { actual ->
                val packet = actual.weaken(width)
                val preserved = loop.invariant?.let {
                    failure = LoopBackProof.INVARIANT
                    it.proofs.prove(terms, opened, packet) ?: return@proveOnEdge null
                }
                val decreased = checked.decrease?.let {
                    failure = LoopBackProof.DECREASE
                    terms.assumption(opened, checked.decreaseGoal(packet, preserved)) ?: return@proveOnEdge null
                }
                val proof = checked.proof(packet, preserved, decreased) ?: return@proveOnEdge null
                frame?.close(opened, back.goal(actual), proof) ?: proof
            } ?: missing(failure)
        }

        fun yieldNormal(value: PureValue, type: LymTerm, end: SirEffectTerminator): CheckedEffectRegion {
            reachedExit?.let { return finishExit(it) }
            if (functionBody) proveReturn(value)
            val locals = normalLocals.associateWith(::current)
            val normalVersions = locals.mapValues { it.value.operand.index }
            val prefix = steps.toList()
            val depth = scope.bindings.size
            val completionScope = scope
            val ambient = ambientArgs()
            fun emit(state: List<MutableLocal>, back: EffectCleanupBack?, exit: EffectCleanupExit?,
                     replyType: RegionReplyType?): CheckedEffectRegion {
                val captures = state.map(locals::getValue)
                val payload = if (captures.isEmpty()) value.term else {
                    val reply = replyType?.let { it.type.weaken(depth - it.scope) } ?: type
                    EffectCallOperands.pack(listOf(reply) + state.map { it.typeAt(depth) }, listOf(value.term) + captures.map { it.term },
                        listOf(replyType?.sort ?: level(1)) + List(state.size) { level(1) })
                }
                val certificate = back?.weaken(depth - incoming.bindings.size)
                val exitCertificate = exit?.weaken(depth - incoming.bindings.size)
                val backProof = certificate?.let {
                    val loop = checkNotNull(loopDestination).iteration
                    val actual = it.projected(payload, ::accessor)
                    val observed = loop.variables.map(locals::getValue)
                    proveLoopBack(loop, it.back, completionScope, actual, observed) { missing ->
                        val kind = if (missing == LoopBackProof.INVARIANT) "an invariant" else "a decrease"
                        throw LogicDiagnostic(regionBody.span, "continue after cleanup needs $kind proof for the completed locals " +
                            "that holds for every pending exit reaching this normal completion")
                    }
                }
                val proof = if (exitCertificate == null) backProof else {
                    val conclusion = checkNotNull(loopDestination?.iteration?.conclusion)
                    val actual = exitCertificate.projected(payload, ::accessor)
                    val evidence = proveLoopExit(conclusion, completionScope, actual, captures)
                        ?: throw LogicDiagnostic(regionBody.span, "break after cleanup needs evidence for the actual #exits state")
                    exitCertificate.combine(payload, backProof, evidence, ::accessor)
                }
                val completed = if (captures.isEmpty() && proof == null) end else
                    SirEffectTerminator.Return(value.sir, captures.map { it.operand }, proof?.let { SirValue.Proof(it) })
                return finishRegion(prefix, depth, completed, type) { target, cleanupGuard ->
                    val packet = when {
                        exitCertificate != null -> exitCertificate.intro(checkNotNull(cleanupGuard),
                            payload, checkNotNull(proof), ::accessor)
                        certificate != null -> certificate.intro(payload, checkNotNull(proof), ::accessor)
                        else -> payload
                    }
                    coreCall(EffectCore.done, ambient + target.type + target.normal(packet))
                }.copy(normalLocals = normalVersions)
            }
            return emit(emptyList(), null, null, null).copy(carry = ::emit)
        }

        fun transfer(direction: LoopTransfer, span: SourceSpan): CheckedEffectRegion {
            val destination = loopDestination ?: throw LogicDiagnostic(span, "loop transfer needs an enclosing loop")
            reachedExit?.let { return finishExit(it) }
            val retained = destination.locals.map(::current)
            val values = retained.map { it.operand }
            val packed = EffectCallOperands.pack(destination.typesAt(scope.bindings.size), retained.map { it.term })
            val types = ambientArgs()
            if (direction != LoopTransfer.BACK) {
                val conclusion = destination.iteration.conclusion.takeUnless { destination.crossesCleanup }
                val proof = conclusion?.let {
                    proveLoopExit(it, scope, packed, retained, natural = direction == LoopTransfer.NATURAL_EXIT)
                        ?: throw LogicDiagnostic(span,
                            "${if (direction == LoopTransfer.EXIT) "break" else "natural loop completion"} needs evidence for the actual #exits state")
                }
                val output = conclusion?.refinementAt(scope.bindings.size)?.pack(packed, checkNotNull(proof)) ?: packed
                return complete(SirEffectTerminator.LoopExit(values, proof?.let { SirValue.Proof(it) }), null) { target ->
                    coreCall(EffectCore.done, types + target.type + target.leaveLoop(output))
                }
            }
            if (destination.crossesCleanup) {
                return complete(SirEffectTerminator.PendingLoopBack(values), null) { target ->
                    coreCall(EffectCore.done, types + target.type + target.continueLoop(packed))
                }
            }
            val active = destination.iteration
            val depth = scope.bindings.size
            val progress = proveLoopProgress(active, span, retained::get)
            val back = active.back(depth)
            if (!back.requiresProof) {
                return complete(SirEffectTerminator.LoopBack(values, progress = progress), null) { target ->
                    coreCall(EffectCore.done, types + target.type + target.continueLoop(packed))
                }
            }
            val proof = proveLoopBack(active, back, scope, packed, retained) { missing ->
                val property = if (missing == LoopBackProof.INVARIANT) "satisfies the invariant" else "decreases"
                throw LogicDiagnostic(span, "loop back edge needs evidence that its actual state $property")
            }
            return complete(SirEffectTerminator.LoopBack(values, SirValue.Proof(proof), progress), null) { target ->
                val step = back.atUniverse(encodingUniverse).pack(packed, proof)
                coreCall(EffectCore.done, types + target.type + target.continueLoop(step))
            }
        }

        fun checkedCaptures(
            scope: LogicScope, read: Collection<Int>, target: CaptureScope = CaptureScope.DATA,
            reject: ((String) -> Nothing)? = null,
        ): List<SirLoopCapture>? {
            val retainAmbient = target == CaptureScope.WORKER
            val first = if (retainAmbient) typePrefixDepth else EffectCore.ambientBinders
            val ambientSlots = if (retainAmbient) (0 until first).toList() else emptyList()
            val captures = read.filterTo(mutableSetOf()) { it >= first }
            for (slot in scope.bindings.lastIndex downTo first) {
                if (slot !in captures) continue
                val type = scope.bindings[slot].type
                val reads = if (type.maxLooseBVarIndex < 0) emptyList() else
                    (0 until slot).filter { type.usesOuterBinder(slot - 1 - it) }
                if (type.maxLooseBVarIndex >= slot || !retainAmbient && reads.any { it < EffectCore.ambientBinders }) {
                    return reject?.invoke("this loop capture type needs a local outside its argument scope")
                }
                captures.addAll(reads.filter { it >= first })
            }
            val ordered = captures.sorted()
            var captureScope = if (retainAmbient) typePrefix.context else CoreContext.empty
            return ordered.mapIndexed { position, slot ->
                val type = scope.bindings[slot].type
                val domain = if (type.maxLooseBVarIndex < 0) type else {
                    val retained = ambientSlots + ordered.take(position)
                    val earlier = retained.mapIndexed { index, original -> original to bound(retained.lastIndex - index) }.toMap()
                    type.instantiateArguments(List(slot) { earlier[it] ?: unitValue })
                }
                // A measured predicate specializes its fixed inputs in the enclosing scope.
                // Only its proof, never the fixed inputs, travels with the loop state.
                val measured = target == CaptureScope.MEASURED_INVARIANT
                val sort = if (domain.maxUniverseParameterId < 0) fixedSort(domain, captureScope) else null
                val fixedParameter = measured && slot in sourceTypeSlots
                if (!fixedParameter && (!(sort == 1 || measured && sort == 0) || kernel.whnf(captureScope, domain) is LymTerm.Sort)) {
                    return reject?.invoke(if (measured) "a measured invariant needs a Type 0 value or proof"
                        else "a loop capture needs a Type 0 data value")
                }
                captureScope = captureScope.extend(null, domain)
                SirLoopCapture(SirValue.Local(slot), domain)
            }
        }

        fun loopCaptures(
            scope: LogicScope, read: Collection<Int>, span: SourceSpan, target: CaptureScope = CaptureScope.DATA,
        ): List<SirLoopCapture> =
            checkNotNull(checkedCaptures(scope, read, target) { throw LogicDiagnostic(span, it) })

        fun rememberInitializer(name: String, local: CheckedLocal, observe: Boolean = false) {
            val definition = local.definition ?: return
            val slot = local.operand.index
            if (scope.programLocalDefinition(slot) == null) {
                val evaluation = steps.lastOrNull()?.end as? SirEffectTerminator.Evaluate ?: return
                if (slot != scope.bindings.lastIndex) return
                when (evaluation.value) {
                    is SirValue.Natural, is SirValue.Text -> if (!observe) return
                    is SirValue.Projection, is SirValue.StableField, is SirValue.Constructor,
                    is SirValue.Apply, is SirValue.Call, is SirValue.Lambda -> Unit
                    else -> return
                }
                val dependencies = listOf(definition.initializer, evaluation.result)
                if (dependencies.any { it.maxLooseBVarIndex >= slot - EffectCore.ambientBinders || it.maxUniverseParameterId >= 0 }) return
                // A local initializer may use erased evidence, e.g. the bound of an Index.
                // Keep the proof in the checked term, but do not require a Type 0 slot for it.
                // The result type and any actual loop captures still undergo the full check.
                val read = (EffectCore.ambientBinders until slot).filter { position ->
                    val index = slot - 1 - position
                    if (evaluation.result.usesOuterBinder(index)) return@filter true
                    if (!definition.initializer.usesOuterBinder(index)) return@filter false
                    val domain = scope.bindings[position].type.weaken(scope.bindings.size - position)
                    kernel.whnf(scope.context, kernel.infer(scope.context, domain)) != prop()
                }
                if (checkedCaptures(scope, read, CaptureScope.WORKER) == null) return
                // A loop packet contains the actual slot. Keep its equality to the initializer
                // so entry proofs can be transported without replacing a runtime operand.
                if (observe && dataUniverse(evaluation.result.weaken(1), scope.context) == 0) observeEvaluation(local)
            }
            scope = scope.withProgramLocalAlias(name, slot, definition)
        }

        fun emitLoop(
            loopBody: LoopIteration, decreases: DecreaseClause?, inFunctionFlow: Boolean,
            invariants: (LogicScope) -> LoopClauseSet = { LoopClauseSet(emptyList()) }, exitClauses: List<Exits> = emptyList(),
            controlled: List<MutableLocal> = emptyList(),
            accessibility: LoopAccessibility? = null,
            witnesses: List<GhostVariable> = emptyList(),
            position: String? = null,
        ): LoopExitEvidence? {
            val iterationBody = loopBody.expression
            val variables = mutable.values.filter { !it.loopControlled || it in controlled }
            val depth = scope.bindings.size
            val types = variables.map { it.typeAt(depth) }
            val initial = variables.map(::current)
            val finite = accessibility?.let {
                val slot = variables.indexOf(it.cursor)
                check(slot >= 0) { "a finite loop must carry its cursor" }
                SirLoopAccessibility(slot, it.relation, it.initial)
            }
            val header = variables.fold(scope) { current, variable -> current.extend(variable.name, variable.typeAt(current.bindings.size)) }
            val carried = if (position == null) header else
                header.withAlias(position, checkNotNull(header.local(controlled.single().name)))
            val packet = EffectCallOperands.argumentType(types)
            val initialValues = initial.map { it.term }
            val rawInitial = EffectCallOperands.pack(types, initialValues)
            val logical = witnesses.bindWitnesses(carried)
            val checkedInvariants = invariants(logical)
            val authored = checkedInvariants.values
            // The heap predicate is checked at the actual carried state.
            // Witnesses live only inside the local existential, between the
            // carried values and the telescope of heap observations.
            val heap = checkedInvariants.heap?.let { predicate ->
                val body = predicate.proposition.withoutBinders(witnesses.size, under = predicate.inputs.size)
                if (body == null || predicate.inputs.filterIsInstance<SirProofHeapInput.Reached>().any {
                        it.observation.receiver.index >= carried.bindings.size
                    }) {
                    throw LogicDiagnostic(iterationBody.span, "a heap invariant cannot depend on a changing ghost witness")
                }
                predicate.copy(proposition = body)
            }
            val ghostClaims = if (witnesses.isEmpty()) null else {
                if (authored.isEmpty() || scope.ghostLoop != null) {
                    throw LogicDiagnostic(iterationBody.span, "a ghost loop update needs a local invariant over its witnesses")
                }
                GhostLoopClaims(witnesses, authored.first().span, carried, authored.map { it.proposition }, depth,
                    { body -> packetLambda(types, body) })
            }
            // Heap preservation uses the measured computation. With a
            // separate local history, its measure must still be a function
            // of the loop packet, independent of the hidden witnesses.
            val witnessedRank = ghostClaims != null && heap == null
            val clauses = if (ghostClaims == null) authored else listOf(LoopInvariantClause(ghostClaims.span, ghostClaims.proposition))
            val invariant = clauses.takeIf { it.isNotEmpty() }?.let { clauses ->
                for (clause in clauses) {
                    val proposition = clause.proposition
                    if (proposition.maxLooseBVarIndex >= carried.bindings.size ||
                        (0 until EffectCore.ambientBinders).any { proposition.usesOuterBinder(carried.bindings.lastIndex - it) }) {
                        throw LogicDiagnostic(clause.span, "the loop invariant needs a predicate on ordinary local values")
                    }
                }
                val reads = (EffectCore.ambientBinders until depth).filter { slot ->
                    clauses.any { it.proposition.usesOuterBinder(carried.bindings.lastIndex - slot) } ||
                        types.any { it.usesOuterBinder(depth - 1 - slot) }
                }
                val target = if (decreases == null || witnessedRank) CaptureScope.DATA else CaptureScope.MEASURED_INVARIANT
                val captures = loopCaptures(scope, reads, clauses.first().span, target)
                val frozenBinders = captures.mapIndexed { index, capture ->
                    capture.local.index to bound(captures.lastIndex + types.size - index)
                }.toMap()
                val carriedBinders = types.indices.reversed().map(::bound)
                val values = List(depth) { frozenBinders[it] ?: unitValue } + carriedBinders
                // Fixed inputs stay in the lexical scope. Only the carried state varies
                // between the entry, the loop header and each back edge.
                val fields = EffectCallOperands.unpack(types.map { it.weaken(1) }, bound(0), ::accessor)
                val invariants = CheckedLoopInvariants(clauses, depth, ghostClaims) { body ->
                    LymTerm.Lam(packet, body.instantiateArguments(fields, addedBinders = 1))
                }
                val proof = checkNotNull(proveOnEdge(scope, rawInitial, initial,
                    { body -> LymTerm.App(invariants.predicate.weaken(1), body) }, initial = true) { packet ->
                    invariants.prove(terms, scope, packet, initial = true)
                })
                kernel.checkTerm(scope.context, proof, LymTerm.App(invariants.predicate, rawInitial))
                val proposition = invariants.proposition.instantiateArguments(values)
                LoopInvariantState(SirLoopRefinement(proposition, SirValue.Proof(proof), captures), invariants)
            }
            val refinement = invariant?.refinement
            val lexicalRefinement = invariant?.let { EffectValueRefinement(packet, it.proofs.predicate) }
            val conclusion = exitClauses.takeIf { it.isNotEmpty() }?.let { clauses ->
                val checked = clauses.map { clause -> clause to terms.proposition(clause.expr, logical) }
                val exitGhosts = ghostClaims?.let {
                    GhostLoopClaims(witnesses, clauses.first().span, carried, checked.map { it.second }, depth,
                        { body -> packetLambda(types, body) }, clauses)
                }
                CheckedLoopExits(checked, packet, depth, exitGhosts) { packetLambda(types, it) }
            }
            val exitRefinement = conclusion?.refinementAt(depth)
            val carriedVersions = variables.withIndex().associate { (index, variable) -> variable to depth + index }
            val iterationScope = if (refinement == null) carried else {
                val values = types.indices.reversed().map(::bound)
                val raw = EffectCallOperands.pack(types.map { it.weaken(types.size) }, values)
                val domain = checkNotNull(lexicalRefinement).weaken(types.size).goal(raw)
                checkNotNull(invariant).proofs.expose(carried.extend(null, domain, isGhost = true), raw.weaken(1), bound(0))
            }
            fun bindMeasuredHeader(body: LymTerm): LymTerm.Lam {
                if (lexicalRefinement == null) return packetLambda(types, body)
                val property = iterationScope.bindings.last().type
                val telescope = types.foldRightIndexed(LymTerm.Lam(property, body) as LymTerm) { slot, type, tail ->
                    LymTerm.Lam(type.weaken(slot), tail)
                }
                return LymTerm.Lam(lexicalRefinement.type,
                    lexicalRefinement.projections(types, ::accessor).fold(telescope.weaken(1), LymTerm::App))
            }
            val rank = if (!witnessedRank || decreases == null) null else
                GhostLoopRank(ghostClaims, packet, depth, carried, logical, authored.map { it.proposition }, decreases,
                    terms, kernel.typeQueries()) { body -> packetLambda(types, body) }
            val access = if (rank == null) finite else {
                val claims = checkNotNull(ghostClaims)
                val holds = proveOnEdge(scope, rawInitial, initial, { claims.initialGoal(scope, it) }, initial = true) { state ->
                    claims.holds(terms, scope, state)
                } ?: throw LogicDiagnostic(claims.span, "loop entry needs the initial rank witness")
                rank.initial(scope, rawInitial, holds)
            }
            val measure = decreases?.takeIf { rank == null }?.let { decrease ->
                val nat = LymTerm.Const(CorePrelude.NAT)
                terms.expr(decrease.expr, iterationScope, nat).also { kernel.checkTerm(iterationScope.context, it, nat) }
            }
            val measureFunction = measure?.let(::bindMeasuredHeader)
            val state = LoopState(variables, packet, measureFunction, depth, invariant, conclusion, access, lexicalRefinement, rank)
            val region = elaborateRegion(EffectRegionBody.Source(iterationBody), iterationScope, null, functionBody = false, allowsReturn = inFunctionFlow, loop = state,
                // Keep carrying an outer variable hidden by the progress binder, but
                // do not let assignment or a cleanup rebind its name in the body.
                capturedMutable = if (position == null) mutable else mutable.remove(position),
                capturedVersions = versions + carriedVersions, inheritedWriteScope = writeScope,
                returnLocals = returnLocals, failureLocals = failureLocals, caughtFailure = caughtFailure,
                matchEntry = (loopBody as? LoopIteration.Match)?.entry,
                negativeFallthrough = if (loopBody is LoopIteration.Conditional) LoopTransfer.NATURAL_EXIT else LoopTransfer.BACK)
            assignments = assignments + region.assignments
            val ambientTypes = ambientArgs()
            val exits = effectRegionExitsAtCalls(region.blocks, ::callMayEscape)
            val returned = if (exits.returns) returnPacketAt(depth) else null
            fun exit(error: LymTerm) = EffectRegionResult(exitRefinement?.type ?: packet, returned,
                failureType(depth, error, exits.mayEscape), workUniverse = encodingUniverse)
            fun iteration(flow: EffectRegionResult): LymTerm =
                region.core(EffectIterationResult(state.backType(iterationScope.bindings.size, encodingUniverse),
                    flow.weaken(iterationScope.bindings.size - depth)))
            val control: SirLoopControl
            val emit: () -> EffectStepCore
            if (measure != null) {
                control = SirLoopControl.Measured(measure, refinement)
                val initialPacket = lexicalRefinement?.pack(rawInitial, checkNotNull(refinement).initial.term) ?: rawInitial
                val measured = checkNotNull(measureFunction)
                emit = {
                    val flow = exit(ambientTypes[1])
                    val step = bindMeasuredHeader(iteration(flow))
                    EffectStepCore.Action(coreCall(EffectLoopOperands.measuredComputation,
                        ambientTypes + (lexicalRefinement?.type ?: packet) + flow.type + measured + step + initialPacket), flow)
                }
            } else {
                control = SirLoopControl.Partial(bodyEmission.loops.size, refinement, accessibility = access)
                val slot = bodyEmission.slots
                val entryScope = scope
                val encoded = EncodedPartialLoop(slot, depth) {
                    val flow = exit(ambientTypes[1])
                    val workerIteration = iteration(flow)
                    val actionType = if (flow.exceptional == null) flow.type else
                        exit(caughtFailure?.type ?: checkNotNull(workerCarrier())).type
                    if (actionType.maxLooseBVarIndex >= depth ||
                        (0 until EffectCore.ambientBinders).any { actionType.usesOuterBinder(depth - 1 - it) }) {
                        throw LogicDiagnostic(iterationBody.span, "an outlined loop result needs a type on its fixed local values")
                    }
                    val reads = (EffectCore.ambientBinders until depth).filter { slot ->
                        workerIteration.usesOuterBinder(iterationScope.bindings.lastIndex - slot) ||
                            actionType.usesOuterBinder(depth - 1 - slot) || types.any { it.usesOuterBinder(depth - 1 - slot) }
                    }
                    val captures = loopCaptures(entryScope, reads + refinement?.frozen.orEmpty().map { it.local.index },
                        iterationBody.span, CaptureScope.WORKER)
                    val captureBinders = captures.mapIndexed { index, capture ->
                        capture.local.index to bound(captures.lastIndex - index)
                    }.toMap()
                    // A worker is already abstracted over the caller's type parameters.
                    // Keep them in that prefix, outside the per-iteration data packet.
                    val fixed = List(depth) { slot ->
                        if (slot in sourceTypeSlots) bound(captures.size + typePrefixDepth - 1 - slot)
                        else captureBinders[slot] ?: unitValue
                    }
                    val actionTemplate = actionType.instantiateArguments(fixed)
                    val stateTemplates = types.map { it.instantiateArguments(fixed) }
                    val captureScope = captures.fold(typePrefix.context) { current, capture -> current.extend(null, capture.type) }
                    if (actionTemplate.maxLooseBVarIndex >= captures.size + typeCount ||
                        !payloadSort(actionTemplate, captureScope, iterationBody.span).leq(encodingUniverse.succ())) {
                        throw LogicDiagnostic(iterationBody.span, "outlined loop result does not fit the computation universe")
                    }
                    val signature = SirPartialLoopSignature(captures.map(SirLoopCapture::local),
                        captures.map(SirLoopCapture::type), actionTemplate)
                    PartialLoopCore(workerIteration, flow, signature,
                        signature.operands(stateTemplates, refinement, ::accessor, loopAmbient(entryScope)))
                }
                bodyEmission = bodyEmission.copy(loops = bodyEmission.loops.add(encoded), slots = bodyEmission.slots + 1)
                emit = {
                    val (_, flow, signature, operands) = encoded.core
                    val captured = signature.captures.map { bound(depth - 1 - (it as SirValue.Local).index) }
                    val initialState = operands.stateRefinement(captured)?.pack(rawInitial, checkNotNull(refinement).initial.term) ?: rawInitial
                    EffectStepCore.Action(coreCall(EffectCore.invoke, ambientTypes + operands.argumentType + operands.resultFamily +
                        bound(depth + slot) + operands.pack(captured, initialState)), flow)
                }
            }
            val end = SirEffectTerminator.Loop(types, initial.map { it.operand }, control,
                SirEffectRegion(region.blocks), SirNormalEdge(steps.size + 1), exitRefinement?.predicate,
                heapInvariant = heap)
            val exitPacket = conclusion?.let {
                EffectCallOperands.pack(types.map { it.weaken(types.size) }, state.originalValues(carried.bindings.size))
            }
            val domain = exitPacket?.let { checkNotNull(conclusion).refinementAt(carried.bindings.size).goal(it) }
            steps += EffectStep(end, null, ambientTypes, emit, { tail ->
                if (exitRefinement == null) packetLambda(types, tail) else {
                    val telescope = types.foldRightIndexed(LymTerm.Lam(checkNotNull(domain), tail) as LymTerm) { slot, type, body ->
                        LymTerm.Lam(type.weaken(slot), body)
                    }
                    LymTerm.Lam(exitRefinement.type, exitRefinement.projections(types, ::accessor).fold(telescope.weaken(1), LymTerm::App))
                }
            })
            scope = if (domain == null) carried else carried.extend(null, domain, isGhost = true)
            if (conclusion == null) for (variable in witnesses) {
                scope = scope.deferWitness(variable.name, variable, iterationBody.span)
            }
            for ((variable, slot) in carriedVersions) {
                update(variable, CheckedLocal(SirValue.Local(slot), bound(scope.bindings.lastIndex - slot)))
            }
            // The paired exit proof is an ordinary local fact. Make its components
            // available to heap completion too, without retaining loop-local names.
            if (heap != null && conclusion != null && conclusion.claims.isNotEmpty()) {
                val goals = conclusion.claims.map { it.weaken(1) }
                for ((goal, proof) in goals.zip(ContractConjunction(goals).open(bound(0)))) {
                    noteProofDirective(SirEffectProofDirective.StaticFact(goal, proof))
                }
            }
            return conclusion?.let { LoopExitEvidence(it, checkNotNull(exitPacket), carried.bindings.size) }
        }

        fun measuredBody(
            statement: WhileStmt, inFunctionFlow: Boolean, cursor: MutableLocal? = null, position: String? = null,
        ): LoopExitEvidence? {
            val invariants = statement.contracts.filterIsInstance<Invariant>()
            val exits = statement.contracts.filterIsInstance<Exits>()
            if (statement.contracts.size != invariants.size + exits.size) {
                throw LogicDiagnostic(statement.span, "this loop fragment supports exit conditions and invariants")
            }
            val stopped = Expr.Block(emptyList(), null, statement.span)
            return emitLoop(LoopIteration.Conditional(Expr.If(statement.condition, statement.body, stopped, statement.span)),
                statement.decreases, inFunctionFlow,
                { at ->
                    val planned = heapProof.plan(invariants.map(Invariant::expr), at)
                    val ordinary = ArrayList<LoopInvariantClause>()
                    val observed = ArrayList<LymTerm>()
                    for (clause in invariants) {
                        val proposition = terms.proposition(clause.expr, planned.scope)
                        if (planned.usesHeap(proposition)) observed.add(proposition)
                        else ordinary.add(LoopInvariantClause(clause.span, planned.close(proposition).predicate.proposition))
                    }
                    val heap = if (observed.isEmpty()) null else {
                        if (!declaration.requiresTermination || statement.decreases == null) {
                            throw LogicDiagnostic(statement.span, "heap invariants need a measured loop in a #terminating function")
                        }
                        val and = LymTerm.Const(LName("lym.logic.And"))
                        val proposition = observed.reduceRight { first, rest -> LymTerm.App(LymTerm.App(and, first), rest) }
                        planned.close(proposition).predicate
                    }
                    LoopClauseSet(ordinary, heap)
                }, exits, controlled = listOfNotNull(cursor), position = position,
                witnesses = if (ghosts.hasVariables) ghostWrites(statement.body, scope) else emptyList())
        }

        fun forLoop(statement: ForStmt, inFunctionFlow: Boolean) {
            val exits = statement.contracts.filterIsInstance<Exits>()
            val invariants = statement.contracts.filterIsInstance<Invariant>()
            if (statement.contracts.size != invariants.size + exits.size) {
                throw LogicDiagnostic(statement.span, "this for fragment supports invariants and exit conditions")
            }
            fun simple(pattern: Pattern): Boolean = pattern is Pattern.Wildcard || pattern is Pattern.Binding && pattern.type == null
            val pattern = statement.pattern
            val pair = (pattern as? Pattern.Constructor)?.takeIf {
                it.name == "Pair.intro" && it.args.size == 2 && it.args.all(::simple)
            }
            if (!simple(pattern) && pair == null) {
                throw LogicDiagnostic(pattern.span, "for item needs a variable, wildcard or pair of these patterns")
            }
            val span = statement.span
            val countName = statement.progress?.count
            val positionName = statement.progress?.position
            val itemNames = (pair?.args ?: listOf(pattern)).filterIsInstance<Pattern.Binding>().map { it.name }
            val progressNames = statement.progress?.names.orEmpty()
            val bindings = itemNames + statement.yielded?.names.orEmpty() + progressNames
            if (bindings.size != bindings.toSet().size || statement.completion?.let(progressNames::contains) == true) {
                throw LogicDiagnostic(span, "for bindings in the same scope must have distinct names")
            }
            val concluded = inValueScope {
                val ordinal = scope.bindings.size
                val traversal = Expr.Name("\$forTraversal$ordinal", span)
                val view = Expr.Name("\$forView$ordinal", span)
                val cursor = Expr.Name("\$forCursor$ordinal", span)
                val advanced = Expr.Name("\$forNext$ordinal", span)
                val selected = evaluateOperand(statement.traversal, null)
                val selectedType = kernel.whnf(scope.context, kernel.infer(scope.context, selected.term))
                val (familyHead, viewTypes) = familyApplication(selectedType)
                val family = familyHead?.name
                if (family == rankedTraversalFamily) {
                    if (countName != null || statement.completion != null) {
                        throw LogicDiagnostic(span, "a ranked traversal exposes the current cursor with progress (_, position)")
                    }
                    val definition = selected.definition
                    scope = if (definition == null) scope.withAlias(traversal.value, selected.term) else
                        scope.withProgramLocalAlias(traversal.value, selected.operand.index, definition)
                    val receiver = evaluateOperand(Expr.Field(traversal, "view", span), null)
                    scope = scope.withProgramLocalAlias(view.value, receiver.operand.index, checkNotNull(receiver.definition))
                    val initial = evaluateOperand(Expr.Field(view, "initial", span), null)
                    val start = observeEvaluation(initial)?.local(scope) ?: initial
                    val type = kernel.infer(scope.context, start.term)
                    requireClosedDataType(type, span)
                    val state = MutableLocal(cursor.value, type, writeScope, loopControlled = true)
                    mutable = mutable.put(cursor.value, state)
                    update(state, start)
                    return@inValueScope measuredBody(statement.rankedLoop(view, cursor), inFunctionFlow, state, positionName)
                }
                val effectView = family == effectTraversalViewFamily
                val selectedDepth = scope.bindings.size
                val evidence = statement.yielded?.evidence
                val nextModel = statement.yielded?.next
                val checksYield = evidence != null || nextModel != null
                val done = statement.completion
                val needsStepProofs = checksYield || done != null
                val usesStepLaws = needsStepProofs && family in iteratorLawWrappers
                val usesFiniteIterator = declaration.requiresTermination && family in finiteIteratorWrappers
                val usesFiniteEffectView = declaration.requiresTermination && effectView
                val observesPull = usesStepLaws || usesFiniteIterator
                val observesInitial = observesPull || usesFiniteEffectView || positionName != null && invariants.isNotEmpty()
                if ((nextModel != null || positionName != null) && !effectView && family !in iteratorLawWrappers) {
                    throw LogicDiagnostic(span, "named for positions need a traversal carrying a checked executable model")
                }
                val selectionObservation = if (usesFiniteEffectView) observeEvaluation(selected) else null
                fun selectedAt(at: LogicScope): LymTerm = selected.term.weaken(at.bindings.size - selectedDepth)
                scope = scope.withAlias(view.value, selectedAt(scope))
                if (nextModel != null || positionName != null) scope = scope.withAlias(traversal.value, selectedAt(scope))
                val positionsValue = Expr.Name("\$forPositions$ordinal", span)
                val positions = if (effectView) evaluateOperand(Expr.Field(view, "positions", span), null) else null
                val positionsDepth = scope.bindings.size
                if (positions != null) {
                    scope = scope.withProgramLocalAlias(positionsValue.value, positions.operand.index, checkNotNull(positions.definition))
                }
                var iteratorValue: CheckedLocal? = null
                var iteratorDepth = scope.bindings.size
                val storesNext = if (family in iteratorWrappers) {
                    val iterator = evaluateOperand(Expr.Field(view, "iterator", span), null)
                    iteratorValue = iterator
                    iteratorDepth = scope.bindings.size
                    scope = if (!observesInitial) scope.withAlias(view.value, iterator.term) else
                        scope.withProgramLocalAlias(view.value, iterator.operand.index, checkNotNull(iterator.definition))
                    true
                } else family == iteratorFamily
                val evaluatedInitial = evaluateOperand(Expr.Field(if (effectView) positionsValue else view, "initial", span), null)
                val initialObservation = if (observesInitial) checkNotNull(observeEvaluation(evaluatedInitial)) else null
                val initial = initialObservation?.local(scope) ?: evaluatedInitial
                val cursorType = kernel.infer(scope.context, initial.term)
                requireClosedDataType(cursorType, span)
                val state = MutableLocal(cursor.value, cursorType, writeScope, loopControlled = true)
                mutable = mutable.put(cursor.value, state)
                update(state, initial)

                val observesCount = countName != null && invariants.isNotEmpty()
                val count = countName?.let {
                    val nat = LymTerm.Const(CorePrelude.NAT)
                    val zero = evaluateOperand(Expr.IntLiteral(BigInteger.ZERO, span), nat)
                    val zeroValue = if (observesCount) checkNotNull(observeEvaluation(zero)).local(scope) else zero
                    MutableLocal("\$forCount$ordinal", nat, writeScope, loopControlled = true).also { counter ->
                        mutable = mutable.put(counter.name, counter)
                        update(counter, zeroValue)
                    }
                }
                val successor = count?.let {
                    Expr.Call(Expr.Name(CorePrelude.NAT.child("Succ").value, span), listOf(Expr.Name(it.name, span)), span)
                }
                val countObservation = if (observesCount) {
                    RegionValueObservation("\$forNextCount$ordinal", checkNotNull(successor), checkNotNull(count).typeAt(scope.bindings.size), emptyList())
                } else null
                fun bindCount(at: LogicScope): LogicScope = if (count == null) at else
                    at.withAlias(checkNotNull(countName), checkNotNull(at.local(count.name)))

                val next = Expr.Field(view, "next", span)
                val step = if (storesNext) {
                    // This protocol stores a total function in the selected traversal value.
                    val callable = evaluateOperand(next, null)
                    val projection = checkNotNull(callable.definition) { "iterator next must be an evaluated record projection" }
                    Expr.Name("\$forStep$ordinal", span).also {
                        scope = scope.withProgramLocalAlias(it.value, callable.operand.index, projection)
                    }
                } else next
                val pull = Expr.Call(step, listOf(cursor), span)
                val rememberNext = AssignStmt(cursor.value, advanced, span)
                val advance = listOf(rememberNext) + listOfNotNull(count?.let { counter ->
                    val value = countObservation?.let { Expr.Name(it.name, span) } ?: checkNotNull(successor)
                    AssignStmt(counter.name, value, span)
                })
                val itemPattern: Pattern
                val body: Expr.Block
                if (pair == null) {
                    itemPattern = pattern
                    body = statement.body.copy(statements = advance + statement.body.statements)
                } else {
                    val item = Expr.Name("\$forItem$ordinal", span)
                    itemPattern = Pattern.Binding(item.value, span)
                    val unpack = Expr.When(item, listOf(WhenCase(pair, statement.body, pair.span)), span)
                    body = Expr.Block(advance, unpack, span)
                }
                val stopped = Expr.Block(emptyList(), null, span)
                fun application(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)
                val iteration = LName("lym.program.iteration")
                val reach = iteration.child("Reach")
                val itemType = viewTypes.getOrNull(if (effectView) 1 else 0)
                val levels = listOf(level(0), level(0))
                fun field(at: LogicScope, receiver: LymTerm, member: String): LymTerm {
                    val type = kernel.whnf(at.context, kernel.infer(at.context, receiver))
                    val (head, parameters) = familyApplication(type)
                    val family = checkNotNull(head)
                    return (parameters + receiver).fold(LymTerm.Const(accessor(family.name.child(member)), family.levels) as LymTerm,
                        LymTerm::App)
                }
                fun specAt(at: LogicScope): LymTerm = viewTypes[if (effectView) 2 else 1].weaken(at.bindings.size - selectedDepth)
                fun iteratorAt(at: LogicScope): LymTerm = checkNotNull(iteratorValue?.definition).initializer
                    .weaken(at.bindings.size - iteratorDepth + 1)
                fun positionsAt(at: LogicScope): LymTerm = if (!effectView) field(at, selectedAt(at), "laws") else
                    checkNotNull(positions?.definition).initializer.weaken(at.bindings.size - positionsDepth + 1)
                fun modelAt(at: LogicScope): LymTerm = field(at, positionsAt(at), "model")
                fun initialAt(at: LogicScope): LymTerm = field(at, if (effectView) positionsAt(at) else iteratorAt(at), "initial")
                fun elementType(at: LogicScope): LymTerm = checkNotNull(itemType).weaken(at.bindings.size - selectedDepth)
                fun effectSuccessorAt(at: LogicScope): LymTerm = viewTypes[4].weaken(at.bindings.size - selectedDepth)
                val transport = LymTerm.Const(preludeName("lym.core.transport"), listOf(level(1), level(1)))
                fun effectViewAccess(at: LogicScope, accessAtCursor: LymTerm, start: LymTerm): LymTerm {
                    fun evidence(goal: LymTerm) = terms.assumption(at, goal, includeGhostValues = true)
                        ?: throw LogicDiagnostic(span, "#terminating for needs accessibility evidence for the selected view's actual initial cursor")
                    val observed = selectionObservation ?: return evidence(application(accessAtCursor, start))
                    val actual = observed.local(at).term
                    // Reuse the checked projection to transport evidence along the traversal call's result equality.
                    val projected = start.abstractOccurrences(actual) ?: return evidence(application(accessAtCursor, start))
                    val viewType = observed.type(at)
                    val sort = kernel.whnf(at.context, kernel.infer(at.context, viewType)) as LymTerm.Sort
                    val accessAtView = LymTerm.Lam(viewType, application(accessAtCursor.weaken(1), projected))
                    val source = observed.initializer(at)
                    return application(transport.copy(levels = listOf(sort.level, level(1))), viewType, accessAtView, source, actual,
                        observed.equality(at), evidence(application(accessAtView, source)))
                }
                fun finiteAccessibility(at: LogicScope): LoopAccessibility {
                    val relation = if (effectView) effectSuccessorAt(at) else application(LymTerm.Const(iteration.preludeMember("Next"), levels),
                        elementType(at), cursorType, iteratorAt(at))
                    val tree = LymTerm.Const(LName("lym.logic.wellfounded.AccessibilityTree"), listOf(level(0)))
                    val family = LymTerm.Lam(cursorType, application(tree, cursorType, relation.weaken(1), bound(0)))
                    val start = initialAt(at)
                    val access = if (effectView) effectViewAccess(at, family, start)
                        else field(at, field(at, selectedAt(at), "finite"), "access")
                    val actual = checkNotNull(initialObservation)
                    val actualInitial = actual.local(at).term
                    val initial = application(transport, cursorType, family, start, actualInitial, actual.equality(at), access)
                    kernel.checkTerm(at.context, initial, LymTerm.App(family, actualInitial))
                    return LoopAccessibility(state, relation, initial)
                }
                fun reaches(at: LogicScope, cursor: LymTerm): LymTerm =
                    application(LymTerm.Const(reach, levels), elementType(at), cursorType, iteratorAt(at), initialAt(at), cursor)
                // Entry evidence is built on initializers. proveOnEdge transports the
                // entire invariant to the evaluated cursor and counter exactly once.
                fun initialReach(at: LogicScope): LymTerm =
                    application(LymTerm.Const(reach.child("initial"), levels), elementType(at), cursorType, iteratorAt(at), initialAt(at))
                val followingAlias = "\$forObservedFollowing$ordinal"
                fun initialPosition(at: LogicScope, type: LymTerm): Pair<LymTerm, LymTerm> {
                    val initial = field(at, specAt(at), "initial")
                    val from = application(modelAt(at), initialAt(at))
                    val specToStart = application(LymTerm.Const(preludeName("lym.core.eqSym"), listOf(level(1))),
                        type, from, initial, field(at, positionsAt(at), "initialModel"))
                    return initial to specToStart
                }
                fun loopInvariants(at: LogicScope): List<LoopInvariantClause> = buildList {
                    val current = checkNotNull(at.local(cursor.value))
                    val named = bindCount(at)
                    if (usesStepLaws) {
                        add(LoopInvariantClause(span, reaches(at, current), initialize = { entry, _ -> initialReach(entry) }))
                    }
                    val positionType by lazy { kernel.whnf(at.context, field(at, specAt(at), "state")) }
                    val modeledPosition by lazy { application(modelAt(at), current) }
                    for (clause in invariants) {
                        if (positionName == null) {
                            add(LoopInvariantClause(clause.span, terms.proposition(clause.expr, named)))
                            continue
                        }
                        val type = positionType
                        requireClosedDataType(type, clause.span)
                        val proposition = terms.proposition(clause.expr, named.extend(positionName, type))
                        val independent = proposition.withoutInnerBinders(1)
                        if (independent != null) {
                            add(LoopInvariantClause(clause.span, independent))
                            continue
                        }
                        val family = LymTerm.Lam(type, proposition)
                        val model = modeledPosition
                        val position = LoopInvariantPosition(type, family, model, { initialPosition(it, type) },
                            followingAlias.takeIf { nextModel != null })
                        add(LoopInvariantClause(clause.span, LymTerm.App(family, model), position = position))
                    }
                }
                val lawsValue = Expr.Name("\$forLaws$ordinal", span)
                val modelValue = Expr.Name("\$forModel$ordinal", span)
                val modelInputs = if (effectView) listOf(modelValue.value to Expr.Field(positionsValue, "model", span)) else
                    listOf(lawsValue.value to Expr.Field(traversal, "laws", span), modelValue.value to Expr.Field(lawsValue, "model", span))
                fun modelObservation(
                    at: LogicScope, name: String, cursor: Expr.Name, inputs: List<Pair<String, Expr>>,
                    establish: ((LogicScope, CheckedEvaluation) -> LogicScope)? = null,
                ): RegionValueObservation {
                    val type = kernel.whnf(at.context, field(at, specAt(at), "state"))
                    return RegionValueObservation(name, Expr.Call(modelValue, listOf(cursor), span), type, inputs, establish)
                }
                fun transportObservation(at: LogicScope, observation: CheckedEvaluation, predicate: LymTerm, proof: LymTerm): LymTerm {
                    val value = observation.local(at).term
                    val transported = application(LymTerm.Const(LName("lym.core.subst"), listOf(level(1))),
                        observation.type(at), predicate, observation.initializer(at), value, observation.equality(at), proof)
                    kernel.checkTerm(at.context, transported, LymTerm.App(predicate, value))
                    return transported
                }
                fun bindCompletion(at: LogicScope, position: CheckedEvaluation?, completed: LymTerm): RegionMatchArm {
                    val proof = if (position == null) completed
                        else transportObservation(at, position, field(at, specAt(at), "completed"), completed)
                    return RegionMatchArm(at.withFact(proof).withAlias(checkNotNull(done), proof))
                }
                fun bindYield(at: LogicScope, position: CheckedEvaluation?, item: LymTerm, next: LymTerm, yielded: LymTerm): RegionMatchArm {
                    fun bindEvidence(scope: LogicScope, proof: LymTerm): LogicScope {
                        val proved = scope.withFact(proof)
                        return if (evidence == null) proved else proved.withAlias(evidence, proof)
                    }
                    if (position == null && nextModel == null) {
                        return RegionMatchArm(bindEvidence(at, yielded), shadowed = setOfNotNull(evidence))
                    }
                    val model = modelAt(at)
                    val beforeModel = position?.local(at)?.term ?: application(model, checkNotNull(at.local(cursor.value)))
                    val currentYield = if (position == null) yielded else {
                        val predicate = field(at, specAt(at), "yielded")
                        val family = LymTerm.Lam(position.type(at), application(predicate.weaken(1), bound(0), item.weaken(1),
                            application(model, next).weaken(1)))
                        transportObservation(at, position, family, yielded)
                    }
                    val observation = nextModel?.let { name ->
                        modelObservation(at, name, advanced, if (position == null) modelInputs else emptyList()) { observedScope, actualNext ->
                            val added = observedScope.bindings.size - at.bindings.size
                            val predicate = application(field(observedScope, specAt(observedScope), "yielded"),
                                beforeModel.weaken(added), item.weaken(added))
                            val transported = transportObservation(observedScope, actualNext, predicate, currentYield.weaken(added))
                            val scope = if (positionName != null && invariants.isNotEmpty()) {
                                observedScope.withAlias(followingAlias, actualNext.local(observedScope).term)
                            } else observedScope
                            bindEvidence(scope, transported)
                        }
                    }
                    val entered = if (observation == null) bindEvidence(at, currentYield) else at
                    return RegionMatchArm(entered, listOfNotNull(observation), setOfNotNull(evidence))
                }
                fun enterIterationCase(case: EffectMatchCase, subject: CheckedMatchSubject, position: CheckedEvaluation?): RegionMatchArm {
                    val at = case.scope
                    val itemCase = case.constructor == pullResultFamily.child("item")
                    if (!itemCase && done == null) return RegionMatchArm(at)
                    val pullObservation = checkNotNull(subject.observation)
                    val initializer = pullObservation.initializer(at)
                    val actual = pullObservation.local(at).term
                    val item = bound(2)
                    val next = bound(1)
                    val before = checkNotNull(at.local(cursor.value))
                    val constructor = application(LymTerm.Const(case.constructor, levels), elementType(at), cursorType)
                    val result = if (itemCase) application(constructor, item, next) else constructor
                    val same = application(LymTerm.Const(preludeName("lym.core.eqTrans"), listOf(level(1))), subject.type,
                        initializer, actual, result, pullObservation.equality(at), bound(0))
                    val prior = if (!usesStepLaws) null else {
                        terms.assumption(at, reaches(at, before))
                            ?: throw LogicDiagnostic(span, "iterator proof state lacks reachability for the actual cursor")
                    }
                    if (!itemCase) {
                        val completed = field(at, positionsAt(at), "completed")
                        return bindCompletion(at, position, application(completed, before, checkNotNull(prior), same))
                    }
                    val iterator = iteratorAt(at)
                    val edge = application(LymTerm.Const(iteration.child("observedIteratorAdvance"), levels), elementType(at),
                        cursorType, iterator, before, item, next, same)
                    val stepScope = if (usesFiniteIterator) at.withFact(edge) else at
                    if (prior == null) return RegionMatchArm(stepScope)
                    val advance = application(LymTerm.Const(reach.child("advance"), levels), elementType(at), cursorType,
                        iterator, initialAt(at), before, next, prior, edge)
                    kernel.checkTerm(at.context, advance, reaches(at, next))
                    val reached = stepScope.withFact(advance)
                    if (!checksYield) return RegionMatchArm(reached)
                    val yielded = application(field(at, positionsAt(at), "yielded"), before, item, next, prior, same)
                    return bindYield(reached, position, item, next, yielded)
                }
                fun observed(pattern: Pattern): Pattern = if (!observesPull) pattern else Pattern.Alias("\$forObserved$ordinal", pattern, span)
                val cases = listOf(
                    WhenCase(Pattern.Constructor("end", emptyList(), span), stopped, span),
                    WhenCase(observed(Pattern.Constructor("item", listOf(itemPattern, Pattern.Binding(advanced.value, span)), span)), body, span),
                )
                val selection = Expr.When(pull, cases, span)
                val headObservation = positionName?.let { modelObservation(scope, it, cursor, modelInputs) }
                val match = RegionMatchEntry(selection, headObservation) { atPull, subject ->
                    val (head, arguments) = familyApplication(kernel.whnf(atPull.context, subject.type))
                    val resolved = when (head?.name) {
                        pullResultFamily -> {
                            if (effectView) throw LogicDiagnostic(pull.span, "an effect traversal view needs a certified SpecifiedPull reply")
                            if (arguments.size != 2 || !kernel.isTypeDefEq(atPull.context, arguments[1], cursorType)) {
                                throw LogicDiagnostic(pull.span, "for next(cursor) changes the declared cursor type")
                            }
                            if (needsStepProofs && !usesStepLaws) {
                                throw LogicDiagnostic(span, "for yield and done need checked traversal laws or a proof supplied by the actual pull")
                            }
                            ResolvedRegionMatch(selection, pullResultFamily.child("end"), if (observesPull) ::enterIterationCase else null)
                        }
                        specifiedPullFamily -> {
                            val actual = checkNotNull(atPull.local(cursor.value))
                            if (arguments.size != 6 || !kernel.isTypeDefEq(atPull.context, arguments[2], cursorType) ||
                                !kernel.isDefEq(atPull.context, cursorType, arguments[5], actual)) {
                                throw LogicDiagnostic(pull.span, "for next(cursor) must certify its actual current cursor")
                            }
                            if (effectView) {
                                fun same(index: Int, expected: LymTerm): Boolean =
                                    kernel.isDefEq(atPull.context, kernel.infer(atPull.context, expected), arguments[index], expected)
                                if (!same(0, elementType(atPull)) || !same(1, specAt(atPull)) || !same(4, effectSuccessorAt(atPull))) {
                                    throw LogicDiagnostic(pull.span, "for next(cursor) changes its traversal view specification")
                                }
                                if (!same(3, modelAt(atPull))) {
                                    throw LogicDiagnostic(pull.span, "for next(cursor) must certify the executable model of the selected traversal view")
                                }
                            }
                            val erased = Pattern.Wildcard(span)
                            val certified = listOf(
                                WhenCase(Pattern.Constructor("end", listOf(erased), span), stopped, span),
                                WhenCase(Pattern.Constructor("item", listOf(itemPattern, Pattern.Binding(advanced.value, span),
                                    erased, erased), span), body, span),
                            )
                            val naturalCase = specifiedPullFamily.child("end")
                            ResolvedRegionMatch(selection.copy(cases = certified), naturalCase) { case, _, position ->
                                val at = case.scope
                                if (case.constructor == naturalCase) {
                                    if (done == null) RegionMatchArm(at) else bindCompletion(at, position, bound(0))
                                } else {
                                    val reached = if (usesFiniteEffectView) at.withFact(bound(1)) else at
                                    bindYield(reached, position, bound(3), bound(2), bound(0))
                                }
                            }
                        }
                        else -> throw LogicDiagnostic(pull.span, "for next(cursor) needs a PullResult or SpecifiedPull for its cursor")
                    }
                    if (count == null) resolved else ResolvedRegionMatch(resolved.match, resolved.naturalCase) { case, checked, position ->
                        val entered = resolved.enterCase?.invoke(case, checked, position) ?: RegionMatchArm(case.scope)
                        val observedCount = countObservation.takeUnless { case.constructor == resolved.naturalCase }
                        RegionMatchArm(bindCount(entered.scope), entered.observations + listOfNotNull(observedCount),
                            entered.shadowed + checkNotNull(countName))
                    }
                }
                emitLoop(LoopIteration.Match(match), null, inFunctionFlow, { at -> LoopClauseSet(loopInvariants(at)) }, exits,
                    controlled = listOfNotNull(state, count),
                    accessibility = if (usesFiniteIterator || usesFiniteEffectView) finiteAccessibility(scope) else null)
            }
            if (concluded != null) scope = concluded.expose(scope)
        }

        fun returnedValue(
            expression: Expr, expected: LymTerm?, inFunctionFlow: Boolean = false,
            retain: (CheckedLocal) -> PureValue = CheckedLocal::value,
        ): PureValue {
            when (expression) {
                is Expr.PairLiteral -> return terms.programPair(expression, scope, expected, EffectCore.ambientBinders, callEvaluation)
                is Expr.ListLiteral -> return terms.programList(expression, scope, expected, { scope },
                    callEvaluation.declaredResult) { element, type ->
                    inStandaloneValueBlock(element) { returnedValue(element, type) }
                }
                is Expr.IntLiteral -> {
                    val type = expected ?: throw LogicUnsolved(expression.span, "integer literal needs a supported expected type")
                    return valueOperand(expression, type, retain)
                }
                is Expr.BoolLiteral, is Expr.UnitLiteral ->
                    return terms.programValue(expression, scope, expected, EffectCore.ambientBinders)
                else -> Unit
            }
            return retain(evaluated(expression, expected, inFunctionFlow = inFunctionFlow))
        }
        fun functionReturnValue(expression: Expr): PureValue {
            val depth = scope.bindings.size
            val result = resultAt(depth)
            if (!certifyReturn) return returnedValue(expression, result)
            val packet = checkedResultRefinement(kernel.typeQueries(), scope, result, expression.span)
            val value = returnedValue(expression, packet.data, inFunctionFlow = true, retain = CheckedLocal::pureArgument)
            val actual = packet.weaken(scope.bindings.size - depth)
            val proof = terms.returnEvidence(scope, value, actual.goal(value.term))
                ?: if (carried != null) throw NeedsExitProof()
                else throw LogicDiagnostic(expression.span, "cannot establish the callback #ensures for the returned value")
            return actual.certified(value, proof)
        }

        evaluateField = { expression, expected ->
            attemptOperand {
                inStandaloneValueBlock(expression) { returnedValue(expression, expected, retain = CheckedLocal::pureArgument) }
            }
        }

        fun establishCheck(statement: Expr.Check, name: String? = null, annotation: TypeAst? = null) {
            val frame = scope.ghostLoop
            if (frame != null) {
                val opened = frame.open(scope)
                val goal = terms.checkGoal(statement, opened, annotation?.let { terms.localTypeAnnotation(it, opened) })
                val proof = terms.checkLocalProof(statement, opened, goal)
                val (claim, evidence) = frame.checkedFact(opened, goal, proof)
                noteProofDirective(SirEffectProofDirective.StaticFact(claim, evidence))
                val after = opened.withFact(proof)
                if (name != null) mutable = mutable.remove(name)
                scope = frame.save(scope, opened, if (name == null) after else after.withAlias(name, proof, isGhost = true))
                if (goal.withoutInnerBinders(frame.width) != null) scope = scope.withFact(evidence)
                return
            }
            val (planned, dependencies) = heapProof.planAssertion(statement, annotation, scope)
            val proposition = terms.checkGoal(statement, planned.scope, annotation?.let { terms.localTypeAnnotation(it, planned.scope) })
            val script = statement.proof?.statements?.singleOrNull() as? ProofStmt.Action
            val byAssumption = script?.name == "assumption" && script.args.isEmpty() && script.body == null && script.caseBlock == null
            if (!planned.usesHeap(proposition) && !(planned.hasHeap && statement.proof != null) && dependencies.isEmpty()) {
                val local = planned.close(proposition).predicate.proposition
                val proof = try {
                    terms.checkLocalProof(statement, scope, local)
                } catch (failure: LogicDiagnostic) {
                    // A plain reply has no proof field. Check the assertion
                    // under the invocation law at the reached continuation.
                    if (statement.proof != null && !byAssumption || steps.none {
                            it.end is SirEffectTerminator.InvokeCallback || it.end is SirEffectTerminator.Invocation
                        }) throw failure
                    null
                }
                if (proof != null) {
                    noteProofDirective(SirEffectProofDirective.StaticFact(local, proof))
                    scope = scope.withFact(proof)
                    name?.let {
                        mutable = mutable.remove(it)
                        scope = scope.withAlias(it, proof)
                    }
                    return
                }
            }
            val byReflexivity = script?.name == "exact" && script.body == null && script.caseBlock == null &&
                (script.args.singleOrNull() as? Expr.Name)?.value == "refl"
            val premises = ArrayList<LymTerm>()
            val proof = if (statement.proof == null || byAssumption || byReflexivity) null else {
                var proofScope = planned.scope
                for ((name, dependency) in dependencies) {
                    val domain = planned.domain(dependency)
                    proofScope = proofScope.extend(name, domain.weaken(premises.size), isGhost = true).withFact(bound(0))
                    premises.add(domain)
                }
                val evidence = terms.checkLocalProof(statement, proofScope, proposition.weaken(premises.size))
                proofScope.lambda(evidence, planned.scope.bindings.size)
            }
            val closed = planned.close(proposition, proof, premises)
            val claim = if (name == null) closed.predicate else {
                val frozen = freezeAtPoint(planned.captureTypes(closed.predicate))
                val preserved = closed.predicate.copy(inputs = frozen.keys.toList())
                mutable = mutable.remove(name)
                scope = scope.withHeapFact(name, preserved, frozen)
                preserved
            }
            val evidence = when {
                closed.proof != null -> SirHeapAssertionProof.Explicit(closed.proof, closed.premises)
                byReflexivity -> SirHeapAssertionProof.Reflexivity
                else -> SirHeapAssertionProof.Search
            }
            noteProofDirective(SirEffectProofDirective.Assert(claim, evidence))
        }

        fun elaborateStatement(statement: Stmt, inFunctionFlow: Boolean) {
            if (statement is GhostStmt && statement.statement is VarStmt) {
                checkShadow(statement.statement.name, statement.span)
            }
            val frame = scope.ghostLoop
            if (frame != null && (statement is GhostStmt || statement is AssignStmt && scope.ghostVariable(statement.name) != null ||
                    statement is ValStmt && statement.isGhost && statement.value !is Expr.Check)) {
                val opened = frame.open(scope)
                val logical = if (statement is ValStmt) GhostStmt(statement, statement.span) else statement
                val next = ghosts.statement(logical, opened, frame.width) { error("ghost statements have no runtime guard") }
                scope = frame.save(scope, opened, checkNotNull(next))
                return
            }
            val updated = ghosts.statement(statement, scope) { condition ->
                val guard = evaluatedValue(condition, CorePrelude.boolType())
                scope to guard.pureArgument().term
            }
            if (updated != null) {
                scope = updated
                return
            }
            when (statement) {
                is VarStmt -> {
                    checkShadow(statement.name, statement.span)
                    val before = scope
                    val declared = statement.type?.let { terms.localTypeAnnotation(it, before) }
                    val initializer = localInitializer(statement.value, declared)
                    val depth = before.bindings.size
                    val added = scope.bindings.size - depth
                    val type = declared ?: kernel.infer(scope.context, initializer.term).withoutInnerBinders(added)
                        ?: throw LogicDiagnostic(statement.span, "a mutable local type cannot depend on its initializer's temporary values")
                    if (type.maxLooseBVarIndex < 0) requireClosedDataType(type, statement.span)
                    else {
                        val dependencies = (0 until depth).filter { type.usesOuterBinder(depth - 1 - it) }
                        // Aliases can share a slot. A val snapshot of a var still names its old value.
                        val mutableIndices = mutable.filterValues { versions.getValue(it) in dependencies }.keys
                        if (mutableIndices.isNotEmpty()) {
                            fun checkIndex(input: HeapObservationSyntax, shadowed: Set<String>) {
                                val name = input.bindingName() ?: return
                                if (name in mutableIndices && name !in shadowed) {
                                    throw LogicDiagnostic(statement.span, "a mutable local needs a data type indexed by fixed values")
                                }
                            }
                            val annotation = statement.type
                            if (annotation == null) statement.value.visitHeapObservationSyntax(visit = ::checkIndex)
                            else annotation.visitHeapObservationSyntax(emptySet(), ::checkIndex)
                        }
                        if (dependencies.any { it < EffectCore.ambientBinders } ||
                            type.maxUniverseParameterId >= 0 || dataUniverse(type, before.context) != 0 ||
                            kernel.whnf(before.context, type) is LymTerm.Sort) {
                            throw LogicDiagnostic(statement.span, "a mutable local needs a data type indexed by fixed values")
                        }
                        loopCaptures(before, dependencies, statement.span, CaptureScope.WORKER)
                    }
                    kernel.checkTerm(scope.context, initializer.term, type.weaken(added))
                    val variable = MutableLocal(statement.name, type, writeScope, depth = depth)
                    mutable = mutable.put(statement.name, variable)
                    declaredHere += variable
                    update(variable, initializer)
                    rememberInitializer(statement.name, initializer, observe = true)
                }
                is AssignStmt -> {
                    val variable = mutable[statement.name]
                        ?: throw LogicDiagnostic(statement.span, "assignment needs a mutable local in this region")
                    if (variable.writeScope !== writeScope) {
                        throw LogicDiagnostic(statement.span, "a value expression cannot assign to enclosing mutable variable '${statement.name}'")
                    }
                    val assigned = evaluatedValue(statement.value, variable.typeAt(scope.bindings.size))
                    kernel.checkTerm(scope.context, assigned.term, variable.typeAt(scope.bindings.size))
                    if (versions.getValue(variable) != assigned.operand.index) assignments = assignments + variable
                    val carried = loopDestination?.iteration?.let { it.measure != null && variable in it.variables } == true
                    update(variable, assigned)
                    rememberInitializer(statement.name, assigned, observe = !carried)
                    if (carried) observeEvaluation(assigned)
                }
                is WhileStmt -> measuredBody(statement, inFunctionFlow)?.let { scope = it.expose(scope) }
                is ForStmt -> forLoop(statement, inFunctionFlow)
                is BreakStmt, is ContinueStmt -> throw LogicDiagnostic(statement.span, "loop transfer cannot leave a value block")
                is ValStmt -> {
                    checkShadow(statement.name, statement.span)
                    if (statement.value is Expr.Check) {
                        establishCheck(statement.value, statement.name, statement.type)
                    } else if (statement.isGhost) {
                        val planned = heapProof.planBinding(statement, scope)
                        val annotation = statement.type?.let { terms.localTypeAnnotation(it, planned.scope) }
                        val (value, type) = terms.checkedGhostInitializer(statement.value, planned.scope, annotation)
                        val closed = planned.closeValue(value, type)
                        scope = if (closed.observations.isEmpty()) {
                            terms.bindGhostAlias(scope, statement.name, closed.term, closed.type)
                        } else {
                            val actual = reuseReachedReads(closed)
                            if (actual == null) scope.withHeapValue(statement.name, closed.term, freezeAtPoint(closed.observations))
                            else terms.bindGhostAlias(scope, statement.name, actual.first, actual.second)
                        }
                    } else if (!bindEffectGroup(statement)) {
                        val declared = statement.type?.let { terms.localTypeAnnotation(it, scope) }
                        val declaredGroups = terms.initializerGroups(statement.value, scope, statement.type)
                        val actual = localInitializer(statement.value, declared, statement.name)
                        rememberInitializer(statement.name, actual)
                        // An Evaluate reply can hide the checked head of a partial application.
                        val slot = actual.operand.index
                        val groups = declaredGroups ?: actual.definition?.let { terms.remainingGroups(it.initializer, scope, slot) }
                        scope = scope.withLocalGroups(statement.name, slot, groups)
                    }
                    mutable = mutable.remove(statement.name)
                }
                is DestructureValStmt -> {
                    if (statement.isGhost) throw LogicDiagnostic(statement.span, "ghost binding requires ghost elaboration")
                    for (name in statement.bindings) if (name != "_") checkShadow(name, statement.span)
                    val pair = localInitializer(statement.value, null).pureArgument()
                    val depth = scope.bindings.size
                    val type = kernel.infer(scope.context, pair.term)
                    val fields = terms.pairBindings(scope, statement, type)
                    for ((name, projection) in fields) {
                        val added = scope.bindings.size - depth
                        val field = projection.weaken(added).programValue(pair.weakenCore(added))
                        recordEvaluation(field, kernel.infer(scope.context, field.term), statement.span, name)
                        mutable = mutable.remove(name)
                    }
                }
                is ExprStmt -> {
                    val value = statement.expr
                    val conditional = value.effectConditional()
                    when {
                        value is Expr.UnitLiteral -> Unit
                        value is Expr.Check -> establishCheck(value)
                        conditional != null -> evaluated(value, if (value is Expr.If) unit else CorePrelude.boolType(),
                            inFunctionFlow = inFunctionFlow)
                        value is Expr.When -> evaluated(value, unit, inFunctionFlow = inFunctionFlow)
                        value is Expr.Try && (value.finalizer != null || inFunctionFlow) -> {
                            val hint = unit.takeIf { value.finalizer == null }
                            val control = handle(value, hint, allowsReturn = inFunctionFlow)
                            if (control.replyType == null) recordExit(control.end, control.core) else bindControlResult(control)
                        }
                        value is Expr.Try -> evaluated(value, unit)
                        value is Expr.Throw -> raise(value)
                        value is Expr.Call || value is Expr.Block || value is Expr.WithContext ->
                            evaluated(value, inFunctionFlow = inFunctionFlow, statement = true)
                        else -> throw LogicDiagnostic(statement.span, "unsupported expression statement in a checked field program region")
                    }
                }
                is FieldAssignStmt -> {
                    val call = statement.value as? Expr.Call
                    if (call?.let { arraySlotRequest(it, statement.target) } == null) {
                        val target = statement.target
                        if (terms.isClassSuperCall(target)) {
                            throw LogicDiagnostic(target.span, "super member '${target.name}' is read-only")
                        }
                        val receiver = evaluateOperand(target.target, null)
                        val member = checkedField(scope, receiver.term, target.name) ?: run {
                            val type = kernel.infer(scope.context, receiver.term)
                            if (terms.effectGetter(target, type, scope.context, pendingCalls) != null ||
                                terms.pureGetter(scope, type, target) != null) {
                                throw LogicDiagnostic(target.span, "computed property '${target.name}' is read-only")
                            }
                            throw LogicDiagnostic(target.span, "no checked nominal field '${target.name}' on the receiver type")
                        }
                        val before = scope.bindings.size
                        val value = valueOperand(statement.value, member.type, CheckedLocal::pureArgument)
                        val added = scope.bindings.size - before
                        val selected = member.copy(type = member.type.weaken(added),
                            addressAccessor = member.addressAccessor.weaken(added), key = member.key.weaken(added))
                        fieldRequest(receiver.copy(term = receiver.term.weaken(added)), selected, value)
                    }
                }
                is ReturnStmt -> {
                    if (!inFunctionFlow) throw LogicDiagnostic(statement.span, "return needs a function control-flow position")
                    val value = functionReturnValue(statement.value ?: Expr.UnitLiteral(statement.span))
                    val type = resultAt(scope.bindings.size)
                    kernel.checkTerm(scope.context, value.term, type)
                    proveReturn(value)
                    val types = ambientArgs()
                    val state = returnLocals.map(::current)
                    val packet = EffectValuePacket(returnLocals.map { it.typeAt(scope.bindings.size) }).prepend(type, functionResultSort)
                    val saved = packet.pack(listOf(value.term) + state.map { it.term })
                    recordExit(SirEffectTerminator.FunctionReturn(value.sir, state.map { it.operand })) { target ->
                        coreCall(EffectCore.done, types + target.type + target.transfer(saved))
                    }
                }
                else -> throw LogicDiagnostic(statement.span, "unsupported statement in a checked field program region")
            }
        }

        evaluateBlock = { expressionBlock, resultType, binding, inFunctionFlow ->
            val value = expressionBlock.checkAsStatementIf {
                resultType != null && kernel.whnf(scope.context, resultType) == unit
            }
            val depth = scope.bindings.size
            val before = checkedExits
            val result = inValueScope {
                value.statements.forEach { elaborateStatement(it, inFunctionFlow) }
                val type = resultType?.weaken(scope.bindings.size - depth)
                if (value.result == null && checkedExits != before) {
                    unreachableReply(contextualType(type ?: unit.takeIf { inFunctionFlow }, value.span))
                } else evaluated(value.result ?: Expr.UnitLiteral(value.span), type, inFunctionFlow = inFunctionFlow)
            }
            if (binding != null) scope = scope.withAlias(binding, result.term)
            result
        }

        fun observeRegionValue(plan: RegionValueObservation): CheckedEvaluation {
            val first = steps.size
            for ((name, initializer) in plan.inputs) {
                val local = evaluatedValue(initializer, null)
                scope = scope.withProgramLocalAlias(name, local.operand.index, checkNotNull(local.definition))
            }
            val evaluated = evaluatedValue(plan.expression, plan.type, plan.name)
            val actual = checkNotNull(observeEvaluation(evaluated)) { "region observation needs the last evaluated initializer" }
            for (index in first until steps.size) {
                val step = steps[index]
                val evaluation = step.end as? SirEffectTerminator.Evaluate ?: continue
                steps = steps.set(index, EffectStep(evaluation.copy(logicObservation = true),
                    step.replyType, step.ambientTypes, step.emit, step.continueWith, step.failure))
            }
            mutable = mutable.remove(plan.name)
            plan.establish?.let { scope = it(scope, actual) }
            return actual
        }

        fun finishTailValue(returned: PureValue, expected: LymTerm?, depth: Int, span: SourceSpan): CheckedEffectRegion {
            val actual = expected?.weaken(scope.bindings.size - depth) ?: kernel.infer(scope.context, returned.term)
            includePayload(payloadSort(actual, scope.context, span))
            kernel.checkTerm(scope.context, returned.term, actual)
            return yieldNormal(returned, actual, SirEffectTerminator.Return(returned.sir))
        }

        fun finishTailSelection(control: CheckedControl, expected: LymTerm?, depth: Int, span: SourceSpan): CheckedEffectRegion {
            reachedExit?.let { return finishExit(it) }
            if (control.replyType == null) return complete(control.end, null, control.core)
            val prefix = steps
            val directives = proofDirectives
            val selectedDepth = scope.bindings.size
            val value = bindControlResult(control).value()
            if (loop != null) return transfer(fallthrough, span)
            val region = finishTailValue(value, expected, depth, span)
            val completeTail = control.completeTail ?: return region
            val carry = checkNotNull(region.carry)
            return region.copy(carry = { state, back, exit, replyType ->
                if (back == null && exit == null) carry(state, back, exit, replyType)
                else {
                    // A cleanup must package the state where the remaining statements established its evidence.
                    val selected = completeTail { arm, binders ->
                        if (arm.resultType == null) arm else {
                            val added = selectedDepth - incoming.bindings.size + binders
                            arm.withState(state, back?.weaken(added), exit?.weaken(added), replyType)
                        }
                    }
                    finishRegion(prefix, selectedDepth, selected.end, control.replyType, directives = directives) { output, guard ->
                        selected.core(output, guard)
                    }.copy(normalLocals = region.normalLocals)
                }
            })
        }

        fun enterPattern(binding: EffectPatternBindings) {
            scope = binding.scope
            for (name in binding.shadowed) mutable = mutable.remove(name)
        }

        entryObservations.forEach(::observeRegionValue)
        if (indexedIntrinsic != null) {
            val arguments = declaration.params.map { local(Expr.Name(it.name, it.span)) }
            val result = checkNotNull(expected)
            val returned = emitIndexedRequest(indexedIntrinsic, arguments, result, declaration.span).value()
            return yieldNormal(returned, result.weaken(1), SirEffectTerminator.Return(returned.sir))
        }
        if (matchEntry != null) {
            val head = matchEntry.headObservation?.let(::observeRegionValue)
            if (head != null && loop?.invariant != null) {
                val depth = scope.bindings.size
                val raw = EffectCallOperands.pack(loop.variables.map { it.typeAt(depth) }, loop.originalValues(depth))
                scope = loop.invariant.proofs.exposePosition(terms, scope, raw,
                    head.initializer(scope), head.local(scope).term, head.equality(scope))
            }
            val subject = checkedMatchSubject(matchEntry.match)
            val resolved = matchEntry.resolve(scope, subject)
            val selected = selectCases(resolved.match, expected, loopTail = true, allowsReturn = allowsReturn, checked = subject,
                enterCase = resolved.enterCase?.let { enter -> { case, checked -> enter(case, checked, head) } },
                naturalCase = resolved.naturalCase)
            return complete(selected.end, null, selected.core)
        }

        val expression = when (regionBody) {
            is EnteredCall -> {
                val depth = scope.bindings.size
                val value = emitCheckedInvocation(regionBody.span, regionBody.target, regionBody.error, regionBody.arguments)
                return finishTailValue(value, expected, depth, regionBody.span)
            }
            is EffectRegionBody.Source -> regionBody.expression
            is EffectRegionBody.Rows -> when (val decision = regionBody.continuation.next(scope)) {
                is EffectPatternDecision.Leaf -> {
                    enterPattern(decision.bind(scope))
                    decision.body
                }
                is EffectPatternDecision.Guard -> {
                    val before = scope.bindings.size
                    val hint = expected?.weaken(before - incoming.bindings.size)
                    val evaluated = inValueScope {
                        enterPattern(decision.success.bind(scope))
                        conditionValue(decision.condition, booleanOnly = true)
                    }
                    val success = EffectPatternContinuation(decision.success.body.span) { decision.success }
                    val control = selectObservedBoolean(evaluated, decision.condition.span, before, hint,
                        loopTail = loop != null, allowsReturn = allowsReturn,
                        positive = EffectRegionBody.Rows(success), negative = EffectRegionBody.Rows(decision.remaining))
                    return finishTailSelection(control, hint, before, regionBody.span)
                }
                is EffectPatternDecision.Split -> {
                    val depth = scope.bindings.size
                    val hint = expected?.weaken(depth - incoming.bindings.size)
                    val subject = CheckedLocal(SirValue.Local(decision.position), bound(scope.bindings.lastIndex - decision.position))
                    val type = kernel.infer(scope.context, subject.term)
                    val sort = payloadSort(type, scope.context, decision.span)
                    includePayload(sort)
                    val plan = decision.plan(scope, subject.term, type, sort)
                    val control = selectCheckedMatch(plan, decision.span, hint, loopTail = loop != null,
                        allowsReturn = allowsReturn, checked = CheckedMatchSubject(subject, type, depth, sort = sort))
                    return finishTailSelection(control, hint, depth, decision.span)
                }
            }
        }
        val block = (expression as? Expr.Block ?: Expr.Block(emptyList(), expression, expression.span)).checkAsStatementIf {
            loop != null || expected != null && kernel.whnf(scope.context, expected) == unit
        }
        val last = block.statements.lastOrNull()
        val tailReturn = (last as? ReturnStmt)?.takeIf { functionBody && block.result == null }
        val statements = if (tailReturn != null) block.statements.dropLast(1) else block.statements
        for ((index, statement) in statements.withIndex()) {
            val tailStatement = index == statements.lastIndex && block.result == null
            val guard = (statement as? ExprStmt)?.expr as? Expr.If
            if (guard != null && loop == null && reachedExit == null && (!tailStatement || tailReturn != null)) {
                val remaining = Expr.Block(statements.drop(index + 1) + listOfNotNull(tailReturn), block.result, block.span)
                // Elaborate the remaining statements in the branch that can reach them.
                val selection = when {
                    guard.elseBranch.isEmptyStatement() && guard.thenBranch.explicitlyLeavesRegion() -> guard.copy(elseBranch = remaining)
                    guard.thenBranch.isEmptyStatement() && guard.elseBranch.explicitlyLeavesRegion() -> guard.copy(thenBranch = remaining)
                    else -> null
                }
                if (selection != null) {
                    val depth = scope.bindings.size
                    val hint = expected?.weaken(depth - incoming.bindings.size)
                    val selected = select(selection, hint, allowsReturn = allowsReturn, observesGuardContinuation = true)
                    return finishTailSelection(selected, hint, depth, guard.span)
                }
            }
            when (statement) {
                is BreakStmt, is ContinueStmt -> {
                    if (!tailStatement) {
                        throw LogicDiagnostic(statement.span, "this loop transfer needs the tail of its region")
                    }
                    return transfer(if (statement is BreakStmt) LoopTransfer.EXIT else LoopTransfer.BACK, statement.span)
                }
                is ExprStmt -> if (loop != null && tailStatement) {
                    (statement.expr as? Expr.When)?.let { selection ->
                        val selected = selectCases(selection, expected = null, loopTail = true, allowsReturn = allowsReturn)
                        return complete(selected.end, null, selected.core)
                    }
                    statement.expr.effectConditional()?.let { conditional ->
                        val selected = select(conditional, expected = null, loopTail = true,
                            allowsReturn = allowsReturn && statement.expr is Expr.If)
                        return complete(selected.end, null, selected.core)
                    }
                }
                else -> Unit
            }
            elaborateStatement(statement, inFunctionFlow = allowsReturn)
        }
        val tail = tailReturn?.value ?: block.result
        val tailScope = scope.bindings.size
        val tailType = expected?.weaken(tailScope - incoming.bindings.size)
        if (tail == null) reachedExit?.let { return finishExit(it) }
        if (functionBody && certifyReturn && tail !is Expr.Throw) {
            val value = functionReturnValue(tail ?: Expr.UnitLiteral(block.span))
            return finishTailValue(value, tailType, tailScope, tail?.span ?: block.span)
        }
        if (tail == null || tail is Expr.UnitLiteral) {
            if (loop != null) return transfer(fallthrough, tail?.span ?: block.span)
            if (tailType != null && !kernel.isTypeDefEq(scope.context, tailType, unit)) {
                throw LogicDiagnostic(tail?.span ?: block.span, "this region returns Unit but its expected result type differs")
            }
            val value = PureValue(SirValue.Constructor(CorePrelude.UNIT, CorePrelude.UNIT.child("unit"),
                emptyList(), emptyList(), emptyList()), unitValue)
            return yieldNormal(value, unit, SirEffectTerminator.ReturnUnit)
        }
        if (tail is Expr.Throw) {
            raise(tail)
            return finishExit(checkNotNull(reachedExit))
        }
        val conditional = tail.effectConditional()
        val control = when {
            conditional != null -> select(conditional, tailType, booleanOnly = loop == null && tail !is Expr.If, loopTail = loop != null,
                allowsReturn = allowsReturn && tail is Expr.If, onFalse = negativeFallthrough)
            tail is Expr.When -> selectCases(tail, tailType, loopTail = loop != null, allowsReturn = allowsReturn, terminal = functionBody)
            tail is Expr.Try -> handle(tail, tailType, allowsReturn = allowsReturn)
            else -> null
        }
        if (control != null) return finishTailSelection(control, tailType, tailScope, tail.span)
        if (loop != null) {
            returnedValue(tail, tailType, inFunctionFlow = allowsReturn)
            return transfer(fallthrough, tail.span)
        }
        return finishTailValue(returnedValue(tail, tailType, inFunctionFlow = allowsReturn), tailType, tailScope, tail.span)
    }

    val region = elaborateRegion(EffectRegionBody.Source(body), parameters, workerResult, functionBody = true, inheritedWriteScope = LocalWriteScope(),
        indexedIntrinsic = indexedOperation, capturedFields = telescope.entryFields(typePrefixDepth, typePrefixDepth, parameters.bindings.size))
    // A direct field equality is also an observation. A callee may supply its
    // evidence through an abstract heap contract or a checked write frame.
    val observesField = authoredPosts.any { it is SirFieldPost }
    val preservesField = authoredPosts.any { it is SirFieldPost && it.kind == SirFieldPostKind.OLD }
    val observedCalls = authoredPosts.isNotEmpty() && effectTerminators(region.blocks).any { call ->
        val signature = when (call) {
            is SirEffectTerminator.Invoke -> bodyEmission.calls[call.instance]?.signature
            is SirEffectTerminator.InvokeBound -> bodyEmission.factories[call.target]?.method?.signature
            else -> null
        }
        val contract = signature?.contract ?: return@any false
        contract.postconditions.any { it is SirHeapPost } ||
            preservesField && contract.access?.modifies != null && contract.postconditions.none { it is SirFieldPost }
    }
    val hasObservedExits = observedCalls || authoredPosts.any { it is SirHeapPost &&
        (it.exit == SirPostExit.RAISED || it.observations.isNotEmpty()) }
    // Induction and observed calls prove field equalities over the same reached heap as the other clauses.
    val needsHeapProof = observesField && observedCalls || authoredPosts.isNotEmpty() &&
        (descent != null && bodyEmission.peers.isNotEmpty() || effectTerminators(region.blocks).any {
            it is SirEffectTerminator.Loop && it.control is SirLoopControl.Measured ||
                it is SirEffectTerminator.InvokeCallback && observesField
        })
    val postconditions: List<SirEffectPost> = when {
        needsHeapProof -> authoredPosts.mapIndexed { index, post ->
            if (post is SirFieldPost) heapPost(authoredClauses[index].expr, normalScope, SirPostExit.RETURNED) else post
        }
        hasObservedExits -> authoredPosts
        else -> authoredPosts.map { if (it is SirHeapPost) SirValuePost(it.proposition) else it }
    }
    if (bodyEmission.workUniverse != level(0) && effectTerminators(region.blocks).any { end ->
            when (end) {
                is SirEffectTerminator.Evaluate, is SirEffectTerminator.FieldRequest, is SirEffectTerminator.IndexedRequest,
                is SirEffectTerminator.Return, SirEffectTerminator.ReturnUnit, is SirEffectTerminator.Selection,
                is SirEffectTerminator.Match, is SirEffectTerminator.FunctionReturn, is SirEffectTerminator.Raise,
                is SirEffectTerminator.Handling, is SirEffectTerminator.MatchException, is SirEffectTerminator.UpcastException,
                is SirEffectTerminator.Cleanup, is SirEffectTerminator.LoopExit, is SirEffectTerminator.LoopBack,
                is SirEffectTerminator.PendingLoopBack, is SirEffectTerminator.Loop, is SirEffectTerminator.InvokeCallback,
                is SirEffectTerminator.CallbackBinding -> false
                is SirEffectTerminator.AllocateObject -> end.virtualFactories.isNotEmpty()
                is SirEffectTerminator.Invoke -> end.target in peers
                else -> true
            }
        }) {
        throw LogicDiagnostic(declaration.span,
            "higher-universe effect work supports evaluations, field requests, nonvirtual allocations, direct and callback calls, branch joins, handlers, cleanup and loops")
    }
    encodingUniverse = bodyEmission.workUniverse
    if (encodingUniverse == level(0)) {
        val dynamicTargets = effectCallbackInstances(region.blocks).mapTo(hashSetOf(), EffectCallInstance::target)
        staticCalls = effectCallInstances(region.blocks).filter { instance ->
            instance.target !in dynamicTargets && bodyEmission.calls[instance]?.signature?.staticLeaf == true
        }.mapTo(linkedSetOf(), EffectCallInstance::target)
    }
    val universeParameters = (prepared.universeParameters + terms.usedUniverses()).distinct().sorted()
    return ElaboratedEffectBody(workerCarrier(), bodyEmission.needsPeerFailureState) { error ->
        bodyEmission = bodyEmission.copy(requiredCarrier = error)
        val languageText = LymTerm.Const(LName("lym.core.String"))
        var workerAmbient = typePrefix
        val linkedSlots = IntArray(bodyEmission.slots) { -1 }
        val targets = effectCallInstances(region.blocks, staticCalls)
        for (target in targets) {
            if (target.target in peers) continue
            val call = bodyEmission.calls.getValue(target)
            linkedSlots[call.slot] = workerAmbient.bindings.size
            workerAmbient = workerAmbient.extend(null, coreCall(EffectCore.publishedCode, ambientArgs(workerAmbient)))
            val owner = (ambientArgs(workerAmbient) + bound(0)).fold(
                call.signature.ownerAccessor.copy(levels = listOf(encodingUniverse)) as LymTerm, LymTerm::App)
            val registeredOwner = call.signature.registeredOwner(workerAmbient.bindings.size - typePrefixDepth)
            workerAmbient = workerAmbient.extend(null, CorePrelude.eqType(languageText, owner, registeredOwner))
            linkedSlots[call.slot + 1] = workerAmbient.bindings.size
            val added = workerAmbient.bindings.size - typePrefixDepth
            workerAmbient = workerAmbient.extend(null, coreCall(EffectCore.registeredName,
                ambientArgs(workerAmbient) + call.argumentType.weaken(added) + call.resultFamily.weaken(added) + bound(1)))
        }
        for (target in effectBoundTargets(region.blocks)) {
            val factory = bodyEmission.factories.getValue(target)
            linkedSlots[factory.slot] = workerAmbient.bindings.size
            val types = ambientArgs(workerAmbient)
            workerAmbient = workerAmbient.extend(null, factory.method.factoryType(types[0], types[1], ::accessor))
        }
        for (target in effectCallbackInstances(region.blocks)) {
            val factory = bodyEmission.callbacks.getValue(target)
            val types = ambientArgs(workerAmbient)
            val code = workerAmbient.valueAt(linkedSlots[bodyEmission.calls.getValue(target).slot])
            linkedSlots[factory.slot] = workerAmbient.bindings.size
            val callback = factory.callback.at(workerAmbient).atUniverse(encodingUniverse)
            workerAmbient = workerAmbient.extend(null, callback.factoryType(types[0], types[1], code, ::accessor))
        }
        val adaptations = effectTerminators(region.blocks).filterIsInstance<SirEffectTerminator.AdaptCallback>()
            .sortedBy { it.ordinal }
        for (site in adaptations) {
            val factory = bodyEmission.callbackAdaptations[site.ordinal]
            linkedSlots[factory.slot] = workerAmbient.bindings.size
            val types = ambientArgs(workerAmbient)
            val adapter = factory.adapter.weaken(workerAmbient.bindings.size - typePrefixDepth)
            workerAmbient = workerAmbient.extend(null, adapter.factoryType(encodingUniverse, types[0], types[1]))
        }
        for (target in targets) {
            if (target.target !in peers) continue
            val linked = bodyEmission.peers.getValue(target.target)
            linkedSlots[linked.slot] = workerAmbient.bindings.size
            workerAmbient = workerAmbient.extend(null,
                EffectCore.functionHandle(ambientArgs(workerAmbient)[0], linked.resultFamily))
        }
        val loopScopes = mutableListOf<Pair<LogicScope, EffectPartialLoopOperands>>()
        val retainedLoops = effectPartialLoops(region.blocks)
        val loopSignatures = retainedLoops.associate { (_, control) -> control.ordinal to bodyEmission.loops[control.ordinal].core.signature }
        for ((_, control) in retainedLoops) {
            check(control.ordinal == loopScopes.size)
            val encoded = bodyEmission.loops[control.ordinal]
            linkedSlots[encoded.slot] = workerAmbient.bindings.size
            val operands = encoded.core.operands.inAmbient(loopAmbient(workerAmbient))
            loopScopes += workerAmbient to operands
            workerAmbient = workerAmbient.extend(null,
                EffectCore.functionHandle(ambientArgs(workerAmbient)[0], operands.resultFamily, encodingUniverse))
        }
        fun virtualArguments(scope: LogicScope, hiddenCount: Int): List<LymTerm> =
            linkedSlots.reversed().map { slot -> if (slot in 0 until hiddenCount) bound(scope.bindings.lastIndex - slot) else unitValue }

        val worker = bindWorkerValues(workerAmbient)
        val sourceOperands = workerValuesAt(worker, workerAmbient.bindings.size)
        val coreResult = workerResult.weaken(workerAmbient.bindings.size - typePrefixDepth, under = telescope.workerDomains.size)
        val signature = coreCall(EffectCore.computation, ambientArgs(worker) + coreResult)
        val core = region.core(EffectRegionResult(workerResult, workUniverse = encodingUniverse))
        val closedBody = if (linkedSlots.isEmpty()) core else {
            val replacements = virtualArguments(worker, workerAmbient.bindings.size) +
                ambientArgs(worker) + sourceOperands
            core.instantiateArguments(replacements)
        }
        val abstractSignature = worker.pi(signature) as LymTerm.Pi
        val abstractWorker = worker.lambda(closedBody) as LymTerm.Lam
        // Keep virtual SIR slots in the original telescope. Specialize its E binder in the Core worker only.
        fun specializeError(value: LymTerm.Lam): LymTerm.Lam = if (error == null) value else
            LymTerm.Lam(value.domain, (value.body as LymTerm.Lam).body.instantiateArguments(listOf(error)))
        val definition = if (error == null) UncheckedDeclaration(name, abstractSignature, abstractWorker,
            universeParameters = universeParameters) else {
            val signatureAfterError = (abstractSignature.codomain as LymTerm.Pi).codomain.instantiateArguments(listOf(error))
            UncheckedDeclaration(name, LymTerm.Pi(abstractSignature.domain, signatureAfterError), specializeError(abstractWorker),
                universeParameters = universeParameters)
        }
        val loopWorkers = retainedLoops.map { (_, control) ->
            val encoded = bodyEmission.loops[control.ordinal]
            val (core, _, signature) = encoded.core
            val (base, layout) = loopScopes[control.ordinal]
            val stateDomains = layout.stateDomains
            val argumentTypes = signature.captureDomains(loopAmbient(base)) + stateDomains
            val dataScope = argumentTypes.fold(base) { scope, type -> scope.extend(null, type) }
            val fixed = signature.captures.indices.map { index -> bound(argumentTypes.lastIndex - index) }
            val inScope = layout.weaken(argumentTypes.size)
            val state = inScope.stateRefinement(fixed)
            val args = stateDomains.indices.reversed().map(::bound)
            val loopScope = if (state == null) dataScope else
                dataScope.extend(null, state.goal(EffectCallOperands.pack(inScope.carriedAt(fixed), args)), isGhost = true)
            val ghost = loopScope.bindings.size - dataScope.bindings.size
            val captures = signature.captures.mapIndexed { index, value ->
                (value as SirValue.Local).index to bound(argumentTypes.lastIndex - index + ghost)
            }.toMap()
            val lexical = callerTypesAt(loopScope) + (typePrefixDepth until encoded.lexicalDepth).map { captures[it] ?: unitValue }
            val iterationState = args.map { it.weaken(ghost) } + if (state == null) emptyList() else listOf(bound(0))
            val operands = virtualArguments(loopScope, base.bindings.size) + ambientArgs(loopScope) + lexical + iterationState
            val iteration = core.instantiateArguments(operands)
            PartialLoopWorkerCandidate(control.ordinal, specializeError(loopScope.lambda(iteration) as LymTerm.Lam))
        }
        val sir = SirEffectFunction(name, parameterTypes, authoredResult, region.blocks, error ?: bodyEmission.nominalError, requirements,
            pure = declaration.isPure, coreErrorType = error, partialLoopSignatures = loopSignatures,
            contextParameters = telescope.callSignature.contextParameters, typeParameters = telescope.typeParameters,
            parameterSorts = telescope.parameterSorts, universeParameters = universeParameters, measure = prepared.signature.measure,
            declaredExceptions = prepared.declaredExceptions, entryObservations = telescope.entryObservations, staticCalls = staticCalls,
            virtualEntryRequirements = prepared.virtualEntryRequirements, certifiedResult = carried != null,
            ghostParameters = telescope.callSignature.ghostParameters)
        DeclarationCandidate.EffectProgram(sir, definition, declaration.visibility == Visibility.PUBLIC, noThrow = declaration.noThrow,
            access = access, postconditions = postconditions, loopWorkers = loopWorkers,
            terminating = declaration.requiresTermination, literalWorkers = bodyEmission.literalWorkers)
    }
}
