package lymc.elab

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.prop
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.WellFoundedDecreaseClause
import lymc.signature.preludeName
import lymc.sir.SirValue

internal val wellFoundedRecursor = preludeName("lym.logic.wellfounded.wellFoundedRec")
internal val measureRecursor = preludeName("lym.math.nat.recursion.measureRec")

// A dependent match can rebind the recursive callback at a refined current index.
// Give it an internal name so it follows the same telescope as any later parameter.
private const val callback = "\$wellFoundedCall"

internal class WellFoundedCall(
    private val root: RecursiveParameters,
    private val inputs: WellFoundedInputs,
) : RecursiveTarget {
    override val genericParameterCount = root.prefix.bindings.size
    override val arity = root.scope.bindings.size - genericParameterCount

    fun edge(terms: LogicTerms, scope: LogicScope, call: SourceSpan, argument: (Int) -> SourceSpan): LogicArgument {
        val span = inputs.positions.singleOrNull()?.let { argument(it - genericParameterCount) } ?: call
        return LogicArgument(span) { goal ->
            terms.decreaseEvidence(scope, checkNotNull(goal))
                ?: throw LogicDiagnostic(span, "recursive call needs a proof of the declared decrease at these arguments")
        }
    }

    /** The callback takes the index first. Abstract the actual call in source order
     * so that no value is duplicated or moved past another argument. */
    fun reference(
        scope: LogicScope, kernel: CoreTypeQueries, span: SourceSpan,
        operand: (LogicScope, Int, SourceSpan, Int) -> SirValue,
    ): PureValue {
        val function = scope.local(callback) ?: throw LogicDiagnostic(span, "recursive callback is not available here")
        val slot = checkNotNull(scope.localPosition(function))
        if (arity == 1) return PureValue(SirValue.Local(slot), function)
        val signature = kernel.whnf(scope.context, kernel.infer(scope.context, function)) as LymTerm.Pi
        val nextContext = scope.context.extend(null, signature.domain)
        val edge = (kernel.whnf(nextContext, signature.codomain) as LymTerm.Pi).domain
        val start = scope.bindings.size
        var local = scope
        for (i in 0 until arity) {
            val parameter = root.scope.bindings[genericParameterCount + i]
            local = local.extend(null, parameter.type.weaken(start - genericParameterCount, under = i))
        }
        fun destination(position: Int) = start + position - genericParameterCount
        val positions = inputs.positions.map(::destination)
        val child = inputs.term(local, positions)
        val premise = edge.instantiateArguments(listOf(child), addedBinders = arity)
        local = local.extend(null, premise)
        val rest = listOf(start + arity) + root.otherParameters.map(::destination)
        val invoke: LymTerm = LymTerm.App(local.valueAt(slot), child.weaken(1))
        val body = rest.fold(invoke) { applied, position -> LymTerm.App(applied, local.valueAt(position)) }
        val values = listOf(inputs.construct(local, positions)) + rest.map { operand(local, it, span, genericParameterCount) }
        return local.abstractStep(start, PureValue(SirValue.Apply(SirValue.Local(slot), values), body))
    }
}

private class RecursionOperator(
    val name: LName, val types: List<LymTerm>, val inputs: List<PureValue>,
)

internal class RecursionWitness(val relation: LymTerm, val tree: LymTerm)

internal fun recursionWitness(
    terms: LogicTerms, kernel: CoreTypeQueries, scope: LogicScope, staticCount: Int, clause: WellFoundedDecreaseClause,
    carrier: LymTerm, universe: CoreLevel, input: LymTerm,
): RecursionWitness {
    // Resolve in the original scope first. A local relation can shadow a global
    // one even if it is subsequently rejected as a varying argument.
    val relationType = LymTerm.Pi(carrier, LymTerm.Pi(carrier.weaken(1), prop()))
    val relation = terms.expr(clause.relation, scope, relationType)
    kernel.checkArgument(scope.context, relation, relationType, clause.relation.span) {
        "#decreases needs a binary relation on the decreasing parameter type"
    }
    if (relation.withoutInnerBinders(scope.bindings.size - staticCount) == null) {
        throw LogicDiagnostic(clause.relation.span, "the relation must be fixed across recursive calls")
    }
    val tree: LymTerm = LymTerm.Const(LName("lym.logic.wellfounded.AccessibilityTree"), listOf(universe))
    val access = listOf(carrier, relation, input).fold(tree, LymTerm::App)
    val witness = terms.expr(clause.witness, scope, access)
    kernel.checkArgument(scope.context, witness, access, clause.witness.span) {
        "#decreases needs an AccessibilityTree for the declared relation and entry argument"
    }
    return RecursionWitness(relation, witness)
}

private fun recursiveStep(
    terms: LogicTerms, kernel: CoreTypeQueries, root: RecursiveParameters, inputs: WellFoundedInputs,
    stepType: LymTerm, end: Int, body: Expr,
): PureValue {
    val scope = root.scope
    val start = scope.bindings.size
    val count = root.prefix.bindings.size
    var step = scope.leaveValueBlock(root.prefix).hideBindings((count until start).toList())
    fun bind(name: String?, type: LymTerm, source: Int? = null) {
        val depth = source?.let(scope::contextDepthOf)
        step = step.extend(name, type, isContext = depth != null, contextBinderDepth = depth ?: 0,
            parameterGroups = source?.let { scope.groupedParameters[it] })
        if (source != null && source >= end) step = step.withFact(bound(0))
    }
    val subject = kernel.whnf(step.context, stepType) as LymTerm.Pi
    var target = subject.codomain
    bind(root.subject.nameHint, subject.domain, inputs.positions.singleOrNull())

    // For a product, give the body separate binders for its fields. Rebind the
    // callback under them so a match can refine both the current measure and
    // every dependent parameter. Only projections occur in the rank and motive.
    val outer = if (inputs.positions.size == 1) null else {
        val raw = kernel.whnf(step.context, target) as LymTerm.Pi
        bind(null, raw.domain)
        val outer = step
        step = step.hideBindings(listOf(start, start + 1))
        inputs.positions.forEachIndexed { field, position ->
            bind(scope.bindings[position].nameHint, inputs.fieldType(step, field), position)
        }
        val slots = (outer.bindings.size until step.bindings.size).toList()
        val index = inputs.term(step, slots)
        target = target.instantiateArguments(listOf(index), addedBinders = step.bindings.size - start)
        outer
    }
    fun parameter(name: String?, source: Int? = null) {
        val binder = kernel.whnf(step.context, target) as LymTerm.Pi
        bind(name, binder.domain, source)
        target = binder.codomain
    }
    parameter(callback)
    for (other in root.otherParameters) parameter(scope.bindings[other].nameHint, other)
    terms.totalDefinition = checkNotNull(terms.totalDefinition).copy(wellFounded = WellFoundedCall(root, inputs))
    val value = terms.programValue(body, step, target, count, tailPosition = true)
    val action = step.abstractStep(outer?.bindings?.size ?: start, value)
    if (outer == null) return action
    val arguments = inputs.projections(outer, start) + PureValue(SirValue.Local(start + 1), bound(0))
    val application = PureValue(SirValue.Apply(action.sir, arguments.map { it.sir }),
        arguments.fold(action.term) { function, argument -> LymTerm.App(function, argument.term) })
    return outer.abstractStep(start, application)
}

private fun LogicScope.abstractStep(from: Int, body: PureValue) =
    PureValue(SirValue.Lambda(bindings.drop(from).map { it.type }, body.sir), lambda(body.term, from))

/** Build an ordinary call to the checked library recursor. Its step returns a
 * function over the other value arguments followed by all precondition proofs. */
internal fun wellFoundedProgram(
    terms: LogicTerms,
    kernel: CoreTypeQueries,
    scope: LogicScope,
    result: LymTerm,
    span: SourceSpan,
    declaration: FunDecl,
    body: Expr,
): PureProgramBody {
    val count = declaration.typeParams.size
    val end = count + declaration.params.size
    val clause = declaration.wellFoundedDecrease
    val measure = declaration.decreases?.let {
        val nat = LymTerm.Const(CorePrelude.NAT)
        terms.expr(it.expr, scope, nat).also { value ->
            kernel.checkArgument(scope.context, value, nat, it.span) { "#decreases needs a Nat measure" }
        }
    }
    val positions = if (clause != null) listOf(scope.lastNamedPosition(clause.parameter)) else {
        val rank = checkNotNull(measure)
        (count until scope.bindings.size).filter { rank.usesOuterBinder(scope.bindings.lastIndex - it) }
            .ifEmpty { throw LogicDiagnostic(span, "a total program measure must depend on an ordinary parameter") }
    }
    if (positions.any { it !in count until end }) {
        throw LogicDiagnostic(span, "#decreases needs the name of a value parameter")
    }
    val inputs = WellFoundedInputs(kernel, scope, count, positions, { terms.effectArgumentAccessor(it, span) }, span)
    val root = inputs.parameters(result)
    val start = scope.bindings.size
    val carrier = root.subject.type.weaken(start - count)
    val at = root.prefix.extend(root.subject.nameHint, root.subject.type)
    val resultSort = kernel.whnf(at.context, kernel.infer(at.context, root.resultFamily)) as LymTerm.Sort
    val motive = LymTerm.Lam(root.subject.type, root.resultFamily).weaken(start - count)
    val levels = listOf(inputs.universe, resultSort.level)
    val input = inputs.initial()
    val operator = if (clause != null) {
        val witness = recursionWitness(terms, kernel, scope, count, clause, carrier, inputs.universe, input.term)
        RecursionOperator(wellFoundedRecursor, listOf(carrier, witness.relation, motive), listOf(
            input, PureValue(SirValue.Ghost(witness.tree), witness.tree)))
    } else {
        RecursionOperator(measureRecursor, listOf(carrier, motive, inputs.rank(checkNotNull(measure))), listOf(input))
    }
    val head: LymTerm = LymTerm.Const(operator.name, levels)
    val prefix = (operator.types + operator.inputs.map { it.term }).fold(head, LymTerm::App)
    val stepType = (kernel.whnf(scope.context, kernel.infer(scope.context, prefix)) as LymTerm.Pi).domain
    val action = recursiveStep(terms, kernel, root, inputs, stepType, end, body)
    kernel.checkArgument(scope.context, action.term, stepType, body.span)
    val invocation = SirValue.Call(operator.name, levels, operator.types, operator.inputs.map { it.sir } + action.sir)
    val recursion: LymTerm = LymTerm.App(prefix, action.term)
    val applied = root.otherParameters.fold(recursion) { function, i ->
        LymTerm.App(function, root.parameter(i))
    }
    val program = if (root.otherParameters.isEmpty()) invocation else SirValue.Apply(invocation,
        root.otherParameters.map { terms.caseOperand(scope, it, span, count) })
    return PureProgramBody(PureValue(program, applied))
}
