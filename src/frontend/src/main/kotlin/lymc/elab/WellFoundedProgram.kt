package lymc.elab

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.dataUniverse
import lymc.core.instantiateArguments
import lymc.core.normalize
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

internal class WellFoundedCall(private val root: RecursiveParameters) : RecursiveTarget {
    override val genericParameterCount = root.prefix.bindings.size
    override val arity = root.scope.bindings.size - genericParameterCount
    override val subjectOperand = root.subjectPosition - genericParameterCount

    fun edge(terms: LogicTerms, scope: LogicScope, span: SourceSpan) = LogicArgument(span) { goal ->
        terms.decreaseEvidence(scope, checkNotNull(goal))
            ?: throw LogicDiagnostic(span, "recursive call needs a proof of the declared decrease at this argument")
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
        val next = local.valueAt(start + subjectOperand)
        val premise = edge.weaken(arity, under = 1).instantiateArguments(listOf(next))
        local = local.extend(null, premise)
        val inputs = listOf(start + subjectOperand, start + arity) + root.otherParameters.map { start + it - genericParameterCount }
        val body = inputs.fold(local.valueAt(slot)) { applied, position -> LymTerm.App(applied, local.valueAt(position)) }
        val applied = SirValue.Apply(SirValue.Local(slot), inputs.map { operand(local, it, span, genericParameterCount) })
        return PureValue(SirValue.Lambda(local.bindings.drop(start).map { it.type }, applied), local.lambda(body, start))
    }
}

private class RecursionOperator(
    val name: LName, val types: List<LymTerm>, val inputs: List<PureValue>,
)

private fun relationOperator(
    terms: LogicTerms, kernel: CoreTypeQueries, root: RecursiveParameters, clause: WellFoundedDecreaseClause,
    carrier: LymTerm, universe: CoreLevel, motive: LymTerm,
): RecursionOperator {
    val scope = root.scope
    // Resolve in the original scope first. A local relation can shadow a global
    // one even if it is subsequently rejected as a varying argument.
    val relationType = LymTerm.Pi(carrier, LymTerm.Pi(carrier.weaken(1), prop()))
    val relation = terms.expr(clause.relation, scope, relationType)
    kernel.checkArgument(scope.context, relation, relationType, clause.relation.span) {
        "#decreases needs a binary relation on the decreasing parameter type"
    }
    if (relation.withoutInnerBinders(scope.bindings.size - root.prefix.bindings.size) == null) {
        throw LogicDiagnostic(clause.relation.span, "the relation must be fixed across recursive calls")
    }
    val input = root.parameter(root.subjectPosition)
    val tree: LymTerm = LymTerm.Const(LName("lym.logic.wellfounded.AccessibilityTree"), listOf(universe))
    val access = listOf(carrier, relation, input).fold(tree, LymTerm::App)
    val witness = terms.expr(clause.witness, scope, access)
    kernel.checkArgument(scope.context, witness, access, clause.witness.span) {
        "#decreases needs an AccessibilityTree for the declared relation and entry argument"
    }
    return RecursionOperator(wellFoundedRecursor, listOf(carrier, relation, motive), listOf(
        PureValue(SirValue.Local(root.subjectPosition), input), PureValue(SirValue.Ghost(witness), witness)))
}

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
    val position = if (clause != null) scope.lastNamedPosition(clause.parameter) else {
        val rank = checkNotNull(measure)
        (count until scope.bindings.size).singleOrNull { rank.usesOuterBinder(scope.bindings.lastIndex - it) }
            ?: throw LogicDiagnostic(span, "a total program measure must depend on one ordinary parameter")
    }
    if (position !in count until end) {
        throw LogicDiagnostic(span, "#decreases needs the name of a value parameter")
    }
    val root = recursiveParameters(scope, result, count, position)
        ?: throw LogicDiagnostic(span, "the decreasing parameter type must be fixed across recursive calls")
    val start = scope.bindings.size
    val carrier = root.subject.type.weaken(start - count)
    val sort = kernel.whnf(scope.context, kernel.infer(scope.context, carrier)) as? LymTerm.Sort
    val universe = sort?.level?.normalize()?.dataUniverse()
    if (universe == null || kernel.isTypeBinding(scope.context, carrier)) {
        throw LogicDiagnostic(span, "the decreasing parameter must have a data type")
    }
    val at = root.prefix.extend(root.subject.nameHint, root.subject.type)
    val resultSort = kernel.whnf(at.context, kernel.infer(at.context, root.resultFamily)) as LymTerm.Sort
    val motive = LymTerm.Lam(root.subject.type, root.resultFamily).weaken(start - count)
    val levels = listOf(universe, resultSort.level)
    val operator = if (clause != null) relationOperator(terms, kernel, root, clause, carrier, universe, motive)
    else {
        val input = root.parameter(position)
        val rank = LymTerm.Lam(carrier, checkNotNull(measure?.abstractOccurrences(input)))
        RecursionOperator(measureRecursor, listOf(carrier, motive, rank), listOf(PureValue(SirValue.Local(position), input)))
    }
    val head: LymTerm = LymTerm.Const(operator.name, levels)
    val prefix = (operator.types + operator.inputs.map { it.term }).fold(head, LymTerm::App)
    val stepType = (kernel.whnf(scope.context, kernel.infer(scope.context, prefix)) as LymTerm.Pi).domain
    var step = scope.leaveValueBlock(root.prefix).hideBindings((count until start).toList())
    var target = stepType
    fun bind(name: String?, source: Int? = null) {
        val binder = kernel.whnf(step.context, target) as LymTerm.Pi
        val depth = source?.let(scope::contextDepthOf)
        step = step.extend(name, binder.domain, isContext = depth != null, contextBinderDepth = depth ?: 0,
            parameterGroups = source?.let { scope.groupedParameters[it] })
        if (source != null && source >= end) step = step.withFact(bound(0))
        target = binder.codomain
    }
    bind(root.subject.nameHint, position)
    bind(callback)
    for (other in root.otherParameters) bind(scope.bindings[other].nameHint, other)

    terms.totalDefinition = checkNotNull(terms.totalDefinition).copy(wellFounded = WellFoundedCall(root))
    val value = terms.programValue(body, step, target, count, tailPosition = true)
    val action = step.lambda(value.term, start)
    kernel.checkArgument(scope.context, action, stepType, body.span)
    val actionSir = SirValue.Lambda(step.bindings.drop(start).map { it.type }, value.sir)
    val invocation = SirValue.Call(operator.name, levels, operator.types, operator.inputs.map { it.sir } + actionSir)
    val recursion: LymTerm = LymTerm.App(prefix, action)
    val applied = root.otherParameters.fold(recursion) { function, i ->
        LymTerm.App(function, root.parameter(i))
    }
    val program = if (root.otherParameters.isEmpty()) invocation else SirValue.Apply(invocation,
        root.otherParameters.map { terms.caseOperand(scope, it, span, count) })
    return PureProgramBody(PureValue(program, applied))
}
