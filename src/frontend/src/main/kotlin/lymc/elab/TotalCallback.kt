package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.prop
import lymc.core.weaken
import lymc.frontend.SourceShape
import lymc.frontend.SourceSpan
import lymc.frontend.ast.TypeAst
import lymc.sir.EffectValueRefinement
import lymc.sir.SirValue

internal val ApplicationGroups.totalContract: SourceShape.TotalContract?
    get() = (shape as? SourceShape.Function)?.totalContract

/** The data field is the function over its authored parameters and erased premises.
 * Its property quantifies over exactly those binders and refers to that same function. */
internal fun LogicTerms.totalCallbackType(
    ast: TypeAst.Callable, outer: LogicScope, kernel: CoreTypeQueries,
): LymTerm {
    if (ast.params.isEmpty() || ast.params.any { it.isContext || it.isGhost } ||
        ast.exceptional != null || ast.throwsTypes.isNotEmpty() ||
        ast.hasAccessClause || ast.noEscape.isNotEmpty()) {
        throw LogicDiagnostic(ast.span, "a total callback needs ordinary parameters and value postconditions")
    }
    ast.requirements.firstOrNull { !it.isStatic }?.let {
        throw LogicDiagnostic(it.span, "a total callback type needs a static precondition (#requires static)")
    }
    val params = bind(outer, emptyList(), ast.params)
    val result = typeAnnotation(ast.result, params)
    val entry = bindRequirements(ast.requirements, params, ast.params.size, ghost = false).scope
    val start = outer.bindings.size
    val reply = result.weaken(ast.requirements.size)
    val function = entry.pi(reply, start)
    if (ast.ensures.isEmpty()) return function
    val rank = (kernel.whnf(outer.context, kernel.infer(outer.context, function)) as LymTerm.Sort).level
    val exit = entry.extend("result", reply)
    val goal = ContractConjunction(ast.ensures.map { post ->
        proposition(post.expr, exit).also { kernel.checkTerm(exit.context, it, prop()) }
    }).type

    // Insert f outside the entire telescope, then substitute f(args, proofs) for result.
    val width = entry.bindings.size - start
    val applied = (width - 1 downTo 0).fold(bound(width)) { f, i -> LymTerm.App(f, bound(i)) }
    val claim = goal.weaken(1, under = width + 1).instantiateArguments(listOf(applied))
    val predicate = entry.bindings.drop(start).foldRightIndexed(claim) { index, binder, tail ->
        LymTerm.Pi(binder.nameHint, binder.type.weaken(1, under = index), tail)
    }
    return EffectValueRefinement(function, LymTerm.Lam(function, predicate), rank).type
}

/** Read the checked function and its law only for a source group declaring a postcondition. */
internal fun SourceShape.TotalContract.refinement(
    kernel: CoreTypeQueries, scope: LogicScope, type: LymTerm, span: SourceSpan,
): EffectValueRefinement? {
    if (!hasPostcondition) return null
    return checkedResultRefinement(kernel, scope, type, span)
}

internal fun checkedResultRefinement(
    kernel: CoreTypeQueries, scope: LogicScope, type: LymTerm, span: SourceSpan,
): EffectValueRefinement {
    return EffectValueRefinement.read(kernel.whnf(scope.context, type))
        ?: throw LogicDiagnostic(span, "a total callback postcondition needs evidence for the selected function")
}

/** Apply the public law to the closed function, then prove its result while the
 * local witnesses are in scope. The block closes the proof over the same lets. */
internal fun LogicTerms.totalCallbackEvidence(
    kernel: CoreTypeQueries, outer: LogicScope, entry: LogicScope, frame: BlockFrame<PureValue>, result: PureValue,
    refinement: EffectValueRefinement, span: SourceSpan,
): LymTerm {
    val function = entry.lambda(frame.closeTerm(result.term, PureValue::term), outer.bindings.size)
    var claim = kernel.whnf(outer.context, refinement.goal(function))
    for (index in outer.bindings.size until entry.bindings.size) {
        claim = (claim as? LymTerm.Pi)?.codomain
            ?: throw LogicDiagnostic(span, "total callback postcondition does not match the argument group")
    }
    return returnEvidence(frame.scope, result, claim.weaken(frame.bindings.size))
        ?: throw LogicDiagnostic(span, "cannot establish the total callback postcondition for this result")
}

internal fun EffectValueRefinement.certified(lambda: PureValue, law: LymTerm): PureValue {
    val packed = SirValue.Constructor(EffectValueRefinement.family, constructor.name, constructor.levels,
        listOf(data, predicate), listOf(lambda.sir, SirValue.Proof(law)))
    return PureValue(packed, pack(lambda.term, law))
}
