package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.usesOuterBinder
import lymc.elab.proof.Equality
import lymc.elab.proof.RewriteDirection
import lymc.elab.proof.rewriteEqualityGoal
import lymc.frontend.SourceSpan
import lymc.sir.EffectCore
import lymc.sir.EffectMeasure
import lymc.sir.EffectRecursionOrder

internal class EffectDescent(
    private val terms: LogicTerms, private val kernel: CoreTypeQueries,
    private val measure: EffectMeasure, private val caller: LName, peers: List<LName>,
    private val parameters: IntRange, private val entrySize: Int,
) {
    private val order = if (measure is EffectMeasure.Natural) EffectRecursionOrder(peers) else null

    private fun measured(position: Int) = position in parameters &&
        measure.uses(position - EffectCore.ambientBinders, entrySize - EffectCore.ambientBinders)

    /** Follow only fields of a matched measure input. The match equations in
     * the scope run from the innermost constructor out to the original slot. */
    fun observes(scope: LogicScope, position: Int): Boolean {
        if (position < entrySize) return measured(position)
        val fields = mutableSetOf(position)
        for (path in scope.constructorEquations()) {
            val equality = Equality.read(kernel.infer(scope.context, path)) ?: continue
            val subject = scope.localPosition(equality.left) ?: continue
            if (fields.none { equality.right.usesOuterBinder(scope.bindings.lastIndex - it) }) continue
            if (measured(subject)) return true
            fields.add(subject)
        }
        return false
    }

    fun proof(scope: LogicScope, target: LName, child: LymTerm, current: LymTerm, span: SourceSpan): LymTerm {
        fun direct(goal: LymTerm): LymTerm? = when (measure) {
            is EffectMeasure.Relational -> terms.decreaseEvidence(scope, goal)
            is EffectMeasure.Natural -> terms.assumption(scope, goal) ?: terms.naturalReflexivity(scope, goal, child)
        }
        fun prove(goal: LymTerm): LymTerm? {
            direct(goal)?.let { return it }
            // Specialize the outer subject before any of its fields. Rebuild
            // the original goal with checked transports in the opposite order.
            var pending = goal
            val transports = mutableListOf<LymTerm>()
            val paths = scope.constructorEquations().toList()
            for (path in paths.asReversed()) {
                val equality = Equality.read(kernel.infer(scope.context, path)) ?: continue
                val subject = scope.localPosition(equality.left) ?: continue
                if (!pending.usesOuterBinder(scope.bindings.lastIndex - subject) || !observes(scope, subject)) continue
                val rewritten = rewriteEqualityGoal(kernel, scope.context, pending, equality, path,
                    RewriteDirection.FORWARD) ?: continue
                transports.add(rewritten.transport)
                pending = rewritten.goal
                direct(pending)?.let { return transports.foldRight(it, LymTerm::App) }
            }
            return scope.localEvidence().firstNotNullOfOrNull { evidence ->
                if (evidence in paths) return@firstNotNullOfOrNull null
                val equality = Equality.read(kernel.infer(scope.context, evidence)) ?: return@firstNotNullOfOrNull null
                val position = scope.localPosition(equality.left) ?: return@firstNotNullOfOrNull null
                if (!measured(position)) return@firstNotNullOfOrNull null
                val rewritten = rewriteEqualityGoal(kernel, scope.context, goal, equality, evidence,
                    RewriteDirection.FORWARD) ?: return@firstNotNullOfOrNull null
                direct(rewritten.goal)?.let { proof -> LymTerm.App(rewritten.transport, proof) }
            }
        }
        if (measure is EffectMeasure.Relational) {
            return prove(measure.goal(child, current))
                ?: throw LogicDiagnostic(span, "recursive call to '$target' needs evidence of the declared decrease at its actual argument")
        }
        val relation = checkNotNull(order).relation(caller, target)
        prove(relation.goal(child, current))?.let { return it }
        if (relation == EffectRecursionOrder.Relation.AT_MOST) {
            val strict = prove(EffectRecursionOrder.Relation.SMALLER.goal(child, current))
            if (strict != null) return listOf(child, current, strict).fold(
                LymTerm.Const(EffectRecursionOrder.weakenStrict) as LymTerm, LymTerm::App)
            throw LogicDiagnostic(span, "recursive call to later member '$target' needs evidence that its actual measure does not increase")
        }
        throw LogicDiagnostic(span, "recursive call to '$target' needs evidence that its actual measure decreases")
    }
}
