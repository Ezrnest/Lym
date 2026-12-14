package lymc.sir

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreRecursor
import lymc.core.CoreRecursorCase
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArgumentsUnder
import lymc.core.weaken

/** Conditions live under the fresh indices, subject and earlier conditions.
 * Their witnesses live at the original call. A missing arm supplies a function
 * from its actual fields and the specialized conditions to False. */
class FieldMatchCoverage(
    val conditions: List<LymTerm>,
    val witnesses: List<LymTerm>,
    val exclusions: Map<LName, LymTerm>,
) {
    init { require(conditions.isNotEmpty() && conditions.size == witnesses.size && exclusions.isNotEmpty()) }

    /** The body is under all index, subject and condition binders. */
    fun requireConditions(body: LymTerm): LymTerm =
        conditions.foldRight(body) { premise, result -> LymTerm.Pi(premise, result) }

    fun liftMotive(arity: Int, motive: LymTerm): LymTerm =
        motive.replaceBody(arity, requireConditions(motive.underLambdas(arity).weaken(conditions.size)))

    fun apply(
        kernel: CoreTypeQueries, scope: CoreContext, recursor: CoreRecursor, levels: List<CoreLevel>,
        parameters: List<LymTerm>, motive: LymTerm, arms: List<LymTerm>, indices: List<LymTerm>, subject: LymTerm,
    ): LymTerm {
        val familyLevels = levels.filterIndexed { index, _ ->
            recursor.universeParameters[index] != recursor.motiveLevelParameter
        }
        val level = levels[recursor.universeParameters.indexOf(checkNotNull(recursor.motiveLevelParameter))]
        var body = motive.underLambdas(indices.size + 1)
        repeat(conditions.size) { body = (body as LymTerm.Pi).codomain }
        val selected = arms.iterator()
        val branches = recursor.matchCases.map { case ->
            val branch = IndexedFieldCase(kernel, scope, case, familyLevels, parameters, indices.size, conditions)
            val impossible = exclusions[case.constructorName]
            val value = if (impossible == null) {
                selected.next().underLambdas(case.fieldCount).weaken(conditions.size)
            } else {
                val proof = impossible.underLambdas(branch.binders.size)
                val result = branch.atConstructor(body, conditions.size)
                val eliminate = LymTerm.Const(CorePrelude.FALSE_PROP.child("rec"), listOf(level))
                val target = LymTerm.Lam(CorePrelude.falseType(), result.weaken(1))
                LymTerm.App(LymTerm.App(eliminate, target), proof)
            }
            branch.close(value)
        }
        require(!selected.hasNext())
        val applied = recursor.applyFieldMatch(levels, parameters, motive, branches, indices, subject)
        return witnesses.fold(applied, LymTerm::App)
    }
}

/** Reopen a constructor without its implicit recursive results. This context
 * can be reused for a computation and for a proof with a different motive. */
class IndexedFieldCase(
    kernel: CoreTypeQueries, scope: CoreContext, case: CoreRecursorCase, levels: List<CoreLevel>,
    parameters: List<LymTerm>, indexCount: Int, conditions: List<LymTerm>,
) {
    private val fields = case.fieldCount
    private val inputs: List<LymTerm>
    val binders: List<CoreBinding>

    init {
        val head = LymTerm.Const(case.constructorName, levels)
        val applied = parameters.fold(head as LymTerm, LymTerm::App)
        var type = kernel.infer(scope, applied)
        var inner = scope
        val telescope = ArrayList<CoreBinding>(fields + conditions.size)
        repeat(fields) {
            val binder = kernel.whnf(inner, type) as LymTerm.Pi
            telescope.add(CoreBinding(binder.nameHint, binder.domain))
            inner = inner.extend(binder.nameHint, binder.domain)
            type = binder.codomain
        }
        var result = kernel.whnf(inner, type)
        val indices = List(indexCount) {
            val application = result as LymTerm.App
            result = application.function
            application.argument
        }.asReversed()
        val instance = (fields - 1 downTo 0).fold(applied.weaken(fields)) { f, i -> LymTerm.App(f, bound(i)) }
        inputs = indices + instance
        for ((i, condition) in conditions.withIndex()) telescope.add(CoreBinding(null, atConstructor(condition, i)))
        binders = telescope
    }

    fun atConstructor(term: LymTerm, under: Int = 0): LymTerm =
        term.weaken(fields, under = inputs.size + under).instantiateArgumentsUnder(inputs, under)

    fun close(term: LymTerm): LymTerm =
        binders.foldRight(term) { binder, body -> LymTerm.Lam(binder.nameHint, binder.type, body) }
}

private fun LymTerm.underLambdas(count: Int): LymTerm {
    var body = this
    repeat(count) { body = (body as LymTerm.Lam).body }
    return body
}

private fun LymTerm.replaceBody(count: Int, replacement: LymTerm): LymTerm {
    if (count == 0) return replacement
    val binder = this as LymTerm.Lam
    return LymTerm.Lam(binder.nameHint, binder.domain, binder.body.replaceBody(count - 1, replacement))
}
