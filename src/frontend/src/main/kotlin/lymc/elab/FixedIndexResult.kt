package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken

internal data class FixedIndexResult(val carrier: LymTerm, val level: CoreLevel, val family: LymTerm)

/** Abstract the index and subject together, specializing the result at each index constructor. */
internal fun fixedIndexResult(
    kernel: CoreTypeQueries,
    outer: CoreContext,
    index: LymTerm,
    subject: LymTerm,
    subjectPosition: Int?,
    subjectTypeAtIndex: LymTerm,
    expected: LymTerm,
    visible: (LName) -> Boolean,
): FixedIndexResult? {
    val carrier = kernel.infer(outer, index)
    val (familyHead, parameters) = familyApplication(kernel.whnf(outer, carrier))
    val data = familyHead?.let { kernel.environment.lookupInductive(it.name) } ?: return null
    val recursor = data.recursor
    val motiveParameter = recursor.motiveLevelParameter ?: return null
    if (recursor.indexCount != 0 || recursor.blockInductiveNames.size != 1 || !visible(recursor.recursorName)) return null
    val (constructor, arguments) = familyApplication(kernel.whnf(outer, index))
    val layout = recursor.constructorCases.singleOrNull { it.constructorName == constructor?.name } ?: return null
    val fields = arguments.drop(recursor.parameterCount).map { it as? LymTerm.BVar ?: return null }
    if (fields.size != layout.fieldCount || fields.distinct().size != fields.size) return null

    val resultSort = kernel.whnf(outer, kernel.infer(outer, expected)) as LymTerm.Sort
    val resultAtIndex = LymTerm.Pi("subject", subjectTypeAtIndex, resultSort)
    val indexed = outer.extend("index", carrier)
    val resultFamilySort = kernel.whnf(indexed, kernel.infer(indexed, resultAtIndex)) as LymTerm.Sort
    val familyLevels = data.universeParameters.zip(familyHead.levels).toMap()
    val recursorLevels = recursor.universeParameters.map {
        if (it == motiveParameter) resultFamilySort.level else familyLevels.getValue(it)
    }
    var term: LymTerm = LymTerm.Const(recursor.recursorName, recursorLevels)
    var signature = kernel.infer(outer, term)
    fun apply(argument: LymTerm) {
        val binder = kernel.whnf(outer, signature) as LymTerm.Pi
        kernel.checkTerm(outer, argument, binder.domain)
        term = LymTerm.App(term, argument)
        signature = binder.codomain.instantiateArguments(listOf(argument))
    }
    val family = try {
        for (parameter in parameters) apply(parameter)
        apply(LymTerm.Lam("index", carrier, resultAtIndex))
        for (case in recursor.constructorCases) {
            var type = (kernel.whnf(outer, signature) as LymTerm.Pi).domain
            var scope = outer
            val binders = List(case.fieldCount + case.recursiveFields.size) {
                val binder = kernel.whnf(scope, type) as LymTerm.Pi
                scope = scope.extend(binder.nameHint, binder.domain)
                type = binder.codomain
                binder
            }
            val subjectBinder = kernel.whnf(scope, type) as LymTerm.Pi
            val depth = binders.size
            val body = if (case.constructorName == layout.constructorName) {
                val substitutions = MutableList<LymTerm>(outer.size) { position -> bound(outer.size + depth - position) }
                for ((offset, field) in fields.withIndex()) {
                    val position = offset + case.recursiveFields.count { it.fieldOffset < offset }
                    substitutions[outer.size - 1 - field.index] = bound(depth - position)
                }
                if (subjectPosition != null) substitutions[subjectPosition] = bound(0)
                expected.instantiateArguments(substitutions)
            } else {
                // The index equation rules out these cases. Keep a well-typed constant result there.
                expected.weaken(depth + 1)
            }
            val branch: LymTerm = LymTerm.Lam(subjectBinder.nameHint, subjectBinder.domain, body)
            apply(binders.foldRight(branch) { binder, result -> LymTerm.Lam(binder.nameHint, binder.domain, result) })
        }
        val candidate = LymTerm.Lam("index", carrier, LymTerm.App(term.weaken(1), bound(0)))
        val specialized = LymTerm.App(LymTerm.App(candidate, index), subject)
        candidate.takeIf { kernel.isTypeDefEq(outer, specialized, expected) }
    } catch (_: CoreKernelException) {
        // A captured local may depend on the fixed index independently of the scrutinee.
        null
    } ?: return null
    val sort = kernel.whnf(outer, kernel.infer(outer, carrier)) as LymTerm.Sort
    return FixedIndexResult(carrier, sort.level, family)
}
