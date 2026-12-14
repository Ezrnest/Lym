package lymc.elab

import lymc.core.CoreBinding
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.withoutInnerBinders

internal sealed interface RecursiveTarget {
    val genericParameterCount: Int
    val arity: Int
    val subjectOperand: Int
}

/** Both structural and well-founded recursion abstract the same dependent telescope. */
internal class RecursiveParameters(
    val scope: LogicScope,
    val prefix: LogicScope,
    val subjectPosition: Int,
    val subject: CoreBinding,
    val otherParameters: List<Int>,
    /** The result and generalized value parameters scoped under the static prefix and the subject. */
    val resultFamily: LymTerm,
) {
    fun parameter(position: Int): LymTerm = bound(scope.bindings.lastIndex - position)
}

internal fun recursiveParameters(
    scope: LogicScope, result: LymTerm, staticCount: Int, position: Int,
): RecursiveParameters? {
    val binding = scope.bindings[position]
    // The recursor binds its subject before the generalized ordinary parameters.
    val subjectType = binding.type.withoutInnerBinders(position - staticCount) ?: return null
    val prefix = scope.bindings.take(staticCount).foldIndexed(LogicScope()) { index, current, parameter ->
        val depth = scope.contextDepthOf(index)
        current.extend(parameter.nameHint, parameter.type, isContext = depth != null, contextBinderDepth = depth ?: 0)
    }
    val others = (staticCount until scope.bindings.size).filter { it != position }
    fun afterSubjectMove(index: Int): Int = when {
        index == position -> staticCount
        index in staticCount until position -> index + 1
        else -> index
    }
    fun rebase(term: LymTerm, oldDepth: Int, newDepth: Int): LymTerm {
        if (position == staticCount) return term
        return term.instantiateArguments(List(oldDepth) { index -> bound(newDepth - 1 - afterSubjectMove(index)) })
    }
    val output = rebase(result, scope.bindings.size, scope.bindings.size)
    val family = others.foldRight(output) { index, rest ->
        val parameter = scope.bindings[index]
        LymTerm.Pi(parameter.nameHint, rebase(parameter.type, index, afterSubjectMove(index)), rest)
    }
    return RecursiveParameters(scope, prefix, position, CoreBinding(binding.nameHint, subjectType), others, family)
}
