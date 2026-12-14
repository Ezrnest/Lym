package lymc.elab

import lymc.core.CoreBinding
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.core.withoutInnerBinders

internal sealed interface RecursiveTarget {
    val genericParameterCount: Int
    val arity: Int
}

/** Both structural and well-founded recursion abstract the same dependent telescope. */
internal class RecursiveParameters(
    val scope: LogicScope,
    val prefix: LogicScope,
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
    return recursiveParameters(scope, result, staticCount, CoreBinding(binding.nameHint, subjectType), mapOf(position to bound(0)))
}

/** Replace all carried parameters by projections in the static prefix extended
 * by the subject. The remaining arguments keep their source order. */
internal fun recursiveParameters(
    scope: LogicScope, result: LymTerm, staticCount: Int, subject: CoreBinding, fields: Map<Int, LymTerm>,
): RecursiveParameters {
    val prefix = scope.bindings.take(staticCount).foldIndexed(LogicScope()) { index, current, parameter ->
        val depth = scope.contextDepthOf(index)
        current.extend(parameter.nameHint, parameter.type, isContext = depth != null, contextBinderDepth = depth ?: 0)
    }
    val others = (staticCount until scope.bindings.size).filter { it !in fields }
    val first = staticCount + 1
    val slots = IntArray(scope.bindings.size) { it }
    others.forEachIndexed { index, source -> slots[source] = first + index }
    val unchanged = fields.size == 1 && fields[staticCount] == bound(0)
    fun rebase(term: LymTerm, oldDepth: Int, newDepth: Int): LymTerm {
        if (unchanged) return term
        return term.instantiateArguments(List(oldDepth) { index ->
            fields[index]?.weaken(newDepth - first) ?: bound(newDepth - 1 - slots[index])
        })
    }
    val output = rebase(result, scope.bindings.size, first + others.size)
    val family = others.foldRight(output) { index, rest ->
        val parameter = scope.bindings[index]
        LymTerm.Pi(parameter.nameHint, rebase(parameter.type, index, slots[index]), rest)
    }
    return RecursiveParameters(scope, prefix, subject, others, family)
}
