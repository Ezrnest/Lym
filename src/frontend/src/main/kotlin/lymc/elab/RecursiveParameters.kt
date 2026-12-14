package lymc.elab

import lymc.core.CoreBinding
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.frontend.SourceSpan

internal sealed interface RecursiveTarget {
    val genericParameterCount: Int
    val arity: Int
    val kind: String get() = when (this) {
        is StructuralCall -> "structural"
        is WellFoundedCall -> "well-founded"
    }
}

/** Rebuild the static telescope at a recursive call, including the domains of
 * fixed parameters that follow a generalized index. */
internal fun RecursiveTarget.staticArguments(
    kernel: CoreTypeQueries, scope: LogicScope, generics: List<LogicArgument>, where: SourceSpan,
    indices: Map<Int, LymTerm> = emptyMap(),
): List<LymTerm> = buildList {
    for (position in 0 until genericParameterCount) {
        val index = indices[position]
        val actual = index ?: bound(scope.bindings.lastIndex - position)
        val supplied = generics.getOrNull(position)
        val build = supplied?.build
        if (indices.isNotEmpty() || build != null) {
            val domain = scope.bindings[position].type.instantiateArguments(this)
            kernel.checkArgument(scope.context, actual, domain, where) {
                "recursive field indices do not fit parameter '${scope.bindings[position].nameHint}'"
            }
            if (build != null) {
                val value = build(domain)
                kernel.checkArgument(scope.context, value, domain, supplied.span)
                if (!kernel.isDefEq(scope.context, domain, actual, value)) {
                    if (index != null) throw LogicDiagnostic(supplied.span,
                        "structural recursive call index does not match the smaller field")
                    throw LogicDiagnostic(supplied.span, "$kind recursive call must keep its type arguments")
                }
            }
        }
        add(actual)
    }
}

internal class StructuralSignature(
    val function: LName,
    val genericParameterCount: Int,
    val subjectOperand: Int,
    val subjectType: LymTerm,
    /** Static parameter position to its argument in the subject family. */
    val indexArguments: Map<Int, Int>,
)

internal class StructuralCall(
    private val signature: StructuralSignature,
    override val arity: Int,
    val match: Int,
    private val hypotheses: Map<Int, Int>,
) : RecursiveTarget {
    val target get() = signature.function
    override val genericParameterCount get() = signature.genericParameterCount
    val subjectOperand get() = signature.subjectOperand

    fun smallerField(
        kernel: CoreTypeQueries, scope: LogicScope, operand: LymTerm?, generics: List<LogicArgument>, where: SourceSpan,
    ): Int {
        val local = operand as? LymTerm.BVar
            ?: throw LogicDiagnostic(where, "recursive call needs a direct smaller constructor field")
        val field = scope.bindings.lastIndex - local.index
        if (field !in hypotheses) throw LogicDiagnostic(where, "recursive call needs a direct smaller constructor field")
        val indices = if (signature.indexArguments.isEmpty()) emptyMap() else {
            val (_, arguments) = familyApplication(kernel.whnf(scope.context, kernel.infer(scope.context, local)))
            signature.indexArguments.mapValues { (_, offset) -> arguments[offset] }
        }
        val actuals = staticArguments(kernel, scope, generics, where, indices)
        // The recursor has a hypothesis at every index. A function declared
        // only on e.g. Chain<Succ(n)> cannot consume every such hypothesis.
        kernel.checkArgument(scope.context, local, signature.subjectType.instantiateArguments(actuals), where) {
            "recursive field does not match the declared subject indices"
        }
        return field
    }

    fun hypothesis(scope: LogicScope, field: Int): LymTerm = bound(scope.bindings.lastIndex - hypotheses.getValue(field))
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
