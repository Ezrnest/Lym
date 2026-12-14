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
    private val hypotheses: Map<Int, Hypothesis>,
) : RecursiveTarget {
    class Hypothesis(val position: Int, val parameterCount: Int)
    class Descent(val field: Int, val hypothesis: LymTerm, val arguments: List<LymTerm>) {
        fun result(): LymTerm = arguments.fold(hypothesis, LymTerm::App)
    }

    val target get() = signature.function
    override val genericParameterCount get() = signature.genericParameterCount
    val subjectOperand get() = signature.subjectOperand

    /** Follow only value aliases and application operands, never unfold a
     * helper or reduce a lambda to manufacture a smaller argument. */
    private fun fieldApplication(scope: LogicScope, term: LymTerm): Pair<Int, List<LymTerm>>? {
        var target = term
        val arguments = ArrayDeque<LymTerm>()
        while (true) {
            when (target) {
                is LymTerm.App -> {
                    arguments.addFirst(target.argument)
                    target = target.function
                }
                is LymTerm.Let -> {
                    if (target.body == bound(0)) {
                        target = target.value
                    } else {
                        val position = scope.localPosition(target) ?: return null
                        val definition = scope.programLocalDefinition(position) ?: return null
                        target = definition.initializer.weaken(scope.bindings.size - position)
                    }
                }
                is LymTerm.BVar -> return scope.localPosition(target)?.let { it to arguments }
                else -> return null
            }
        }
    }

    fun descent(
        kernel: CoreTypeQueries, scope: LogicScope, operand: LymTerm?, generics: List<LogicArgument>, where: SourceSpan,
    ): Descent {
        fun missing(): Nothing = throw LogicDiagnostic(where, "recursive call needs a direct smaller constructor field")
        val (field, supplied) = fieldApplication(scope, operand ?: missing()) ?: missing()
        val hypothesis = hypotheses[field] ?: missing()
        if (supplied.size != hypothesis.parameterCount) {
            throw LogicDiagnostic(where, "recursive field needs all ${hypothesis.parameterCount} arguments")
        }
        val indices = if (signature.indexArguments.isEmpty()) emptyMap() else {
            val (_, arguments) = familyApplication(kernel.whnf(scope.context, kernel.infer(scope.context, operand)))
            signature.indexArguments.mapValues { (_, offset) -> arguments[offset] }
        }
        val actuals = staticArguments(kernel, scope, generics, where, indices)
        // The recursor has a hypothesis at every index. A function declared
        // only on e.g. Chain<Succ(n)> cannot consume every such hypothesis.
        kernel.checkArgument(scope.context, operand, signature.subjectType.instantiateArguments(actuals), where) {
            "recursive field does not match the declared subject indices"
        }
        // The recursor binds one hypothesis for a functional field. It takes
        // the field's own arguments before the generalized function arguments.
        return Descent(field, bound(scope.bindings.lastIndex - hypothesis.position), supplied)
    }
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
