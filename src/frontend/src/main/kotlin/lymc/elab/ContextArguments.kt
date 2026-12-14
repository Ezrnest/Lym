package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LymTerm
import lymc.core.PROP_SORT_LEVEL
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.render
import lymc.frontend.SourceSpan
import lymc.frontend.ast.ContextEntry
import lymc.frontend.ast.CoercionRole
import lymc.frontend.ast.ScopedContextRule
import lymc.signature.CallableSignature
import lymc.sir.NominalUpcast

internal fun ContextEntry.coercionRole(): CoercionRole? = when (rule) {
    ScopedContextRule.VALUE_COERCION -> CoercionRole.VALUE
    ScopedContextRule.TYPE_COERCION -> CoercionRole.TYPE
    ScopedContextRule.FUNCTION_COERCION -> CoercionRole.CALL
    ScopedContextRule.INSTANCE -> throw LogicDiagnostic(span, "scoped instance rules are not supported yet")
    null -> null
}

/** Anonymous entries have a name for candidate visibility, outside the source identifier grammar. */
internal fun contextEntryName(entry: ContextEntry): String =
    entry.name ?: "context at ${entry.span.start.line}:${entry.span.start.column}"

internal fun checkContextEntryType(
    scope: LogicScope, type: LymTerm, kernel: CoreTypeQueries, span: SourceSpan, entry: String = "withContext entry",
) {
    val sort = kernel.whnf(scope.context, kernel.infer(scope.context, type)) as? LymTerm.Sort
    if (sort?.level?.equivalentTo(PROP_SORT_LEVEL) == true || kernel.isTypeBinding(scope.context, type)) {
        throw LogicDiagnostic(span, "$entry needs an ordinary value")
    }
}

/** Index written operands in telescope order, with null for an omitted context argument. */
internal fun contextArgumentPlan(
    signature: CallableSignature, operandCount: Int, span: SourceSpan, capturedValues: Int = 0,
): List<Int?>? {
    val first = signature.genericParameterCount + capturedValues
    val contexts = signature.contextParameters
    if (contexts.isEmpty()) return null
    val valueCount = signature.authoredParameterCount - first
    if (operandCount == valueCount) return List(valueCount) { it }

    val writtenCount = valueCount - contexts.size
    if (operandCount != writtenCount) {
        throw LogicDiagnostic(span,
            "call needs $writtenCount arguments with lexical context or $valueCount including every context argument")
    }
    val contextSlots = contexts.toSet()
    var operand = 0
    return List(valueCount) { slot -> if (first + slot in contextSlots) null else operand++ }
}

internal data class LexicalContextBinding(val name: String, val position: Int, val depth: Int)

internal sealed interface LexicalContextResolution {
    data class Selected(val position: Int, val depth: Int, val upcast: NominalUpcast?) : LexicalContextResolution {
        val projected: Boolean get() = upcast != null
    }

    data class Ambiguous(val names: List<String>, val representative: Selected) : LexicalContextResolution {
        val depth: Int get() = representative.depth
        val projected: Boolean get() = representative.projected
    }

    data object Missing : LexicalContextResolution
}

private data class ContextCandidate(val binding: LexicalContextBinding, val value: LymTerm, val upcast: NominalUpcast?)

/** Use the nearest participating frame. Direct type matches take precedence within that frame. */
internal fun resolveLexicalContext(
    scope: LogicScope, expected: LymTerm, kernel: CoreTypeQueries,
    project: (LymTerm, LymTerm) -> NominalUpcast? = { _, _ -> null },
    includeGhostValues: Boolean = false,
): LexicalContextResolution {
    fun resolve(frame: List<ContextCandidate>): LexicalContextResolution? {
        if (frame.isEmpty()) return null
        val distinct = ArrayList<ContextCandidate>(frame.size)
        for (candidate in frame) {
            if (distinct.none { kernel.isDefEq(scope.context, expected, candidate.value, it.value) }) distinct += candidate
        }
        val first = distinct.first()
        val representative = LexicalContextResolution.Selected(first.binding.position, first.binding.depth, first.upcast)
        return if (distinct.size == 1) representative else LexicalContextResolution.Ambiguous(distinct.map { it.binding.name }, representative)
    }

    val frames = scope.visibleContextBindings()
        .filter { includeGhostValues || !scope.isGhostBinding(it.position) }
        .groupBy { it.depth }
    for (bindings in frames.values) {
        val typed = bindings.map { binding ->
            val slot = bound(scope.bindings.lastIndex - binding.position)
            binding to kernel.infer(scope.context, slot)
        }
        val exact = typed.mapNotNull { (binding, type) ->
            if (!kernel.isTypeDefEq(scope.context, type, expected)) null
            else ContextCandidate(binding, scope.valueAt(binding.position), null)
        }
        resolve(exact)?.let { return it }
        val projected = typed.mapNotNull { (binding, type) ->
            val upcast = project(type, expected) ?: return@mapNotNull null
            ContextCandidate(binding, upcast.apply(scope.valueAt(binding.position)), upcast)
        }
        resolve(projected)?.let { return it }
    }
    return LexicalContextResolution.Missing
}

internal fun findLexicalContext(
    scope: LogicScope, expected: LymTerm, kernel: CoreTypeQueries, span: SourceSpan, description: String,
): Int? = resolveLexicalContext(scope, expected, kernel).requireUnambiguous(span, description)?.position

private fun LexicalContextResolution.requireUnambiguous(span: SourceSpan, description: String): LexicalContextResolution.Selected? =
    when (this) {
        is LexicalContextResolution.Selected -> this
        is LexicalContextResolution.Ambiguous -> throw LogicDiagnostic(span, "ambiguous lexical $description from ${names.joinToString()}")
        LexicalContextResolution.Missing -> null
    }
