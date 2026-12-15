package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LymTerm
import lymc.core.PROP_SORT_LEVEL
import lymc.core.equivalentTo
import lymc.core.renderDiagnostic
import lymc.core.weaken
import lymc.frontend.SourceShape
import lymc.frontend.SourceSpan
import lymc.frontend.ast.ContextEntry
import lymc.frontend.ast.FunDecl
import lymc.signature.CallableSignature
import lymc.sir.SirValue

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

/** A positional call either supplies every value or omits every context slot. */
private fun omittedContextSlots(valueCount: Int, operandCount: Int, contexts: List<Int>): Set<Int> =
    if (operandCount == valueCount) emptySet() else contexts.toSet()

/** Positions in the same telescope as [contextParameterPositions], including the generic prefix. */
internal fun FunDecl.operatorOperandPositions(): List<Int> {
    val count = operatorSpec?.fixity?.arity ?: params.count { !it.isContext }
    val omitted = omittedContextSlots(params.size, count, contextParameterPositions())
    return (typeParams.size until typeParams.size + params.size).filterNot { it in omitted }
}

/** Index written operands in telescope order, with null for an omitted context argument. */
internal fun contextArgumentPlan(
    signature: CallableSignature, operandCount: Int, span: SourceSpan, capturedValues: Int = 0,
): List<Int?>? {
    val first = signature.genericParameterCount + capturedValues
    val contexts = signature.contextParameters
    if (contexts.isEmpty()) return null
    val valueCount = signature.authoredParameterCount - first
    val contextSlots = omittedContextSlots(valueCount, operandCount, contexts)
    if (contextSlots.isEmpty()) return List(valueCount) { it }
    val writtenCount = valueCount - contextSlots.size
    if (operandCount != writtenCount) {
        throw LogicDiagnostic(span,
            "call needs $writtenCount arguments with lexical context or $valueCount including every context argument")
    }
    var operand = 0
    return List(valueCount) { slot -> if (first + slot in contextSlots) null else operand++ }
}

internal data class LexicalContextBinding(val name: String, val position: Int, val depth: Int)

/** The chosen term is the same one used for comparison, logical application and executable lowering.
 * Only materialize intermediate calls once the caller has selected this candidate. */
internal sealed class ContextEvidence(val term: LymTerm, val shape: SourceShape?, val match: ContextMatch) {
    class Local(val position: Int, term: LymTerm, shape: SourceShape?) :
        ContextEvidence(term, shape, ContextMatch.EXACT)

    class Parent(val position: Int, val source: LymTerm, val target: LymTerm, term: LymTerm, shape: SourceShape?) :
        ContextEvidence(term, shape, ContextMatch.PARENT)

    class Projected(val receiver: ContextEvidence, val projection: ResolvedProjection) :
        ContextEvidence(projection.apply(receiver.term), null, ContextMatch.PARENT)

    class Instance(
        val prefix: ResolvedApplication, val premises: List<ContextEvidence>, shape: SourceShape?,
        val index: SirValue.Natural?,
    ) : ContextEvidence(premises.fold(prefix.term()) { head, input -> LymTerm.App(head, input.term) },
        shape, ContextMatch.INSTANCE)

    /** Emitting an effect-region temporary extends the live telescope. Local positions stay fixed. */
    fun materialize(added: () -> Int = { 0 }, retain: ((PureValue) -> PureValue)? = null): PureValue {
        val value = when (this) {
            is Local -> return PureValue(SirValue.Local(position), term.weaken(added()))
            is Parent -> PureValue(SirValue.NominalUpcast(SirValue.Local(position), source.weaken(added()), target.weaken(added())),
                term.weaken(added()))
            is Projected -> {
                val input = receiver.materialize(added, retain)
                projection.weaken(added()).programValue(input)
            }
            is Instance -> {
                val inputs = premises.map { it.materialize(added, retain) to added() }
                val depth = added()
                val head = prefix.callee
                val arguments = prefix.arguments.map { it.weaken(depth) }
                val values = inputs.map { it.first.sir }
                val call = if (index == null) SirValue.Call(head.name, head.levels, arguments, values)
                else SirValue.Call(head.name, head.levels, arguments.dropLast(1), listOf(index) + values)
                // A retained child is now a local in both representations. Later children may have
                // introduced more binders, so use the position at which each result was obtained.
                val applied = if (retain == null) term else inputs.fold(arguments.fold(head as LymTerm, LymTerm::App)) {
                    function, (input, at) -> LymTerm.App(function, input.term.weaken(depth - at))
                }
                PureValue(call, applied)
            }
        }
        return retain?.invoke(value) ?: value
    }
}

internal class MissingLexicalContext(span: SourceSpan, message: String) : LogicDiagnostic(span, message)

internal sealed interface LexicalContextResolution {
    data class Selected(val name: String, val depth: Int, val evidence: ContextEvidence) : LexicalContextResolution
    data class Ambiguous(val names: List<String>, val representative: Selected) : LexicalContextResolution
    data class Missing(val premise: String? = null) : LexicalContextResolution

    fun requireCandidate(type: LymTerm, span: SourceSpan): Selected = requireCandidate(span) { type.renderDiagnostic() }

    fun requireCandidate(span: SourceSpan, describe: () -> String): Selected = when (this) {
        is Selected -> this
        is Ambiguous -> representative
        is Missing -> throw MissingLexicalContext(span, "missing lexical context for ${describe()}" +
            (premise?.let { " (required by $it)" } ?: ""))
    }

    fun ambiguity(type: LymTerm, span: SourceSpan): LogicDiagnostic? =
        if (this is Ambiguous) LogicDiagnostic(span, "ambiguous lexical context for ${type.renderDiagnostic()} from ${names.joinToString()}")
        else null
}
