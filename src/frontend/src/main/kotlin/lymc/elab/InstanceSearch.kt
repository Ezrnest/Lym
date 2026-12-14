package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LDeclaration
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.renderDiagnostic
import lymc.core.usesOuterBinder
import lymc.core.withoutInnerBinders
import lymc.elab.LexicalContextResolution.Ambiguous
import lymc.elab.LexicalContextResolution.Missing
import lymc.elab.LexicalContextResolution.Selected
import lymc.frontend.SourceShape
import lymc.frontend.SourceSpan
import lymc.signature.CallPhase
import lymc.signature.CallableSignature
import lymc.sir.NominalUpcast

/** An incomplete search cannot justify choosing a weaker overload or an outer binding. */
internal class IncompleteInstanceSearch(span: SourceSpan, message: String) : LogicDiagnostic(span, message)

internal data class ScopedInstanceRule(val rule: InstanceRule, val depth: Int)

/** A registered builder is an ordinary checked function. Its result determines all static arguments
 * before we look for any of its lexical inputs. No proof obligations are discharged by search. */
internal class InstanceRule(
    val declaration: LDeclaration, signature: CallableSignature, val shape: SourceShape.Function?,
    kernel: CoreTypeQueries, span: SourceSpan,
) {
    val name get() = declaration.name
    val genericCount = signature.genericParameterCount
    val premiseCount = signature.contextParameters.size
    val resultFamily: LRecordClass

    init {
        fun invalid(reason: String): Nothing = throw LogicDiagnostic(span, "instance '${name.sourceDeclarationSpelling()}' $reason")
        if (!declaration.kind.definition || signature.phase != CallPhase.PROGRAM || signature.isValue ||
            signature.requirements.isNotEmpty() || signature.ghostParameters.isNotEmpty() ||
            signature.explicitParameterCount != genericCount + premiseCount) {
            invalid("requires a total function with only context parameters and no preconditions")
        }
        fun record(type: LymTerm): LRecordClass {
            val (head, arguments) = familyApplication(type)
            val family = head?.let { kernel.environment.lookupInductive(it.name) as? LRecordClass }
            if (family == null || family.parameterCount != arguments.size) {
                invalid("requires checked record types for its premises and result")
            }
            return family
        }
        var rest = declaration.type
        repeat(signature.explicitParameterCount) { index ->
            val binder = rest as LymTerm.Pi
            if (index >= genericCount) record(binder.domain)
            rest = binder.codomain
        }
        val result = rest.withoutInnerBinders(premiseCount)
            ?: invalid("cannot use a premise in its result type")
        resultFamily = record(result)
        if ((0 until genericCount).any { !result.usesOuterBinder(it) }) {
            invalid("must determine its generic arguments from the result")
        }
    }
}

/** One search per omitted argument. Every trial sees the same lexical environment and owns its
 * inference variables. A failed trial spends budget but cannot commit a program evaluation. */
internal class LexicalContextSearch(
    private val scope: LogicScope, private val kernel: CoreTypeQueries, private val span: SourceSpan,
    private val grouping: FunctionGrouping, private val project: (LymTerm, LymTerm) -> NominalUpcast?,
    includeGhostValues: Boolean, rules: List<ScopedInstanceRule>,
) {
    private val bindings = scope.visibleContextBindings()
        .filter { includeGhostValues || !scope.isGhostBinding(it.position) }
        .groupBy { it.depth }
    private val builders = rules.groupBy { it.depth }
    private val depths = if (builders.isEmpty()) bindings.keys else (bindings.keys + builders.keys).sortedDescending()
    private val active = mutableListOf<LymTerm>()
    private val path = mutableListOf<String>()
    private var remaining = MAX_ATTEMPTS

    private companion object {
        const val MAX_ATTEMPTS = 256
        const val MAX_DEPTH = 32
    }

    fun resolve(expected: LymTerm): LexicalContextResolution {
        if (builders.isEmpty()) return search(expected)
        if (active.any { kernel.isTypeDefEq(scope.context, it, expected) }) fail("cycle", expected)
        if (active.size >= MAX_DEPTH) fail("budget exhausted (depth $MAX_DEPTH)", expected)
        active.add(expected)
        try {
            return search(expected)
        } finally {
            active.removeLast()
        }
    }

    private fun fail(reason: String, expected: LymTerm): Nothing =
        throw IncompleteInstanceSearch(span, "instance search $reason for ${expected.renderDiagnostic()}" +
            if (path.isEmpty()) "" else " via ${path.joinToString(" -> ")}")

    private fun search(expected: LymTerm): LexicalContextResolution {
        var missing = Missing()
        for (depth in depths) {
            val typed = bindings[depth].orEmpty().map { binding ->
                val slot = bound(scope.bindings.lastIndex - binding.position)
                binding to kernel.infer(scope.context, slot)
            }
            val exact = typed.mapNotNull { (binding, type) ->
                if (!kernel.isTypeDefEq(scope.context, type, expected)) return@mapNotNull null
                val position = binding.position
                Selected(binding.name, depth, ContextEvidence.Local(position, scope.valueAt(position), scope.groupedParameters[position]?.shape))
            }
            choose(expected, exact)?.let { return it }
            val projected = typed.mapNotNull { (binding, type) ->
                val view = project(type, expected) ?: return@mapNotNull null
                val position = binding.position
                Selected(binding.name, depth, ContextEvidence.Parent(position, kernel.whnf(scope.context, type), expected,
                    view.apply(scope.valueAt(position)), scope.groupedParameters[position]?.shape))
            }
            choose(expected, projected)?.let { return it }

            val rules = builders[depth] ?: continue
            val target = kernel.whnf(scope.context, expected)
            val head = familyApplication(target).first ?: continue
            val applicable = mutableListOf<Selected>()
            for ((rule, _) in rules) {
                if (rule.resultFamily.name != head.name) continue
                if (--remaining < 0) fail("budget exhausted ($MAX_ATTEMPTS attempts)", expected)
                val result = attempt(rule, target, depth) ?: continue
                when (result) {
                    is Selected -> applicable += result
                    is Ambiguous -> return result
                    is Missing -> if (missing.premise == null) missing = result
                }
            }
            choose(expected, applicable)?.let { return it }
        }
        return missing
    }

    private fun choose(expected: LymTerm, candidates: List<Selected>): LexicalContextResolution? {
        if (candidates.isEmpty()) return null
        val distinct = ArrayList<Selected>(candidates.size)
        for (candidate in candidates) {
            if (distinct.none { kernel.isDefEq(scope.context, expected, candidate.evidence.term, it.evidence.term) }) {
                distinct += candidate
            }
        }
        val first = distinct.first()
        return if (distinct.size == 1) first else Ambiguous(distinct.map { it.name }, first)
    }

    private fun attempt(rule: InstanceRule, target: LymTerm, depth: Int): LexicalContextResolution? {
        val generic = List(rule.genericCount) { LogicArgument(span, null) }
        val prefix = try {
            LogicApplication(kernel, scope.context, rule.declaration, null, generic, span)
                .resolvePrefix(target, deferredBinders = rule.premiseCount)
        } catch (_: LogicDiagnostic) {
            // Only inferred static slots are present. Their types or levels may rule out this builder.
            return null
        }
        var rest = prefix.resultType(rule.declaration)
        var result = rest
        repeat(rule.premiseCount) { result = (result as LymTerm.Pi).codomain }
        if (!kernel.isTypeDefEq(scope.context, checkNotNull(result.withoutInnerBinders(rule.premiseCount)), target)) return null

        val name = rule.name.sourceDeclarationSpelling()
        val inputs = rule.shape?.let { grouping.Inputs(it, emptyList()) }
        val premises = mutableListOf<Selected>()
        var ambiguity: List<String>? = null
        path.add(name)
        try {
            repeat(rule.premiseCount) { slot ->
                val binder = rest as LymTerm.Pi
                val selected = when (val input = resolve(binder.domain)) {
                    is Selected -> input
                    is Missing -> return Missing("$name -> ${input.premise ?: binder.domain.renderDiagnostic()}")
                    is Ambiguous -> {
                        // A representative can stand in for an overload trial, but must never
                        // determine which dependent obligations are searched or skipped.
                        if (binder.codomain.usesOuterBinder(0)) {
                            throw IncompleteInstanceSearch(span,
                                "ambiguous lexical context for ${binder.domain.renderDiagnostic()} " +
                                "from ${input.names.joinToString()} via ${path.joinToString(" -> ")}")
                        }
                        ambiguity = input.names.map { "$name($it)" }
                        input.representative
                    }
                }
                inputs?.context(slot, selected.evidence.shape, span)
                premises.add(selected)
                rest = binder.codomain.instantiateArguments(listOf(selected.evidence.term))
            }
        } finally {
            path.removeLast()
        }
        val evidence = ContextEvidence.Instance(prefix, premises.map { it.evidence }, inputs?.result())
        kernel.checkTerm(scope.context, evidence.term, target)
        val description = if (premises.isEmpty()) name else premises.joinToString(", ", "$name(", ")") { it.name }
        val selected = Selected(description, depth, evidence)
        return ambiguity?.let { Ambiguous(it, selected) } ?: selected
    }
}
