package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LDeclaration
import lymc.core.LName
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
import lymc.frontend.ContextTrace
import lymc.frontend.SourceShape
import lymc.frontend.SourceSpan
import lymc.signature.CallPhase
import lymc.signature.CallableSignature
import lymc.sir.NominalUpcast
import lymc.sir.RecordFieldBinding

/** An incomplete search cannot justify choosing a weaker overload or an outer binding. */
internal class IncompleteInstanceSearch(span: SourceSpan, val outcome: String, message: String) : LogicDiagnostic(span, message)

internal data class ScopedInstanceRule(val rule: InstanceRule, val depth: Int)

/** A registered builder is an ordinary checked function. Its result determines all static arguments
 * before we look for any of its lexical inputs. No proof obligations are discharged by search. */
internal class InstanceRule(
    val declaration: LDeclaration, signature: CallableSignature, val shape: SourceShape.Function?,
    kernel: CoreTypeQueries, span: SourceSpan, outputs: Map<LName, Set<Int>> = emptyMap(),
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
        val hidden = outputs[resultFamily.name].orEmpty()
        val inputs = familyApplication(result).second.filterIndexed { index, _ -> index !in hidden }
        if ((0 until genericCount).any { slot -> inputs.none { it.usesOuterBinder(slot) } }) {
            invalid("must determine its generic arguments from the result inputs")
        }
    }
}

/** One search per omitted argument. Every trial sees the same lexical environment and owns its
 * inference variables. A failed trial spends budget but cannot commit a program evaluation. */
internal class LexicalContextSearch(
    private val scope: LogicScope, private val kernel: CoreTypeQueries, private val span: SourceSpan,
    private val grouping: FunctionGrouping, private val project: (LymTerm, LymTerm) -> NominalUpcast?,
    includeGhostValues: Boolean, rules: List<ScopedInstanceRule>,
    private val outputs: Map<LName, Set<Int>> = emptyMap(),
    private val onContext: ((ContextTrace) -> Unit)? = null,
    private val kind: String = "argument",
    private val parents: ((LRecordClass) -> List<RecordFieldBinding>)? = null,
) {
    private val bindings = scope.visibleContextBindings()
        .filter { includeGhostValues || !scope.isGhostBinding(it.position) }
        .groupBy { it.depth }
    private val builders = rules.groupBy { it.depth }
    private val depths = if (builders.isEmpty()) bindings.keys else (bindings.keys + builders.keys).sortedDescending()
    private val active = mutableListOf<ContextGoal>()
    private val path = mutableListOf<String>()
    private val visibleParents = mutableMapOf<LName, List<RecordFieldBinding>>()
    private var remaining = MAX_ATTEMPTS

    private companion object {
        const val MAX_ATTEMPTS = 256
        const val MAX_DEPTH = 32
    }

    fun resolve(type: LymTerm): LexicalContextResolution {
        val inputs = if (outputs.isEmpty()) null else
            dictionaryInputs(kernel, outputs, kernel.whnf(scope.context, type), span)
        val result = resolve(inputs ?: ContextGoal.Exact(type))
        if (inputs != null && result is Selected) {
            val supplied = kernel.infer(scope.context, result.evidence.term)
            if (!kernel.isTypeDefEq(scope.context, type, supplied)) {
                throw LogicDiagnostic(span, "lexical context output mismatch: '${result.name}' supplies " +
                    "${supplied.renderDiagnostic()}, expected ${type.renderDiagnostic()}")
            }
        }
        return result
    }

    fun resolve(expected: ContextGoal): LexicalContextResolution {
        val observe = onContext ?: return resolveGoal(expected, null)
        val visits = mutableListOf<ContextTrace.Scope>()
        var outcome = "failed"
        var choices = emptyList<String>()
        try {
            val result = resolveGoal(expected, visits)
            when (result) {
                is Selected -> {
                    outcome = result.evidence.match.name.lowercase()
                    choices = listOf(result.name)
                }
                is Ambiguous -> {
                    outcome = "ambiguous"
                    choices = result.names
                }
                is Missing -> outcome = "missing"
            }
            return result
        } catch (failure: IncompleteInstanceSearch) {
            outcome = failure.outcome
            throw failure
        } finally {
            observe(ContextTrace(span, kind, expected.describe(), path.toList(), outcome, choices, visits))
        }
    }

    private fun resolveGoal(expected: ContextGoal, visits: MutableList<ContextTrace.Scope>?): LexicalContextResolution {
        if (builders.isEmpty()) return search(expected, visits)
        if (active.any { it.sameKey(kernel, scope.context, expected) }) fail(expected)
        if (active.size >= MAX_DEPTH) fail(expected, "depth $MAX_DEPTH")
        active.add(expected)
        try {
            return search(expected, visits)
        } finally {
            active.removeLast()
        }
    }

    private fun fail(expected: ContextGoal, limit: String? = null, role: String? = null): Nothing {
        val outcome = if (limit == null) "cycle" else "exhausted"
        val reason = if (limit == null) "cycle" else "budget exhausted ($limit)"
        val route = if (role == null) path else path + role
        throw IncompleteInstanceSearch(span, outcome, "instance search $reason for ${expected.describe()}" +
            if (route.isEmpty()) "" else " via ${route.joinToString(" -> ")}")
    }

    private fun spend(expected: ContextGoal, role: String? = null) {
        if (--remaining < 0) fail(expected, "$MAX_ATTEMPTS attempts", role)
    }

    private fun record(head: LymTerm.Const): LRecordClass? =
        kernel.environment.lookupInductive(head.name) as? LRecordClass

    /** A role is a checked field of the actual value. Keep distinct paths even when they visit the
     * same record family. Only the resulting dictionary terms determine whether paths coincide. */
    private fun collectParents(
        receiver: Selected, type: LymTerm, expected: ContextGoal, candidates: MutableList<Selected>,
        visit: ContextTrace.Scope?, length: Int = 0,
    ) {
        val (head, arguments) = familyApplication(type)
        val family = record(head ?: return) ?: return
        val fields = visibleParents.getOrPut(head.name) { checkNotNull(parents)(family) }
        for (binding in fields) {
            val name = "${receiver.name}.${binding.projection.value.substringAfterLast('.')}"
            if (length >= MAX_DEPTH) fail(expected, "parent depth $MAX_DEPTH", name)
            spend(expected, name)
            visit?.let { it.parentEdges++ }
            val field = ResolvedProjection(binding, head.levels, arguments)
            val value = ContextEvidence.Projected(receiver.evidence, field)
            val selected = Selected(name, receiver.depth, value)
            val result = kernel.infer(scope.context, value.term)
            if (expected.matches(kernel, scope.context, result)) candidates.add(selected)
            else collectParents(selected, kernel.whnf(scope.context, result), expected, candidates, visit, length + 1)
        }
    }

    private fun search(expected: ContextGoal, visits: MutableList<ContextTrace.Scope>?): LexicalContextResolution {
        var missing = Missing()
        val exactType = (expected as? ContextGoal.Exact)?.type
        val target by lazy(LazyThreadSafetyMode.NONE) { exactType?.let { kernel.whnf(scope.context, it) } }
        val targetRecord by lazy(LazyThreadSafetyMode.NONE) {
            when (expected) {
                is ContextGoal.Exact -> familyApplication(checkNotNull(target)).first?.let(::record)
                is ContextGoal.Inputs -> expected.family
            }
        }
        for (depth in depths) {
            val visit = visits?.let { ContextTrace.Scope(depth).also(it::add) }
            val typed = bindings[depth].orEmpty().map { binding ->
                visit?.let { it.bindings++ }
                val slot = bound(scope.bindings.lastIndex - binding.position)
                binding to kernel.infer(scope.context, slot)
            }
            fun LexicalContextBinding.local() =
                ContextEvidence.Local(position, scope.valueAt(position), scope.groupedParameters[position]?.shape)
            val exact = typed.mapNotNull { (binding, type) ->
                if (!expected.matches(kernel, scope.context, type)) null
                else Selected(binding.name, depth, binding.local())
            }
            choose(expected, exact, visit)?.let { return it }
            val projected = mutableListOf<Selected>()
            for ((binding, type) in typed) {
                if (exactType != null) project(type, exactType)?.let { view ->
                    val local = binding.local()
                    projected += Selected(binding.name, depth, ContextEvidence.Parent(local.position,
                        kernel.whnf(scope.context, type), exactType, view.apply(local.term), local.shape))
                }
                if (parents != null && targetRecord != null) collectParents(Selected(binding.name, depth, binding.local()),
                    kernel.whnf(scope.context, type), expected, projected, visit)
            }
            choose(expected, projected, visit)?.let { return it }

            val rules = builders[depth] ?: continue
            val family = targetRecord ?: continue
            val applicable = mutableListOf<Selected>()
            for ((rule, _) in rules) {
                visit?.let { it.rules++ }
                if (rule.resultFamily.name != family.name) continue
                spend(expected)
                visit?.let { it.attempts++ }
                val result = attempt(rule, expected, target, depth) ?: continue
                when (result) {
                    is Selected -> applicable += result
                    is Ambiguous -> return result
                    is Missing -> if (missing.premise == null) missing = result
                }
            }
            choose(expected, applicable, visit)?.let { return it }
        }
        return missing
    }

    private fun choose(
        expected: ContextGoal, candidates: List<Selected>, visit: ContextTrace.Scope?,
    ): LexicalContextResolution? {
        if (candidates.isEmpty()) return null
        visit?.candidates = candidates.size
        if (candidates.size == 1) return candidates.single()
        val type = when (expected) {
            is ContextGoal.Exact -> expected.type
            is ContextGoal.Inputs -> {
                val types = candidates.map { kernel.infer(scope.context, it.evidence.term) }
                if (types.drop(1).any { !kernel.isTypeDefEq(scope.context, it, types.first()) }) {
                    val choices = candidates.zip(types).joinToString { (candidate, actual) ->
                        "${candidate.name}: ${actual.renderDiagnostic()}"
                    }
                    throw IncompleteInstanceSearch(span, "ambiguous",
                        "ambiguous lexical context for ${expected.describe()} from $choices")
                }
                types.first()
            }
        }
        val distinct = ArrayList<Selected>(candidates.size)
        for (candidate in candidates) {
            val same = distinct.indexOfFirst { kernel.isDefEq(scope.context, type, candidate.evidence.term, it.evidence.term) }
            if (same < 0) distinct += candidate
            else if (distinct[same].name != candidate.name)
                distinct[same] = distinct[same].copy(name = "${distinct[same].name} = ${candidate.name}")
        }
        val first = distinct.first()
        return if (distinct.size == 1) first else Ambiguous(distinct.map { it.name }, first)
    }

    private fun attempt(rule: InstanceRule, goal: ContextGoal, target: LymTerm?, depth: Int): LexicalContextResolution? {
        val generic = List(rule.genericCount) { LogicArgument(span, null) }
        val prefix = try {
            LogicApplication(kernel, emptyList(), scope.context, rule.declaration, null, generic, span)
                .resolvePrefix(target, deferredBinders = rule.premiseCount, resultInputs = goal as? ContextGoal.Inputs)
        } catch (_: LogicDiagnostic) {
            // Only inferred static slots are present. Their types or levels may rule out this builder.
            return null
        }
        var rest = prefix.resultType(rule.declaration)
        var result = rest
        repeat(rule.premiseCount) { result = (result as LymTerm.Pi).codomain }
        val actual = checkNotNull(result.withoutInnerBinders(rule.premiseCount))
        if (!goal.matches(kernel, scope.context, actual)) return null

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
                            throw IncompleteInstanceSearch(span, "ambiguous",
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
        kernel.checkTerm(scope.context, evidence.term, actual)
        val description = if (premises.isEmpty()) name else premises.joinToString(", ", "$name(", ")") { it.name }
        val selected = Selected(description, depth, evidence)
        return ambiguity?.let { Ambiguous(it, selected) } ?: selected
    }
}
