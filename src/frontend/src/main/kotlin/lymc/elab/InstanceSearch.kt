package lymc.elab

import lymc.core.CoreLiteral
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
import lymc.signature.CallableSignature
import lymc.sir.NominalUpcast
import lymc.sir.RecordFieldBinding
import lymc.sir.SirValue

/** An incomplete search cannot justify choosing a weaker overload or an outer binding. */
internal class IncompleteInstanceSearch(span: SourceSpan, val outcome: String, message: String) : LogicDiagnostic(span, message)

internal data class ScopedInstanceRule(val rule: InstanceRule, val depth: Int)

/** The requested record determines the generic arguments and any ordinary numeral
 * before we look for lexical inputs. Search never discharges proof obligations. */
internal class InstanceRule(
    val declaration: LDeclaration, signature: CallableSignature, val shape: SourceShape.Function?,
    kernel: CoreTypeQueries, span: SourceSpan, outputs: Map<LName, Set<Int>> = emptyMap(),
    attachment: BindingQuery.Instances? = null,
) {
    val name get() = declaration.name
    val premiseCount = signature.contextParameters.size
    val inferredCount = signature.explicitParameterCount - premiseCount
    val hasIndex = inferredCount > signature.genericParameterCount
    val resultFamily: LRecordClass

    init {
        val target = checkInstanceType(declaration.type, signature.takeIf { declaration.kind.definition },
            { (kernel.environment.lookupInductive(it) as? LRecordClass)?.parameterCount }, { outputs[it].orEmpty() }, attachment) {
            throw LogicDiagnostic(span, "instance '${name.sourceDeclarationSpelling()}' $it")
        }
        resultFamily = kernel.environment.lookupInductive(target) as LRecordClass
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
    private val attached: ((LRecordClass, LName, SourceSpan) -> List<InstanceRule>)? = null,
    private val parents: ((LRecordClass) -> List<RecordFieldBinding>)? = null,
) {
    private val bindings = scope.visibleContextBindings()
        .filter { includeGhostValues || !scope.isGhostBinding(it.position) }
        .groupBy { it.depth }
    private val builders = rules.groupBy { it.depth }
    private val depths = if (builders.isEmpty()) bindings.keys else (bindings.keys + builders.keys).sortedDescending()
    private val byFamily = mutableMapOf<Pair<LName, LName>, List<InstanceRule>>()
    private val active = mutableListOf<ContextGoal>()
    private val path = mutableListOf<String>()
    private val visibleParents = mutableMapOf<LName, List<RecordFieldBinding>>()
    private var remaining = MAX_SEARCH_ATTEMPTS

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
        if (active.size >= MAX_SEARCH_DEPTH) fail(expected, "depth $MAX_SEARCH_DEPTH")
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
        if (--remaining < 0) fail(expected, "$MAX_SEARCH_ATTEMPTS attempts", role)
    }

    private fun record(head: LymTerm.Const): LRecordClass? =
        kernel.environment.lookupInductive(head.name) as? LRecordClass

    /** A role is a checked field of the actual value. Keep distinct paths even when they visit the
     * same record family. Only the resulting dictionary terms determine whether paths coincide. */
    private fun collectParents(
        receiver: Selected, type: LymTerm, expected: ContextGoal, candidates: MutableList<Selected>,
        visit: ContextTrace.Scope?, sources: MutableList<Source>?,
    ) {
        walkRecordParents(kernel, scope, receiver, type,
            { family -> visibleParents.getOrPut(family.name) { checkNotNull(parents)(family) } },
            { it.evidence.term }, { current, field, length ->
                val name = current.name + "." + field.field.projection.value.substringAfterLast('.')
                if (length >= MAX_SEARCH_DEPTH) fail(expected, "parent depth $MAX_SEARCH_DEPTH", name)
                spend(expected, name)
                visit?.let { it.parentEdges++ }
                Selected(name, current.depth, ContextEvidence.Projected(current.evidence, field))
            }) { selected, result ->
            expected.matches(kernel, scope.context, result).also {
                if (it) candidates.add(selected)
                else sources?.add(Source(selected, kernel.whnf(scope.context, result)))
            }
        }
    }

    private class Source(val selected: Selected, val type: LymTerm)

    // The source is already bound at this lexical depth. Re-resolving its type as an
    // ordinary premise would capture unrelated instances, or even the rule itself.
    private fun derive(
        sources: List<Source>, family: LRecordClass, goal: ContextGoal, target: LymTerm?,
        results: MutableList<Selected>, visit: ContextTrace.Scope?,
    ) {
        val lookup = attached ?: return
        for (source in sources) {
            val owner = familyApplication(source.type).first?.let(::record) ?: continue
            val rules = byFamily.getOrPut(owner.name to family.name) { lookup(owner, family.name, span) }
            for (rule in rules) {
                spend(goal)
                visit?.let {
                    it.rules++
                    it.attempts++
                }
                val result = attempt(rule, goal, target, source.selected.depth, source)
                if (result is Selected) results += result
            }
        }
    }

    /** A locally supplied numeral may not silently change a law of the selected
     * operation. Check only its actual receivers, never unrelated types in scope. */
    fun linkedMismatch(operation: Selected, family: LName, target: LymTerm): LogicDiagnostic? {
        val result = kernel.environment.lookupInductive(family) as? LRecordClass ?: return null
        val goal = ContextGoal.Exact(target)
        val linked = mutableListOf<Selected>()
        val sources = mutableListOf<Source>()
        // A derived operation may use a different parent from the numeral. Start at
        // each bound receiver once, e.g. subtraction from a ring with a semiring parent.
        val seen = mutableSetOf<Int>()
        fun inspect(evidence: ContextEvidence) {
            when (evidence) {
                is ContextEvidence.Projected -> inspect(evidence.receiver)
                is ContextEvidence.Instance -> evidence.premises.forEach(::inspect)
                is ContextEvidence.Parent -> Unit
                is ContextEvidence.Local -> {
                    if (!seen.add(evidence.position)) return
                    val type = kernel.whnf(scope.context, kernel.infer(scope.context, evidence.term))
                    val root = Selected(scope.bindings[evidence.position].nameHint ?: operation.name, operation.depth, evidence)
                    sources.add(Source(root, type))
                    collectParents(root, type, goal, linked, null, sources)
                }
            }
        }
        inspect(operation.evidence)
        if (linked.isEmpty()) derive(sources, result, goal, target, linked, null)
        if (linked.isEmpty()) return null
        val chosen = resolve(target)
        val actual = chosen.requireCandidate(target, span)
        chosen.ambiguity(target, span)?.let { return it }
        val conflict = linked.firstOrNull {
            !kernel.isDefEq(scope.context, target, it.evidence.term, actual.evidence.term)
        } ?: return null
        return LogicDiagnostic(span, "conflicting literal interpretation for ${goal.describe()}: " +
            "${actual.name} disagrees with ${conflict.name} from ${operation.name}; select a structure with withContext")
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
            val sources = if (attached != null && targetRecord != null) mutableListOf<Source>() else null
            for ((binding, type) in typed) {
                if (exactType != null) project(type, exactType)?.let { view ->
                    val local = binding.local()
                    projected += Selected(binding.name, depth, ContextEvidence.Parent(local.position,
                        kernel.whnf(scope.context, type), exactType, view.apply(local.term), local.shape))
                }
                if (parents != null && targetRecord != null) {
                    val source = Selected(binding.name, depth, binding.local())
                    val actual = kernel.whnf(scope.context, type)
                    sources?.add(Source(source, actual))
                    collectParents(source, actual, expected, projected, visit, sources)
                }
            }
            choose(expected, projected, visit)?.let { return it }

            val family = targetRecord ?: continue
            val applicable = mutableListOf<Selected>()
            if (sources != null) derive(sources, family, expected, target, applicable, visit)
            for ((rule, _) in builders[depth].orEmpty()) {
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

    private fun attempt(
        rule: InstanceRule, goal: ContextGoal, target: LymTerm?, depth: Int, source: Source? = null,
    ): LexicalContextResolution? {
        val inferred = List(rule.inferredCount) { LogicArgument(span, null) }
        val prefix = try {
            LogicApplication(kernel, emptyList(), scope.context, rule.declaration, null, inferred, span)
                .resolvePrefix(target, deferredBinders = rule.premiseCount, resultInputs = goal as? ContextGoal.Inputs)
        } catch (_: LogicDiagnostic) {
            // Only slots inferred from the result are present. Their types or levels may rule out this builder.
            return null
        }
        // An ordinary index must have a runtime source. Only a literal is self-contained.
        val index = if (rule.hasIndex) {
            val value = (prefix.arguments.last() as? LymTerm.Literal)?.value as? CoreLiteral.NatValue ?: return null
            SirValue.Natural(value.value)
        } else null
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
                val selected = if (source != null) {
                    if (!kernel.isTypeDefEq(scope.context, binder.domain, source.type)) return null
                    source.selected
                } else when (val input = resolve(binder.domain)) {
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
                inputs?.context(if (rule.hasIndex) slot + 1 else slot, selected.evidence.shape, span)
                premises.add(selected)
                rest = binder.codomain.instantiateArguments(listOf(selected.evidence.term))
            }
        } finally {
            path.removeLast()
        }
        val evidence = ContextEvidence.Instance(prefix, premises.map { it.evidence }, inputs?.result(), index)
        kernel.checkTerm(scope.context, evidence.term, actual)
        val description = if (premises.isEmpty()) name else premises.joinToString(", ", "$name(", ")") { it.name }
        val selected = Selected(description, depth, evidence)
        return ambiguity?.let { Ambiguous(it, selected) } ?: selected
    }
}
