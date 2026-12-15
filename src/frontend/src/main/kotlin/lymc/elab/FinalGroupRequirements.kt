package lymc.elab

import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.frontend.SourceSpan
import lymc.frontend.SourceShape
import lymc.frontend.afterGroups
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.Requires
import lymc.signature.CallRequirement
import lymc.sir.purePostconditionName

/** Widths count authored arguments only. The final group also consumes the erased proofs. */
internal data class ApplicationGroups(
    val sizes: List<Int>,
    val finalRequirements: List<CallRequirement> = emptyList(),
    val implicitCount: Int = 0,
    val resultSizes: List<Int> = emptyList(),
    val effectWorker: Boolean = false,
    val shape: SourceShape? = null,
) {
    fun drop(count: Int): ApplicationGroups? = when {
        count < sizes.size -> copy(sizes = sizes.drop(count), implicitCount = 0, shape = shape.afterGroups(count))
        count < sizes.size + resultSizes.size -> ApplicationGroups(resultSizes.drop(count - sizes.size), shape = shape.afterGroups(count))
        else -> null
    }
}

internal fun applicationGroups(
    lexicalNames: Map<String, List<List<LogicNameBinding>>>, generics: Map<LName, Int>,
): Map<LName, ApplicationGroups> = buildMap {
    for (layers in lexicalNames.values) for (bindings in layers) for (binding in bindings) {
        val value = binding.valueShape
        if (value is SourceShape.Function) {
            put(binding.name, checkNotNull(value.applicationGroups()))
            continue
        }
        if (binding.parameterGroupSizes.isEmpty() && binding.resultParameterGroups.isEmpty() &&
            binding.functionShape?.result !is SourceShape.Parameter) continue
        val requirements = binding.finalRequirementNames.map { CallRequirement(it, isStatic = true) }
        val implicit = generics[binding.name] ?: 0
        val sizes = binding.parameterGroupSizes.ifEmpty { listOf(checkNotNull(binding.parameterNames).size - implicit) }
        val groups = ApplicationGroups(sizes, requirements, implicit, binding.resultParameterGroups,
            binding.effectGroupWorker, binding.functionShape)
        put(binding.name, groups)
        if (requirements.isNotEmpty()) put(purePostconditionName(binding.name), groups.copy(resultSizes = emptyList()))
    }
}

internal val FunDecl.finalRequirementNames: List<String?>
    get() = if (!isTotal || parameterGroupSizes.isEmpty()) emptyList()
        else contracts.filterIsInstance<Requires>().map { it.proofName }

/** Insert the ordinary proof telescope after the last group, inside the returned function type. */
internal fun LogicTerms.bindFinalRequirements(
    declaration: FunDecl, parameters: LogicScope, result: LymTerm,
): LymTerm {
    var scope = parameters
    var tail = result
    repeat(declaration.parameterGroupSizes.drop(1).sum()) {
        val binder = tail as? LymTerm.Pi
            ?: throw LogicDiagnostic(declaration.span, "grouped result needs a dependent function type")
        scope = scope.extend(binder.nameHint, binder.domain)
        tail = binder.codomain
    }
    val bound = bindRequirements(declaration, scope)
    return bound.scope.pi(tail.weaken(bound.clauses.size), parameters.bindings.size)
}

/** The domains come from the already elaborated result type, including earlier evidence. */
internal fun LogicScope.openFinalRequirements(
    result: LymTerm?, names: List<String?>, span: SourceSpan,
): Pair<LogicScope, LymTerm?> {
    var scope = this
    var tail = result
    for (name in names) {
        val binder = tail as? LymTerm.Pi
            ?: throw LogicDiagnostic(span, "missing proof binder for a final parameter group")
        scope = scope.extend(name, binder.domain).withFact(bound(0))
        tail = binder.codomain
    }
    return scope to tail
}
