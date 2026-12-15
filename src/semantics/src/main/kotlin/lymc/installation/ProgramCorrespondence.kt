package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreRecursor
import lymc.core.LDeclaration
import lymc.core.LDeclarationKind
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.isTypeBinding
import lymc.core.outerBinders
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.sir.EffectCallbackType
import lymc.sir.ErasedIndexRecursion
import lymc.sir.MatchCompanion
import lymc.sir.ProgramLocalDefinition
import lymc.sir.RecordFieldBinding
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirScope
import lymc.sir.SirValue
import lymc.sir.matchesLiteral
import lymc.sir.erasedIndexRecursion
import lymc.sir.matchCases
import lymc.sir.purePostconditionName

/** Actual motive terms from the checked application, scoped by its index and witness binders. */
internal data class CheckedErasedIndexRecursion(
    val recursor: CoreRecursor,
    val shape: ErasedIndexRecursion,
    val motiveIndexType: LymTerm,
    val motiveWitnessType: LymTerm,
    val motiveResultType: LymTerm,
)

class ProgramPostconditionException internal constructor(
    message: String,
    cause: CoreKernelException? = null,
) : RuntimeException(message, cause)

private data class ScopedCase(
    val subject: LymTerm,
    val depth: Int,
    val hypotheses: Map<Int, Int>,
    val reentryFields: Set<Int>,
)

private data class ValueScope(
    val context: CoreContext,
    val erased: Boolean = false,
    val cases: List<ScopedCase> = emptyList(),
    val localBinders: Set<Int> = emptySet(),
    val localDefinitions: Map<Int, ProgramLocalDefinition> = emptyMap(),
    val ghostBinders: Set<Int> = emptySet(),
    val runtimeBindings: List<SirScope> = emptyList(),
    val outer: PureExpressionScope? = null,
    val loopBinders: Set<Int> = emptySet(),
    val loopProjections: Map<SirValue.Let, Int> = emptyMap(),
    val loopGuards: Map<SirValue.Match, Pair<SirCase, Int>> = emptyMap(),
) {
    val sourceDepth: Int get() = outer?.sourceDepth(context.size) ?: context.size
    fun coreSlot(index: Int): Int? =
        if (outer == null) index.takeIf { it in 0 until context.size } else outer.coreSlot(index, context.size)
    fun sourceSlot(index: Int): Int? = if (outer == null) index else outer.sourceSlot(index)
    fun sourceTerm(term: LymTerm, depth: Int = context.size): LymTerm = outer?.rebase(term, depth) ?: term
    fun localReference(term: LymTerm): LymTerm.BVar? = when (term) {
        is LymTerm.BVar -> term
        is LymTerm.Let -> (term.value as? LymTerm.BVar)?.takeIf { variable ->
            val definition = localDefinitions[context.size - 1 - variable.index]
            definition?.use(variable.index) == term
        }
        else -> null
    }
}

/** Source slots stay stable across Core's additional effect-only binders. */
internal class PureExpressionScope(
    val context: CoreContext, private val slots: List<Int?>, private val sourceArguments: List<LymTerm>,
) {
    val sourceSize: Int get() = slots.size
    fun sourceDepth(coreDepth: Int): Int = sourceSize + coreDepth - context.size
    fun coreSlot(index: Int, coreDepth: Int): Int? = when (index) {
        in slots.indices -> slots[index]
        in sourceSize until sourceDepth(coreDepth) -> context.size + index - sourceSize
        else -> null
    }

    fun sourceSlot(coreSlot: Int): Int? = if (coreSlot >= context.size) sourceDepth(coreSlot)
        else slots.indexOf(coreSlot).takeIf { it >= 0 }

    fun rebase(term: LymTerm, coreDepth: Int): LymTerm {
        val extra = coreDepth - context.size
        if (term.maxLooseBVarIndex < extra) return term
        if (term.maxLooseBVarIndex >= sourceDepth(coreDepth)) {
            throw CoreKernelException("ordinary expression uses an out-of-scope SIR binding")
        }
        return term.instantiateArguments(sourceArguments.map { it.weaken(extra) } + (extra - 1 downTo 0).map(::bound))
    }
}

internal class CheckedPureExpression(
    val value: SirValue, val scope: PureExpressionScope, val body: CheckedProgramBody, val captures: List<Int>,
)
/** Repeated expression objects can occur under different lexical bindings. */
internal data class RuntimeValueSite<out T : SirValue>(val value: T, val bindings: List<SirScope>)

internal data class ReusableIndex(val rootBinder: Int, val value: SirValue)

internal class CheckedCallSite(
    val call: SirValue.Call,
    val target: PureCallBinding,
    val depth: Int,
    val runtimeBindings: List<SirScope>,
    val reusable: List<ReusableIndex?>,
    val ordinaryAliases: Map<Int, Int>,
    val scopedArguments: ScopedRuntimeArguments? = null,
    val quotient: CheckedQuotientCall? = null,
    val importedApplication: CheckedImportedPureApplication? = null,
    val forwardedOperand: SirValue? = null,
)

/** An ordinary argument may carry the same checked value as a captured static index. */
internal fun checkedOrdinaryIndexAliases(
    target: ProgramBinding, generics: List<LymTerm>, arguments: List<LymTerm>, dataIndex: (Int) -> Boolean,
): Map<Int, Int> {
    // A re-entry may change an ordinary parameter while keeping its static capture.
    if (target.body.structuralReturn?.calls?.isNotEmpty() == true) return emptyMap()
    return buildMap {
        val firstValue = target.signature.genericParameterCount
        for (index in target.referencedIndexBinders) {
            val position = arguments.indices.firstOrNull {
                firstValue + it !in target.signature.ghostParameters && arguments[it] == generics[index]
            }
            if (position != null && dataIndex(index)) put(index, firstValue + position)
        }
    }
}

internal class CheckedStructuralReturn(
    val match: SirValue.Match,
    val subjectParameter: Int,
    otherParameters: List<Int>,
    calls: Set<RuntimeValueSite<SirValue.RecursiveCall>>,
    varyingIndices: Set<Int>,
) {
    val otherParameters: List<Int> = java.util.List.copyOf(otherParameters)
    val calls: Set<RuntimeValueSite<SirValue.RecursiveCall>> = java.util.Set.copyOf(calls)
    val varyingIndices: Set<Int> = if (calls.isEmpty()) emptySet() else java.util.Set.copyOf(varyingIndices)
    private val argumentByParameter = this.otherParameters.withIndex().associate { it.value to it.index }

    fun argumentIndex(parameter: Int): Int = argumentByParameter.getValue(parameter)
}

/**
 * An induction hypothesis reuses the recursor prefix, not the original subject or its indices.
 * Re-entering this declaration implements that hypothesis only if the prefix stays identical
 * after replacing the index binders and ordinary arguments with the recursive inputs.
 */
private fun SirValue.Match.reentryIndices(
    kernel: LymKernel, context: CoreContext, family: LInductiveClass, levels: Map<Int, CoreLevel>,
    domains: List<LymTerm>, genericCount: Int, branches: List<LymTerm>,
): Set<Int>? {
    val varying = mutableSetOf<Int>()
    // The entire index telescope changes together. Each declaration slot must
    // accept the family's domain instantiated at all earlier indices.
    val actuals = parameters.toMutableList()
    for (index in indices) {
        val slot = domains.lastIndex - ((index as? LymTerm.BVar)?.index ?: return null)
        if (slot !in 0 until genericCount || !varying.add(slot)) return null
        val domain = kernel.infer(context, index)
        if (kernel.isTypeBinding(context, domain) || kernel.isProposition(context, domain)) return null
        val formal = family.familyTelescope.parameters[actuals.size].type.instantiateLevels(levels)
        if (!kernel.isTypeDefEq(context, domain, formal.instantiateArguments(actuals))) return null
        actuals += index
    }
    // Keep every other generic argument in the same telescope when substituting new indices.
    if (varying.isNotEmpty()) for (slot in 0 until genericCount) {
        if (slot !in varying && domains[slot].outerBinders().any { slot - 1 - it in varying }) return null
    }
    for (term in parameters + motive + branches) {
        if (term.outerBinders().any { domains.lastIndex - it >= genericCount || domains.lastIndex - it in varying }) return null
    }
    return varying
}

internal class CheckedProgramBody(
    calls: List<CheckedCallSite>,
    valueTypes: Map<RuntimeValueSite<SirValue>, LymTerm>,
    stableFields: Map<RuntimeValueSite<SirValue.StableField>, CheckedStableFieldRead>,
    nominalUpcasts: Map<RuntimeValueSite<SirValue.NominalUpcast>, CheckedNominalUpcast>,
    emptyEliminationSubjects: Map<RuntimeValueSite<SirValue>, LymTerm>,
    erasedRecursions: Map<RuntimeValueSite<SirValue.RecursorCall>, CheckedErasedIndexRecursion>,
    loops: Map<RuntimeValueSite<SirValue.Let>, CheckedPureLoop>,
    caseFields: Map<SirCase, List<Int>>,
    indexUses: List<SirValue.IndexUse>,
    val structuralReturn: CheckedStructuralReturn?,
    val proofProjection: Int?,
) {
    val calls: List<CheckedCallSite> = java.util.List.copyOf(calls)
    val runtimeCalls: Map<RuntimeValueSite<SirValue.Call>, CheckedCallSite> by lazy {
        this.calls.associateBy { site -> RuntimeValueSite(site.call, site.runtimeBindings) }
    }
    val valueTypes: Map<RuntimeValueSite<SirValue>, LymTerm> = java.util.Map.copyOf(valueTypes)
    val stableFields: Map<RuntimeValueSite<SirValue.StableField>, CheckedStableFieldRead> = java.util.Map.copyOf(stableFields)
    val nominalUpcasts: Map<RuntimeValueSite<SirValue.NominalUpcast>, CheckedNominalUpcast> = java.util.Map.copyOf(nominalUpcasts)
    val emptyEliminationSubjects: Map<RuntimeValueSite<SirValue>, LymTerm> = java.util.Map.copyOf(emptyEliminationSubjects)
    val erasedRecursions: Map<RuntimeValueSite<SirValue.RecursorCall>, CheckedErasedIndexRecursion> = java.util.Map.copyOf(erasedRecursions)
    val loops: Map<RuntimeValueSite<SirValue.Let>, CheckedPureLoop> = java.util.Map.copyOf(loops)
    val caseFields: Map<SirCase, List<Int>> = java.util.Map.copyOf(caseFields)
    val indexUses: List<SirValue.IndexUse> = java.util.List.copyOf(indexUses)
}

/**
 * After checking the whole match against Core, recognize a single proof branch
 * returning a parameter unchanged. Dependent matching can abstract a suffix of
 * the telescope and apply the match to that suffix again. Follow only a direct
 * parameter forwarding, never a constructor field or a computed branch.
 */
private fun SirFunction.proofProjection(kernel: LymKernel, context: CoreContext): Int? {
    val applied = returned as? SirValue.Apply
    val match = (applied?.function ?: returned) as? SirValue.Match ?: return null
    val subject = (match.subject as? SirValue.Local)?.index ?: return null
    val branch = match.cases.singleOrNull() ?: return null
    val source = if (applied == null) branch.body else {
        val function = branch.body as? SirValue.Lambda ?: return null
        if (function.binders.size != applied.arguments.size || applied.arguments.any { it !is SirValue.Local }) return null
        val selected = (function.body as? SirValue.Local)?.index ?: return null
        applied.arguments.getOrNull(selected - parameterTypes.size - branch.binders.size) ?: return null
    }
    val index = (source as? SirValue.Local)?.index ?: return null
    if (index !in genericParameterCount until parameterTypes.size || index in ghostParameters) return null
    if (!kernel.isProposition(context, parameterTypes[subject].weaken(context.size - subject))) return null
    return index - genericParameterCount
}

internal fun applicationOperands(
    term: LymTerm,
    operandCount: Int,
    description: String,
    reject: (String) -> Nothing,
): Pair<LymTerm, List<LymTerm>> {
    var call = term
    val operands = ArrayList<LymTerm>(operandCount)
    repeat(operandCount) {
        val application = call as? LymTerm.App ?: reject("checked $description omits SIR operands")
        operands.add(application.argument)
        call = application.function
    }
    return call to operands.asReversed()
}

private fun checkApplication(
    term: LymTerm,
    head: LymTerm.Const,
    static: List<LymTerm>,
    operandCount: Int,
    reject: (String) -> Nothing,
): List<LymTerm> {
    val (target, operands) = applicationOperands(term, operandCount, "application of '${head.name}'", reject)
    var call = target
    for (generic in static.asReversed()) {
        val application = call as? LymTerm.App ?: reject("checked application of '${head.name}' omits SIR generic arguments")
        if (application.argument != generic) reject("checked application of '${head.name}' changes a SIR generic argument")
        call = application.function
    }
    if (call != head) reject("checked body uses a different SIR target than '${head.name}'")
    return operands
}

/** Recover the selected cases and trailing indices from the checked recursor, in declaration order. */
private fun CoreRecursor.matchOperands(
    term: LymTerm, head: LymTerm.Const, parameters: List<LymTerm>, motive: LymTerm, kernel: LymKernel,
    reject: (String) -> Nothing,
): List<LymTerm> {
    if (blockInductiveNames.size == 1) {
        return checkApplication(term, head, parameters + motive, constructorCases.size + indexCount + 1, reject)
    }
    val operands = checkApplication(term, head, parameters, fixedArgumentCount - parameterCount, reject)
    return checkedMatchArguments(operands, motive, kernel, reject)
}

/** From the operands after the uniform parameters, retain only the selected arms, indices and target. */
internal fun CoreRecursor.checkedMatchArguments(
    operands: List<LymTerm>, motive: LymTerm, kernel: LymKernel, reject: (String) -> Nothing,
): List<LymTerm> {
    if (blockInductiveNames.size == 1) {
        if (operands.first() != motive) reject("match changes constructor parameters or the computation motive")
        return operands.subList(1, operands.size)
    }
    for ((index, name) in blockInductiveNames.withIndex()) {
        if (name == inductiveName) {
            if (operands[index] != motive) reject("checked mutual match changes the selected motive")
        } else {
            val companion = kernel.environment.lookupInductive(name) ?: reject("missing match companion '$name'")
            if (!MatchCompanion.isMotive(operands[index], companion.indexCount)) {
                reject("checked mutual match changes the companion motive for '$name'")
            }
        }
    }
    return buildList {
        for ((index, layout) in constructorCases.withIndex()) {
            val branch = operands[caseArgumentOffset - parameterCount + index]
            if (layout.inductiveName == inductiveName) add(branch)
            else if (!MatchCompanion.isBranch(branch, layout)) {
                reject("checked mutual match changes the companion case for '${layout.constructorName}'")
            }
        }
        addAll(operands.subList(indexArgumentOffset - parameterCount, operands.size))
    }
}

internal fun checkedRecordProjectionReceiver(
    value: SirValue.Projection,
    term: LymTerm,
    kernel: LymKernel,
    accessor: (LName) -> RecordFieldBinding?,
    reject: (String) -> Nothing,
    arguments: List<LymTerm> = value.genericArguments,
): LymTerm {
    val field = value.field
    val record = kernel.environment.lookupInductive(field.family) as? LRecordClass
    if (record == null || field.projection !in record.projectionNames || value.genericArguments.size != record.parameterCount ||
        accessor(field.projection) != field) {
        reject("'${field.projection}' is not a SIR projection of '${field.family}'")
    }
    if (field.isGhost) reject("ghost field '${field.projection}' cannot be projected as a runtime value")
    return checkApplication(term, LymTerm.Const(field.accessor, value.universes), arguments, 1, reject).single()
}

internal fun checkedCallOperands(
    call: SirValue.Call,
    target: PureCallBinding,
    term: LymTerm,
    reject: (String) -> Nothing,
    staticArguments: List<LymTerm> = call.genericArguments,
    erasedOperand: Int? = null,
    rebaseGhost: (LymTerm) -> LymTerm = { it },
): List<LymTerm> {
    val signature = target.signature
    if (target.name != call.name) reject("call to '${call.name}' has a different installed identity")
    if (call.genericArguments.size != signature.genericParameterCount ||
        call.arguments.size + call.genericArguments.size != target.parameterTypes.size) {
        reject("call to '${call.name}' has the wrong SIR arity")
    }
    if (call.arguments.takeLast(signature.requirements.size).any { it !is SirValue.Proof }) {
        reject("call to '${call.name}' must supply proof operands for its preconditions")
    }
    val actuals = checkApplication(term, LymTerm.Const(call.name, call.universes), staticArguments,
        call.arguments.size, reject)
    for ((index, operand) in call.arguments.withIndex()) {
        val ghost = index == erasedOperand || signature.genericParameterCount + index in signature.ghostParameters
        if (ghost != (operand is SirValue.Ghost) || (operand is SirValue.Ghost && rebaseGhost(operand.term) != actuals[index])) {
            reject("call to '${call.name}' changes ghost operand ${index + 1}")
        }
    }
    return actuals
}

internal fun checkConstructorOperands(
    value: SirValue.Constructor,
    term: LymTerm,
    kernel: LymKernel,
    ghostParametersOf: (LName) -> Set<Int>,
    reject: (String) -> Nothing,
    rebaseParameter: (LymTerm) -> LymTerm = { it },
    checkField: (SirValue, LymTerm, Boolean) -> Unit,
) {
    val family = kernel.environment.lookupInductive(value.family) ?: reject("unknown SIR constructor family '${value.family}'")
    val constructor = family.constructors.singleOrNull { it.name == value.name }
        ?: reject("'${value.name}' is not a constructor of '${value.family}'")
    val fieldStart = value.genericArguments.size
    if (family is LRecordClass && fieldStart != family.parameterCount) {
        reject("SIR record '${value.name}' changes the parameter and field boundary")
    }
    var result = constructor.type
    repeat(fieldStart + value.fields.size) {
        result = (result as? LymTerm.Pi)?.codomain ?: reject("wrong arity for SIR constructor '${value.name}'")
    }
    if (result is LymTerm.Pi || fieldStart < family.parameterCount) {
        reject("wrong arity for SIR constructor '${value.name}'")
    }
    val fields = checkApplication(term, LymTerm.Const(value.name, value.universes),
        value.genericArguments.map(rebaseParameter), value.fields.size, reject)
    val ghosts = ghostParametersOf(constructor.name)
    if (ghosts.any { it < fieldStart }) reject("SIR constructor hides a ghost field in its generic arguments")
    for ((index, field) in value.fields.withIndex()) {
        checkField(field, fields[index], fieldStart + index in ghosts)
    }
}

/** Match the checked Core shape to the SIR's ordered bindings and return operation. */
internal fun checkProgramCorrespondence(
    sir: SirFunction,
    definition: LDeclaration,
    kernel: LymKernel,
    accessor: (LName) -> RecordFieldBinding?,
    program: (LName) -> PureCallBinding?,
    stableFieldAt: StableFieldResolver = { _, _, _ -> null },
    nominalUpcast: NominalUpcastResolver = { _, _, _ -> null },
    referenceIdentity: lymc.sir.ReferenceIdentityResolver = { _, _, _ -> null },
    ghostParametersOf: (LName) -> Set<Int>,
): CheckedProgramBody {
    fun reject(reason: String): Nothing =
        throw CoreKernelException("program correspondence for '${sir.name}': $reason")

    if (definition.kind != LDeclarationKind.CHECKED_DEFINITION || definition.name != sir.name ||
        definition.universeParameters != sir.universeParameters) {
        reject("checked definition identity differs from SIR")
    }

    var type = definition.type
    var body = definition.value ?: reject("missing checked body")
    var context = CoreContext.empty
    for ((index, parameterType) in sir.parameterTypes.withIndex()) {
        val signature = type as? LymTerm.Pi ?: reject("missing parameter ${index + 1} in checked signature")
        val binding = body as? LymTerm.Lam ?: reject("missing parameter ${index + 1} in checked body")
        if (signature.domain != parameterType || binding.domain != parameterType) {
            reject("checked parameter ${index + 1} differs from SIR")
        }
        kernel.checkContextParameter(sir.name, sir.callSignature, index, signature.domain, context)
        if (index >= sir.callSignature.explicitParameterCount && !kernel.isProposition(context, parameterType)) {
            reject("precondition parameter ${index + 1} must be a proposition")
        }
        context = context.extend(binding.nameHint, parameterType)
        type = signature.codomain
        body = binding.body
    }
    if (type != sir.returnType) reject("checked return type differs from SIR")
    return checkProgramValueBody(sir.name, sir.returned, body, ValueScope(context, ghostBinders = sir.ghostParameters.toSet()),
        kernel, accessor, program, stableFieldAt, nominalUpcast, referenceIdentity, ghostParametersOf, sir)
}

internal fun checkPureExpression(
    name: LName, value: SirValue.Lambda, term: LymTerm, scope: PureExpressionScope, kernel: LymKernel,
    accessor: (LName) -> RecordFieldBinding?, program: (LName) -> PureCallBinding?,
    stableFieldAt: StableFieldResolver, nominalUpcast: NominalUpcastResolver, referenceIdentity: lymc.sir.ReferenceIdentityResolver,
    ghostParametersOf: (LName) -> Set<Int>,
    resultType: LymTerm, definitions: Map<Int, ProgramLocalDefinition>,
): CheckedPureExpression {
    val captures = sortedSetOf<Int>()
    val body = checkProgramValueBody(name, value, term, ValueScope(scope.context, localDefinitions = definitions, outer = scope),
        kernel, accessor, program, stableFieldAt, nominalUpcast, referenceIdentity, ghostParametersOf, captures = captures, rootType = resultType)
    return CheckedPureExpression(value, scope, body, captures.toList())
}

private fun checkProgramValueBody(
    name: LName, returned: SirValue, term: LymTerm, root: ValueScope, kernel: LymKernel,
    accessor: (LName) -> RecordFieldBinding?, program: (LName) -> PureCallBinding?,
    stableFieldAt: StableFieldResolver, nominalUpcast: NominalUpcastResolver, referenceIdentity: lymc.sir.ReferenceIdentityResolver,
    ghostParametersOf: (LName) -> Set<Int>,
    sir: SirFunction? = null, captures: MutableSet<Int>? = null, rootType: LymTerm? = null,
): CheckedProgramBody {
    fun reject(reason: String): Nothing = throw CoreKernelException("program correspondence for '$name': $reason")
    val genericCount = sir?.genericParameterCount ?: 0
    val parameters = sir?.parameterTypes.orEmpty()
    fun capture(index: Int) {
        if (root.outer != null && index < root.sourceDepth) captures?.add(index)
    }
    val valueTypes = linkedMapOf<RuntimeValueSite<SirValue>, LymTerm>()
    val stableFields = linkedMapOf<RuntimeValueSite<SirValue.StableField>, CheckedStableFieldRead>()
    val nominalUpcasts = linkedMapOf<RuntimeValueSite<SirValue.NominalUpcast>, CheckedNominalUpcast>()
    val emptyEliminationSubjects = linkedMapOf<RuntimeValueSite<SirValue>, LymTerm>()
    val erasedRecursions = linkedMapOf<RuntimeValueSite<SirValue.RecursorCall>, CheckedErasedIndexRecursion>()
    val loops = linkedMapOf<RuntimeValueSite<SirValue.Let>, CheckedPureLoop>()
    val caseFields = linkedMapOf<SirCase, List<Int>>()
    val calls = mutableListOf<CheckedCallSite>()
    val indexUses = mutableListOf<SirValue.IndexUse>()
    val recursiveCalls = linkedSetOf<RuntimeValueSite<SirValue.RecursiveCall>>()
    var varyingIndices = emptySet<Int>()
    val appliedReturn = returned as? SirValue.Apply
    val structuralReturn = ((appliedReturn?.function ?: returned) as? SirValue.Match)?.takeIf { it.structuralReturn }
    val subjectParameter = (structuralReturn?.subject as? SirValue.Local)?.index
    val valueParameters = genericCount until parameters.size
    val otherParameters = if (subjectParameter == null) emptyList() else valueParameters.filter { it != subjectParameter }
    if (structuralReturn != null) {
        if (subjectParameter == null || subjectParameter !in valueParameters ||
            appliedReturn?.arguments.orEmpty() != otherParameters.map { SirValue.Local(it) } ||
            (otherParameters.isNotEmpty() && structuralReturn.cases.any {
                (it.body as? SirValue.Lambda)?.binders?.size != otherParameters.size
            })) {
            reject("structural return must match a value parameter and forward the other parameters in declaration order")
        }
    }

    fun bindBody(term: LymTerm, binders: List<LymTerm>, outer: ValueScope, description: String): Pair<LymTerm, CoreContext> {
        var body = term
        var scope = outer.context
        for (authored in binders) {
            val domain = outer.sourceTerm(authored, scope.size)
            val binder = body as? LymTerm.Lam ?: reject("checked $description is missing a binder")
            if (binder.domain != domain) reject("checked $description changes a binder type")
            scope = scope.extend(binder.nameHint, domain)
            body = binder.body
        }
        return body to scope
    }

    // A named function is represented by a closure at runtime. Check its application to
    // each fresh argument, without introducing an eta equation in the checked definition.
    fun bindReference(term: LymTerm, value: SirValue.Lambda, outer: ValueScope): Pair<LymTerm, CoreContext> {
        val arity = when (val call = value.body) {
            is SirValue.Call -> call.arguments.size
            is SirValue.Constructor -> call.fields.size
            is SirValue.Projection -> 1
            else -> reject("function reference requires a direct call, constructor or projection")
        }
        if (arity != value.binders.size) reject("function reference changes its argument count")
        var local = outer.context
        var type = kernel.infer(local, term)
        for (authored in value.binders) {
            val binder = kernel.whnf(local, type) as? LymTerm.Pi ?: reject("function reference is missing a binder")
            if (binder.domain != outer.sourceTerm(authored, local.size)) reject("function reference changes a binder type")
            local = local.extend(binder.nameHint, binder.domain)
            type = binder.codomain
        }
        val application = (arity - 1 downTo 0).fold(term.weaken(arity)) { function, position ->
            LymTerm.App(function, bound(position))
        }
        return application to local
    }

    fun isDataOperand(context: CoreContext, term: LymTerm): Boolean {
        val type = kernel.infer(context, term)
        return !kernel.isProposition(context, type) && !kernel.isTypeBinding(context, type)
    }

    fun recordEmptyElimination(
        value: SirValue, term: LymTerm, scope: ValueScope, recursor: CoreRecursor, target: LymTerm,
        explicitOperands: List<LymTerm> = emptyList(),
    ) {
        if (recursor.constructorCases.isNotEmpty()) return
        val family = kernel.environment.lookupInductive(recursor.inductiveName) ?: return
        if (family.recursor !== recursor || recursor.blockInductiveNames != listOf(family.name) || family.constructors.isNotEmpty()) return
        // A direct eliminator also requires its explicit prefix to erase in the checked source scope.
        if (explicitOperands.any { isDataOperand(scope.context, it) }) return
        val site = RuntimeValueSite(value, scope.runtimeBindings)
        emptyEliminationSubjects[site] = kernel.infer(scope.context, target)
        if (site !in valueTypes) valueTypes[site] = kernel.infer(scope.context, term)
    }

    // Reuse an evaluated binding or a chain of checked field reads of it.
    fun reusableIndex(term: LymTerm, scope: ValueScope): ReusableIndex? {
        val context = scope.context
        if (!isDataOperand(context, term)) return null
        val local = scope.localReference(term)
        if (local != null) {
            val index = scope.sourceSlot(context.size - 1 - local.index) ?: return null
            if (index in scope.ghostBinders || index in scope.loopBinders) return null
            if (index !in 0 until root.sourceDepth && index !in scope.localBinders) return null
            if (!scope.erased) capture(index)
            val value = if (index < genericCount) {
                SirValue.IndexUse(index, context.lookup(local.index)?.nameHint ?: (index + 1).toString())
            } else {
                SirValue.Local(index)
            }
            return ReusableIndex(index, value)
        }
        val application = term as? LymTerm.App ?: return null
        val (head, arguments) = application.constantApplication() ?: return null
        val field = accessor(head.name)?.takeIf { it.accessor == head.name && !it.isGhost } ?: return null
        val record = kernel.environment.lookupInductive(field.family) as? LRecordClass ?: return null
        if (arguments.size != record.parameterCount + 1) return null
        val source = reusableIndex(application.argument, scope) ?: return null
        return ReusableIndex(source.rootBinder,
            SirValue.Projection(field, head.levels, arguments.dropLast(1), source.value))
    }

    fun checkValue(
        value: SirValue, term: LymTerm, scope: ValueScope, loop: CheckedPureLoop? = null, packetUse: Int? = null,
    ) {
        when (value) {
            is SirValue.Local -> {
                if (value.index in scope.ghostBinders) reject("ghost binding cannot be used as a runtime value")
                if (value.index in scope.loopBinders && value.index != packetUse) {
                    reject("loop state packet cannot be used as a runtime value")
                }
                val slot = scope.coreSlot(value.index)
                val local = scope.localReference(term)
                    ?: EffectCallbackType.valueViewLocal(kernel.typeQueries(), scope.context, term)
                if (value.index < genericCount || slot == null || local?.index != scope.context.size - 1 - slot) {
                    reject("checked return does not use the SIR return operand")
                }
                if (scope.cases.any { value.index in it.hypotheses.values }) {
                    reject("SIR induction hypothesis needs its recursive field binding")
                }
                if (!scope.erased) capture(value.index)
            }
            is SirValue.IndexUse -> {
                if (value.index !in 0 until genericCount ||
                    term != bound(scope.context.size - 1 - value.index)) {
                    reject("checked body changes the type index used as data")
                }
                val type = kernel.infer(scope.context, term)
                if (kernel.isErasedRuntimeBinding(scope.context, type)) {
                    reject("SIR type index used as data does not have a data type")
                }
                if (!scope.erased) indexUses.add(value)
            }
            is SirValue.MatchedValue -> {
                val case = scope.cases.getOrNull(value.match)
                    ?: reject("SIR match subject is outside its case")
                if (term != case.subject.weaken(scope.context.size - case.depth)) {
                    reject("checked body changes the matched value")
                }
            }
            is SirValue.RecursiveCall -> {
                if (value.field in scope.ghostBinders) reject("cannot recurse at runtime on a ghost field")
                val branch = scope.cases.getOrNull(value.match)
                val binder = branch?.hypotheses?.get(value.field)
                    ?: reject("SIR induction hypothesis does not belong to a recursive field of this case")
                val (hypothesis, operands) = applicationOperands(term, value.arguments.size, "recursive call", ::reject)
                if (hypothesis != bound(scope.context.size - 1 - checkNotNull(scope.coreSlot(binder)))) {
                    reject("checked body changes the induction hypothesis")
                }
                for ((argument, checked) in value.arguments.zip(operands)) checkValue(argument, checked, scope)
                if (value.field in branch.reentryFields && value.arguments.size == otherParameters.size) {
                    val site = RuntimeValueSite(value, scope.runtimeBindings)
                    recursiveCalls.add(site)
                    valueTypes[site] = kernel.infer(scope.context, term)
                }
            }
            is SirValue.Natural -> {
                if (!value.matchesLiteral(term)) reject("checked body differs from the SIR natural literal")
            }
            is SirValue.Text -> {
                if (!value.matchesLiteral(term)) reject("checked body differs from the SIR text literal")
                valueTypes[RuntimeValueSite(value, scope.runtimeBindings)] = kernel.infer(scope.context, term)
            }
            is SirValue.Proof -> {
                if (term != scope.sourceTerm(value.term)) reject("checked body differs from the SIR proof operand")
                if (!kernel.isProposition(scope.context, kernel.infer(scope.context, term))) {
                    reject("SIR proof operand does not prove a proposition")
                }
            }
            is SirValue.TypeValue -> {
                if (term != scope.sourceTerm(value.term)) reject("checked body changes the type operand")
                if (!kernel.isTypeBinding(scope.context, kernel.infer(scope.context, term))) {
                    reject("SIR type operand must produce a type")
                }
            }
            is SirValue.Ghost -> reject("ghost operand requires a checked ghost position")
            is SirValue.Let -> {
                val binding = term as? LymTerm.Let ?: reject("checked body drops a SIR local binding")
                if (binding.type != scope.sourceTerm(value.type)) reject("checked body changes a SIR local binding type")
                val checkedLoop = value.loop?.let { checkPureLoopLayout(value, scope.sourceDepth, ::reject) }
                val initializer = value.initializer
                val ghost = initializer as? SirValue.Ghost
                val projection = scope.loopProjections[value]
                if (projection != null && kernel.isErasedRuntimeBinding(scope.context, binding.type)) {
                    reject("loop state field must have a runtime type")
                }
                if (ghost != null) {
                    if (scope.sourceTerm(ghost.term) != binding.value) reject("checked body changes a SIR ghost initializer")
                } else checkValue(initializer, binding.value, scope, loop = checkedLoop, packetUse = projection)
                val context = scope.context
                val slot = scope.sourceDepth
                val bodyScope = scope.copy(
                    context = context.extend(binding.nameHint, binding.type),
                    localBinders = scope.localBinders + slot,
                    localDefinitions = scope.localDefinitions + (context.size to ProgramLocalDefinition(binding.type, binding.value)),
                    ghostBinders = if (ghost == null) scope.ghostBinders else scope.ghostBinders + slot,
                    runtimeBindings = scope.runtimeBindings + value,
                    loopBinders = if (checkedLoop == null) scope.loopBinders else scope.loopBinders + slot,
                    loopProjections = when {
                        checkedLoop != null -> scope.loopProjections + checkedLoop.output.associateWith { slot }
                        projection != null -> scope.loopProjections - value
                        else -> scope.loopProjections
                    },
                )
                checkValue(value.body, binding.body, bodyScope)
                if (checkedLoop != null) loops[RuntimeValueSite(value, scope.runtimeBindings)] = checkedLoop
            }
            is SirValue.Constructor -> {
                checkConstructorOperands(value, term, kernel, ghostParametersOf, ::reject,
                    rebaseParameter = { scope.sourceTerm(it) }) { field, checkedField, ghost ->
                    if (ghost) {
                        if (field !is SirValue.Ghost || scope.sourceTerm(field.term) != checkedField) {
                            reject("SIR constructor changes its checked ghost operand")
                        }
                    } else checkValue(field, checkedField, scope, packetUse = packetUse)
                }
                valueTypes[RuntimeValueSite(value, scope.runtimeBindings)] = kernel.infer(scope.context, term)
            }
            is SirValue.Projection -> {
                val receiver = checkedRecordProjectionReceiver(value, term, kernel, accessor, ::reject,
                    value.genericArguments.map { scope.sourceTerm(it) })
                checkValue(value.receiver, receiver, scope, packetUse = packetUse)
            }
            is SirValue.StableField -> {
                val read = checkStableFieldRead(value, term, scope.context, kernel, stableFieldAt, ::reject) { operand, actual ->
                    checkValue(operand, actual, scope)
                }
                val site = RuntimeValueSite(value, scope.runtimeBindings)
                stableFields[site] = read
                valueTypes[site] = kernel.infer(scope.context, term)
            }
            is SirValue.NominalUpcast -> {
                val view = checkNominalUpcast(value, term, scope.context, kernel, nominalUpcast, ::reject) { operand, actual ->
                    checkValue(operand, actual, scope)
                }
                val site = RuntimeValueSite(value, scope.runtimeBindings)
                nominalUpcasts[site] = view
                valueTypes[site] = view.targetType
            }
            is SirValue.SameRef -> checkReferenceIdentity(value, term, scope.context, kernel, referenceIdentity, ::reject) { operand, actual ->
                checkValue(operand, actual, scope)
            }
            is SirValue.Call -> {
                val target = program(value.name) ?: reject("call to '${value.name}' needs a checked program")
                val genericArguments = value.genericArguments.map { scope.sourceTerm(it) }
                if (loop != null) {
                    if (target !is ProgramBinding || !target.pureLoopRunner ||
                        kernel.environment.lookup(target.name) != target.definition) {
                        reject("pure loop needs the installed Prelude runner")
                    }
                    val actuals = checkedCallOperands(value, target, term, ::reject, genericArguments, erasedOperand = 0) {
                        scope.sourceTerm(it)
                    }
                    checkValue(loop.step, actuals[1], scope, loop = loop)
                    checkValue(value.arguments[2], actuals[2], scope)
                    return
                }
                val arguments = checkedCallOperands(value, target, term, ::reject, genericArguments) { scope.sourceTerm(it) }
                val convention = target.signature
                for ((slot, path) in convention.observedFields.withIndex()) {
                    val receiver = scope.localReference(arguments[path.parameter]) ?: reject("static field premise needs its actual receiver")
                    val owner = sir?.callSignature ?: reject("static field premise needs a current heap observation")
                    val receiverSlot = scope.context.size - 1 - receiver.index
                    val input = owner.observedFields.indexOfFirst { it.parameter + owner.genericParameterCount == receiverSlot &&
                        it.field == path.field }
                    if (input < 0) reject("static field premise is unavailable in this pure caller")
                    val current = bound(scope.context.size - 1 - owner.authoredParameterCount - input)
                    val actual = arguments[convention.authoredParameterCount - convention.genericParameterCount + slot]
                    if (!kernel.isDefEq(scope.context, kernel.infer(scope.context, actual), current, actual)) {
                        reject("static field premise changes the caller's entry observation")
                    }
                }
                val local = target as? ProgramBinding
                val referencedIndexBinders = local?.referencedIndexBinders.orEmpty()
                val reused = genericArguments.mapIndexed { index, argument ->
                    if (index in referencedIndexBinders) reusableIndex(argument, scope) else null
                }
                val aliases = local?.let {
                    checkedOrdinaryIndexAliases(it, genericArguments, arguments) { index ->
                        reused[index] != null || isDataOperand(scope.context, genericArguments[index])
                    }
                }.orEmpty()
                val quotient = (target as? KernelQuotientCall)?.checkedApplication(scope.context, value.universes, arguments)
                val importedApplication = (target as? ImportedPureCall)?.let {
                    CheckedImportedPureApplication(it, scope.context, genericArguments + arguments)
                }
                // Preserve evaluation of every computed data operand. A bare index in an
                // unselected position needs no runtime source, even inside a proof argument.
                val projection = local?.body?.proofProjection?.takeIf { selected ->
                    value.arguments.indices.all { position ->
                        position == selected || when (value.arguments[position]) {
                            is SirValue.Local, is SirValue.IndexUse, is SirValue.Natural, is SirValue.MatchedValue,
                            is SirValue.TypeValue, is SirValue.Ghost, is SirValue.Proof -> true
                            else -> !isDataOperand(scope.context, arguments[position])
                        }
                    }
                }
                if (!scope.erased) {
                    if (projection != null) valueTypes[RuntimeValueSite(value, scope.runtimeBindings)] = kernel.infer(scope.context, term)
                    calls.add(CheckedCallSite(value, target, scope.context.size, scope.runtimeBindings, reused, aliases,
                        quotient = quotient, importedApplication = importedApplication, forwardedOperand = projection?.let(value.arguments::get)))
                }
                for ((position, operand) in value.arguments.withIndex()) {
                    if (operand is SirValue.Ghost) continue
                    val at = if (projection != null && position != projection) scope.copy(erased = true) else scope
                    checkValue(operand, arguments[position], at)
                }
            }
            is SirValue.RecursorCall -> {
                val recursor = kernel.environment.lookupRecursorByName(value.name)
                    ?: reject("'${value.name}' is not a checked eliminator")
                if (kernel.environment.lookupInductive(recursor.inductiveName)?.nestedRecursor === recursor) {
                    reject("nested elimination requires a logical position")
                }
                if (recursor.constructorCases.any { ghostParametersOf(it.constructorName).isNotEmpty() }) {
                    reject("explicit elimination of ghost fields requires a logical position")
                }
                if (value.arguments.size < recursor.fixedArgumentCount) reject("SIR eliminator call is missing operands")
                val head = LymTerm.Const(recursor.recursorName, value.universes)
                val arguments = checkApplication(term, head, emptyList(), value.arguments.size, ::reject)
                val target = value.arguments[recursor.targetArgumentOffset]
                if (target is SirValue.Ghost) {
                    val shape = recursor.erasedIndexRecursion(kernel.environment)
                        ?: reject("erased elimination needs a checked singleton with an index-supplied field and recursive hypothesis")
                    if (arguments.size != recursor.fixedArgumentCount) reject("erased indexed elimination needs exactly its fixed operands")
                    if (scope.sourceTerm(target.term) != arguments[recursor.targetArgumentOffset]) {
                        reject("erased indexed elimination changes its witness")
                    }
                    for (position in 0 until recursor.caseArgumentOffset) {
                        val actual = arguments[position]
                        when (val operand = value.arguments[position]) {
                            is SirValue.TypeValue -> checkValue(operand, actual, scope)
                            is SirValue.Ghost -> if (scope.sourceTerm(operand.term) != actual) {
                                reject("erased indexed elimination changes its static operand ${position + 1}")
                            }
                            else -> reject("erased indexed elimination needs a static operand at position ${position + 1}")
                        }
                    }
                    val motive = arguments[recursor.motiveArgumentOffset] as? LymTerm.Lam
                        ?: reject("erased indexed elimination needs an index binder in its actual motive")
                    val witness = motive.body as? LymTerm.Lam
                        ?: reject("erased indexed elimination needs a witness binder in its actual motive")
                    if (witness.body.withoutInnerBinders(1) == null) reject("erased indexed elimination result depends on its witness")
                    if (kernel.isErasedRuntimeBinding(scope.context, motive.domain)) reject("erased indexed elimination needs a runtime index")
                    val index = recursor.indexArgumentOffset
                    checkValue(value.arguments[index], arguments[index], scope)

                    val arm = value.arguments[recursor.caseArgumentOffset] as? SirValue.Lambda
                        ?: reject("erased indexed elimination needs an inline case with its recursive hypothesis")
                    if (arm.binders.size != 3) reject("erased indexed elimination case needs exactly three binders")
                    val (body, local) = bindBody(arguments[recursor.caseArgumentOffset], arm.binders, scope, "erased indexed case")
                    val ih = arm.binders.lastIndex - (shape.recursiveField + 1)
                    val call = kernel.whnf(local, checkNotNull(local.lookup(ih)).type.weaken(ih + 1)) as? LymTerm.Pi
                        ?: reject("erased indexed elimination needs a recursive argument binder")
                    val afterArgument = local.extend(call.nameHint, call.domain)
                    val edge = kernel.whnf(afterArgument, call.codomain) as? LymTerm.Pi
                        ?: reject("erased indexed elimination needs a recursive descent binder")
                    if (!kernel.isProposition(afterArgument, edge.domain) ||
                        !kernel.isTypeDefEq(local, call.domain, motive.domain.weaken(arm.binders.size))) {
                        reject("erased indexed elimination recursive hypothesis must take the same index type and a proof of descent")
                    }
                    checkValue(arm.body, body, scope.copy(
                        context = local,
                        localBinders = scope.localBinders + (scope.sourceDepth until scope.sourceDepth + arm.binders.size),
                        ghostBinders = scope.ghostBinders + (scope.sourceDepth + shape.recursiveField),
                        runtimeBindings = scope.runtimeBindings + arm,
                    ))
                    val site = RuntimeValueSite(value, scope.runtimeBindings)
                    erasedRecursions[site] = CheckedErasedIndexRecursion(recursor, shape, motive.domain, witness.domain, witness.body)
                    valueTypes[site] = sir?.returnType?.takeIf { value === returned && scope === root }
                        ?: kernel.infer(scope.context, term)
                } else {
                    for ((operand, checkedOperand) in value.arguments.zip(arguments)) checkValue(operand, checkedOperand, scope)
                    if (arguments.size == recursor.fixedArgumentCount) {
                        recordEmptyElimination(value, term, scope, recursor, arguments[recursor.targetArgumentOffset],
                            arguments.subList(0, recursor.targetArgumentOffset))
                    }
                }
            }
            is SirValue.Lambda -> {
                val (body, local) = if (term is LymTerm.Lam) bindBody(term, value.binders, scope, "lambda")
                    else bindReference(term, value, scope)
                valueTypes[RuntimeValueSite(value, scope.runtimeBindings)] =
                    rootType?.takeIf { value === returned && scope === root } ?: kernel.infer(scope.context, term)
                val slot = scope.sourceDepth
                checkValue(value.body, body, scope.copy(
                    context = local,
                    localBinders = scope.localBinders + (slot until slot + value.binders.size),
                    runtimeBindings = scope.runtimeBindings + value,
                    loopBinders = if (loop == null) scope.loopBinders else scope.loopBinders + slot,
                    loopProjections = if (loop == null) scope.loopProjections
                        else scope.loopProjections + loop.header.associateWith { slot },
                    loopGuards = if (loop == null) scope.loopGuards else scope.loopGuards + (loop.guard to (loop.stopped to slot)),
                ), packetUse = packetUse)
            }
            is SirValue.Apply -> {
                val (function, operands) = applicationOperands(term, value.arguments.size, "function application", ::reject)
                checkValue(value.function, function, scope)
                for ((operand, checkedOperand) in value.arguments.zip(operands)) checkValue(operand, checkedOperand, scope)
            }
            is SirValue.Match -> {
                if (value.structuralReturn && (value !== structuralReturn || scope.runtimeBindings.isNotEmpty())) {
                    reject("structural match must be the function's return")
                }
                val family = kernel.environment.lookupInductive(value.family) ?: reject("unknown SIR match family '${value.family}'")
                val recursor = family.recursor
                val layouts = recursor.matchCases
                if (value.parameters.size != recursor.parameterCount ||
                    value.indices.size != recursor.indexCount || value.cases.size != layouts.size) {
                    reject("SIR match does not match the checked recursor signature")
                }
                val actualParameters = value.parameters.map { scope.sourceTerm(it) }
                val arguments = recursor.matchOperands(term, LymTerm.Const(recursor.recursorName, value.universes),
                    actualParameters, scope.sourceTerm(value.motive), kernel, ::reject)
                if (arguments.subList(layouts.size, arguments.lastIndex) != value.indices.map { scope.sourceTerm(it) }) {
                    reject("checked match changes an index argument")
                }
                checkValue(value.subject, arguments.last(), scope)
                valueTypes[RuntimeValueSite(value, scope.runtimeBindings)] = kernel.infer(scope.context, term)
                recordEmptyElimination(value, term, scope, recursor, arguments.last())

                val recursorLevels = recursor.universeParameters.zip(value.universes).toMap()
                val reentry = if (value === structuralReturn) {
                    value.reentryIndices(kernel, scope.context, family, recursorLevels,
                        parameters, genericCount, arguments.take(layouts.size))
                } else null
                if (reentry != null) varyingIndices = reentry
                val familyLevels = family.universeParameters.map(recursorLevels::getValue)
                for ((index, layout) in layouts.withIndex()) {
                    val branch = value.cases[index]
                    if (branch.constructor != layout.constructorName) reject("SIR match changes the constructor order")
                    if (branch.binders.size != layout.fieldCount + layout.recursiveFields.size) {
                        reject("SIR case '${branch.constructor}' has the wrong number of binders")
                    }
                    val (branchTerm, branchContext) = bindBody(arguments[index], branch.binders, scope, "case")
                    val recursiveFields = layout.recursiveFields.associateBy { it.fieldOffset }
                    val hypotheses = mutableMapOf<Int, Int>()
                    val reentryFields = mutableSetOf<Int>()
                    val outerDepth = scope.sourceDepth
                    var slot = 0
                    val positions = List(layout.fieldCount) { offset ->
                        val field = slot++
                        val recursive = recursiveFields[offset]
                        if (recursive != null) {
                            val position = outerDepth + field
                            hypotheses[position] = outerDepth + slot++
                            if (reentry != null && recursive.inductiveName == family.name && recursive.higherOrderBinders.isEmpty()) {
                                reentryFields.add(position)
                            }
                        }
                        field
                    }
                    caseFields[branch] = positions
                    val fields = positions.map { bound(branch.binders.lastIndex - it) }
                    val constructor: LymTerm = LymTerm.Const(layout.constructorName, familyLevels)
                    val reconstructed = (actualParameters.map { it.weaken(branch.binders.size) } + fields).fold(constructor, LymTerm::App)
                    val checkedCase = ScopedCase(reconstructed, branchContext.size, hypotheses, reentryFields)
                    val ghosts = ghostParametersOf(branch.constructor)
                    val localGhosts = ghosts.map { outerDepth + positions[it - family.parameterCount] }
                    val loopGuard = scope.loopGuards[value]
                    if (loopGuard != null) {
                        for (index in branch.binders.indices) {
                            val branchDomain = checkNotNull(branchContext.lookup(index)).type.weaken(index + 1)
                            if (!kernel.isProposition(branchContext, branchDomain)) {
                                reject("pure loop guard case must bind only erased proof fields")
                            }
                        }
                    }
                    checkValue(branch.body, branchTerm, scope.copy(
                        context = branchContext, cases = scope.cases + checkedCase,
                        localBinders = scope.localBinders + positions.map { outerDepth + it },
                        ghostBinders = scope.ghostBinders + localGhosts,
                        runtimeBindings = scope.runtimeBindings + branch,
                        loopGuards = if (loopGuard == null) scope.loopGuards else scope.loopGuards - value,
                    ), packetUse = loopGuard?.takeIf { it.first === branch }?.second)
                }
            }
        }
    }
    checkValue(returned, term, root)
    val structural = structuralReturn?.let {
        CheckedStructuralReturn(it, checkNotNull(subjectParameter), otherParameters, recursiveCalls, varyingIndices)
    }
    return CheckedProgramBody(calls, valueTypes, stableFields, nominalUpcasts,
        emptyEliminationSubjects, erasedRecursions, loops, caseFields, indexUses, structural, sir?.proofProjection(kernel, root.context))
}

/** Check the real callee and arguments before conversion can erase the result binding. */
internal fun checkProgramPostcondition(
    sir: SirFunction,
    postcondition: LymTerm,
    certificate: UncheckedDeclaration,
) {
    fun reject(reason: String): Nothing =
        throw ProgramPostconditionException("postcondition for '${sir.name}': $reason")

    if (certificate.name != purePostconditionName(sir.name) ||
        certificate.universeParameters != sir.universeParameters) {
        reject("certificate identity differs from the checked definition")
    }
    val actual = checkPurePostconditionType(sir.name, sir.universeParameters, sir.parameterTypes, sir.returnType, certificate.type)
    if (actual != postcondition) reject("claimed postcondition differs from the source program")
}

/** Use the same authored result binding for a local proof and its published type. */
internal fun checkPurePostconditionType(
    name: LName, universes: List<Int>, parameters: List<LymTerm>, returnType: LymTerm, statement: LymTerm,
): LymTerm {
    fun reject(reason: String): Nothing = throw ProgramPostconditionException("postcondition for '$name': $reason")

    var proposition = statement
    for ((index, parameterType) in parameters.withIndex()) {
        val quantified = proposition as? LymTerm.Pi ?: reject("missing quantified parameter ${index + 1}")
        if (quantified.domain != parameterType) reject("certificate parameter ${index + 1} differs from the callable")
        proposition = quantified.codomain
    }
    val result = proposition as? LymTerm.Let ?: reject("missing program result binding")
    if (result.type != returnType) reject("result type differs from the source program")
    var applied = result.value
    for (index in parameters.indices) {
        val invocation = applied as? LymTerm.App ?: reject("result binding omits program arguments")
        if (invocation.argument != LymTerm.BVar(index)) reject("result binding changes the program argument order")
        applied = invocation.function
    }
    val callee = applied as? LymTerm.Const ?: reject("result binding does not call the checked definition")
    if (callee.name != name || callee.levels != universes.map(CoreLevel::Param)) {
        reject("result binding does not call the checked definition at its declared universes")
    }
    return result.body
}
