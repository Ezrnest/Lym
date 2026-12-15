package lymc.elab

import lymc.core.*
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Expr
import lymc.frontend.ast.UniverseParam

internal class LogicUnsolved(span: SourceSpan, detail: String) : LogicDiagnostic(span, detail)

/** Leave arguments in application order, even when the head is a binder or a lambda. */
internal fun applicationSpine(term: LymTerm): Pair<LymTerm, List<LymTerm>> {
    val arguments = ArrayList<LymTerm>()
    var head = term
    while (head is LymTerm.App) {
        arguments.add(head.argument)
        head = head.function
    }
    return head to arguments.asReversed()
}

internal fun familyApplication(type: LymTerm): Pair<LymTerm.Const?, List<LymTerm>> {
    val (head, arguments) = applicationSpine(type)
    return (head as? LymTerm.Const) to arguments
}

/** A missing source argument has no builder. Only solved core terms are passed to kernel queries. */
internal data class LogicArgument(
    val span: SourceSpan, val source: Expr?, val build: ((LymTerm?) -> LymTerm)?,
    val inputHint: ((LymTerm, TelescopeInference, Int) -> LymTerm?)?,
    // A built operand can determine an unsolved record domain through a parent.
    val inferView: ((formal: LymTerm, value: LymTerm) -> LymTerm)? = null,
) {
    constructor(span: SourceSpan, source: Expr?, build: ((LymTerm?) -> LymTerm)?) : this(span, source, build, null)
    constructor(span: SourceSpan, build: ((LymTerm?) -> LymTerm)?) : this(span, null, build)
}

internal data class ResolvedApplication(val callee: LymTerm.Const, val arguments: List<LymTerm>) {
    fun term(): LymTerm = arguments.fold(callee as LymTerm, LymTerm::App)

    fun resultType(declaration: LDeclaration): LymTerm {
        var type = declaration.type
        repeat(arguments.size) { type = (type as LymTerm.Pi).codomain }
        return type.instantiateLevels(declaration.universeParameters.zip(callee.levels).toMap())
            .instantiateArguments(arguments)
    }
}

/** Resolve the declaration slot of each argument in source order. */
internal fun bindAuthoredArgumentSlots(
    name: LName,
    parameters: List<String>,
    positionalStart: Int,
    operands: List<Pair<String?, SourceSpan>>,
    reserved: Set<Int> = emptySet(),
    contextSlots: Set<Int> = emptySet(),
): List<Int> {
    val occupied = reserved.toMutableSet()
    val skippedContexts = if (contextSlots.isNotEmpty() && operands.size == parameters.size - positionalStart) {
        // A fully written call can supply unlabelled context parameters positionally.
        val labels = operands.mapNotNullTo(mutableSetOf()) { it.first }
        contextSlots.filterTo(mutableSetOf()) { parameters[it] in labels }
    } else contextSlots
    var next = positionalStart
    return operands.map { (label, span) ->
        val slot = if (label == null) {
            while (next in skippedContexts) next++
            next++
        } else {
            val matches = parameters.indices.filter { parameters[it] == label && label != "_" }
            if (matches.size != 1) {
                val issue = if (matches.isEmpty()) "unknown argument" else "ambiguous argument name"
                throw LogicDiagnostic(span, "$issue '$label' for '$name'")
            }
            matches.single()
        }
        if (slot !in parameters.indices) throw LogicDiagnostic(span, "too many arguments to '$name'")
        if (!occupied.add(slot)) throw LogicDiagnostic(span, "argument '${parameters[slot]}' was already supplied")
        slot
    }
}

/** Bind the authored slots before the shared inference pass checks the dependent domains. */
internal fun bindNamedArguments(
    declaration: LDeclaration,
    parameters: List<String>?,
    implicitCount: Int,
    generics: List<LogicArgument>,
    operands: List<LogicArgument>,
    labels: List<String?>,
    span: SourceSpan,
    contextSlots: Set<Int> = emptySet(),
    contextArgument: ((Int) -> LogicArgument)? = null,
): List<LogicArgument> {
    val name = declaration.name
    val names = parameters ?: throw LogicDiagnostic(span, "'$name' has no named source parameters")
    if (implicitCount > names.size || generics.size > implicitCount) {
        throw LogicDiagnostic(span, "wrong number of type arguments for '$name'")
    }
    require(labels.size == operands.size)
    var type = declaration.type
    for (parameter in names) {
        val binder = type as? LymTerm.Pi
        if (binder == null || binder.nameHint != parameter) {
            throw LogicDiagnostic(span, "named source parameters of '$name' differ from its checked declaration")
        }
        type = binder.codomain
    }
    val bound = arrayOfNulls<LogicArgument>(names.size)
    for ((index, argument) in generics.withIndex()) {
        if (argument.build != null) bound[index] = argument
    }
    val reserved = generics.indices.filterTo(mutableSetOf()) { bound[it] != null }
    val slots = bindAuthoredArgumentSlots(name, names, implicitCount, labels.zip(operands.map { it.span }), reserved, contextSlots)
    for ((index, slot) in slots.withIndex()) bound[slot] = operands[index]
    return bound.mapIndexed { slot, argument ->
        argument ?: if (slot in contextSlots) checkNotNull(contextArgument)(slot) else LogicArgument(span, null)
    }
}

internal class LogicApplication(
    private val kernel: CoreTypeQueries,
    private val callerUniverses: List<UniverseParam>,
    context: CoreContext,
    private val declaration: LDeclaration,
    explicitLevels: List<CoreLevel>?,
    private val arguments: List<LogicArgument>,
    private val where: SourceSpan,
    private val fieldConflict: RecordFieldConflict? = null,
) {
    private var context = context
    private val inference = TelescopeInference(arguments.size, declaration.universeParameters, environment = kernel.environment) {
        arguments[it].build == null
    }
    private val levels = inference.levels
    private val terms = inference.arguments
    private val checked = BooleanArray(arguments.size)
    private val domains = mutableListOf<LymTerm>()
    private var result = declaration.type
    private val declarationScopes by lazy(LazyThreadSafetyMode.NONE) {
        domains.runningFold(CoreContext.empty) { scope, domain -> scope.extend(null, domain) }
    }

    init {
        if (explicitLevels != null) {
            if (explicitLevels.size != declaration.universeParameters.size) {
                throw LogicDiagnostic(where, "wrong number of universe arguments for '${declaration.name.sourceDeclarationSpelling()}'")
            }
            levels.putAll(declaration.universeParameters.zip(explicitLevels))
        }
        for (argument in arguments) {
            val pi = result as? LymTerm.Pi ?: break
            domains.add(pi.domain)
            result = pi.codomain
        }
    }

    fun solve(expected: LymTerm?): LymTerm =
        applyChecked(kernel, context, resolvePrefix(expected).term(), arguments.drop(domains.size))

    fun solveSaturated(expected: LymTerm?): ResolvedApplication {
        check(domains.size == arguments.size) { "a direct program call must consume the resolved signature" }
        return resolvePrefix(expected)
    }

    /** Ordered operands may introduce reply binders. Later operands can contribute type constraints without running. */
    fun resolvePrefix(
        expected: LymTerm?, replyContext: (() -> CoreContext)? = null,
        ordered: Map<Int, (expected: LymTerm?, formal: LymTerm) -> LymTerm?> = emptyMap(),
        deferredBinders: Int = 0,
        evaluationOrder: List<Int>? = null,
        resultInputs: ContextGoal.Inputs? = null,
        knownPremise: LymTerm? = null,
    ): ResolvedApplication {
        if (resultInputs != null) {
            check(expected == null && domains.size == arguments.size)
            var returned = result
            repeat(deferredBinders) { returned = (returned as LymTerm.Pi).codomain }
            resultInputs.constrain(inference, checkNotNull(returned.withoutInnerBinders(deferredBinders)), domains.size)
        }
        if (expected != null && domains.size == arguments.size) {
            var returned = result
            repeat(deferredBinders) { returned = (returned as LymTerm.Pi).codomain }
            val independent = returned.withoutInnerBinders(deferredBinders)
            if (independent != null) constrainType(independent, expected, domains.size, LevelRelation.AT_MOST)
            else inference.match(returned, expected.weaken(deferredBinders), domains.size, depth = deferredBinders, sort = LevelRelation.AT_MOST)
        }
        // An attached builder already has its sole premise. Use its actual type as an
        // additional input, without putting the source value among the inferred operands.
        if (knownPremise != null) {
            check(deferredBinders == 1)
            constrainType((result as LymTerm.Pi).domain, knownPremise, domains.size)
        }
        // Named operands execute in source order while their terms retain declaration positions.
        val pending = evaluationOrder?.toMutableSet()?.apply { addAll(domains.indices) } ?: domains.indices.toMutableSet()
        var delayed: LogicUnsolved? = null
        while (pending.isNotEmpty()) {
            val before = pending.size
            val known = if (ordered.isEmpty()) 0 else terms.count { it != null } + levels.size
            var waitingForOperand = false
            val it = pending.iterator()
            while (it.hasNext()) {
                val i = it.next()
                val arg = arguments[i]
                try {
                    // A context or an annotated lambda input can determine a missing carrier.
                    // Collect only type constraints here. Evaluation still follows the written order.
                    val hint = if (arg.inputHint != null && domain(i) == null) {
                        arg.inputHint.invoke(kernel.whnf(declarationScopes[i], domains[i]), inference, i)
                            ?.also { constrainType(domains[i], it, i) }
                    } else null
                    if (waitingForOperand) {
                        ordered[i]?.invoke(domain(i), kernel.whnf(declarationScopes[i], domains[i]))
                            ?.let { constrainType(domains[i], it, i) }
                        continue
                    }
                    val expectedInput = domain(i, hint = true) ?: hint
                    val operand = arg.build?.invoke(expectedInput) ?: terms[i] ?: continue
                    // Project before recording the new scope: both the operand and
                    // its parent path can introduce reply binders in source order.
                    val term = if (expectedInput == null && arg.inferView != null) {
                        arg.inferView.invoke(kernel.whnf(declarationScopes[i], domains[i]), operand)
                    } else operand
                    val extended = replyContext?.invoke()
                    if (extended != null && extended !== context) {
                        val added = extended.size - context.size
                        check(added > 0) { "an ordered argument may only append reply binders" }
                        for (slot in terms.indices) terms[slot] = terms[slot]?.weaken(added)
                        context = extended
                    }
                    val actual = kernel.infer(context, term)
                    constrainType(domains[i], actual, i)
                    // This domain is fixed once its preceding arguments and universe levels are solved.
                    domain(i)?.let { type ->
                        checkOperand(i, term, type)
                        checked[i] = true
                    }
                    terms[i] = term
                    it.remove()
                } catch (e: LogicUnsolved) {
                    if (!waitingForOperand) delayed = e
                    waitingForOperand = waitingForOperand || i in ordered
                } catch (e: CoreKernelException) {
                    throw LogicDiagnostic(arg.span, e.message ?: "invalid logical argument")
                }
            }
            if (pending.size == before) {
                if (waitingForOperand && terms.count { it != null } + levels.size > known) continue
                if (inference.inferArgumentSorts()) continue
                val missing = pending.first()
                throw delayed ?: LogicUnsolved(arguments[missing].span, "unresolved argument ${missing + 1} of '${declaration.name.sourceDeclarationSpelling()}'")
            }
        }
        inference.inferArgumentSorts()
        val universes = declaration.universeParameters.map {
            levels[it] ?: throw LogicUnsolved(where, inference.unresolvedUniverse(declaration.name.sourceDeclarationSpelling(),
                { id -> callerUniverses.getOrNull(id)?.name ?: "u$id" }, ::describeArgument))
        }
        val supplied = domains.indices.map { i ->
            val value = checkNotNull(terms[i])
            if (!checked[i]) {
                val type = checkNotNull(domain(i))
                checkOperand(i, value, type)
            }
            value
        }
        return ResolvedApplication(LymTerm.Const(declaration.name, universes), supplied)
    }

    private fun describeArgument(position: Int): String {
        var type = declaration.type
        repeat(position) { type = (type as LymTerm.Pi).codomain }
        val name = (type as LymTerm.Pi).nameHint?.takeIf { it != "_" }?.let { " '$it'" }.orEmpty()
        val start = arguments[position].span.start
        return "argument ${position + 1}$name at ${start.line}:${start.column}"
    }

    private fun checkOperand(position: Int, term: LymTerm, type: LymTerm) =
        kernel.checkArgument(context, term, type, arguments[position].span) {
            fieldConflict?.describe(context, declaration, position, type, kernel.infer(context, term))
        }

    private fun constrainType(
        formal: LymTerm, actual: LymTerm, arity: Int, sort: LevelRelation = LevelRelation.AT_LEAST,
    ) {
        // A shared alias can expose parameters that disappear when its definition is unfolded.
        if (inference.match(formal, actual, arity, sort = sort)) return
        val reducedActual = kernel.whnf(context, actual)
        if (reducedActual != actual && inference.match(formal, reducedActual, arity, sort = sort)) return

        var head = formal
        while (head is LymTerm.App) head = head.function
        if (head !is LymTerm.Const || kernel.environment.lookup(head.name)?.kind != LDeclarationKind.CHECKED_DEFINITION) return
        // The formal term belongs to the declaration's prefix. Its bound indices stay available to the matcher.
        val reducedFormal = kernel.whnf(declarationScopes[arity], formal)
        if (reducedFormal == formal || inference.match(reducedFormal, actual, arity, sort = sort)) return
        if (reducedActual != actual) inference.match(reducedFormal, reducedActual, arity, sort = sort)
    }

    private fun domain(i: Int, hint: Boolean = false): LymTerm? {
        val formal = domains[i]
        // A lambda may need its codomain to elaborate the body. The argument's
        // principal sort is a hint until all family constraints have been seen.
        val known = if (hint && formal.maxUniverseParameterId >= 0 && levels.size < declaration.universeParameters.size) {
            val candidates = inference.argumentSorts()
            if (candidates.isEmpty()) levels else if (levels.isEmpty()) candidates else levels + candidates
        } else levels
        if (formal.maxUniverseParameterId >= 0 && known.size < declaration.universeParameters.size &&
            formal.universeParameterIds().any { it !in known }) return null
        val specialized = formal.instantiateLevels(known)
        return inference.specialize(specialized, i)
    }

}

internal inline fun CoreTypeQueries.checkArgument(
    context: CoreContext, term: LymTerm, type: LymTerm, span: SourceSpan, detail: () -> String? = { null },
) {
    try {
        checkTerm(context, term, type)
    } catch (e: CoreKernelException) {
        if (e.missingDeclaration != null) throw e
        throw LogicDiagnostic(span, detail() ?: e.message ?: "argument does not have the required type").also { it.initCause(e) }
    }
}

/** Local functions (and dependent results which reduce to functions) have ordinary Pi binders. */
internal fun applyChecked(kernel: CoreTypeQueries, context: CoreContext, head: LymTerm, args: List<LogicArgument>): LymTerm {
    var term = head
    for (argument in args) {
        val pi = kernel.whnf(context, kernel.infer(context, term)) as? LymTerm.Pi
            ?: throw LogicDiagnostic(argument.span, "logical application requires a function")
        val value = argument.build?.invoke(pi.domain) ?: throw LogicUnsolved(argument.span, "unresolved logical argument")
        kernel.checkArgument(context, value, pi.domain, argument.span)
        term = LymTerm.App(term, value)
    }
    return term
}
