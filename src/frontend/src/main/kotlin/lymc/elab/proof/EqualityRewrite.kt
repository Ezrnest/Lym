package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.PROP_SORT_LEVEL
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.termDependencies
import lymc.core.weaken
import lymc.elab.LexicalVisibility
import lymc.elab.applicationSpine
import lymc.elab.familyApplication

internal data class Equality(
    override val carrier: LymTerm, override val left: LymTerm, override val right: LymTerm, val level: CoreLevel,
) : RewriteRelation {
    fun proposition(): LymTerm = CorePrelude.eqType(carrier, left, right, level)

    /** Move a value along the equality in a family of the indicated sort.
     * For a propositional family this is the usual rewrite implication. */
    fun transport(
        evidence: LymTerm, predicate: LymTerm, fromRight: Boolean = false, resultLevel: CoreLevel = PROP_SORT_LEVEL,
    ): LymTerm {
        val motivePredicate = predicate.weaken(3)
        val atLeft = LymTerm.App(motivePredicate, bound(2))
        val atRight = LymTerm.App(motivePredicate, bound(1))
        val input = if (fromRight) atRight else atLeft
        val output = if (fromRight) atLeft else atRight
        val path = CorePrelude.eqType(carrier.weaken(2), bound(1), bound(0), level)
        val motive = LymTerm.Lam("left", carrier, LymTerm.Lam("right", carrier.weaken(1),
            LymTerm.Lam("path", path, LymTerm.Pi(input, output.weaken(1)))))
        val reflexiveCase = LymTerm.Lam("at", carrier,
            LymTerm.Lam("evidence", LymTerm.App(predicate.weaken(1), bound(0)), bound(0)))
        val recursor = LymTerm.Const(CorePrelude.EQ_REC, listOf(level, resultLevel))
        return listOf(carrier, motive, reflexiveCase, left, right, evidence)
            .fold<LymTerm, LymTerm>(recursor, LymTerm::App)
    }

    companion object {
        fun read(term: LymTerm): Equality? {
            val right = term as? LymTerm.App ?: return null
            val left = right.function as? LymTerm.App ?: return null
            val carrier = left.function as? LymTerm.App ?: return null
            val head = carrier.function as? LymTerm.Const ?: return null
            if (head.name != CorePrelude.EQ || head.levels.size != 1) return null
            return Equality(carrier.argument, left.argument, right.argument, head.levels.single())
        }
    }
}

internal enum class RewriteDirection { FORWARD, BACKWARD }

internal data class RewrittenGoal(val goal: LymTerm, val transport: LymTerm, val conversionOnly: Boolean = false)

internal fun rewriteEqualityGoal(
    queries: CoreTypeQueries,
    context: CoreContext,
    goal: LymTerm,
    equality: Equality,
    evidence: LymTerm,
    direction: RewriteDirection,
    visibleNames: LexicalVisibility? = null,
): RewrittenGoal? {
    val forward = direction == RewriteDirection.FORWARD
    val from = if (forward) equality.left else equality.right
    val to = if (forward) equality.right else equality.left
    fun check(body: LymTerm, replacement: LymTerm, conversionOnly: Boolean = false): RewrittenGoal {
        val rewritten = body.instantiateArguments(listOf(replacement))
        val predicate = LymTerm.Lam("at", equality.carrier, body)
        val transport = equality.transport(evidence, predicate, fromRight = forward)
        queries.checkTerm(context, transport, LymTerm.Pi(rewritten, goal.weaken(1)))
        return RewrittenGoal(rewritten, transport, conversionOnly)
    }

    // Instantiate the case motive without unfolding its named calls. Rewriting the
    // type of an unused case binder would leave the original argument ill-typed.
    val target = instantiateCaseMotive(goal)
    val written = if (from is LymTerm.BVar) target.abstractOccurrences(from) else null
    var writtenFailure: CoreKernelException? = null
    if (written != null) {
        try {
            return check(written, to)
        } catch (failure: CoreKernelException) {
            writtenFailure = failure
        }
    }
    val (head, arguments) = familyApplication(from)
    if (head != null && arguments.isNotEmpty()) {
        val originalNames by lazy { termDependencies(goal, equality.proposition()) }
        val exposed = exposeOccurrences(queries, context, target, from, head, arguments.size, 0, true) { term ->
            visibleNames == null || termDependencies(term, null).all { it in originalNames || it in visibleNames }
        }
        val body = exposed?.abstractOccurrences(from)
        if (body != null) {
            try {
                return check(body, to)
            } catch (failure: CoreKernelException) {
                writtenFailure = failure
            }
        }
    }
    // Reduction can remove dependent eliminator arguments that are irrelevant to the goal.
    val normalized = checkNotNull(Equality.read(queries.normalizeType(context, equality.proposition())))
    val normalizedFrom = if (forward) normalized.left else normalized.right
    val normalizedTo = if (forward) normalized.right else normalized.left
    val reduced = queries.normalizeType(context, goal).abstractOccurrences(normalizedFrom)
    if (reduced != null && (reduced != written || normalizedTo != to)) {
        // An explicit rewrite may request this transport. Repeated simplification must
        // distinguish changing an occurrence from merely normalizing an unrelated wrapper.
        return check(reduced, normalizedTo, conversionOnly = normalizedFrom == normalizedTo)
    }
    writtenFailure?.let { throw it }
    val unreduced = target.abstractOccurrences(from) ?: return null
    return check(unreduced, to)
}

private fun LymTerm.Const.sameInstance(other: LymTerm.Const): Boolean =
    name == other.name && levels.size == other.levels.size && levels.indices.all { levels[it].equivalentTo(other.levels[it]) }

/** Use conversion to find the endpoint without normalizing unrelated parts of the motive. */
private fun exposeOccurrences(
    queries: CoreTypeQueries,
    context: CoreContext,
    goal: LymTerm,
    endpoint: LymTerm,
    head: LymTerm.Const,
    arity: Int,
    depth: Int,
    reduce: Boolean,
    canRetain: (LymTerm) -> Boolean,
): LymTerm? {
    fun expose(term: LymTerm, scope: CoreContext = context, binders: Int = depth): LymTerm? =
        exposeOccurrences(queries, scope, term, endpoint, head, arity, binders, reduce, canRetain)

    val localEndpoint = endpoint.weaken(depth)
    if (goal == localEndpoint) return goal

    val (function, candidateArguments) = applicationSpine(goal)
    if (function is LymTerm.Lam && candidateArguments.isNotEmpty()) {
        expose(applyLambdaPrefix(function, candidateArguments))?.let { return it }
    }
    val candidateHead = function as? LymTerm.Const
    if (candidateHead != null && candidateArguments.size == arity && candidateHead.sameInstance(head)) {
        val matches = try {
            queries.isDefEq(context, queries.infer(context, localEndpoint), goal, localEndpoint)
        } catch (_: CoreKernelException) {
            false
        }
        if (matches) return localEndpoint
    }

    if (reduce && candidateHead != null && goal is LymTerm.App &&
        queries.environment.lookup(candidateHead.name)?.transparency == CoreTransparency.TRANSPARENT) {
        // Follow transparent calls at the head. Search each exposed body as written,
        // so an unrelated argument is never unfolded merely to reach the next wrapper.
        val visited = mutableSetOf<LName>()
        var call = candidateHead to candidateArguments
        while (visited.add(call.first.name)) {
            val exposed = exposeCall(queries, context, call.first, call.second) ?: break
            val match = exposeOccurrences(queries, context, exposed, endpoint, head, arity, depth, false, canRetain)
            // Even the first wrapper may supply a private proof. In that case
            // search its original arguments without copying the proof into the motive.
            if (match != null && canRetain(match)) return match
            val (next, supplied) = familyApplication(exposed)
            if (next == null || supplied.isEmpty()) break
            call = next to supplied
        }
    }

    fun exposeBinder(domain: LymTerm, name: String?, body: LymTerm, rebuild: (LymTerm, LymTerm) -> LymTerm): LymTerm? {
        val domainMatch = expose(domain)
        val bodyMatch = expose(body, context.extend(name, domain), depth + 1)
        return if (domainMatch == null && bodyMatch == null) null else rebuild(domainMatch ?: domain, bodyMatch ?: body)
    }
    return when (goal) {
        is LymTerm.App -> {
            val function = expose(goal.function)
            val argument = expose(goal.argument)
            if (function == null && argument == null) null else LymTerm.App(function ?: goal.function, argument ?: goal.argument)
        }
        is LymTerm.Pi -> exposeBinder(goal.domain, goal.nameHint, goal.codomain) { domain, body ->
            LymTerm.Pi(goal.nameHint, domain, body)
        }
        is LymTerm.Lam -> exposeBinder(goal.domain, goal.nameHint, goal.body) { domain, body ->
            LymTerm.Lam(goal.nameHint, domain, body)
        }
        is LymTerm.Proj -> expose(goal.target)?.let { goal.copy(target = it) }
        else -> null
    }
}

/** Substitute all indices and the subject together. Normalizing the goal
 * instead can compute away the named call the rule is meant to rewrite. */
internal fun instantiateCaseMotive(term: LymTerm): LymTerm {
    var result = term
    while (result is LymTerm.App) {
        val (head, arguments) = applicationSpine(result)
        if (head !is LymTerm.Lam) break
        result = applyLambdaPrefix(head, arguments)
    }
    return result
}

/** Expose a transparent call without reducing projections and other applications in its body. */
private fun exposeCall(
    queries: CoreTypeQueries,
    context: CoreContext,
    head: LymTerm.Const,
    arguments: List<LymTerm>,
): LymTerm? {
    val body = queries.whnf(context, head)
    if (body == head) return null
    return applyLambdaPrefix(body, arguments)
}

private fun applyLambdaPrefix(function: LymTerm, arguments: List<LymTerm>): LymTerm {
    var body = function
    var consumed = 0
    while (body is LymTerm.Lam && consumed < arguments.size) {
        body = body.body
        consumed++
    }
    return arguments.drop(consumed).fold(body.instantiateArguments(arguments.take(consumed)), LymTerm::App)
}
