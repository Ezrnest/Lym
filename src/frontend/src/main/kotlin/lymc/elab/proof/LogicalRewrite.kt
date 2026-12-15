package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.prop
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.elab.LexicalVisibility
import lymc.elab.familyApplication
import lymc.signature.preludeMember

private val logic = LName("lym.logic")
private val iff = logic.child("Iff")
private val and = logic.child("And")
private val or = logic.child("Or")

internal data class LogicalEquivalence(override val left: LymTerm, override val right: LymTerm) : RewriteRelation {
    override val carrier: LymTerm get() = prop()

    companion object {
        fun read(term: LymTerm): LogicalEquivalence? {
            val (head, args) = familyApplication(term)
            if (head == null || head.levels.isNotEmpty() || args.size != 2) return null
            if (head.name == iff) return LogicalEquivalence(args[0], args[1])
            if (head.name != and) return null
            val forward = args[0] as? LymTerm.Pi ?: return null
            val backward = args[1] as? LymTerm.Pi ?: return null
            val right = forward.codomain.withoutInnerBinders(1) ?: return null
            if (right != backward.domain || forward.domain != backward.codomain.withoutInnerBinders(1)) return null
            return LogicalEquivalence(forward.domain, right)
        }
    }
}

private data class LogicalMap(val rewritten: LymTerm, val forward: LymTerm, val backward: LymTerm)

/** Use constructive implication in logical positions. An opaque Prop argument requires equality. */
internal fun rewriteLogicalGoal(
    queries: CoreTypeQueries, context: CoreContext, goal: LymTerm, same: LogicalEquivalence,
    evidence: LymTerm, direction: RewriteDirection, visibleNames: LexicalVisibility,
): RewrittenGoal? {
    fun helper(name: String) = checkedLogicalHelper(queries, visibleNames, name)
    val forward = direction == RewriteDirection.FORWARD
    val source = if (forward) same.left else same.right
    val destination = if (forward) same.right else same.left
    val directions = listOf(LymTerm.Pi(same.left, same.right.weaken(1)), LymTerm.Pi(same.right, same.left.weaken(1)))
    fun implication(name: String, depth: Int) = apply(helper(name), (directions + evidence).map { it.weaken(depth) })

    fun visit(scope: CoreContext, goalPart: LymTerm, depth: Int): LogicalMap? {
        val endpoint = source.weaken(depth)
        if (goalPart == endpoint || queries.isTypeDefEq(scope, goalPart, endpoint)) {
            val (toNew, toOld) = if (forward) "andLeft" to "andRight" else "andRight" to "andLeft"
            return LogicalMap(destination.weaken(depth), implication(toNew, depth), implication(toOld, depth))
        }
        val reduced = queries.whnf(scope, goalPart)
        if (reduced is LymTerm.Pi) {
            val inner = scope.extend(reduced.nameHint, reduced.domain)
            val body = visit(inner, reduced.codomain, depth + 1)
            val codomain = body?.rewritten ?: reduced.codomain
            val domain = if (!reduced.codomain.usesOuterBinder(0) && !codomain.usesOuterBinder(0)) {
                visit(scope, reduced.domain, depth)
            } else null
            if (domain == null && body == null) return null
            return mapFunctions(reduced, domain, body, codomain)
        }
        val (head, args) = familyApplication(reduced)
        val name = when (head?.name) {
            and -> "rewriteAndMap"
            or -> "rewriteOrMap"
            else -> return null
        }
        if (args.size != 2) return null
        val parts = args.map { visit(scope, it, depth) }
        if (parts.all { it == null }) return null
        val rewrittenArgs = args.zip(parts).map { (original, part) -> part?.rewritten ?: original }
        val rewritten = apply(checkNotNull(head), rewrittenArgs)
        fun mapping(input: LymTerm, from: List<LymTerm>, to: List<LymTerm>, backward: Boolean): LymTerm {
            val arrows = args.zip(parts).map { (original, part) ->
                if (part == null) LymTerm.Lam(original, bound(0)) else if (backward) part.backward else part.forward
            }
            return LymTerm.Lam(input, apply(helper(name), (from + to + arrows).map { it.weaken(1) } + bound(0)))
        }
        return LogicalMap(rewritten, mapping(reduced, args, rewrittenArgs, false), mapping(rewritten, rewrittenArgs, args, true))
    }

    val found = visit(context, goal, 0) ?: return null
    queries.checkTerm(context, found.backward, LymTerm.Pi(found.rewritten, goal.weaken(1)))
    return RewrittenGoal(found.rewritten, found.backward)
}

private fun mapFunctions(form: LymTerm.Pi, domain: LogicalMap?, body: LogicalMap?, codomain: LymTerm): LogicalMap {
    val rewritten = LymTerm.Pi(form.nameHint, domain?.rewritten ?: form.domain, codomain)
    fun mapping(input: LymTerm.Pi, output: LymTerm.Pi, argumentMap: LymTerm?, resultMap: LymTerm?, backward: Boolean): LymTerm {
        val argument = argumentMap?.let { LymTerm.App(it.weaken(2), bound(0)) } ?: bound(0)
        val result = LymTerm.App(bound(1), argument)
        val transformed = if (resultMap == null) result else {
            val underOldArgument = LymTerm.Lam(form.domain, resultMap).weaken(2)
            LymTerm.App(LymTerm.App(underOldArgument, if (backward) bound(0) else argument), result)
        }
        return LymTerm.Lam(input, LymTerm.Lam(output.domain.weaken(1), transformed))
    }
    return LogicalMap(rewritten, mapping(form, rewritten, domain?.backward, body?.forward, false),
        mapping(rewritten, form, domain?.forward, body?.backward, true))
}

internal fun CoreTypeQueries.hasLogicalHelper(name: LName): Boolean {
    val kind = environment.lookup(name)?.kind ?: return false
    return kind.definition || kind.theorem
}

internal fun checkedLogicalHelper(queries: CoreTypeQueries, visibleNames: LexicalVisibility, spelling: String): LymTerm.Const {
    val name = logic.preludeMember(spelling)
    if (name !in visibleNames || !queries.hasLogicalHelper(name)) {
        throw RewriteRuleFailure("requires checked logical support '$name'; import lym.logic.*")
    }
    return LymTerm.Const(name)
}

private fun apply(head: LymTerm, args: List<LymTerm>): LymTerm = args.fold(head, LymTerm::App)
