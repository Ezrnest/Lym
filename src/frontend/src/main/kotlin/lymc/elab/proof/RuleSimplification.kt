package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

private const val maxRewriteSteps = 128

internal class SimplificationFailure(val ruleIndex: Int, message: String, cause: Throwable? = null) :
    RuntimeException(message, cause)

/** Apply only the supplied rules, retaining each goal-to-goal proof for composition. */
internal fun simplifyByRules(
    queries: CoreTypeQueries,
    context: CoreContext,
    goal: LymTerm,
    rules: List<RewriteRule>,
    visibleNames: Set<LName> = emptySet(),
    execution: ProofExecution = ProofExecution(),
): RewrittenGoal {
    var target = goal
    val visited = hashSetOf(target)
    val transports = mutableListOf<LymTerm>()
    while (true) {
        val before = transports.size
        for ((index, rule) in rules.withIndex()) {
            val rewritten = try {
                rewriteByRule(queries, context, target, rule, RewriteDirection.FORWARD, visibleNames, execution)
            } catch (_: RewriteRuleMismatch) {
                continue
            } catch (failure: RewriteRuleFailure) {
                throw SimplificationFailure(index, failure.message.orEmpty(), failure)
            } catch (failure: CoreKernelException) {
                if (execution.exhausted || failure.missingDeclaration != null) throw failure
                throw SimplificationFailure(index, "could not construct its rewrite proof: ${failure.message}", failure)
            }
            if (rewritten.goal == target) continue
            if (!visited.add(rewritten.goal)) throw SimplificationFailure(index, "causes a rewrite cycle")
            if (transports.size == maxRewriteSteps) {
                throw SimplificationFailure(index, "exceeded $maxRewriteSteps checked rewrite steps")
            }
            transports.add(rewritten.transport)
            target = rewritten.goal
        }
        if (transports.size == before) break
    }
    val proof = transports.foldRight<LymTerm, LymTerm>(bound(0)) { transport, evidence ->
        LymTerm.App(transport.weaken(1), evidence)
    }
    return RewrittenGoal(target, LymTerm.Lam(target, proof))
}
