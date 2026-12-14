package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreTypeQueries
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.elab.LexicalVisibility

private const val maxRewriteSteps = 128

internal class SimplificationFailure(val ruleIndex: Int, message: String, cause: Throwable? = null) :
    RuntimeException(message, cause)

/** Apply only the supplied rules, retaining each goal-to-goal proof for composition. */
internal fun simplifyByRules(
    queries: CoreTypeQueries,
    context: CoreContext,
    goal: LymTerm,
    rules: List<RewriteRule>,
    visibleNames: LexicalVisibility = LexicalVisibility(),
    execution: ProofExecution = ProofExecution(),
    prove: ((LymTerm) -> LymTerm?)? = null,
    onRewrite: ((LymTerm, RewriteRule) -> Unit)? = null,
): RewrittenGoal {
    val selected = rules.withIndex().distinctBy { it.value.identity() }
    var target = goal
    val visited = hashSetOf(target)
    val transports = mutableListOf<LymTerm>()
    while (true) {
        val before = transports.size
        var blocked: SimplificationFailure? = null
        for ((index, rule) in selected) {
            val rewritten = try {
                rewriteByRule(queries, context, target, rule, RewriteDirection.FORWARD, visibleNames, execution, prove)
            } catch (_: RewriteRuleMismatch) {
                continue
            } catch (missing: MissingRewritePremise) {
                // Another supplied rule may remove the occurrence which needs this condition.
                blocked = blocked ?: SimplificationFailure(index, missing.message.orEmpty(), missing)
                continue
            } catch (failure: RewriteRuleFailure) {
                throw SimplificationFailure(index, failure.message.orEmpty(), failure)
            } catch (failure: CoreKernelException) {
                if (execution.exhausted || failure.missingDeclaration != null) throw failure
                throw SimplificationFailure(index, "could not construct its rewrite proof: ${failure.message}", failure)
            }
            if (rewritten.conversionOnly || rewritten.goal == target) continue
            if (!visited.add(rewritten.goal)) throw SimplificationFailure(index, "causes a rewrite cycle")
            if (transports.size == maxRewriteSteps) {
                throw SimplificationFailure(index, "exceeded $maxRewriteSteps checked rewrite steps")
            }
            transports.add(rewritten.transport)
            onRewrite?.invoke(target, rule)
            target = rewritten.goal
        }
        if (transports.size == before) {
            blocked?.let { throw it }
            break
        }
    }
    val proof = transports.foldRight<LymTerm, LymTerm>(bound(0)) { transport, evidence ->
        LymTerm.App(transport.weaken(1), evidence)
    }
    return RewrittenGoal(target, LymTerm.Lam(target, proof))
}
