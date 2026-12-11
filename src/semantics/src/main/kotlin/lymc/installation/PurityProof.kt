package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

private val callable = LName("lym.program.semantics.callable")
private val linkedWorkerRequests = callable.child("LinkedWorkerRequests")
private val linkedWorkerExistingRequests = callable.child("linkedWorkerExistingRequests")
private val linkedWorkerBindRequests = callable.child("linkedWorkerBindRequests")
private val linkedWorkerHandleRequests = callable.child("linkedWorkerHandleRequests")
private val linkedWorkerContinueAfterCleanupIndexedRequests = callable.child("linkedWorkerContinueAfterCleanupIndexedRequests")
private val continueAfterCleanupIndexedRequestCondition = LName("lym.program.semantics.continueAfterCleanupIndexedRequestCondition")
private val measuredRequestCondition = LName("lym.program.loop.measuredComputationRequestCondition")
private val measuredLinkedRequests = LName("lym.program.loop.measuredComputationLinkedRequests")
private val andIntro = LName("lym.logic.And.intro")

internal val portablePurityReferences = setOf(continueAfterCleanupIndexedRequestCondition, measuredRequestCondition)
internal val linkedPurityReferences = linkedCallReferences + setOf(
    linkedWorkerRequests, linkedWorkerExistingRequests, linkedWorkerBindRequests, linkedWorkerHandleRequests,
    linkedWorkerContinueAfterCleanupIndexedRequests, measuredLinkedRequests,
)

internal class LinkedPurityGoal(val context: CoreContext, val proposition: LymTerm, val prove: () -> LymTerm)

internal fun linkedPurityRequirements(body: CheckedEffectBody): LinkedWorkerRequirements? =
    body.registeredCalls.keys.takeIf { it.isNotEmpty() }?.let { LinkedWorkerRequirements(it.toList(), emptyList()) }

private fun linkedInvocationPurityType(call: LinkedCallReference): LymTerm {
    val under = call.weaken(1)
    val argument = bound(0)
    val result = LymTerm.App(under.resultFamily, argument)
    val law = applyConstant(linkedWorkerRequests, under.rank, listOf(under.system, under.error, result, under.table, under.base,
        forbiddenRequests(under.system, under.universe), under.invoke(argument)))
    return LymTerm.Pi("argument", call.argumentType, law)
}

internal fun linkPortableWorkerRequests(
    parameters: List<LymTerm>, program: LymTerm, certificate: LymTerm, universe: CoreLevel,
): LymTerm = applyConstant(linkedWorkerExistingRequests, listOf(universe),
    parameters + listOf(forbiddenRequests(parameters.first(), universe), program, certificate))

internal fun linkedPurityGoal(
    kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, requirements: LinkedWorkerRequirements, accessor: (LName) -> LName,
): LinkedPurityGoal {
    val sir = linkedWorkers.sir
    val body = linkedWorkers.body
    val calls = LinkedWorkerCalls.prepare(body.context, linkedWorkers, requirements, accessor) { _, call, callee ->
        if (!callee.sourceInterface.pure) {
            throw CoreKernelException("call to '${callee.name}' needs a checked #pure proof")
        }
        linkedInvocationPurityType(call)
    }
    val scope = calls.context
    val added = scope.size - body.context.size
    val system = linkedWorkers.systemAt(scope)
    val error = linkedWorkers.errorAt(scope)
    val result = body.resultAt(scope)
    val program = applyConstant(sir.name, sir.workerUniverses, (scope.size - 1 downTo added).map(::bound))
    val proof = PurityProof(kernel, body.workUniverse, calls)
    return LinkedPurityGoal(scope, proof.goal(scope, system, error, result, program)) {
        proof.prove(scope, system, error, result, linkedWorkers.entry(added))
    }
}

internal fun provePortablePurity(kernel: LymKernel, linkedWorkers: CheckedLinkedWorkers): LymTerm {
    val body = linkedWorkers.body
    val scope = body.context
    val system = linkedWorkers.systemAt(scope)
    val error = linkedWorkers.errorAt(scope)
    return PurityProof(kernel, body.workUniverse).prove(scope, system, error, body.resultType, linkedWorkers.entry(0))
}

private class PurityProof(
    private val kernel: LymKernel, private val universe: CoreLevel, private val calls: LinkedWorkerCalls? = null,
) {
    private val rank = listOf(universe)

    private fun parameters(scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm): List<LymTerm> =
        listOf(system, error, result) + calls?.let { listOf(it.tableAt(scope), it.baseAt(scope)) }.orEmpty()

    fun goal(scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, program: LymTerm): LymTerm =
        if (calls == null) purityCondition(system, error, result, program, universe)
        else applyConstant(linkedWorkerRequests, rank,
            parameters(scope, system, error, result) + listOf(forbiddenRequests(system, universe), program))

    fun prove(scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, code: EffectProofCode): LymTerm {
        val computation = code.computation
        val parameters = parameters(scope, system, error, result)
        val forbidden = forbiddenRequests(system, universe)

        fun proveContinuation(domain: LymTerm, next: LymTerm, exceptional: Boolean = false): LymTerm {
            val name = if (exceptional) "caught" else "reply"
            val continued = code.resume(next, bound(0), addedBinders = 1, exceptional = exceptional)
            return LymTerm.Lam(name, domain, prove(scope.extend(name, domain), system.weaken(1), error.weaken(1),
                result.weaken(1), continued))
        }

        fun composePortable(firstType: LymTerm, first: LymTerm, reply: LymTerm, next: LymTerm, head: LymTerm, tail: LymTerm): LymTerm {
            val before = purityCondition(system, error, firstType, first, universe)
            val after = purityCondition(system.weaken(1), error.weaken(1), result.weaken(1), LymTerm.App(next.weaken(1), bound(0)), universe)
            return applyConstant(andIntro, emptyList(), listOf(before, LymTerm.Pi("reply", reply, after), head, tail))
        }

        when (val step = code.step(kernel, scope)) {
            is EffectProofStep.Request -> throw CoreKernelException("this computation issues a heap or registration request")
            is EffectProofStep.Handle -> {
                val body = prove(scope, system, error, result, code.first(step.first))
                val handler = proveContinuation(error, step.handler, exceptional = true)
                if (calls == null) return composePortable(result, step.first, error, step.handler, body, handler)
                return applyConstant(linkedWorkerHandleRequests, rank,
                    parameters + listOf(step.first, step.handler, forbidden, body, handler))
            }
            is EffectProofStep.Cleanup -> {
                val body = prove(scope, system, error, step.protectedType, code.first(step.first))
                val pending = step.cleanupFamily.domain
                val pendingScope = scope.extend("pending", pending)
                val cleanupBody = code.cleanup(step.cleanup, bound(0), addedBinders = 1)
                val cleaned = step.cleanupFamily.body
                val cleanup = LymTerm.Lam("pending", pending, prove(pendingScope, system.weaken(1), error.weaken(1),
                    cleaned, cleanupBody))
                val resumeScope = pendingScope.extend("cleaned", cleaned)
                val resume = code.resumeCleanup(step.resume, bound(1), bound(0), addedBinders = 2)
                val resumeGoal = purityCondition(system.weaken(2), error.weaken(2), result.weaken(2), resume.computation, universe)
                val resumed = LymTerm.Lam("pending", pending, LymTerm.Lam("cleaned", cleaned,
                    provePurityCondition(kernel, resumeScope, resumeGoal, resume)))
                if (calls == null) return applyConstant(continueAfterCleanupIndexedRequestCondition, rank,
                    listOf(system, error, step.protectedType, step.cleanupFamily, result, forbidden,
                        step.first, step.cleanup, step.resume, body, cleanup, resumed))
                return applyConstant(linkedWorkerContinueAfterCleanupIndexedRequests, rank, parameters +
                    listOf(step.protectedType, step.cleanupFamily, step.first, step.cleanup, step.resume, forbidden, body, cleanup, resumed))
            }
            is EffectProofStep.Bind -> {
                if (step.methodCreation != null || step.invocation is EffectProofInvocation.Bound) {
                    throw CoreKernelException("binding a method issues a registration request")
                }
                val call = calls?.matchBind(scope, step)
                val loop = step.loop as? EffectProofLoop.Measured
                val first = when {
                    call != null -> LymTerm.App(call.law, call.argument)
                    loop != null -> {
                        val law = code.proveIteration(scope, loop, step.reply) { inner, action, iteration ->
                            prove(inner, system.weaken(1), error.weaken(1), action, iteration)
                        }
                        val rule = if (calls == null) measuredRequestCondition else measuredLinkedRequests
                        val loopParameters = listOf(system, error, loop.state, step.reply) + parameters.drop(3)
                        applyConstant(rule, rank, loopParameters + listOf(forbidden, loop.measure, loop.step, law, loop.initial))
                    }
                    else -> {
                        val prefix = code.first(step.first)
                        proveEffectBindSelection(kernel, scope, code, prefix, { goal(scope, system, error, result, computation) }) {
                            inner, specialize, selected ->
                            prove(inner, specialize(system), specialize(error), specialize(result), selected)
                        }?.let { return it }
                        prove(scope, system, error, step.reply, prefix)
                    }
                }
                val tail = proveContinuation(step.reply, step.next)
                if (calls == null) return composePortable(step.reply, step.first, step.reply, step.next, first, tail)
                return applyConstant(linkedWorkerBindRequests, rank,
                    parameters + listOf(step.reply, step.first, step.next, forbidden, first, tail))
            }
            is EffectProofStep.Elimination -> {
                proveCheckedEffectSelection(kernel, scope, code, step, { goal(scope, system, error, result, it) }) { inner, specialize, arm ->
                    prove(inner, specialize(system), specialize(error), specialize(result), arm)
                }?.let { return it }
            }
            else -> Unit
        }
        val condition = purityCondition(system, error, result, computation, universe)
        val proof = provePurityCondition(kernel, scope, condition)
        return if (calls == null) proof else linkPortableWorkerRequests(parameters, computation, proof, universe)
    }

}
