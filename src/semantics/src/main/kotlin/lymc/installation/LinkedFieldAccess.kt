package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCore
import lymc.sir.SirEffectTerminator

internal val linkedWorkerExistingAccess = LName("lym.program.semantics.callable.linkedWorkerExistingAccess")
internal val linkedWorkerDoneBindAccess = LName("lym.program.semantics.callable.linkedWorkerDoneBindAccess")
internal val linkedWorkerObservedReadAccess = LName("lym.program.semantics.callable.linkedWorkerObservedReadAccess")
internal val linkedWorkerAllocationAccess = LName("lym.program.semantics.callable.linkedWorkerAllocationAccess")
internal val linkedWorkerRequestReplyAccess = LName("lym.program.semantics.callable.linkedWorkerRequestReplyAccess")
private val linkedWorkerBindAccess = LName("lym.program.semantics.callable.linkedWorkerBindAccess")
private val linkedWorkerBindAccessWithPost = LName("lym.program.semantics.callable.linkedWorkerBindAccessWithPost")
private val linkedWorkerBindFactoryAccess = LName("lym.program.semantics.callable.linkedWorkerBindFactoryAccess")
internal val linkedWorkerAccessAfterGrowth = LName("lym.program.semantics.callable.linkedWorkerAccessAfterGrowth")
private val linkedWorkerInvokeAccess = LName("lym.program.semantics.callable.linkedWorkerInvokeAccess")
private val linkedWorkerCallAccess = LName("lym.program.semantics.callable.linkedWorkerCallAccess")

private val bindCallbackAccess = LName("lym.program.semantics.callable.linkedNativeClosureFactoryBindAccess")
private val selectedClosureAccess = LName("lym.program.semantics.callable.selectedClosureAccess")
internal val callbackFieldAccessReferences = linkedFactoryReferences + setOf(
    bindCallbackAccess, selectedClosureAccess, linkedWorkerAccessAfterGrowth, EffectCore.invoke, EffectCore.function,
    sameNormalRegistry, concatenateNormalRegistryGrowth, EffectCallbackType.callClosure,
)

internal val linkedCallAccessReferences = setOf(
    linkedWorkerExistingAccess, linkedWorkerDoneBindAccess, linkedWorkerObservedReadAccess,
    linkedWorkerRequestReplyAccess, linkedWorkerAllocationAccess, linkedWorkerBindAccess, linkedWorkerBindAccessWithPost,
) + linkedCallReferences
internal val boundFieldAccessReferences = linkedFactoryReferences + setOf(
    linkedWorkerBindFactoryAccess, linkedWorkerAccessAfterGrowth, linkedWorkerInvokeAccess, linkedWorkerCallAccess,
)

/** The preserved facts in the scope of the actual reply, and the proof relating them to the call. */
internal class LinkedAccessPost(entry: HeapFacts, val proof: LymTerm) {
    val reached = entry.underReply()
}

internal class RecursiveAccessHypothesis(
    val policy: CheckedAccessPolicy, val typeSlots: List<Int>, val depth: Int, val prior: LymTerm,
    val decrease: (CheckedRecursiveDescent) -> LymTerm = CheckedRecursiveDescent::proof,
)

/** Shared by the standalone access proof and call-site frame proofs.
 * The former has access laws as its main premises. The latter must select
 * the separate access premise instead of the worker's completion law. */
internal class LinkedAccessApplications(
    private val registry: LinkedProofRegistry, private val accessor: (LName) -> LName,
    private val callbacks: Collection<CallbackAccess>, private val accessAt: (CoreContext, RegisteredProofCall) -> LymTerm?,
) {
    private val rank = registry.rank

    fun advanceAccess(
        scope: CoreContext, system: LymTerm, error: LymTerm, reply: LymTerm, program: LymTerm,
        terms: AccessBoundaryTerms, law: LymTerm,
    ): LymTerm = registry.advanceFromEntry(scope, law) { before, after, growth, prior ->
        applyConstant(linkedWorkerAccessAfterGrowth, rank, listOf(system, error, reply, registry.tableAt(scope), before, after,
            terms.reads, terms.writes, program, terms.pre, prior, growth))
    }

    fun registeredAccess(
        kernel: LymKernel, scope: CoreContext, call: RegisteredProofCall, actuals: EffectCallPacketArguments,
        frozen: List<LymTerm>, reply: LymTerm, terms: AccessBoundaryTerms,
    ): LymTerm? {
        val reference = call.reference
        val law = (actuals.workerOperands + frozen).fold(accessAt(scope, call) ?: return null, LymTerm::App)
        if (call.callee.callbackPolicies.isEmpty()) {
            val access = if (terms.allocatedResult == null) law else
                invocationAccessClaims(reference, reply, call.argument, terms).member(law, 0)
            return advanceAccess(scope, reference.system, reference.error, reply, reference.invoke(call.argument), terms, access)
        }
        return callbackEvidence(kernel, scope, call, actuals)?.fold(law, LymTerm::App)
    }

    /** The callback receipts must be for these actual handles, in the same
     * registry extension as the invocation whose footprint we are using. */
    fun callbackEvidence(
        kernel: LymKernel, scope: CoreContext, call: RegisteredProofCall, actuals: EffectCallPacketArguments,
    ): List<LymTerm>? {
        val reference = call.reference
        val here = registry.baseAt(scope)
        val growth = registry.growthToCurrentBase(scope, reference.system, reference.error, reference.base)
        val receipts = callbackAccessRequests(reference.copy(base = here), actuals, call.callee).map { request ->
            val inner = request.context(scope)
            val site = request.site
            val parameter = callbacks.firstOrNull { it.invocation.matches(inner, site.handle) }
            val proof = if (parameter != null) {
                val premise = parameter.invocation.applyTo(inner, request.supplied + request.frozen)
                advanceAccess(inner, request.call.system, request.call.error, request.reply, request.program, request.terms, premise)
            } else {
                val selected = registry.selectedCallback(inner, site) ?: return null
                val child = registry.registered(inner, selected.call)
                val decoded = child.reference.arguments.decode(child.argument, accessor).map { kernel.whnf(inner, it) }
                val accessed = registeredAccess(kernel, inner, child, decoded, request.frozen, request.reply, request.terms) ?: return null
                val (reads, writes, pre) = request.terms
                selected.lift(selectedClosureAccess, listOf(reads, writes, pre, accessed))
            }
            request.close(proof)
        }
        return listOf(here, growth) + receipts
    }
}

internal class LinkedFieldAccess private constructor(
    val calls: LinkedWorkerCalls,
    val requirements: LinkedWorkerRequirements,
    private val registry: LinkedProofRegistry,
    private val accessor: (LName) -> LName,
    private val qualifierKeys: Set<LymTerm>,
    val context: CoreContext,
    private val callbacks: Map<Int, CallbackAccess>,
    private val recursive: Map<LName, RecursiveAccessHypothesis> = emptyMap(),
) {
    private val rank = registry.rank

    fun observesQualifier(key: LymTerm): Boolean = key in qualifierKeys

    fun underInduction(hypotheses: Map<LName, RecursiveAccessHypothesis>): LinkedFieldAccess =
        LinkedFieldAccess(calls, requirements, registry, accessor, qualifierKeys, context, callbacks, hypotheses)

    fun parametersAt(scope: CoreContext, operands: List<LymTerm>): List<LymTerm> =
        operands.take(3) + listOf(registry.tableAt(scope), registry.baseAt(scope))

    fun goal(scope: CoreContext, operands: List<LymTerm>, program: LymTerm, pre: LymTerm): LymTerm =
        applyConstant(linkedWorkerDataAccessFrom, rank, parametersAt(scope, operands) + operands.drop(3) + listOf(program, pre))

    fun existingAccess(scope: CoreContext, operands: List<LymTerm>, program: LymTerm, pre: LymTerm, law: LymTerm): LymTerm =
        applyConstant(linkedWorkerExistingAccess, rank, parametersAt(scope, operands) + operands.drop(3) + listOf(program, pre, law))

    private val permissions = LinkedAccessApplications(registry, accessor, callbacks.values) { _, call -> call.law }

    private fun registeredAccess(
        kernel: LymKernel, scope: CoreContext, call: RegisteredProofCall, actuals: EffectCallPacketArguments,
        frozen: List<LymTerm>, reply: LymTerm, terms: AccessBoundaryTerms,
    ): LymTerm = permissions.registeredAccess(kernel, scope, call, actuals, frozen, reply, terms)
        ?: throw CoreKernelException("call to '${call.callee.name}' needs the actual callback's #reads/#modifies proof")

    fun proveCallOrCreation(
        kernel: LymKernel, scope: CoreContext, operands: List<LymTerm>, bind: EffectProofStep.Bind,
        code: EffectProofCode, heapFacts: HeapFacts, facts: List<CheckedEffectStaticFact>,
        proveTail: (CoreContext, List<LymTerm>, EffectProofCode, HeapFacts, LinkedFieldAccess) -> LymTerm,
    ): LymTerm? {
        val (system, error, result, reads, writes) = operands
        val table = registry.tableAt(scope)
        val base = registry.baseAt(scope)
        val parameters = listOf(system, error, result, table, base)
        val creation = bind.methodCreation
        if (creation != null || bind.callbackCreation != null || bind.callbackAdaptation != null) {
            val tail = FactoryProofContinuation.Ordinary { inner, rest, opened ->
                val depth = inner.size - scope.size
                proveTail(inner, operands.mapAccessOperands { it.weaken(depth) }, rest, heapFacts.map { it.weaken(depth) },
                    LinkedFieldAccess(calls, requirements, opened, accessor, qualifierKeys, context, callbacks, recursive))
            }
            val limits = listOf(reads, writes, heapFacts.required)
            return if (creation == null) {
                registry.bindCallbackRun(kernel, scope, system, error, result, code, bind, bindCallbackAccess, limits, tail)
            } else {
                registry.bindFactory(kernel, scope, system, error, code, bind, creation, linkedWorkerBindFactoryAccess,
                    parameters, limits, tail)
            }
        }
        val reply = bind.reply
        val next = bind.next
        val computation = bind.first
        val callParameters = listOf(system, error, reply, table, base)
        fun accessAtCall(program: LymTerm, terms: AccessBoundaryTerms, law: LymTerm): LymTerm =
            permissions.advanceAccess(scope, system, error, reply, program, terms, law)
        val method = bind.invocation as? EffectProofInvocation.Bound
        val selected = method?.let { registry.invocation(scope, system, error, it, FactoryWorkerGuarantee.ACCESS) }
        val invocation = bind.invocation
        var freshReply: LymTerm? = null
        val child = if (invocation is EffectProofInvocation.Callback && invocation.parameter == null) {
            val receipt = registry.selectedCallback(scope, invocation)
                ?: throw CoreKernelException("callback invocation needs its bound worker's #reads/#modifies evidence")
            val call = registry.registered(scope, receipt.call)
            val actuals = call.reference.arguments.decode(call.argument, accessor).map { kernel.whnf(scope, it) }
            instantiateCallAccess(kernel, scope, system, call.callee, actuals.values, actuals.generics,
                call.reference.instance.universeArguments, registry.universe, heapFacts, reads, writes, facts) { frozen, terms ->
                val advanced = registeredAccess(kernel, scope, call, actuals, frozen, reply, terms)
                receipt.lift(selectedClosureAccess, listOf(terms.reads, terms.writes, terms.pre, advanced))
            }
        } else if (invocation is EffectProofInvocation.Callback) {
            val access = callbacks[invocation.parameter]
                ?: throw CoreKernelException("callback invocation needs its actual #reads/#modifies evidence")
            val actual = access.invocation.actual(scope, invocation, accessor)
            instantiateCallAccess(kernel, scope, system, LName("callback"), access.policy, actual.values, actual.generics,
                emptyMap(), registry.universe, heapFacts, reads, writes, facts) { frozen, terms ->
                val law = frozen.fold(access.invocation.apply(scope, actual), LymTerm::App)
                accessAtCall(computation, terms, law)
            }
        } else if (invocation is EffectProofInvocation.Recursive) {
            val hypothesis = recursive[invocation.target]
                ?: throw CoreKernelException("recursive call to '${invocation.target}' needs an access induction premise")
            val descent = invocation.descent
                ?: throw CoreKernelException("recursive call to '${invocation.target}' needs checked descent for its access premise")
            val typeArguments = hypothesis.typeSlots.map(scope::termAt)
            instantiateCallAccess(kernel, scope, system, invocation.target, hypothesis.policy, invocation.actualArguments,
                typeArguments, emptyMap(), registry.universe, heapFacts, reads, writes, facts) { _, terms ->
                val prior = hypothesis.prior.weaken(scope.size - hypothesis.depth)
                val law = LymTerm.App(LymTerm.App(prior, invocation.argument), hypothesis.decrease(descent))
                accessAtCall(computation, terms, law)
            }
        } else if (selected != null) {
            val program = LymTerm.App(selected.worker, checkNotNull(method).argument)
            instantiateCallAccess(kernel, scope, system, selected.callee, selected.dataArguments, emptyList(), emptyList(),
                registry.universe, heapFacts, reads, writes, facts) { frozen, terms ->
                val atEntry = selected.lawAtEntry
                if (atEntry != null) {
                    accessAtCall(program, terms, frozen.fold(atEntry, LymTerm::App))
                } else {
                    val access = checkNotNull((selected.callee as? CheckedEffectProgram)?.dataAccess)
                    check(access is CheckedEffectAccess.Worker && access.linked == null) { "a checked factory targets a leaf method" }
                    val certificate = applyConstant(access.theorem, emptyList(), selected.workerArguments + frozen)
                    linkPortableWorkerAccess(rank, callParameters, program, terms, certificate, frozen.isNotEmpty())
                }
            }
        } else {
            val invocation = bind.invocation as? EffectProofInvocation.Named ?: return null
            val call = registry.registered(scope, invocation)
            val actuals = invocation.checked?.arguments ?: if (code.checkedStep() == null) {
                call.reference.arguments.decode(call.argument, accessor)
            } else {
                throw CoreKernelException("call to '${call.callee.name}' needs its independently checked access operands")
            }
            instantiateCallAccess(kernel, scope, system, call.callee, actuals.values, actuals.generics,
                call.reference.instance.universeArguments, registry.universe, heapFacts, reads, writes, facts) { frozen, terms ->
                val address = terms.allocatedResult
                if (address != null) {
                    val reference = call.reference
                    val claims = invocationAccessClaims(reference, reply, call.argument, terms)
                    val bound = claims.member(actuals.workerOperands.fold(call.law, LymTerm::App), 1)
                    freshReply = registry.advanceFromEntry(scope, bound) { before, after, growth, prior ->
                        applyConstant(freshReplyAfterGrowth, rank, listOf(system, error, reply, table, before, after,
                            computation, address, prior, growth))
                    }
                }
                registeredAccess(kernel, scope, call, actuals, frozen, reply, terms)
            }
        }
        val callerPre = heapFacts.required
        val (childReads, childWrites, childPre) = child.terms
        val ready = listOf(child.ready, child.readInto, child.writeInto)
        fun continuation(after: HeapFacts? = null): LymTerm =
            LymTerm.Lam(reply, proveTail(scope.extend("reply", reply), operands.mapAccessOperands { it.weaken(1) },
                code.resume(next, bound(0), addedBinders = 1), after ?: HeapFacts.none(system, registry.universe).underReply(), this))
        // The direct rule consumes the selection and worker law together.
        if (selected != null && heapFacts.fields.isEmpty()) {
            return applyConstant(linkedWorkerCallAccess, rank, parameters + selected.invokeArguments.drop(4) +
                listOf(childReads, childWrites, reads, writes, callerPre, childPre, next, selected.selection, child.law) +
                ready + continuation())
        }
        val law = if (selected == null) child.law else
            applyConstant(linkedWorkerInvokeAccess, rank, selected.invokeArguments +
                listOf(childReads, childWrites, childPre, selected.selection, child.law))
        val returned = if (heapFacts.fields.isNotEmpty()) {
            tryPreserveLinkedHeapFacts(kernel, scope, callParameters,
                law, childReads, childWrites, childPre, computation, child.ready, heapFacts, registry.universe)
        } else null
        val post = returned?.let { LinkedAccessPost(heapFacts, it) }
        val bindParameters = parameters + listOf(reply, computation, childReads, childWrites, reads, writes,
            callerPre, childPre, next)
        val address = child.terms.allocatedResult
        if (address != null) {
            val after = post?.reached ?: HeapFacts.none(system, registry.universe).underReply()
            val frame = post?.proof ?: applyConstant(linkedWorkerTrivialReplyPost, rank, callParameters + listOf(computation, callerPre))
            val inner = scope.extend("reply", reply)
            val grants = operands.withAllocatedReply(LymTerm.App(address.weaken(1), bound(0)))
            val tail = LymTerm.Lam(reply, proveTail(inner, grants, code.resume(next, bound(0), addedBinders = 1), after, this))
            return applyConstant(linkedWorkerBindFreshAccess, rank, bindParameters +
                listOf(address, LymTerm.Lam(reply, after.required), law) + ready + listOf(checkNotNull(freshReply), frame, tail))
        }
        return bindWithAccess(bindParameters, reply, listOf(law) + ready, continuation(post?.reached), post)
    }

    fun bindAccess(
        scope: CoreContext, operands: List<LymTerm>, bind: EffectProofStep.Bind, pre: LymTerm,
        childPre: LymTerm, first: LymTerm, ready: LymTerm, tail: LymTerm, post: LinkedAccessPost?,
    ): LymTerm {
        val (system, _, _, reads, writes) = operands
        val address = applyConstant(LName("lym.program.computation.PlaceAddress"), emptyList(), listOf(system))
        fun identity(predicate: LymTerm): LymTerm =
            LymTerm.Lam(address, LymTerm.Lam(LymTerm.App(predicate.weaken(1), bound(0)), bound(0)))
        val parameters = parametersAt(scope, operands) +
            listOf(bind.reply, bind.first, reads, writes, reads, writes, pre, childPre, bind.next)
        val readInto = identity(reads)
        val writeInto = if (writes === reads) readInto else identity(writes)
        return bindWithAccess(parameters, bind.reply, listOf(first, ready, readInto, writeInto), tail, post)
    }

    private fun bindWithAccess(
        parameters: List<LymTerm>, reply: LymTerm, premises: List<LymTerm>, tail: LymTerm, post: LinkedAccessPost?,
    ): LymTerm = if (post == null) {
        applyConstant(linkedWorkerBindAccess, rank, parameters + premises + tail)
    } else {
        val predicate = LymTerm.Lam(reply, post.reached.required)
        applyConstant(linkedWorkerBindAccessWithPost, rank, parameters + predicate + premises + listOf(post.proof, tail))
    }

    companion object {
        fun prepare(
            initial: CoreContext, linkedWorkers: CheckedLinkedWorkers, accessor: (LName) -> LName,
            requiresWorkerSelection: Boolean = false, callbackPolicies: Map<Int, CheckedAccessPolicy> = emptyMap(),
        ): LinkedFieldAccess {
            val body = linkedWorkers.body
            val factoryAccess = body.calls.directSites.filterIsInstance<SirEffectTerminator.InvokeBound>().mapTo(linkedSetOf()) { it.target }
            val direct = body.calls.directSites.filterIsInstance<SirEffectTerminator.Invoke>().mapTo(mutableSetOf()) { it.instance }
            // Creating a closure alone never runs its worker. Ask for a worker
            // law only if available, or if a direct invocation requires one.
            val accessCalls = body.registeredCalls.keys.filter {
                it !in body.callbackSlots || it in direct || linkedWorkers.callee(it.target).accessPolicy != null
            }
            val requirements = LinkedWorkerRequirements(accessCalls, body.factorySlots.keys.toList(),
                factoryAccess = factoryAccess, requiresWorkerSelection = requiresWorkerSelection, callbackAccess = callbackPolicies.keys,
                callbacks = body.callbackSlots.keys.toList(), callbackAdapters = body.callbackAdapterSlots.keys.toList())
            val calls = LinkedWorkerCalls.prepare(initial, linkedWorkers, requirements, accessor) { _, reference, callee ->
                linkedInvocationAccessType(reference, callee, accessor)
            }
            val targets = body.registeredCalls.keys.mapTo(factoryAccess.toMutableSet()) { it.target }
            val qualifierKeys = targets.flatMapTo(mutableSetOf()) { target ->
                linkedWorkers.callees[target]?.accessPolicy?.prefixes.orEmpty().map { it.path.field.key }
            }
            var scope = calls.context
            val callbacks = callbackPolicies.mapValues { (parameter, policy) ->
                val access = CallbackAccess(scope, linkedWorkers, calls, parameter, policy)
                scope = scope.extend("callbackAccess", access.law)
                policy.prefixes.mapTo(qualifierKeys) { it.path.field.key }
                access
            }
            return LinkedFieldAccess(calls, requirements, calls.registry(), accessor, qualifierKeys, scope, callbacks)
        }
    }
}
