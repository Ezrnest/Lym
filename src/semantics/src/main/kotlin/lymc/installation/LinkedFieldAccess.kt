package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.SirEffectTerminator

internal val linkedWorkerExistingAccess = LName("lym.program.semantics.callable.linkedWorkerExistingAccess")
internal val linkedWorkerDoneBindAccess = LName("lym.program.semantics.callable.linkedWorkerDoneBindAccess")
internal val linkedWorkerObservedReadAccess = LName("lym.program.semantics.callable.linkedWorkerObservedReadAccess")
internal val linkedWorkerRequestReplyAccess = LName("lym.program.semantics.callable.linkedWorkerRequestReplyAccess")
private val linkedWorkerBindAccess = LName("lym.program.semantics.callable.linkedWorkerBindAccess")
private val linkedWorkerBindAccessWithPost = LName("lym.program.semantics.callable.linkedWorkerBindAccessWithPost")
private val linkedWorkerBindFactoryAccess = LName("lym.program.semantics.callable.linkedWorkerBindFactoryAccess")
private val linkedWorkerAccessAfterGrowth = LName("lym.program.semantics.callable.linkedWorkerAccessAfterGrowth")
private val linkedWorkerInvokeAccess = LName("lym.program.semantics.callable.linkedWorkerInvokeAccess")
private val linkedWorkerCallAccess = LName("lym.program.semantics.callable.linkedWorkerCallAccess")

internal val linkedCallAccessReferences = setOf(
    linkedWorkerExistingAccess, linkedWorkerDoneBindAccess, linkedWorkerObservedReadAccess,
    linkedWorkerRequestReplyAccess, linkedWorkerBindAccess, linkedWorkerBindAccessWithPost,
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

internal class LinkedFieldAccess private constructor(
    val calls: LinkedWorkerCalls,
    val requirements: LinkedWorkerRequirements,
    private val registry: LinkedProofRegistry,
    private val accessor: (LName) -> LName,
    private val qualifierKeys: Set<LymTerm>,
    private val recursive: Map<LName, RecursiveAccessHypothesis> = emptyMap(),
) {
    val context = calls.context
    private val rank = registry.rank

    fun observesQualifier(key: LymTerm): Boolean = key in qualifierKeys

    fun underInduction(hypotheses: Map<LName, RecursiveAccessHypothesis>): LinkedFieldAccess =
        LinkedFieldAccess(calls, requirements, registry, accessor, qualifierKeys, hypotheses)

    fun parametersAt(scope: CoreContext, operands: List<LymTerm>): List<LymTerm> =
        operands.take(3) + listOf(registry.tableAt(scope), registry.baseAt(scope))

    fun goal(scope: CoreContext, operands: List<LymTerm>, program: LymTerm, pre: LymTerm): LymTerm =
        applyConstant(linkedWorkerDataAccessFrom, rank, parametersAt(scope, operands) + operands.drop(3) + listOf(program, pre))

    fun existingAccess(scope: CoreContext, operands: List<LymTerm>, program: LymTerm, pre: LymTerm, law: LymTerm): LymTerm =
        applyConstant(linkedWorkerExistingAccess, rank, parametersAt(scope, operands) + operands.drop(3) + listOf(program, pre, law))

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
        if (creation != null) {
            return registry.bindFactory(kernel, scope, system, error, code, bind, creation, linkedWorkerBindFactoryAccess,
                parameters, listOf(reads, writes, heapFacts.required)) { inner, rest, opened ->
                val depth = inner.size - scope.size
                proveTail(inner, operands.mapAccessOperands { it.weaken(depth) }, rest, heapFacts.map { it.weaken(depth) },
                    LinkedFieldAccess(calls, requirements, opened, accessor, qualifierKeys, recursive))
            }
        }
        val reply = bind.reply
        val next = bind.next
        val computation = bind.first
        val callParameters = listOf(system, error, reply, table, base)
        fun accessAtCall(program: LymTerm, terms: AccessBoundaryTerms, law: LymTerm): LymTerm =
            registry.advanceFromEntry(scope, law) { before, after, growth, prior ->
                applyConstant(linkedWorkerAccessAfterGrowth, rank, listOf(system, error, reply, table, before, after,
                    terms.reads, terms.writes, program, terms.pre, prior, growth))
            }
        val method = bind.invocation as? EffectProofInvocation.Bound
        val selected = method?.let { registry.invocation(scope, system, error, it, FactoryWorkerGuarantee.ACCESS) }
        val invocation = bind.invocation
        val child = if (invocation is EffectProofInvocation.Recursive) {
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
                val law = (actuals.workerOperands + frozen).fold(call.law, LymTerm::App)
                accessAtCall(computation, terms, law)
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
            requiresWorkerSelection: Boolean = false,
        ): LinkedFieldAccess {
            val body = linkedWorkers.body
            val factoryAccess = body.calls.directSites.filterIsInstance<SirEffectTerminator.InvokeBound>().mapTo(linkedSetOf()) { it.target }
            val requirements = LinkedWorkerRequirements(body.registeredCalls.keys.toList(), body.factorySlots.keys.toList(),
                factoryAccess = factoryAccess, requiresWorkerSelection = requiresWorkerSelection)
            val calls = LinkedWorkerCalls.prepare(initial, linkedWorkers, requirements, accessor) { _, reference, callee ->
                linkedInvocationAccessType(reference, callee, accessor)
            }
            val targets = body.registeredCalls.keys.mapTo(factoryAccess.toMutableSet()) { it.target }
            val qualifierKeys = targets.flatMapTo(mutableSetOf()) { target ->
                linkedWorkers.callees[target]?.accessPolicy?.prefixes.orEmpty().map { it.path.field.key }
            }
            return LinkedFieldAccess(calls, requirements, calls.registry(), accessor, qualifierKeys)
        }
    }
}
