package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.succ
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectCleanupOperands
import lymc.sir.EffectCore
import lymc.sir.SirFieldPost
import lymc.sir.SirFieldPostKind

/** Local evidence for an authored field condition. */
internal class CheckedEffectFieldPost(
    val condition: CheckedFieldPostcondition, val theorem: LName, val linked: LinkedFieldPostRequirements?,
)

/** A checked field in the declaration's authored generic and value scope. */
internal class CheckedFieldPostcondition(val claim: SirFieldPost, private val path: CheckedFieldPath) {
    val field get() = path.field

    fun at(
        arguments: List<LymTerm>, typeArguments: List<LymTerm> = emptyList(), levels: Map<Int, CoreLevel> = emptyMap(),
    ): NominalPostField {
        val actual = path.at(typeArguments, arguments, levels)
        return NominalPostField(actual.type, LymTerm.App(actual.addressAccessor, arguments[path.receiverSlot]), actual.key)
    }
}

internal data class NominalPostField(val type: LymTerm, val receiver: LymTerm, val key: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm): NominalPostField =
        NominalPostField(transform(type), transform(receiver), transform(key))
}

internal data class NominalFieldPostConditions(val pre: LymTerm, val post: LymTerm, val universe: CoreLevel = level(0)) {
    val rank: List<CoreLevel> get() = listOf(universe)
}

internal fun nominalFieldPostConditions(
    system: LymTerm, error: LymTerm, result: LymTerm, field: NominalPostField, entryOld: LymTerm?,
    outcomeCarrier: LymTerm.Const? = null, rank: CoreLevel = level(0),
): NominalFieldPostConditions {
    val path = initialPath(system, outcomeCarrier ?: error, result, field, entryOld, registry = null, workUniverse = rank)
    val post = if (outcomeCarrier == null) path.exits.post else applyConstant(LName("lym.program.semantics.exitCondition"),
        listOf(rank, rank.succ()), listOf(error, EffectCleanupOperands.exitType(outcomeCarrier, result, rank), path.heap,
            path.exits.post, LymTerm.Lam(error, path.layouts.weaken(1))))
    return NominalFieldPostConditions(path.pre, post, rank)
}

internal fun linkedFieldPostLaw(parameters: List<LymTerm>, program: LymTerm, terms: NominalFieldPostConditions): LymTerm =
    applyConstant(linkedWorkerExitLaw, terms.rank, parameters + listOf(program, terms.pre, terms.post))

internal fun linkPortableFieldPost(
    parameters: List<LymTerm>, program: LymTerm, terms: NominalFieldPostConditions, proof: LymTerm,
): LymTerm = applyConstant(linkedWorkerExistingExit, terms.rank, parameters + listOf(program, terms.pre, terms.post, proof))

internal fun linkInvokedFieldPost(
    invocation: List<LymTerm>, terms: NominalFieldPostConditions, selection: LymTerm, child: LymTerm,
): LymTerm = applyConstant(linkedWorkerInvokeExit, terms.rank, invocation + listOf(terms.pre, terms.post, selection, child))

internal fun nominalFieldPostType(
    scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, computation: LymTerm,
    field: NominalPostField, entryOld: LymTerm?, registry: LinkedProofRegistry?, workUniverse: CoreLevel,
): LymTerm = initialPath(system, error, result, field, entryOld, registry, workUniverse).law(scope, result, computation)

internal fun proveNominalFieldPost(
    kernel: LymKernel, context: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm,
    code: EffectProofCode, field: NominalPostField, entryOld: LymTerm?, registry: LinkedProofRegistry?,
    requirements: LinkedFieldPostRequirements?, accessor: (LName) -> LName, workUniverse: CoreLevel,
): LymTerm {
    val path = initialPath(system, error, result, field, entryOld, registry, workUniverse)
    val proof = NominalFieldPostSearch(kernel, requirements, accessor).prove(context, result, code, path)
    kernel.checkTerm(context, proof, path.law(context, result, code.computation))
    return proof
}

private val heapName = LName("lym.program.semantics.Heap")
private val fieldKeyName = LName("lym.program.heap.ObjectFieldKey")
private val nativeFieldViewName = LName("lym.program.heap.nominalFieldView")
private val exitName = LName("lym.program.computation.Exit")
private val conjunctionName = LName("lym.logic.And")
private val callable = LName("lym.program.semantics.callable")
private val linkedWorkerExitLaw = callable.child("LinkedWorkerExitLaw")
private val linkedWorkerExistingExit = callable.child("linkedWorkerExistingExit")
private val linkedStartWorkerFrom = callable.child("startLinkedWorkerFrom")
private val linkedBindWorkerPost = callable.child("bindLinkedWorkerPost")
private val linkedWorkerBindExit = callable.child("linkedWorkerBindExit")
private val linkedHandleWorkerPost = callable.child("handleLinkedWorkerPost")
private val linkedWorkerHandleExit = callable.child("linkedWorkerHandleExit")
private val linkedWorkerRequestReplyExit = callable.child("linkedWorkerRequestReplyExit")
private val linkedWorkerInvokeExit = callable.child("linkedWorkerInvokeExit")
private val linkedWorkerBindFactoryExit = callable.child("linkedWorkerBindFactoryExit")
private val linkedWorkerAdaptExit = callable.child("linkedWorkerAdaptExit")
private val linkedWorkerAdaptNormalExit = callable.child("linkedWorkerAdaptNormalExit")
private val linkedWorkerExitAfterGrowth = callable.child("linkedWorkerExitAfterGrowth")
private val mapExitCondition = LName("lym.program.semantics.mapExitCondition")
private val cleanupIndexedWorkerPost = LName("lym.program.semantics.cleanupIndexedWorkerPost")
private val workerContinueAfterCleanupIndexedExit = LName("lym.program.semantics.workerContinueAfterCleanupIndexedExit")
private val cleanupIndexedLinkedWorkerPost = callable.child("cleanupIndexedLinkedWorkerPost")
private val linkedWorkerContinueAfterCleanupIndexedExit = callable.child("linkedWorkerContinueAfterCleanupIndexedExit")

internal val cleanupFieldPostReferences = setOf(cleanupIndexedWorkerPost, workerContinueAfterCleanupIndexedExit,
    cleanupIndexedLinkedWorkerPost, linkedWorkerContinueAfterCleanupIndexedExit)

internal val linkedFieldPostReferences = linkedFactoryReferences + linkedCallReferences + setOf(
    linkedWorkerExitLaw, linkedWorkerExistingExit, linkedStartWorkerFrom, linkedBindWorkerPost, linkedWorkerBindExit,
    linkedHandleWorkerPost, linkedWorkerHandleExit, linkedWorkerRequestReplyExit, linkedWorkerInvokeExit,
    linkedWorkerBindFactoryExit, linkedWorkerAdaptExit, linkedWorkerAdaptNormalExit, linkedWorkerExitAfterGrowth,
    linkedWorkerNormalAfterGrowth, linkedWorkerNormalExits, linkedWorkerInvokeNormal, mapExitCondition,
)

private fun rule(workUniverse: CoreLevel, member: String, vararg arguments: LymTerm): LymTerm =
    applyConstant(preludeName("lym.program.semantics.$member"), listOf(workUniverse), arguments.asList())

private fun fieldHolds(universe: CoreLevel, system: LymTerm, field: NominalPostField, value: LymTerm, heap: LymTerm): LymTerm {
    val view = applyConstant(nativeFieldViewName, listOf(universe), listOf(field.type, field.key))
    return rule(universe, "nominalFieldHolds", system, heap, field.receiver, view, field.key, value)
}

private fun initialPath(
    system: LymTerm, error: LymTerm, result: LymTerm, field: NominalPostField, entryOld: LymTerm?,
    registry: LinkedProofRegistry?, workUniverse: CoreLevel,
): FieldPath {
    val heap = applyConstant(heapName, listOf(workUniverse), listOf(system))
    val actual = field.map { it.weaken(2) }
    val returnedFact = fieldFact(workUniverse, system.weaken(2), actual, entryOld?.weaken(2) ?: bound(1))
    val normal = LymTerm.Lam("returned", result, LymTerm.Lam("after", heap.weaken(1),
        LymTerm.App(returnedFact, bound(0))))
    val failed = LymTerm.Lam(error, rule(workUniverse, "nativeHeapLayouts", system.weaken(1)))
    val post = applyConstant(LName("lym.program.semantics.exitCondition"), listOf(workUniverse, workUniverse.succ()),
        listOf(error, result, heap, normal, failed))
    return FieldPath(system, error, field, entryOld, entryOld, ExitProofs(post, UseExit.Observation, UseExit.Layouts), registry, workUniverse)
}

private fun fieldFact(universe: CoreLevel, system: LymTerm, field: NominalPostField, value: LymTerm): LymTerm =
    rule(universe, "nativeFieldFact", system, field.type, field.receiver, field.key, value)

/** Each exit consumes the observation available on that path, in the heap where the exit occurred. */
private sealed interface UseExit {
    data object Observation : UseExit
    data object Layouts : UseExit
    data class Continue(
        val result: LymTerm, val next: LymTerm, val exits: ExitProofs, val code: EffectProofCode,
        val registry: LinkedProofRegistry?,
        val exceptional: Boolean = false,
        val pendingCleanup: LymTerm? = null,
    ) : UseExit
    data class Clean(
        val protectedType: LymTerm, val cleanupFamily: LymTerm.Lam, val result: LymTerm,
        val resume: LymTerm, val cleanup: LymTerm, val code: EffectProofCode, val exits: ExitProofs,
        val registry: LinkedProofRegistry?, val raised: Boolean,
    ) : UseExit

    fun map(transform: (LymTerm) -> LymTerm, transport: (EffectProofCode) -> EffectProofCode): UseExit = when (this) {
        Observation, Layouts -> this
        is Continue -> copy(result = transform(result), next = transform(next), exits = exits.map(transform, transport), code = transport(code),
            pendingCleanup = pendingCleanup?.let(transform))
        is Clean -> copy(protectedType = transform(protectedType), cleanupFamily = transform(cleanupFamily) as LymTerm.Lam, result = transform(result),
            resume = transform(resume), cleanup = transform(cleanup), code = transport(code), exits = exits.map(transform, transport))
    }
}

private data class ExitProofs(val post: LymTerm, val normal: UseExit, val failed: UseExit) {
    fun map(transform: (LymTerm) -> LymTerm, transport: (EffectProofCode) -> EffectProofCode): ExitProofs =
        ExitProofs(transform(post), normal.map(transform, transport), failed.map(transform, transport))
}

private data class FieldPath(
    val system: LymTerm, val error: LymTerm, val field: NominalPostField,
    val entryOld: LymTerm?, val observed: LymTerm?, val exits: ExitProofs, val registry: LinkedProofRegistry?,
    val workUniverse: CoreLevel,
) {
    val rank = listOf(workUniverse)
    val heap: LymTerm get() = applyConstant(heapName, rank, listOf(system))
    fun rule(member: String, vararg arguments: LymTerm) = rule(workUniverse, member, *arguments)
    val layouts: LymTerm get() = rule("nativeHeapLayouts", system)
    val pre: LymTerm get() = observed?.let { fieldFact(workUniverse, system, this.field, it) } ?: layouts

    fun law(scope: CoreContext, result: LymTerm, computation: LymTerm): LymTerm =
        apply(scope, listOf(result), "WorkerExitLaw", linkedWorkerExitLaw, listOf(computation, pre, exits.post))

    fun linkedParameters(scope: CoreContext, types: List<LymTerm>): List<LymTerm> =
        listOf(system, error) + types + checkNotNull(registry).let { listOf(it.tableAt(scope), it.baseAt(scope)) }

    fun apply(scope: CoreContext, types: List<LymTerm>, portable: String, linked: LName, arguments: List<LymTerm>): LymTerm =
        if (registry == null) applyConstant(preludeName("lym.program.semantics.$portable"), rank, listOf(system, error) + types + arguments)
        else applyConstant(linked, rank, linkedParameters(scope, types) + arguments)

    fun projectFact(member: String, heap: LymTerm, proof: LymTerm): LymTerm = applyConstant(
        conjunctionName.child(member), emptyList(), listOf(LymTerm.App(layouts, heap),
            fieldHolds(workUniverse, system, field, checkNotNull(observed), heap), proof))

    fun map(
        transform: (LymTerm) -> LymTerm, transport: (EffectProofCode) -> EffectProofCode = { it.specialize(transform) },
    ): FieldPath = FieldPath(
        transform(system), transform(error), field.map(transform), entryOld?.let(transform),
        observed?.let(transform), exits.map(transform, transport), registry, workUniverse)

    fun weaken(count: Int): FieldPath = map({ it.weaken(count) }, { it.weaken(count) })
}

private class NominalFieldPostSearch(
    private val kernel: LymKernel, private val requirements: LinkedFieldPostRequirements?, private val accessor: (LName) -> LName,
) {
    private data class CallOutcome(val carrier: LymTerm.Const, val result: LymTerm)

    fun prove(scope: CoreContext, result: LymTerm, code: EffectProofCode, path: FieldPath): LymTerm {
        val system = path.system
        val error = path.error
        val exits = path.exits
        return when (val step = code.step(kernel, scope)) {
            is EffectProofStep.Exit -> {
                val member = if (step.raised) "workerRaiseExit" else "workerDoneExit"
                val exit = if (step.raised) exits.failed else exits.normal
                val local = path.rule(member, system, error, result, step.value, path.pre, exits.post,
                    terminal(scope, path, exit, step.value))
                if (path.registry == null) local else applyConstant(linkedWorkerExistingExit, path.rank,
                    path.linkedParameters(scope, listOf(result)) + listOf(code.computation, path.pre, exits.post, local))
            }
            is EffectProofStep.Request -> request(scope, path, result, code, step)
            is EffectProofStep.Bind -> {
                val (prefixResult, first, next) = step
                val registry = path.registry
                val creation = step.methodCreation
                if (creation != null) {
                    return checkNotNull(registry).bindFactory(kernel, scope, system, error, code, step, creation,
                        linkedWorkerBindFactoryExit, path.linkedParameters(scope, listOf(result)), listOf(path.pre, exits.post)) { inner, rest, opened ->
                        val depth = inner.size - scope.size
                        prove(inner, result.weaken(depth), rest, path.weaken(depth).copy(registry = opened))
                    }
                }
                val types = listOf(prefixResult, result)
                val prefixPost = path.apply(scope, types, "bindWorkerPost", linkedBindWorkerPost, listOf(next, exits.post))
                val prefixExits = ExitProofs(prefixPost, UseExit.Continue(result, next, exits, code, registry), exits.failed)
                val childPath = path.copy(exits = prefixExits)
                val prefix = when (val call = step.invocation) {
                    is EffectProofInvocation.Bound -> boundInvocation(scope, step, call, childPath)
                    is EffectProofInvocation.Named -> registeredInvocation(scope, step, call, childPath)
                    is EffectProofInvocation.Recursive -> unsupported("recursive call without a checked contract")
                    is EffectProofInvocation.Callback -> unsupported("callback invocation without a checked field contract")
                    null -> prove(scope, prefixResult, code.first(first), childPath)
                }
                path.apply(scope, types, "workerBindExit", linkedWorkerBindExit, listOf(first, next, path.pre, exits.post, prefix))
            }
            is EffectProofStep.Handle -> {
                val (first, handler) = step
                val prefixPost = path.apply(scope, listOf(result), "handleWorkerPost", linkedHandleWorkerPost, listOf(handler, exits.post))
                val prefixExits = ExitProofs(prefixPost, exits.normal,
                    UseExit.Continue(result, handler, exits, code, path.registry, exceptional = true))
                val prefix = prove(scope, result, code.first(first), path.copy(exits = prefixExits))
                path.apply(scope, listOf(result), "workerHandleExit", linkedWorkerHandleExit,
                    listOf(first, handler, path.pre, exits.post, prefix))
            }
            is EffectProofStep.Cleanup -> cleanup(scope, result, code, path, step)
            is EffectProofStep.Elimination -> {
                if (step.application.first.name == EffectCore.computation.child("invoke")) {
                    unsupported("a registered call without a checked field postcondition")
                }
                proveCheckedEffectSelection(kernel, scope, code, step, { path.law(scope, result, it) }) { inner, specialize, arm ->
                    prove(inner, specialize(result), arm, path.map(specialize))
                } ?: unsupported("an opaque computation")
            }
            null -> unsupported("an opaque computation")
        }
    }

    private fun cleanup(
        scope: CoreContext, result: LymTerm, code: EffectProofCode, path: FieldPath, step: EffectProofStep.Cleanup,
    ): LymTerm {
        val types = listOf(step.protectedType, step.cleanupFamily, result)
        val protectedPost = path.apply(scope, types, "cleanupIndexedWorkerPost", cleanupIndexedLinkedWorkerPost,
            listOf(step.cleanup, step.resume, path.exits.post))
        val normal = UseExit.Clean(step.protectedType, step.cleanupFamily, result, step.resume, step.cleanup,
            code, path.exits, path.registry, raised = false)
        val exits = ExitProofs(protectedPost, normal, normal.copy(raised = true))
        val law = prove(scope, step.protectedType, code.first(step.first), path.copy(exits = exits))
        return path.apply(scope, types, "workerContinueAfterCleanupIndexedExit", linkedWorkerContinueAfterCleanupIndexedExit,
            listOf(step.first, step.cleanup, step.resume, path.pre, path.exits.post, law))
    }

    private fun boundInvocation(
        scope: CoreContext, step: EffectProofStep.Bind, site: EffectProofInvocation.Bound, path: FieldPath,
    ): LymTerm {
        val registry = checkNotNull(path.registry)
        val claims = checkNotNull(requirements).bound[site.origin.target].orEmpty()
        if (claims.isEmpty()) unsupported("call to '${site.origin.target}' without a checked postcondition for this actual field")
        val call = registry.fieldPostInvocation(scope, path.system, path.error, site)
        val worker = LymTerm.App(call.worker, site.argument)
        val normal = call.normalAtEntry?.let { law ->
            linkInvokedWorkerNormal(call, registry.advanceNormalFromEntry(scope, path.system, path.error, step.reply, worker, law))
        }
        val outcome = site.checked.outcomeCarrier?.let { CallOutcome(it, site.checked.normalType) }
        val levels = call.callee.sourceInterface.universeParameters.zip(call.instance.universeArguments).toMap()
        return adaptInvocation(scope, step, path, call.callee, claims, normal, outcome, { post ->
            post.at(call.dataArguments, site.checked.arguments.generics, levels)
        }) { index, old, terms ->
            val atEntry = call.fieldPostAtEntry(index)
            val member = if (atEntry != null) {
                val law = old?.let { LymTerm.App(atEntry, it) } ?: atEntry
                advanceFieldPost(scope, path, step.reply, worker, terms, law)
            } else {
                val checked = checkNotNull((call.callee as? CheckedEffectProgram)?.postconditions?.getOrNull(index)) {
                    "field postcondition has neither a scoped law nor local evidence"
                }
                check(checked.linked == null) { "a checked factory targets a leaf method" }
                val certificate = applyConstant(checked.theorem, call.instance.universeArguments,
                    call.workerArguments + listOfNotNull(old))
                linkPortableFieldPost(path.linkedParameters(scope, listOf(step.reply)), worker, terms, certificate)
            }
            linkInvokedFieldPost(call.invokeArguments, terms, call.selection, member)
        }
    }

    private fun registeredInvocation(
        scope: CoreContext, step: EffectProofStep.Bind, site: EffectProofInvocation.Named, path: FieldPath,
    ): LymTerm {
        val registry = checkNotNull(path.registry)
        val call = registry.registered(scope, site)
        val bundle = registeredFieldPostBundle(call.reference, call.callee, checkNotNull(requirements), accessor)
        val normal = bundle.normal(call.law)?.let { component ->
            registry.advanceNormalFromEntry(scope, path.system, path.error, step.reply, step.first, LymTerm.App(component, call.argument))
        }
        val checked = site.checked
        if (checked == null && call.reference.outcomeCarrier != null) unsupported("a call without its checked outcome")
        val arguments = checked?.arguments ?: call.reference.arguments.decode(call.argument, accessor)
        val outcome = checked?.outcomeCarrier?.let { CallOutcome(it, checked.normalType) }
        val levels = call.callee.sourceInterface.universeParameters.zip(call.reference.instance.universeArguments).toMap()
        return adaptInvocation(scope, step, path, call.callee, bundle.clauses, normal, outcome, { post ->
            post.at(arguments.values, arguments.generics, levels)
        }) { index, old, terms ->
            val component = bundle.field(call.law, index)
            val law = (listOf(call.argument) + listOfNotNull(old)).fold(component, LymTerm::App)
            advanceFieldPost(scope, path, step.reply, step.first, terms, law)
        }
    }

    private fun advanceFieldPost(
        scope: CoreContext, path: FieldPath, result: LymTerm, program: LymTerm,
        terms: NominalFieldPostConditions, law: LymTerm,
    ): LymTerm {
        val registry = checkNotNull(path.registry)
        return registry.advanceFromEntry(scope, law) { before, after, growth, prior ->
            applyConstant(linkedWorkerExitAfterGrowth, path.rank, listOf(path.system, path.error, result, registry.tableAt(scope),
                before, after, program, terms.pre, terms.post, prior, growth))
        }
    }

    private fun adaptInvocation(
        scope: CoreContext, step: EffectProofStep.Bind, path: FieldPath, callee: EffectCallBinding,
        clauses: List<Int>, normal: LymTerm?, outcome: CallOutcome?, resolve: (CheckedFieldPostcondition) -> NominalPostField,
        invokeLaw: (Int, LymTerm?, NominalFieldPostConditions) -> LymTerm,
    ): LymTerm {
        val (system, error, field) = path
        val posts = callee.fieldPostconditions
        val candidates = clauses.mapNotNull { index ->
            val post = posts[index]
            val actual = resolve(post)
            val matches = kernel.isTypeDefEq(scope, field.type, actual.type) &&
                kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), field.receiver, actual.receiver) &&
                kernel.isDefEq(scope, LymTerm.Const(fieldKeyName), field.key, actual.key) &&
                (post.claim.kind != SirFieldPostKind.OLD || path.observed != null)
            if (matches) index to actual else null
        }
        val preferred = if (path.entryOld == null) SirFieldPostKind.RESULT else SirFieldPostKind.OLD
        val (index, actual) = candidates.firstOrNull { (index, _) -> posts[index].claim.kind == preferred } ?: candidates.firstOrNull()
            ?: unsupported("call to '${callee.name}' without a checked postcondition for this actual field")
        val old = path.observed.takeIf { posts[index].claim.kind == SirFieldPostKind.OLD }
        val result = step.reply
        val child = nominalFieldPostConditions(system, error, outcome?.result ?: result, actual, old, outcome?.carrier,
            path.workUniverse)
        val parameters = path.linkedParameters(scope, listOf(result))
        val called = invokeLaw(index, old, child)

        val before = path.weaken(2)
        val premise = LymTerm.App(path.pre.weaken(1), bound(0))
        val readyProof = if (old == null && path.observed != null) before.projectFact("left", bound(1), bound(0)) else bound(0)
        val ready = LymTerm.Lam(path.heap, LymTerm.Lam(premise, readyProof))

        // A successful certificate identifies either this particular reply or the value observed before the call.
        val normalArm = if (outcome == null) {
            val returned = path.weaken(1).copy(observed = old?.weaken(1) ?: bound(0))
            LymTerm.Lam(result, terminal(scope.extend("returned", result), returned, returned.exits.normal, bound(0)))
        } else afterObservedOutcome(scope, path, child, result, outcome, old)
        val adaptation = parameters + listOf(step.first, path.pre, child.pre, child.post, path.exits.post, called)
        if (normal != null) {
            return applyConstant(linkedWorkerAdaptNormalExit, path.rank, adaptation + listOf(normal, ready, normalArm))
        }
        val failed = path.weaken(1).copy(observed = null)
        val failedArm = LymTerm.Lam(error, terminal(scope.extend("raised", error), failed, failed.exits.failed, bound(0)))
        val remap = applyConstant(mapExitCondition, listOf(path.workUniverse, path.workUniverse.succ()),
            listOf(error, result, path.heap, child.post, path.exits.post, normalArm, failedArm))
        return applyConstant(linkedWorkerAdaptExit, path.rank, adaptation + listOf(ready, remap))
    }

    private fun afterObservedOutcome(
        scope: CoreContext, path: FieldPath, child: NominalFieldPostConditions, reply: LymTerm, outcome: CallOutcome, old: LymTerm?,
    ): LymTerm {
        val entered = path.weaken(1)
        val actual = observedExit(entered.error, reply.weaken(1), false, bound(0), path.workUniverse)
        fun atHeap(predicate: LymTerm): LymTerm = LymTerm.App(LymTerm.App(predicate.weaken(2), actual.weaken(1)), bound(0))
        val motive = LymTerm.Lam("outcome", reply, LymTerm.Pi("heap", entered.heap,
            LymTerm.Pi("observed", atHeap(child.post), atHeap(path.exits.post).weaken(1))))
        fun arm(raised: Boolean): LymTerm.Lam {
            val payload = if (raised) outcome.carrier else outcome.result
            val reached = entered.copy(observed = if (raised) null else old?.weaken(1) ?: bound(0))
            val saved = observedExit(outcome.carrier, outcome.result.weaken(1), raised, bound(0), path.workUniverse)
            val proof = terminal(scope.extend("payload", payload), reached, reached.exits.normal, saved)
            return LymTerm.Lam(payload, proof)
        }
        return LymTerm.Lam("outcome", reply, EffectCleanupOperands.eliminateExit(outcome.carrier, outcome.result.weaken(1),
            motive.weaken(1) as LymTerm.Lam, arm(raised = false).weaken(1) as LymTerm.Lam,
            arm(raised = true).weaken(1) as LymTerm.Lam, bound(0), path.workUniverse, motiveRank = level(0)))
    }

    private fun terminal(scope: CoreContext, path: FieldPath, use: UseExit, value: LymTerm): LymTerm {
        val heap = path.heap
        val inHeap = scope.extend("exitHeap", heap)
        val premise = LymTerm.App(path.pre.weaken(1), bound(0))
        val innerScope = inHeap.extend("observed", premise)
        val inner = path.weaken(2)
        val actual = value.weaken(2)
        val answer = when (val target = use.map({ it.weaken(2) }, { it.weaken(2) })) {
            UseExit.Layouts -> if (inner.observed == null) bound(0) else inner.projectFact("left", bound(1), bound(0))
            UseExit.Observation -> {
                val desired = inner.entryOld ?: actual
                if (inner.observed == null || !kernel.isDefEq(innerScope, inner.field.type, desired, inner.observed)) {
                    throw CoreKernelException("no established nominal field observation matches this normal exit")
                }
                bound(0)
            }
            is UseExit.Continue -> {
                val continuation = target.pendingCleanup?.let { target.code.resumeCleanup(target.next, it, actual) }
                    ?: target.code.resume(target.next, actual, exceptional = target.exceptional)
                // The continuation can use the enclosing bindings. The composition rule supplies actual registry growth.
                val resumed = inner.copy(exits = target.exits, registry = target.registry)
                fromReachedHeap(innerScope, target.result, continuation, resumed)
            }
            is UseExit.Clean -> {
                val tag = if (target.raised) "failed" else "ok"
                val pending = applyConstant(exitName.child(tag), inner.rank, listOf(inner.error, target.protectedType, actual))
                val resume = LymTerm.App(target.resume, pending)
                // The cleanup starts outside the protected region's lexical bindings.
                // The composition rule supplies actual registry growth from that region.
                val cleanupPath = inner.copy(registry = target.registry)
                val cleanupType = instantiateCleanupFamily(target.cleanupFamily, pending)
                val post = cleanupPath.apply(innerScope, listOf(cleanupType, target.result),
                    "bindWorkerPost", linkedBindWorkerPost, listOf(resume, target.exits.post))
                val continued = UseExit.Continue(target.result, target.resume, target.exits, target.code, target.registry,
                    pendingCleanup = pending)
                val exits = ExitProofs(post, continued, target.exits.failed)
                val cleanup = target.code.cleanup(target.cleanup, pending)
                fromReachedHeap(innerScope, cleanupType, cleanup, cleanupPath.copy(exits = exits))
            }
        }
        return LymTerm.Lam("exitHeap", heap, LymTerm.Lam("observed", premise, answer))
    }

    private fun fromReachedHeap(scope: CoreContext, result: LymTerm, code: EffectProofCode, path: FieldPath): LymTerm {
        val law = prove(scope, result, code, path)
        return path.apply(scope, listOf(result), "startWorkerFrom", linkedStartWorkerFrom,
            listOf(code.computation, path.pre, path.exits.post, law, bound(1), bound(0)))
    }

    private fun request(
        scope: CoreContext, path: FieldPath, result: LymTerm, code: EffectProofCode, request: EffectProofStep.Request,
    ): LymTerm {
        val (reply, op, next, fieldRequest) = request
        val (system, error, field, entryOld, observed, exits) = path
        val withReply = path.weaken(1)
        fun continueAfter(after: FieldPath, transition: (LymTerm) -> LymTerm): LymTerm {
            val middle = LymTerm.Lam("reply", reply, after.pre)
            val edge = transition(middle)
            val tail = LymTerm.Lam("reply", reply, prove(scope.extend("reply", reply), result.weaken(1),
                code.resume(next, bound(0), addedBinders = 1), after))
            return path.apply(scope, listOf(result), "workerRequestReplyExit", linkedWorkerRequestReplyExit,
                listOf(reply, op, next, path.pre, middle, exits.post, edge, tail))
        }
        if (fieldRequest == null) {
            proveReadOnlyHeapFact(kernel, scope, system, error, request, path.pre, path.workUniverse)?.let { fact ->
                return continueAfter(withReply) { fact }
            }
            request.allocation?.let { allocation ->
                val layout = allocation.layout ?: unsupported("allocation without a checked separated layout")
                return continueAfter(withReply) {
                    if (observed == null) {
                        path.rule("allocateKeepsLayoutsAt", system, error, allocation.cellType, allocation.origin, allocation.value, layout)
                    } else {
                        path.rule("allocateKeepsFieldAt", system, error, allocation.cellType, field.type, allocation.origin,
                            allocation.value, layout, field.receiver, field.key, observed)
                    }
                }
            }
            unsupported("a non-field heap request")
        }
        val (operandType, receiver, key, value) = fieldRequest
        val sameReceiver = kernel.isDefEq(scope, LymTerm.Const(CorePrelude.NAT), field.receiver, receiver)
        val sameKey = kernel.isDefEq(scope, LymTerm.Const(fieldKeyName), field.key, key)
        val sameField = sameReceiver && sameKey
        val reader = value == null
        val keep = reader && (!sameField || entryOld != null)
        val after = when {
            keep -> withReply
            reader -> withReply.copy(observed = bound(0))
            sameField -> withReply.copy(observed = checkNotNull(value).weaken(1))
            else -> withReply
        }
        return continueAfter(after) { middle ->
            when {
                keep -> path.rule("readKeepsHeapFact", system, error, operandType, receiver, key, path.pre)
                reader -> withLayouts(path, reply, op, middle,
                    path.rule("readEstablishesReply", system, error, operandType, receiver, key))
                sameField -> withLayouts(path, reply, op, middle,
                    path.rule("writeEstablishesFieldAt", system, error, operandType, receiver, key, checkNotNull(value)))
                observed == null -> path.rule("writeKeepsLayoutsAt", system, error, operandType, receiver, key, checkNotNull(value))
                !sameKey -> path.rule("writeKeepsDistinctFieldAt", system, error, field.type, operandType, field.receiver,
                    field.key, receiver, key, checkNotNull(value), observed, keysApart(scope, field.key, key))
                else -> {
                    val apart = ExitObservationProofs(kernel, scope, emptyList(), includeLocalProofs = true)
                        .distinctAddresses(field.receiver, receiver) ?: unsupported("a write whose receiver could alias the observed field")
                    path.rule("writeKeepsSeparateReceiverAt", system, error, field.type, operandType, field.receiver, field.key,
                        receiver, key, checkNotNull(value), observed, apart)
                }
            }
        }
    }

    private fun withLayouts(path: FieldPath, reply: LymTerm, op: LymTerm, middle: LymTerm, edge: LymTerm): LymTerm {
        if (path.observed == null) return edge
        val forget = LymTerm.Lam("before", path.heap, LymTerm.Lam("known", LymTerm.App(path.pre.weaken(1), bound(0)),
            path.weaken(2).projectFact("left", bound(1), bound(0))))
        return path.rule("atomicReplyWeakenPre", path.system, path.error, reply, op, path.pre, middle, path.layouts, forget, edge)
    }

    private fun keysApart(scope: CoreContext, first: LymTerm, second: LymTerm): LymTerm =
        distinctNominalFieldKeys(kernel, scope, first, second) ?: unsupported("unproved separation of field keys")

    private fun unsupported(reason: String): Nothing = throw CoreKernelException("cannot prove nominal field postcondition for $reason")
}
