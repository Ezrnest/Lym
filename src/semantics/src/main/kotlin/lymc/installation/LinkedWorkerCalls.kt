package lymc.installation

import java.util.IdentityHashMap
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.succ
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCore
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallbackType
import lymc.sir.EffectArgumentTelescope
import lymc.sir.EffectPartialLoopOperands
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.purePostconditionName

private val linkedRegistry = LName("lym.program.semantics.LinkedRegistry")
private val codeTable = LName("lym.core.List")
private val callable = LName("lym.program.semantics.callable")
private val linkedFactorySelections = callable.child("LinkedFactorySelections")
private val selectedWorkerFrom = callable.child("SelectedWorkerFrom")
private val selectedWorkerAfterGrowth = callable.child("selectedWorkerAfterGrowth")
private val selectedWorkerEntryStep = callable.child("selectedWorkerEntryStep")
private val resumeLoopIteration = preludeName("lym.program.computation.resumeLoopIteration")
internal val namedEffectHandle = preludeName("lym.program.linking.namedHandle")

internal val linkedCallReferences = setOf(linkedRegistry, codeTable, EffectCore.publishedCode, EffectCore.callRegistered)
internal val linkedFactoryReferences = setOf(linkedFactorySelections, selectedWorkerFrom, selectedWorkerAfterGrowth,
    LName("lym.program.semantics.RegistryGrowth"), LName("lym.program.semantics.tableShape"), LName("lym.program.linking.CodeKey"))

internal val linkedRecursiveLoopReferences = setOf(selectedWorkerFrom, selectedWorkerAfterGrowth, selectedWorkerEntryStep,
    resumeLoopIteration)

internal class LinkedWorkerRequirements(
    val calls: List<EffectCallInstance>, val factories: List<LName>, val loops: List<Int> = emptyList(),
    val factoryNormals: Set<LName> = emptySet(),
    val factoryAccess: Set<LName> = emptySet(),
    val factoryPosts: Map<LName, List<Int>> = emptyMap(),
    val callbacks: List<EffectCallInstance> = emptyList(),
    val callbackParameters: List<Int> = emptyList(),
    val callbackAdapters: List<Int> = emptyList(),
    val nominalAdmissions: List<CheckedNominalAdmission> = emptyList(),
    val nominalCalls: List<EffectCallInstance> = emptyList(),
    val factoryValuePosts: Set<LName> = emptySet(),
    val requiresWorkerSelection: Boolean = false,
    val fieldCallbacks: Boolean = false,
    val returnedCalls: Set<EffectCallInstance> = emptySet(),
    val returnedValues: Boolean = false,
    val fieldAdmissions: List<CheckedFieldCallbackAdmission> = emptyList(),
    val measuredCalls: Set<EffectCallInstance> = emptySet(),
    val measuredCompletionCalls: Set<EffectCallInstance> = emptySet(),
    val callbackCreationLaws: Boolean = false,
    val callbackAccess: Set<Int> = emptySet(),
)

internal sealed interface FactoryWorkerGuarantee {
    data object NORMAL : FactoryWorkerGuarantee
    data object ACCESS : FactoryWorkerGuarantee
    data class FieldPost(val ordinal: Int) : FactoryWorkerGuarantee
    data object VALUE_POSTS : FactoryWorkerGuarantee
    data object COMPLETION : FactoryWorkerGuarantee
}

internal fun EffectBoundMethod.needsAbstractAdapter(callerCarrier: LymTerm?): Boolean =
    allocationSlot != null || outcomeCarrier != null || signature.workerCarrier?.let { it != callerCarrier } == true

/** Factory worker laws quantify the capture and precisely the packet accepted by its worker. */
internal fun linkedFactoryWorkerType(
    method: EffectBoundMethod, accessor: (LName) -> LName, law: (capture: LymTerm, packet: LymTerm) -> LymTerm,
): LymTerm = LymTerm.Pi("capture", method.captureType,
    LymTerm.Pi("argument", method.factoryArgumentType(bound(0), accessor), law(bound(1), bound(0))))

internal data class LinkedFactoryWorkerReference(
    val method: EffectBoundMethod,
    val system: LymTerm, val error: LymTerm, val table: LymTerm, val base: LymTerm,
    val ticket: LymTerm, val adapter: LymTerm,
    val universe: CoreLevel,
) {
    fun weaken(count: Int): LinkedFactoryWorkerReference = copy(system = system.weaken(count), error = error.weaken(count),
        table = table.weaken(count), base = base.weaken(count), ticket = ticket.weaken(count), adapter = adapter.weaken(count))
}

internal class LinkedFactoryCompletionPremises(
    val creation: ((LinkedFactoryWorkerReference) -> LymTerm)?,
    val worker: (CoreContext, LinkedFactoryWorkerReference) -> LymTerm?,
)

/** A source call refers to an actual name in the linked image. Its capture is a linker concern. */
internal data class LinkedCallReference(
    val system: LymTerm, val error: LymTerm, val table: LymTerm, val base: LymTerm,
    val argumentType: LymTerm, val resultFamily: LymTerm, val code: LymTerm, val name: LymTerm,
    val instance: EffectCallInstance, val arguments: EffectArgumentTelescope, private val authoredReturnType: LymTerm,
    val universe: CoreLevel,
    val callbackParameters: List<Int> = emptyList(),
    val nominalAdmissions: List<CheckedNominalAdmission> = emptyList(),
    val outcomeCarrier: LymTerm.Const? = null,
    val fieldAdmissions: List<CheckedFieldCallbackAdmission> = emptyList(),
    val returnedMeasuredField: CheckedFieldCallbackAdmission? = null,
) {
    val rank: List<CoreLevel> = listOf(universe)
    val hasEntryAdmissions: Boolean get() = nominalAdmissions.isNotEmpty() || fieldAdmissions.isNotEmpty()

    fun handle(): LymTerm = applyConstant(namedEffectHandle, rank, listOf(system, error, argumentType, resultFamily, code, name))

    fun weaken(count: Int): LinkedCallReference = LinkedCallReference(system.weaken(count), error.weaken(count),
        table.weaken(count), base.weaken(count), argumentType.weaken(count), resultFamily.weaken(count),
        code.weaken(count), name.weaken(count), instance, arguments.weakenAmbient(count),
        authoredReturnType.weaken(count, arguments.parameterTypes.size), universe, callbackParameters,
        nominalAdmissions, outcomeCarrier, fieldAdmissions, returnedMeasuredField)

    fun invoke(argument: LymTerm): LymTerm = applyConstant(EffectCore.callRegistered, rank,
        listOf(system, error, argumentType, resultFamily, code, name, argument))

    fun authoredResult(operands: List<LymTerm>): LymTerm =
        authoredReturnType.instantiateArguments(operands.take(arguments.parameterTypes.size))
}

internal data class RegisteredProofCall(
    val callee: EffectCallBinding, val argument: LymTerm, val law: LymTerm, val reference: LinkedCallReference,
    val normalLaw: LymTerm?,
)

/** Shared call bindings for one checked worker. Certificate-specific laws belong to [LinkedWorkerCalls]. */
internal class CheckedLinkedWorkers(
    val sir: SirEffectFunction, val body: CheckedEffectBody, val callees: Map<LName, EffectCallBinding>,
) {
    class Registry(val scope: CoreContext, val tableSlot: Int, val baseSlot: Int)

    private data class ScopeSlots(val depth: Int, val table: Int, val registry: Int)

    private inner class NamedCall(
        private val instance: EffectCallInstance, private val checked: CheckedRegisteredEffectCall,
    ) {
        private val callbacks = callbackParameters(instance.target)
        private val admissions = nominalAdmissions(instance.target)
        private val fields = fieldAdmissions(instance.target)
        private val references = mutableMapOf<ScopeSlots, LinkedCallReference>()

        fun at(scope: CoreContext, registry: Registry): LinkedCallReference =
            references.getOrPut(ScopeSlots(scope.size, registry.tableSlot, registry.baseSlot)) {
                val slot = checked.codeSlot
                val family = checked.familyAt(scope.size)
                val signature = checked.signatureAt(scope.size)
                // These terms only refer to the checked caller parameters and the two registry binders.
                LinkedCallReference(systemAt(scope), errorAt(scope), scope.termAt(registry.tableSlot),
                    scope.termAt(registry.baseSlot), family.domain, family, scope.termAt(slot), scope.termAt(slot + 2),
                    instance, signature.arguments, signature.returnType, body.workUniverse, callbacks, admissions, checked.outcomeCarrier, fields,
                    callee(instance.target).returnedMeasuredField)
            }
    }

    private class Callee(val binding: EffectCallBinding) {
        val callbackParameters by lazy(LazyThreadSafetyMode.NONE) { normalCallbackParameters(binding.sourceInterface.arguments) }
        val nominalAdmissions by lazy(LazyThreadSafetyMode.NONE) { binding.nominalNormalAdmissions() }
        val fieldAdmissions by lazy(LazyThreadSafetyMode.NONE) { binding.fieldCallbackNormalAdmissions() }
    }

    private val registries = IdentityHashMap<CoreContext, Registry>()
    private val names = mutableMapOf<LName, Callee>()
    private val namedCalls = mutableMapOf<EffectCallInstance, NamedCall>()
    private val entries = mutableMapOf<Int, EffectProofCode>()

    fun callee(name: LName): EffectCallBinding = callees.getValue(name)

    private fun metadata(name: LName): Callee = names.getOrPut(name) { Callee(callee(name)) }

    fun callbackParameters(name: LName): List<Int> = metadata(name).callbackParameters
    fun nominalAdmissions(name: LName): List<CheckedNominalAdmission> = metadata(name).nominalAdmissions
    fun fieldAdmissions(name: LName): List<CheckedFieldCallbackAdmission> = metadata(name).fieldAdmissions

    fun systemAt(scope: CoreContext): LymTerm = scope.termAt(0)
    fun errorAt(scope: CoreContext): LymTerm = sir.coreErrorType ?: scope.termAt(1)

    // At the entry no proof-specific binder is used, so its weakening only depends on the added depth.
    fun entry(added: Int): EffectProofCode = entries.getOrPut(added) { body.proofPoints.entry(added) }

    fun registry(initial: CoreContext): Registry = registries.getOrPut(initial) {
        val rank = listOf(body.workUniverse)
        val code = applyConstant(EffectCore.publishedCode, rank, listOf(systemAt(initial), errorAt(initial)))
        val table = initial.extend("table", applyConstant(codeTable, listOf(body.workUniverse.succ()), listOf(code)))
        val registry = applyConstant(linkedRegistry, rank, listOf(systemAt(table), errorAt(table), bound(0)))
        Registry(table.extend("registry", registry), initial.size, table.size)
    }

    fun reference(target: EffectCallInstance, scope: CoreContext, registry: Registry): LinkedCallReference =
        namedCalls.getOrPut(target) { NamedCall(target, body.registeredCalls.getValue(target)) }.at(scope, registry)
}

/** Proof binders follow the source worker arguments: table, base registry, then laws in checked target order. */
internal class LinkedWorkerCalls private constructor(
    val context: CoreContext,
    val universe: CoreLevel,
    private val tableSlot: Int,
    private val baseSlot: Int,
    private val callSlots: Map<EffectCallInstance, Int>,
    private val laws: Map<EffectCallInstance, RegisteredCallPremise>,
    private val callees: Map<LName, EffectCallBinding>,
    private val factories: Map<LName, FactoryPremise>,
    private val callbacks: Map<EffectCallInstance, CallbackFactoryPremise>,
    private val callbackAdapters: Map<Int, CallbackFactoryPremise>,
    private val callbackParameters: Map<Int, ParameterCallbackPremise>,
    val accessor: (LName) -> LName,
    private val loops: Map<Int, RecursiveLoopPremise>,
    val returnedValues: Boolean,
    val callbackViews: Map<LName, Int>,
) {
    fun registry(): LinkedProofRegistry = LinkedProofRegistry(this, emptyList())

    fun tableAt(scope: CoreContext): LymTerm = scope.termAt(tableSlot)
    fun baseAt(scope: CoreContext): LymTerm = scope.termAt(baseSlot)

    /** Instantiate this certificate's law binders for the same worker arguments and registry as another certificate. */
    fun withSharedRegistry(initial: CoreContext, table: LymTerm, base: LymTerm): Pair<CoreContext, List<LymTerm>> {
        var scope = initial
        val arguments = (0 until tableSlot).map(scope::termAt).toMutableList()
        arguments.add(table)
        arguments.add(base)
        for (slot in baseSlot + 1 until context.size) {
            val binding = checkNotNull(context.lookup(context.size - slot - 1))
            scope = scope.extend(binding.nameHint, binding.type.instantiateArguments(arguments))
            arguments.replaceAll { it.weaken(1) }
            arguments.add(bound(0))
        }
        return scope to arguments
    }

    fun matchBind(scope: CoreContext, bind: EffectProofStep.Bind): RegisteredProofCall? =
        (bind.invocation as? EffectProofInvocation.Named)?.let { matchInvocation(scope, it) }

    fun matchInvocation(scope: CoreContext, call: EffectProofInvocation.Named): RegisteredProofCall {
        fun matches(slot: Int): Boolean =
            call.code == scope.termAt(slot) && call.registeredName == scope.termAt(slot + 2)
        val target = call.instance?.takeIf { callSlots[it]?.let(::matches) == true }
            ?: callSlots.entries.firstOrNull { (_, slot) -> call.instance == null && matches(slot) }?.key
            ?: throw CoreKernelException("registered call has no checked capability slot")
        val (reference, law) = registeredLaw(scope, target)
        return RegisteredProofCall(callees.getValue(target.target), call.argument, law, reference,
            laws.getValue(target).normalSlot?.let(scope::termAt))
    }

    fun matchValuePosts(
        scope: CoreContext, site: EffectProofInvocation.Named,
    ): Pair<RegisteredProofCall, LinkedValuePost>? {
        val premise = laws[site.instance ?: return null] ?: return null
        val valuePosts = premise.valuePosts ?: return null
        val call = matchInvocation(scope, site)
        val observed = valuePosts.at(call, scope.size - premise.slot) ?: return null
        return call to observed
    }

    fun registeredLaw(scope: CoreContext, target: EffectCallInstance): Pair<LinkedCallReference, LymTerm> {
        val premise = laws[target] ?: throw CoreKernelException("registered call to '${target.target}' needs a checked law at this proof point")
        return premise.call.weaken(scope.size - premise.slot) to scope.termAt(premise.slot)
    }

    fun hasRegisteredLaw(target: EffectCallInstance): Boolean = target in laws
    fun hasValueLaw(target: EffectCallInstance): Boolean = laws[target]?.valuePosts != null

    fun registeredAccessLaw(scope: CoreContext, target: EffectCallInstance): LymTerm? =
        laws[target]?.accessSlot?.let(scope::termAt)

    fun hasReturnedClosure(target: EffectCallInstance): Boolean = laws[target]?.returnedClosureSlot != null

    fun returnedDepth(target: EffectCallInstance): Int =
        if (hasReturnedClosure(target)) callees.getValue(target.target).returnedClosureDepth else 0

    fun returnedClosureLaw(scope: CoreContext, target: EffectCallInstance): LymTerm =
        scope.termAt(checkNotNull(laws.getValue(target).returnedClosureSlot))

    fun hasNominalLaw(target: EffectCallInstance): Boolean = laws[target]?.call?.hasEntryAdmissions == true

    private val nominalCallsByReceiver by lazy(LazyThreadSafetyMode.NONE) {
        buildMap<LymTerm, MutableMap<EffectCallInstance, MutableList<CheckedNominalAdmission>>> {
            for ((target, proof) in laws) for (admission in proof.call.nominalAdmissions) {
                getOrPut(admission.call.receiverType, ::linkedMapOf).getOrPut(target, ::mutableListOf).add(admission)
            }
        }
    }

    fun nominalCallsOn(receiverType: LymTerm): Map<EffectCallInstance, List<CheckedNominalAdmission>> =
        nominalCallsByReceiver[receiverType].orEmpty()

    fun factory(name: LName): FactoryPremise = factories.getValue(name)
    fun callbackSelection(scope: CoreContext, instance: EffectCallInstance): LymTerm =
        scope.termAt(callbacks.getValue(instance).selectionSlot)

    fun callbackAdapterSelection(scope: CoreContext, ordinal: Int): LymTerm =
        scope.termAt(callbackAdapters.getValue(ordinal).selectionSlot)

    fun callbackCreationCompletion(scope: CoreContext, site: EffectProofStep.Bind): LymTerm {
        val (premise, capture) = when {
            site.callbackCreation != null -> callbacks.getValue(site.callbackCreation.origin.instance) to site.callbackCreation.capture
            site.callbackAdaptation != null -> callbackAdapters.getValue(site.callbackAdaptation.origin.ordinal) to site.callbackAdaptation.actualHandle
            else -> throw CoreKernelException("a callback factory needs its checked creation point")
        }
        val slot = premise.completionSlot ?: throw CoreKernelException("callback creation needs its registered factory's completion")
        return LymTerm.App(scope.termAt(slot), capture)
    }

    fun parameterCallback(scope: CoreContext, handle: LymTerm, parameter: Int?): Pair<LinkedCallbackReceiptSignature, LymTerm>? {
        val premise = if (parameter == null) {
            callbackParameters.values.firstOrNull { scope.termAt(it.handleSlot) == handle }
        } else callbackParameters[parameter]
        if (premise == null || premise.post != null) return null
        return premise.signature.weaken(scope.size - premise.receiptSlot) to scope.termAt(premise.receiptSlot)
    }

    fun callbackValuePost(scope: CoreContext, site: EffectProofInvocation.Callback): LinkedValuePost? {
        val entry = callbackParameters[site.parameter] ?: return null
        if (scope.termAt(entry.handleSlot) != site.handle) return null
        val slot = entry.receiptSlot
        return entry.post?.at(scope.size - slot, site.argument, scope.termAt(slot))
    }

    fun loop(scope: CoreContext, ordinal: Int): Pair<LinkedRecursiveLoop, LymTerm> {
        val premise = loops[ordinal] ?: throw CoreKernelException("recursive loop needs a checked independent worker selection")
        return premise.loop.weaken(scope.size - premise.slot) to scope.termAt(premise.slot)
    }

    companion object {
        fun prepare(
            initial: CoreContext, worker: CheckedLinkedWorkers, requirements: LinkedWorkerRequirements, accessor: (LName) -> LName,
            factoryCompletion: LinkedFactoryCompletionPremises? = null,
            directAccess: Set<EffectCallInstance> = emptySet(),
            kernel: LymKernel? = null,
            observeNormal: Boolean = false,
            premise: (CoreContext, LinkedCallReference, EffectCallBinding) -> LymTerm,
        ): LinkedWorkerCalls = prepareCalls(initial, worker, requirements, accessor, premise, factoryCompletion, directAccess,
            kernel, observeNormal)

        fun prepareValuePosts(
            initial: CoreContext, worker: CheckedLinkedWorkers, requirements: LinkedWorkerRequirements, accessor: (LName) -> LName,
        ): LinkedWorkerCalls = prepareCalls(initial, worker, requirements, accessor, premise = null)

        private fun prepareCalls(
            initial: CoreContext, linked: CheckedLinkedWorkers, requirements: LinkedWorkerRequirements, accessor: (LName) -> LName,
            premise: ((CoreContext, LinkedCallReference, EffectCallBinding) -> LymTerm)?,
            factoryCompletion: LinkedFactoryCompletionPremises? = null,
            directAccess: Set<EffectCallInstance> = emptySet(),
            kernel: LymKernel? = null,
            observeNormal: Boolean = false,
        ): LinkedWorkerCalls {
            val body = linked.body
            val sir = linked.sir
            val callees = linked.callees
            fun system(scope: CoreContext) = linked.systemAt(scope)
            fun error(scope: CoreContext) = linked.errorAt(scope)
            val universe = body.workUniverse
            val rank = listOf(universe)
            val registry = linked.registry(initial)
            val tableSlot = registry.tableSlot
            val baseSlot = registry.baseSlot
            var scope = registry.scope
            val laws = linkedMapOf<EffectCallInstance, RegisteredCallPremise>()
            val slots = linkedMapOf<EffectCallInstance, Int>()
            for (target in requirements.calls) {
                val callee = linked.callee(target.target)
                slots[target] = body.registeredCalls.getValue(target).codeSlot
                val call = linked.reference(target, scope, registry)
                val valuePosts = if (premise == null) RegisteredValuePostLaws(call, callee, accessor) else null
                val slot = scope.size
                scope = scope.extend("callLaw", valuePosts?.type ?: checkNotNull(premise)(scope, call, callee))
                val accessSlot = if (target !in directAccess) null else scope.size.also {
                    scope = scope.extend("callAccess", linkedInvocationAccessType(call.weaken(1), callee, accessor))
                }
                val returnedClosureSlot = if (target !in requirements.returnedCalls) null else scope.size.also {
                    if (!callee.returnsNormalClosure && callee.returnedMeasuredField == null) {
                        throw CoreKernelException("call to '${callee.name}' needs a checked returned callback")
                    }
                    val type = linkedInvocationReturnedClosureType(checkNotNull(kernel), scope, call.weaken(scope.size - slot), accessor,
                        callee.returnedClosureDepth, requirements.returnedValues)
                    scope = scope.extend("returnedClosure", type)
                }
                // Use the ordinary registered normal-exit theorem for this very invocation.
                // A receipt requiring additional entry evidence cannot be assumed unconditionally.
                val normalSlot = if (observeNormal && callee.sourceInterface.noThrow && callee.hasNormalExitProof &&
                    !call.hasEntryAdmissions && call.callbackParameters.isEmpty() && call.outcomeCarrier == null) {
                    scope.size.also {
                        scope = scope.extend("callNormal", linkedInvocationNormalType(call.weaken(it - slot), accessor))
                    }
                } else null
                laws[target] = RegisteredCallPremise(slot, call, valuePosts, accessSlot, returnedClosureSlot, normalSlot)
            }
            val factories = requirements.factories.associateWith { name ->
                val method = body.calls.boundSignatures.getValue(name)
                val callee = if (method.allocationSlot == null) callees.getValue(name) else null
                val ordinary = callee?.takeIf { it.virtualMethod == null }
                val slot = body.factorySlots.getValue(name)
                // Completion uses the selected worker's signed law for local and imported methods alike.
                val completionFactory = ordinary != null || method.allocationSlot != null
                val abstractWorker = factoryCompletion != null && completionFactory
                val adapterSlot = if (abstractWorker || callee is ImportedEffectCall || method.needsAbstractAdapter(sir.coreErrorType)) {
                    val position = scope.size
                    scope = scope.extend("methodWorker", method.abstractWorkerType(system(scope), error(scope), accessor))
                    position
                } else null
                val selectionSlot = scope.size
                val world = system(scope)
                val failure = error(scope)
                val adapter = adapterSlot?.let(scope::termAt) ?: method.capturedWorker(world, failure, accessor)
                scope = scope.extend("factorySelection", applyConstant(linkedFactorySelections, rank,
                    method.factoryParameters(world, failure, accessor) + listOf(scope.termAt(tableSlot), scope.termAt(slot), adapter)))
                fun factoryReference() =
                    LinkedFactoryWorkerReference(method, system(scope), error(scope), scope.termAt(tableSlot),
                        scope.termAt(baseSlot), scope.termAt(slot), adapter.weaken(scope.size - selectionSlot), universe)
                val creationCompletion = if (completionFactory) factoryCompletion?.creation?.invoke(factoryReference()) else null
                val creationCompletionSlot = if (creationCompletion != null) {
                    val position = scope.size
                    scope = scope.extend("factoryCreationCompletion", creationCompletion)
                    position
                } else null
                val guarantees = buildMap {
                    val noAmbientFailure = method.outcomeCarrier != null || (callee?.sourceInterface?.noThrow ?: method.signature.noThrow)
                    if (adapterSlot != null && noAmbientFailure && name in requirements.factoryNormals) {
                        put(FactoryWorkerGuarantee.NORMAL, scope.size)
                        scope = scope.extend("methodNormal", linkedFactoryWorkerNormalType(method, system(scope), error(scope),
                            scope.termAt(tableSlot), scope.termAt(baseSlot), scope.termAt(adapterSlot), accessor))
                    }
                    if (callee != null && name in requirements.factoryValuePosts) {
                        val selectedWorker = adapterSlot?.let(scope::termAt)
                            ?: method.capturedWorker(system(scope), error(scope), accessor)
                        put(FactoryWorkerGuarantee.VALUE_POSTS, scope.size)
                        scope = scope.extend("methodValuePosts", linkedFactoryWorkerValuePostType(method, callee, system(scope),
                            error(scope), scope.termAt(tableSlot), scope.termAt(baseSlot), selectedWorker, universe, accessor))
                    }
                    val workerLaw = if (completionFactory) factoryCompletion?.worker?.invoke(scope, factoryReference()) else null
                    if (workerLaw != null) {
                        put(FactoryWorkerGuarantee.COMPLETION, scope.size)
                        scope = scope.extend("methodCompletion", workerLaw)
                    }
                    val access = callee?.accessPolicy
                    if (adapterSlot != null && access != null && name in requirements.factoryAccess) {
                        put(FactoryWorkerGuarantee.ACCESS, scope.size)
                        scope = scope.extend("methodAccess", linkedFactoryWorkerAccessType(method, system(scope), error(scope),
                            scope.termAt(tableSlot), scope.termAt(baseSlot), scope.termAt(adapterSlot), access.boundary, universe, accessor))
                    }
                    if (callee == null || (callee !is ImportedEffectCall && method.outcomeCarrier == null)) return@buildMap
                    val workerSlot = checkNotNull(adapterSlot)
                    for (ordinal in requirements.factoryPosts[name].orEmpty()) {
                        val post = callee.fieldPostconditions[ordinal]
                        put(FactoryWorkerGuarantee.FieldPost(ordinal), scope.size)
                        scope = scope.extend("methodPost", linkedFactoryWorkerFieldPostType(method, system(scope), error(scope),
                            scope.termAt(tableSlot), scope.termAt(baseSlot), scope.termAt(workerSlot), post,
                            callee.sourceInterface.universeParameters, accessor))
                    }
                }
                FactoryPremise(method, callee, slot, selectionSlot, accessor, adapterSlot, guarantees, creationCompletionSlot)
            }
            fun callbackFactoryPremise(operands: List<LymTerm>, ticket: LymTerm, worker: LymTerm): CallbackFactoryPremise {
                val table = scope.termAt(tableSlot)
                val selectionSlot = scope.size
                val creation = if (factoryCompletion?.creation == null) null else applyConstant(factoryCreationCompletes, rank,
                    operands + listOf(table, scope.termAt(baseSlot), ticket))
                scope = scope.extend("callbackSelection", applyConstant(linkedFactorySelections, rank, operands + listOf(table, ticket, worker)))
                val completionSlot = creation?.let { type ->
                    scope.size.also { scope = scope.extend("callbackFactoryCompletion", type.weaken(1)) }
                }
                return CallbackFactoryPremise(selectionSlot, completionSlot)
            }
            val callbacks = requirements.callbacks.associateWith { instance ->
                val typeDepth = body.typeSlots.lastOrNull()?.plus(1) ?: scope.size
                val callback = body.calls.callbackBindings.getValue(instance).weakenAmbient(scope.size - typeDepth)
                val code = scope.termAt(body.registeredCalls.getValue(instance).codeSlot)
                val ticket = scope.termAt(body.callbackSlots.getValue(instance))
                val world = system(scope)
                val failure = error(scope)
                callbackFactoryPremise(callback.factoryOperands(world, failure, code, accessor), ticket,
                    callback.worker(world, failure, code, accessor))
            }
            val callbackAdapters = requirements.callbackAdapters.associateWith { ordinal ->
                val typeDepth = body.typeSlots.lastOrNull()?.plus(1) ?: scope.size
                val adapter = body.calls.callbackAdapters.getValue(ordinal).weaken(scope.size - typeDepth)
                val ticket = scope.termAt(body.callbackAdapterSlots.getValue(ordinal))
                val world = system(scope)
                val failure = error(scope)
                callbackFactoryPremise(adapter.factoryOperands(universe, world, failure), ticket, adapter.worker(universe, world, failure))
            }
            val loops = requirements.loops.associateWith { ordinal ->
                val worker = body.partialLoops[ordinal].first
                val world = system(scope)
                val failure = error(scope)
                val operands = worker.operands(scope::termAt)
                val loop = LinkedRecursiveLoop(worker, world, failure, scope.termAt(tableSlot),
                    scope.termAt(worker.slot), worker.step(List(worker.slot, scope::termAt), accessor), worker.again(operands), operands)
                val premise = RecursiveLoopPremise(scope.size, loop)
                scope = scope.extend("loopSelection", loop.selection(scope.termAt(baseSlot)))
                premise
            }
            val callbackParameters = requirements.callbackParameters.associateWith { parameter ->
                val firstValue = initial.size - body.arguments.workerDomains.size
                val handleSlot = firstValue + parameter
                val erased = body.typeSlots.map(scope::termAt)
                val preceding = (firstValue until handleSlot).map(scope::termAt)
                val shape = body.arguments.callbackShapeAt(parameter, preceding, erased)
                    ?: throw CoreKernelException("#nothrow proof needs a checked type for callback parameter $parameter")
                val signature = linkedCallbackNormalSignature(system(scope), error(scope), scope.termAt(tableSlot), shape, universe)
                val slot = scope.size
                val post = if (premise == null) {
                    CallbackValuePostLaw(shape, system(scope), error(scope), scope.termAt(tableSlot),
                        scope.termAt(baseSlot), scope.termAt(handleSlot), universe, accessor)
                } else null
                scope = if (post != null) scope.extend("callbackPost", post.type) else
                    scope.extend("callbackNormal", applyConstant(linkedClosureNormalReceipt, signature.levels,
                        signature.indices + listOf(scope.termAt(baseSlot), scope.termAt(handleSlot))))
                ParameterCallbackPremise(handleSlot, slot, signature, post)
            }
            return LinkedWorkerCalls(scope, universe, tableSlot, baseSlot, slots, laws, callees, factories, callbacks, callbackAdapters,
                callbackParameters, accessor, loops, requirements.returnedValues, body.values.callbackViews)
        }
    }
}

private class CallbackFactoryPremise(val selectionSlot: Int, val completionSlot: Int?)

private class ParameterCallbackPremise(
    val handleSlot: Int, val receiptSlot: Int, val signature: LinkedCallbackReceiptSignature,
    val post: CallbackValuePostLaw?,
)

private class RegisteredCallPremise(
    val slot: Int, val call: LinkedCallReference, val valuePosts: RegisteredValuePostLaws?, val accessSlot: Int?, val returnedClosureSlot: Int?,
    val normalSlot: Int?,
)
private class RecursiveLoopPremise(val slot: Int, val loop: LinkedRecursiveLoop)

internal class LinkedRecursiveLoop(
    val worker: CheckedPartialLoopWorker,
    val system: LymTerm, val error: LymTerm, val table: LymTerm, val handle: LymTerm, val step: LymTerm, val again: LymTerm,
    private val operands: EffectPartialLoopOperands,
) {
    private val rank = listOf(worker.universe)
    private val selectedWorker by lazy(LazyThreadSafetyMode.NONE) { worker.registeredBody(system, error, handle, step, again, operands) }

    fun selection(base: LymTerm): LymTerm =
        applyConstant(selectedWorkerFrom, rank, selectionArguments() + base)

    fun afterGrowth(before: LymTerm, after: LymTerm, growth: LymTerm, proof: LymTerm): LymTerm =
        applyConstant(selectedWorkerAfterGrowth, rank, selectionArguments() + listOf(before, after, proof, growth))

    private fun selectionArguments() = listOf(system, error, table, operands.argumentType, operands.resultFamily, handle, selectedWorker)

    fun rounds(state: LymTerm, result: LymTerm, captures: List<LymTerm>, base: LymTerm, selected: LymTerm): LinkedLoopRounds {
        val world = system.weaken(1)
        val failure = error.weaken(1)
        val atState = operands.weaken(1)
        val packed = atState.pack(captures.map { it.weaken(1) }, bound(0))
        val call = LymTerm.Lam(state, worker.invokeRegistered(atState, world, failure, handle.weaken(1), packed))
        val round = LymTerm.Lam(state, LymTerm.App(step.weaken(1), packed))
        val repeat = LymTerm.Lam(state, call.weaken(1))
        val repeated = LymTerm.App(call.weaken(2), bound(0))
        val computation = applyConstant(EffectCore.computation, rank, listOf(system, error, result))
        val stable = LymTerm.Lam(state, LymTerm.Lam(state.weaken(1),
            CorePrelude.eqRefl(computation.weaken(2), repeated, sortLevel = worker.universe.succ().succ())))
        val enterWorker = applyConstant(selectedWorkerEntryStep, rank, listOf(system, error, operands.argumentType,
            operands.resultFamily, table, base, handle, selectedWorker, selected))
        val enter = LymTerm.Lam(state, LymTerm.App(enterWorker.weaken(1), packed))
        return LinkedLoopRounds(call, round, repeat, stable, enter)
    }

    fun weaken(count: Int): LinkedRecursiveLoop = LinkedRecursiveLoop(worker, system.weaken(count), error.weaken(count),
        table.weaken(count), handle.weaken(count), step.weaken(count), again.weaken(count), operands.weaken(count))
}

internal data class LinkedLoopRounds(
    val call: LymTerm, val step: LymTerm.Lam, val again: LymTerm, val stable: LymTerm, val enter: LymTerm,
)

private fun CheckedPartialLoopWorker.invokeRegistered(
    operands: EffectPartialLoopOperands, system: LymTerm, error: LymTerm, handle: LymTerm, packed: LymTerm,
    addedBinders: Int = 0,
): LymTerm = applyConstant(EffectCore.invoke, listOf(universe),
    listOf(system, error, operands.argumentType.weaken(addedBinders), operands.resultFamily.weaken(addedBinders), handle, packed))

internal fun CheckedPartialLoopWorker.registeredBody(
    system: LymTerm, error: LymTerm, handle: LymTerm, step: LymTerm, again: LymTerm,
    operands: EffectPartialLoopOperands,
): LymTerm.Lam {
    val world = system.weaken(1)
    val failure = error.weaken(1)
    val entered = operands.weaken(1)
    val actual = bound(0)
    val state = entered.stateType(entered.captures(actual))
    val next = LymTerm.App(LymTerm.App(again.weaken(2), bound(1)), bound(0))
    val invoke = invokeRegistered(entered, world.weaken(1), failure.weaken(1), handle.weaken(2), next, addedBinders = 1)
    val repeat = LymTerm.Lam(state, invoke)
    val iteration = LymTerm.App(step.weaken(1), actual)
    val body = applyConstant(resumeLoopIteration, listOf(universe),
        listOf(world, failure, state, entered.resultAt(actual), iteration, repeat))
    return LymTerm.Lam(operands.argumentType, body)
}

internal sealed interface FactoryProofContinuation {
    class Ordinary(val prove: (CoreContext, EffectProofCode, LinkedProofRegistry) -> LymTerm) : FactoryProofContinuation

    class Observing(
        val before: LymTerm, val growth: LymTerm,
        val prove: (CoreContext, EffectProofCode, LinkedProofRegistry, LymTerm) -> LymTerm,
    ) : FactoryProofContinuation
}

private fun FactoryProofContinuation.stateArguments(): List<LymTerm> = when (this) {
    is FactoryProofContinuation.Ordinary -> emptyList()
    is FactoryProofContinuation.Observing -> listOf(before, growth)
}

private fun FactoryProofContinuation.binders(names: List<String>): List<String> =
    if (this is FactoryProofContinuation.Observing) names + "creationGrowth" else names

private fun FactoryProofContinuation.resume(
    scope: CoreContext, code: EffectProofCode, registry: LinkedProofRegistry, growthSlot: Int,
): LymTerm = when (this) {
    is FactoryProofContinuation.Ordinary -> prove(scope, code, registry)
    is FactoryProofContinuation.Observing -> prove(scope, code, registry, scope.termAt(growthSlot))
}

/** Registry evidence follows the actual creation replies in this proof branch. */
internal class LinkedProofRegistry internal constructor(private val calls: LinkedWorkerCalls, private val issued: List<LinkedRegistryStep>) {
    val universe: CoreLevel get() = calls.universe
    val rank: List<CoreLevel> = listOf(universe)

    fun tableAt(scope: CoreContext): LymTerm = calls.tableAt(scope)
    fun baseAt(scope: CoreContext): LymTerm = issued.lastOrNull()?.registry(scope) ?: calls.baseAt(scope)

    fun withCallbackReceipt(
        scope: CoreContext, signature: LinkedCallbackReceiptSignature, handle: LymTerm, registry: LymTerm,
        growth: LymTerm, receipt: LymTerm, depth: Int = 1,
    ): LinkedProofRegistry = LinkedProofRegistry(calls, issued + ReceivedCallback(scope.size, signature, handle, registry, growth, receipt, depth,
        calls.accessor.takeIf { calls.returnedValues }))
    /** Re-export only the receipt from the actual return, at that registry. */
    fun forwardedReceipt(scope: CoreContext, handle: LymTerm, registry: LymTerm, depth: Int): LymTerm {
        val received = issued.lastOrNull() as? ReceivedCallback
        if (received == null || received.handle(scope) != handle || received.registry(scope) != registry || received.layers != depth) {
            throw CoreKernelException("a forwarded callback needs the receipt of the actual returned handle")
        }
        return received.fullReceipt(scope)
    }

    fun registered(scope: CoreContext, site: EffectProofInvocation.Named): RegisteredProofCall = calls.matchInvocation(scope, site)
    fun returnedClosureAt(
        kernel: LymKernel, scope: CoreContext, site: EffectProofInvocation.Named, before: LymTerm, growth: LymTerm,
        entryGrowth: () -> LymTerm,
    ): ReturnedClosureAt? {
        val target = site.instance ?: return null
        if (!calls.hasReturnedClosure(target)) return null
        val call = calls.matchInvocation(scope, site)
        val signature = call.reference.returnedClosureSignature(kernel, scope, call.argument, calls.accessor, call.callee.returnedClosureDepth)
        val measured = call.reference.returnedFieldGuarantee(kernel, scope, call.argument, calls.accessor)
        val premises = callbackPremises(scope, call.reference, site.actualArguments)
        val law = LymTerm.App(calls.returnedClosureLaw(scope, target), call.argument)
        val observed = premises.fold(law, LymTerm::App)
        val post = LymTerm.App(LymTerm.App(observed, before), if (premises.isEmpty()) entryGrowth() else growth)
        return ReturnedClosureAt(signature, post, measured, call.callee.returnedClosureDepth)
    }

    /** Apply the postcondition attached to this exact handle, with growth from its issuance. */
    fun nestedClosureAt(
        kernel: LymKernel, scope: CoreContext, site: EffectProofInvocation.Callback, reply: LymTerm,
        before: LymTerm, registry: LymTerm, growth: LymTerm,
    ): ReturnedClosureAt? {
        val handle = issued.lastOrNull { step -> when (step) {
            is ReceivedCallback -> step.handle(scope) == site.handle
            is IssuedCallback -> step.wrapped(scope) == site.handle
            is IssuedMethod -> false
        } } ?: return null
        val (outer, depth) = when (handle) {
            is ReceivedCallback -> handle.signature(scope) to (handle.layers - 1)
            is IssuedCallback -> handle.signature(scope) to calls.returnedDepth(handle.target ?: return null)
            is IssuedMethod -> return null
        }
        if (depth < 1) return null
        val (system, error) = outer.indices
        val actualGrowth = growthAt(scope, system, error, registry, growth, handle.registry(scope))
        val shape = checkedCallbackShape(kernel, scope, reply, depth)
            ?: throw CoreKernelException("a nested callback receipt requires a callable reply")
        val signature = linkedCallbackNormalSignature(system, error, tableAt(scope), shape, universe)
        val post = if (handle is ReceivedCallback) {
            listOf(site.argument, before, actualGrowth).fold(handle.post(scope), LymTerm::App)
        } else {
            // Recover the registered call at this exact capture and input. Its law
            // starts at worker entry, while the selection starts at issuance.
            check(handle is IssuedCallback)
            val creation = checkNotNull(handle.creationAt(scope))
            val law = callbackWorkerReturnsClosure(scope, creation)
            val registered = calls.registeredLaw(scope, creation.origin.instance).first
            val admitted = if (registered.callbackParameters.isEmpty()) growthAt(scope, system, error, registry, growth) else growth
            val checked = listOf(site.argument, before, admitted).fold(law, LymTerm::App)
            val worker = LymTerm.App(creation.adapter.worker, creation.capture)
            applyConstant(selectedClosureExitPostAt, outer.levels, outer.indices + listOf(
                handle.registry(scope), worker, site.handle, handle.handle(scope), handle.invokes(scope),
                handle.selection(scope), site.argument, before, actualGrowth,
                ReturnedClosureContract(signature, depth).observation(), checked))
        }
        return ReturnedClosureAt(signature, post, null, depth)
    }

    fun hasRegisteredLaw(target: EffectCallInstance): Boolean = calls.hasRegisteredLaw(target)
    fun registeredAccessLaw(scope: CoreContext, target: EffectCallInstance): LymTerm? = calls.registeredAccessLaw(scope, target)
    fun hasNominalLaw(target: EffectCallInstance): Boolean = calls.hasNominalLaw(target)
    fun nominalCallsOn(receiverType: LymTerm): Map<EffectCallInstance, List<CheckedNominalAdmission>> = calls.nominalCallsOn(receiverType)

    fun callbackValuePostAt(
        scope: CoreContext, system: LymTerm, error: LymTerm, reply: LymTerm, program: LymTerm, site: EffectProofInvocation.Callback,
    ): LinkedValuePost? {
        calls.callbackValuePost(scope, site)?.let { return advanceValuePost(scope, system, error, reply, program, it) }
        val selected = selectedCallback(scope, site) ?: return null
        val reached = valuePostAt(scope, selected.call) ?: return null
        val observed = ExitObservation(reached.predicate, anyValue(error)).predicate(error, reply, universe)
        val law = selected.lift(selectedClosureObservedExit, listOf(observed, reached.law))
        return reached.copy(law = law)
    }

    /** Rebuild the worker packet and obtain its selection at the current registry,
     * including any intervening closure creations. */
    fun selectedCallback(scope: CoreContext, site: EffectProofInvocation.Callback): SelectedCallback? {
        val index = issued.indexOfLast { it is IssuedCallback && it.wrapped(scope) == site.handle }
        val created = issued.getOrNull(index) as? IssuedCallback ?: return null
        val origin = created.creationAt(scope) ?: return null
        if (!EffectCallbackType.hasContract(origin.adapter.shape.errorType)) return null
        val target = origin.origin.instance
        if (!calls.hasRegisteredLaw(target)) return null
        val (reference, _) = calls.registeredLaw(scope, target)
        val packet = LymTerm.App(origin.adapter.unpack, site.argument)
        val call = EffectProofInvocation.Named(target, reference.code, reference.name, packet)
        val raw = created.handle(scope)
        val worker = LymTerm.App(origin.adapter.worker, origin.capture)
        val selected = issuedSelection(scope, index, listOf(reference.system, reference.error, tableAt(scope)) +
            origin.adapter.signature + listOf(raw, worker))
        return SelectedCallback(call, created.signature(scope),
            listOf(baseAt(scope), worker, site.handle, raw, created.invokes(scope), selected, site.argument))
    }

    fun valuePostAt(scope: CoreContext, site: EffectProofInvocation.Named): LinkedValuePost? {
        val (call, post) = calls.matchValuePosts(scope, site) ?: return null
        val reference = call.reference
        val reply = LymTerm.App(reference.resultFamily, call.argument)
        return advanceValuePost(scope, reference.system, reference.error, reply, reference.invoke(call.argument), post)
    }

    fun recursiveLoop(scope: CoreContext, ordinal: Int): Pair<LinkedRecursiveLoop, LymTerm> {
        val (loop, selected) = calls.loop(scope, ordinal)
        return loop to advanceFromEntry(scope, selected, loop::afterGrowth)
    }

    fun factoryCreationCompletion(scope: CoreContext, site: EffectProofMethodCreation): LymTerm =
        calls.factory(site.target).creationCompletion(scope, site.capture)

    fun advanceFromEntry(scope: CoreContext, law: LymTerm, lawAfter: (LymTerm, LymTerm, LymTerm, LymTerm) -> LymTerm): LymTerm =
        advance(scope, calls.baseAt(scope), issued, law, lawAfter)

    fun bindFactory(
        kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, code: EffectProofCode,
        step: EffectProofStep.Bind, site: EffectProofMethodCreation, rule: LName,
        ruleParameters: List<LymTerm>, extraPremises: List<LymTerm> = emptyList(),
        proveTail: (CoreContext, EffectProofCode, LinkedProofRegistry) -> LymTerm,
    ): LymTerm = bindFactory(kernel, scope, system, error, code, step, site, rule, ruleParameters, extraPremises,
        FactoryProofContinuation.Ordinary(proveTail))

    fun bindFactory(
        kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, code: EffectProofCode,
        step: EffectProofStep.Bind, site: EffectProofMethodCreation, rule: LName,
        ruleParameters: List<LymTerm>, extraPremises: List<LymTerm>, tail: FactoryProofContinuation,
    ): LymTerm {
        val creation = calls.factory(site.target).creationArguments(scope, system, error, site)
        val prefix = applyConstant(rule, rank, ruleParameters + creation + step.next + extraPremises + tail.stateArguments())
        val created = IssuedMethod(site.target, site.origin, site.capture, scope.size)
        val binders = listOf("handle", "issuedRegistry", "growth", "selection")
        val creationGrowthSlot = scope.size + binders.size
        return factoryContinuation(kernel, scope, prefix, tail.binders(binders)) { inner ->
            val continuation = code.resume(step.next, created.handle(inner), addedBinders = inner.size - scope.size)
            tail.resume(inner, continuation, LinkedProofRegistry(calls, issued + created), creationGrowthSlot)
        }
    }

    private fun callbackFactory(scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofCallbackCreation): CallbackFactoryProof {
        val signature = linkedCallbackNormalSignature(system, error, tableAt(scope), site.adapter.shape, universe)
        return CallbackFactoryProof(signature, site.adapter.factoryOperands, site.adapter.worker, site.ticket,
            calls.callbackSelection(scope, site.origin.instance), site.capture)
    }

    private fun callbackFactory(scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofCallbackAdaptation): CallbackFactoryProof {
        val adapter = site.adapter
        val signature = linkedCallbackNormalSignature(system, error, tableAt(scope), adapter.target, universe)
        return CallbackFactoryProof(signature, adapter.factoryOperands(universe, system, error),
            adapter.worker(universe, system, error), site.ticket, calls.callbackAdapterSelection(scope, site.origin.ordinal), site.actualHandle)
    }

    fun callbackCreationCompletion(scope: CoreContext, step: EffectProofStep.Bind): LymTerm = calls.callbackCreationCompletion(scope, step)

    fun bindCallbackRun(
        kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm,
        code: EffectProofCode, step: EffectProofStep.Bind, rule: LName, premises: List<LymTerm>, tail: FactoryProofContinuation,
    ): LymTerm {
        val factory = step.callbackCreation?.let { callbackFactory(scope, system, error, it) }
            ?: callbackFactory(scope, system, error, checkNotNull(step.callbackAdaptation))
        val indices = factory.indices(result, tableAt(scope), baseAt(scope))
        val prefix = applyConstant(rule, factory.signature.levels, indices + listOf(factory.selection, factory.capture, step.next) +
            premises + tail.stateArguments())
        return resumeCallbackFactory(kernel, scope, code, step, factory, prefix, null, tail, step.callbackCreation)
    }

    fun bindCallback(
        kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, policy: LymTerm,
        observation: LymTerm, code: EffectProofCode, step: EffectProofStep.Bind, site: EffectProofCallbackCreation,
        tail: FactoryProofContinuation,
    ): LymTerm {
        val factory = callbackFactory(scope, system, error, site)
        val admitted = site.takeIf { calls.hasNominalLaw(it.origin.instance) }
        val receipt = if (admitted == null && calls.hasRegisteredLaw(site.origin.instance) && !calls.hasValueLaw(site.origin.instance)) {
            { inner: CoreContext, created: IssuedCallback, registry: LinkedProofRegistry ->
                val added = inner.size - scope.size
                val shifted = site.map { it.weaken(added) }
                registry.issueNamedCallbackReceipt(inner, shifted, created)
            }
        } else null
        return bindCallbackFactory(kernel, scope, result, policy, observation, code, step, factory, receipt, tail, admitted)
    }

    fun adaptCallback(
        kernel: LymKernel, scope: CoreContext, system: LymTerm, error: LymTerm, result: LymTerm, policy: LymTerm,
        observation: LymTerm, code: EffectProofCode, step: EffectProofStep.Bind, site: EffectProofCallbackAdaptation,
        tail: FactoryProofContinuation,
    ): LymTerm {
        val factory = callbackFactory(scope, system, error, site)
        return bindCallbackFactory(kernel, scope, result, policy, observation, code, step, factory,
            { inner, created, registry ->
                val shifted = site.map { it.weaken(inner.size - scope.size) }
                val target = shifted.adapter.target
                val local = inner.extend("packet", target.argumentType)
                val sourceHandle = shifted.actualHandle.weaken(1)
                val (source, original) = callbackReceipt(local, sourceHandle)
                val before = baseAt(local)
                val reached = created.registry(local)
                val carried = applyConstant(carryLinkedClosureNormalReceipt, source.levels,
                    source.indices + listOf(before, reached, sourceHandle, original, created.growth(local)))
                val normal = applyConstant(linkedClosureReceiptNormal, source.levels,
                    source.indices + listOf(reached, sourceHandle, carried, shifted.adapter.weaken(1).repack(bound(0))))
                val adapted = LymTerm.Lam("packet", target.argumentType, normal)
                registry.issueCallbackReceipt(inner, created,
                    LymTerm.App(shifted.adapter.worker(universe, system.weaken(inner.size - scope.size),
                        error.weaken(inner.size - scope.size)), shifted.actualHandle), adapted)
            }, tail)
    }

    private fun bindCallbackFactory(
        kernel: LymKernel, scope: CoreContext, result: LymTerm, policy: LymTerm,
        observation: LymTerm, code: EffectProofCode, step: EffectProofStep.Bind,
        factory: CallbackFactoryProof, receipt: ((CoreContext, IssuedCallback, LinkedProofRegistry) -> LymTerm)?,
        tail: FactoryProofContinuation, admitted: EffectProofCallbackCreation? = null,
    ): LymTerm {
        val parameters = factory.indices(result, tableAt(scope), baseAt(scope), policy)
        val rule = when (tail) {
            is FactoryProofContinuation.Ordinary -> linkedNativeClosureFactoryBindConditionWith
            is FactoryProofContinuation.Observing -> linkedNativeClosureFactoryBindConditionObservingAt
        }
        val premises = listOf(factory.selection, factory.capture, step.next, observation)
        val prefix = applyConstant(rule, factory.signature.levels, parameters + premises + tail.stateArguments())
        return resumeCallbackFactory(kernel, scope, code, step, factory, prefix, receipt, tail, admitted)
    }

    private fun resumeCallbackFactory(
        kernel: LymKernel, scope: CoreContext, code: EffectProofCode, step: EffectProofStep.Bind, factory: CallbackFactoryProof,
        prefix: LymTerm, receipt: ((CoreContext, IssuedCallback, LinkedProofRegistry) -> LymTerm)?,
        tail: FactoryProofContinuation, admitted: EffectProofCallbackCreation?,
    ): LymTerm {
        val binders = listOf("callback", "handle", "issuedRegistry", "growth", "selection", "invokes")
        val creationGrowthSlot = scope.size + binders.size
        return factoryContinuation(kernel, scope, prefix, tail.binders(binders)) { inner ->
            val receiptSlot = inner.size.takeIf { receipt != null }
            val created = IssuedCallback(scope.size, receiptSlot, factory.signature, admitted, step.callbackCreation)
            val registry = LinkedProofRegistry(calls, issued + created)
            fun resume(local: CoreContext): LymTerm {
                val continuation = code.resume(step.next, created.wrapped(local), addedBinders = local.size - scope.size)
                return tail.resume(local, continuation, registry, creationGrowthSlot)
            }
            if (receipt == null) return@factoryContinuation resume(inner)
            val signature = created.signature(inner)
            val type = applyConstant(linkedClosureNormalReceipt, signature.levels,
                signature.indices + listOf(created.registry(inner), created.wrapped(inner)))
            LymTerm.Let(type, receipt(inner, created, registry), resume(inner.extend("receipt", type)))
        }
    }

    private fun factoryContinuation(
        kernel: LymKernel, scope: CoreContext, prefix: LymTerm, names: List<String>, prove: (CoreContext) -> LymTerm,
    ): LymTerm {
        val tail = (kernel.whnf(scope, kernel.infer(scope, prefix)) as? LymTerm.Pi)?.domain
            ?: throw CoreKernelException("factory creation law lacks its checked continuation")
        var inner = scope
        var remaining = tail
        val binders = names.map { name ->
            val binder = kernel.whnf(inner, remaining) as? LymTerm.Pi
                ?: throw CoreKernelException("factory creation continuation lacks '$name'")
            inner = inner.extend(name, binder.domain)
            remaining = binder.codomain
            name to binder.domain
        }
        return LymTerm.App(prefix, binders.foldRight(prove(inner)) { (name, type), body -> LymTerm.Lam(name, type, body) })
    }

    fun callbackNormal(scope: CoreContext, site: EffectProofInvocation.Callback): LymTerm {
        val (signature, receipt) = callbackReceipt(scope, site.handle, site.parameter)
        return applyConstant(linkedClosureReceiptNormal, signature.levels,
            signature.indices + listOf(baseAt(scope), site.handle, receipt, site.argument))
    }

    fun admittedCallbackNormalAt(
        scope: CoreContext, site: EffectProofInvocation.Callback, policy: LymTerm, before: LymTerm, growth: LymTerm,
        proveNamed: (LinkedCallReference, LymTerm, LymTerm) -> LymTerm,
    ): LymTerm? {
        val target = site.admittedTarget ?: return null
        val index = issued.indexOfLast { it is IssuedCallback && it.wrapped(scope) == site.handle }
        val created = issued.getOrNull(index) as? IssuedCallback
        val binding = created?.admittedAt(scope)?.takeIf { it.origin.instance == target }
            ?: throw CoreKernelException("callback to '${target.target}' needs the actual local binding with nominal admissions")
        val (reference, law) = calls.registeredLaw(scope, target)
        val namedPacket = LymTerm.App(binding.adapter.unpack, site.argument)
        val worker = LymTerm.App(binding.adapter.worker, binding.capture)
        val signature = created.signature(scope)
        val raw = created.handle(scope)
        val selection = issuedSelection(scope, index, listOf(reference.system, reference.error, reference.table) +
            binding.adapter.signature + listOf(raw, worker))
        val selected = LymTerm.App(LymTerm.App(selection, before), growth)
        val normal = proveNamed(reference, law, namedPacket)
        return applyConstant(selectedClosureNormalConditionAt, signature.levels, signature.indices +
            listOf(policy, worker, site.handle, raw, site.argument, before, created.invokes(scope), selected, normal))
    }

    fun namedNormal(
        scope: CoreContext, system: LymTerm, error: LymTerm, reply: LymTerm, first: LymTerm,
        site: EffectProofInvocation.Named, registered: RegisteredProofCall,
    ): LymTerm {
        if (registered.reference.hasEntryAdmissions) {
            throw CoreKernelException("call to '${registered.callee.name}' needs normal-exit evidence at its actual entry state")
        }
        val law = LymTerm.App(registered.law, registered.argument)
        val premises = callbackPremises(scope, registered.reference, site.actualArguments)
        return if (premises.isEmpty()) advanceNormalFromEntry(scope, system, error, reply, first, law)
        else premises.fold(law, LymTerm::App)
    }

    fun callbackPremises(scope: CoreContext, target: LinkedCallReference, actuals: List<LymTerm>): List<LymTerm> {
        if (target.callbackParameters.isEmpty()) return emptyList()
        val receipts = target.callbackParameters.map { parameter ->
            val actual = actuals.getOrNull(parameter)
                ?: throw CoreKernelException("call to '${target.instance.target}' needs its checked callback argument $parameter")
            callbackReceipt(scope, actual).second
        }
        return listOf(baseAt(scope), growthToCurrentBase(scope, target.system, target.error, target.base)) + receipts
    }

    fun growthToCurrentBase(scope: CoreContext, system: LymTerm, error: LymTerm, from: LymTerm): LymTerm {
        val later = if (from == calls.baseAt(scope)) issued else {
            val index = issued.indexOfLast { it.registry(scope) == from }
            if (index < 0) throw CoreKernelException("registry growth needs an actual earlier selection")
            issued.drop(index + 1)
        }
        val indices = linkedNormalRegistryIndices(system, error, tableAt(scope), universe)
        val initialGrowth = applyConstant(sameNormalRegistry, rank, indices + from)
        return advance(scope, from, later, initialGrowth) { before, after, next, prior ->
            applyConstant(concatenateNormalRegistryGrowth, rank,
                indices + listOf(from, before, after, prior, next))
        }
    }

    fun growthAt(
        scope: CoreContext, system: LymTerm, error: LymTerm, registry: LymTerm, currentGrowth: LymTerm,
        from: LymTerm = calls.baseAt(scope),
    ): LymTerm {
        val base = baseAt(scope)
        if (from == base) return currentGrowth
        return applyConstant(concatenateNormalRegistryGrowth, rank,
            linkedNormalRegistryIndices(system, error, tableAt(scope), universe) +
                listOf(from, base, registry, growthToCurrentBase(scope, system, error, from), currentGrowth))
    }

    fun callbackReceiptAfterGrowth(
        scope: CoreContext, handle: LymTerm, registry: LymTerm, growth: LymTerm,
    ): LymTerm {
        val (signature, there) = callbackReceipt(scope, handle)
        return applyConstant(carryLinkedClosureNormalReceipt, signature.levels,
            signature.indices + listOf(baseAt(scope), registry, handle, there, growth))
    }

    private fun callbackReceipt(
        scope: CoreContext, handle: LymTerm, parameter: Int? = null,
    ): Pair<LinkedCallbackReceiptSignature, LymTerm> {
        fun carry(
            signature: LinkedCallbackReceiptSignature, earlier: LymTerm, later: List<LinkedRegistryStep>, proof: LymTerm,
        ): Pair<LinkedCallbackReceiptSignature, LymTerm> =
            signature to advance(scope, earlier, later, proof) { before, after, growth, prior ->
                applyConstant(carryLinkedClosureNormalReceipt, signature.levels,
                    signature.indices + listOf(before, after, handle, prior, growth))
            }
        if (handle is LymTerm.App) {
            val (callee, arguments) = handle.constantApplication() ?: throw CoreKernelException("unregistered callback expression")
            calls.callbackViews[callee.name]?.let { position ->
                val source = arguments[position]
                val (signature, normal) = callbackReceipt(scope, source)
                val same = applyConstant(purePostconditionName(callee.name), callee.levels, arguments)
                val proof = applyConstant(linkedNonthrowingIdentityReceipt, signature.levels, signature.indices +
                    listOf(baseAt(scope), source, handle, normal, same))
                return signature.nonthrowingView() to proof
            }
        }
        calls.parameterCallback(scope, handle, parameter)?.let { (indices, receipt) ->
            return carry(indices, calls.baseAt(scope), issued, receipt)
        }
        val index = issued.indexOfLast { step -> when (step) {
            is IssuedCallback -> step.wrapped(scope) == handle
            is ReceivedCallback -> step.handle(scope) == handle
            is IssuedMethod -> false
        } }
        val step = issued.getOrNull(index) ?: throw CoreKernelException("callback needs a checked receipt for its actual handle")
        val (signature, proof) = when (step) {
            is IssuedCallback -> step.signature(scope) to (step.receiptSlot?.let(scope::termAt)
                ?: throw CoreKernelException("callback needs a checked #nothrow contract"))
            is ReceivedCallback -> step.signature(scope) to step.receipt(scope)
            is IssuedMethod -> error("a method has no callback receipt")
        }
        return carry(signature, step.registry(scope), issued.drop(index + 1), proof)
    }

    private fun issueNamedCallbackReceipt(scope: CoreContext, site: EffectProofCallbackCreation, created: IssuedCallback): LymTerm {
        return issueCallbackReceipt(scope, created, LymTerm.App(site.adapter.worker, site.capture), callbackWorkerNormal(scope, site))
    }

    fun callbackWorkerReturnsClosure(scope: CoreContext, site: EffectProofCallbackCreation): LymTerm {
        val target = calls.registeredLaw(scope, site.origin.instance).first
        return applyCapturedLaw(scope, site, target, calls.returnedClosureLaw(scope, site.origin.instance))
    }

    fun callbackWorkerNormal(scope: CoreContext, site: EffectProofCallbackCreation): LymTerm {
        val (target, law) = calls.registeredLaw(scope, site.origin.instance)
        if (target.callbackParameters.isNotEmpty()) return applyCapturedLaw(scope, site, target, law)
        val argumentScope = scope.extend("argument", target.argumentType)
        val under = target.weaken(1)
        val argument = bound(0)
        val reply = LymTerm.App(under.resultFamily, argument)
        val child = advanceNormalFromEntry(argumentScope, under.system, under.error, reply, under.invoke(argument),
            LymTerm.App(law.weaken(1), argument))
        return applyCapturedLaw(scope, site, target, LymTerm.Lam(target.argumentType, child))
    }

    private fun applyCapturedLaw(
        scope: CoreContext, site: EffectProofCallbackCreation, target: LinkedCallReference, law: LymTerm,
    ): LymTerm {
        val packet = LymTerm.App(site.adapter.unpack.weaken(1), bound(0))
        val premises = callbackPremises(scope, target, site.capturedArguments)
        val applied = premises.fold(LymTerm.App(law.weaken(1), packet) as LymTerm) { term, premise ->
            LymTerm.App(term, premise.weaken(1))
        }
        return LymTerm.Lam(site.adapter.signature.first(), applied)
    }

    private fun issueCallbackReceipt(scope: CoreContext, created: IssuedCallback, worker: LymTerm, normal: LymTerm): LymTerm {
        val signature = created.signature(scope)
        return applyConstant(selectedClosureNormalReceipt, signature.levels, signature.indices +
            listOf(created.registry(scope), worker, created.wrapped(scope), created.handle(scope),
                created.invokes(scope), created.selection(scope), normal))
    }

    fun invocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofInvocation.Bound,
        guarantee: FactoryWorkerGuarantee? = null,
    ): LinkedMethodInvocation = selectedInvocation(scope, system, error, site) { guarantee }
        ?: throw CoreKernelException("call to '${site.origin.target}' needs a checked guarantee for the selected method worker")

    fun normalInvocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofInvocation.Bound,
    ): LinkedMethodInvocation? = selectedInvocation(scope, system, error, site) { FactoryWorkerGuarantee.NORMAL }

    fun completionInvocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofInvocation.Bound,
    ): LinkedMethodInvocation? {
        val guarantee = FactoryWorkerGuarantee.COMPLETION
        if (!calls.factory(site.origin.target).hasWorkerLaw(guarantee)) return null
        return selectedInvocation(scope, system, error, site) { guarantee }
    }

    fun valuePostInvocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofInvocation.Bound,
    ): LinkedMethodInvocation? {
        val guarantee = FactoryWorkerGuarantee.VALUE_POSTS
        if (!calls.factory(site.origin.target).hasWorkerLaw(guarantee)) return null
        return selectedInvocation(scope, system, error, site) { guarantee }
    }

    fun hasVirtualWorkerNormal(slot: EffectProofVirtualSlot): Boolean =
        calls.factory(slot.target).hasWorkerLaw(FactoryWorkerGuarantee.NORMAL)

    fun virtualWorker(
        scope: CoreContext, system: LymTerm, error: LymTerm, slot: LName, handle: LymTerm, argument: LymTerm,
        guarantee: FactoryWorkerGuarantee,
    ): LinkedVirtualInvocation {
        val index = issued.indexOfLast { it is IssuedMethod && it.handle(scope) == handle }
        val created = issued.getOrNull(index) as? IssuedMethod
            ?: throw CoreKernelException("virtual slot '$slot' needs evidence for the actual selected method handle")
        val factory = calls.factory(created.target)
        if (factory.method.allocationSlot != slot) throw CoreKernelException("selected method handle belongs to a different virtual slot")
        val law = factory.workerLaw(scope, guarantee) ?: throw CoreKernelException(
            "virtual slot '$slot' needs a checked worker guarantee from '${created.target}'")
        val capture = created.capture.weaken(scope.size - created.scopeDepth)
        val worker = LymTerm.App(factory.adapter(scope, system, error), capture)
        val resultFamily = factory.method.factoryResultFamily(capture, factory.accessor)
        val result = resultFamily.applyKnownLambdas(listOf(argument))
        val parameters = listOf(system, error, tableAt(scope))
        val signature = listOf(resultFamily.domain, resultFamily, handle, worker)
        val selected = issuedSelection(scope, index, parameters + signature)
        return LinkedVirtualInvocation(created.target, result, LymTerm.App(worker, argument),
            parameters + baseAt(scope) + signature + argument, selected, LymTerm.App(LymTerm.App(law, capture), argument)) {
            val inputs = factory.method.sourceArgumentsFromCapture(capture, argument, factory.accessor)
            factory.method.signature.arguments.decodeOperands(inputs).values
        }
    }

    fun virtualWorkerNormal(
        scope: CoreContext, system: LymTerm, error: LymTerm, slot: LName, handle: LymTerm, argument: LymTerm,
    ): LymTerm {
        val call = virtualWorker(scope, system, error, slot, handle, argument, FactoryWorkerGuarantee.NORMAL)
        val child = advanceNormalFromEntry(scope, system, error, call.result, call.program, call.law)
        return applyConstant(linkedWorkerInvokeNormal, rank,
            call.invokeArguments + listOf(call.selection, child))
    }

    fun fieldPostInvocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofInvocation.Bound,
    ): LinkedMethodInvocation = selectedInvocation(scope, system, error, site, FactoryPremise::firstFieldPost)
        ?: throw CoreKernelException("call to '${site.origin.target}' needs a checked #ensures for the selected method worker")

    private fun selectedInvocation(
        scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofInvocation.Bound,
        requestedGuarantee: (FactoryPremise) -> FactoryWorkerGuarantee?,
    ): LinkedMethodInvocation? {
        val factory = calls.factory(site.origin.target)
        val guarantee = requestedGuarantee(factory)
        if (factory.usesAbstractAdapter && (guarantee == null || !factory.hasWorkerLaw(guarantee))) return null
        val index = issued.indexOfLast { it is IssuedMethod && it.origin === site.origin && it.handle(scope) == site.handle }
        if (index < 0) throw CoreKernelException("bound invocation has no selection for its actual handle")
        val method = factory.method
        val receiver = site.receiver
        val worker = LymTerm.App(factory.adapter(scope, system, error), receiver)
        val table = tableAt(scope)
        val base = baseAt(scope)
        val signature = listOf(site.argumentType, site.resultFamily, site.handle, worker)
        val selected = issuedSelection(scope, index, listOf(system, error, table) + signature)
        val source = site.sourceArguments
        return LinkedMethodInvocation(checkNotNull(factory.callee), method.signature.instance, source, site.dataArguments, worker,
            listOf(system, error, table, base) + signature + site.argument,
            selected, method.workerArguments(system, error, source), guarantee) { law ->
            factory.workerLaw(scope, law)?.let { LymTerm.App(LymTerm.App(it, receiver), site.argument) }
        }
    }

    private fun issuedSelection(scope: CoreContext, index: Int, signature: List<LymTerm>): LymTerm {
        val created = issued[index] as IssuedWorker
        return advance(scope, created.registry(scope), issued.drop(index + 1), created.selection(scope)) { before, after, growth, law ->
            applyConstant(selectedWorkerAfterGrowth, rank, signature + listOf(before, after, law, growth))
        }
    }

    private fun advance(
        scope: CoreContext, start: LymTerm, later: List<LinkedRegistryStep>, proof: LymTerm,
        lawAfter: (LymTerm, LymTerm, LymTerm, LymTerm) -> LymTerm,
    ): LymTerm {
        var base = start
        var law = proof
        for (next in later) {
            val newBase = next.registry(scope)
            law = lawAfter(base, newBase, next.growth(scope), law)
            base = newBase
        }
        return law
    }
}

internal class LinkedVirtualInvocation(
    val target: LName, val result: LymTerm, val program: LymTerm, val invokeArguments: List<LymTerm>,
    val selection: LymTerm, val law: LymTerm, val dataArguments: () -> List<LymTerm>,
)

internal class FactoryPremise(
    val method: EffectBoundMethod, val callee: EffectCallBinding?, val factorySlot: Int, val lawSlot: Int,
    val accessor: (LName) -> LName, private val adapterSlot: Int?, private val guarantees: Map<FactoryWorkerGuarantee, Int>,
    private val creationCompletionSlot: Int?,
) {
    val usesAbstractAdapter: Boolean get() = adapterSlot != null
    val firstFieldPost: FactoryWorkerGuarantee.FieldPost?
        get() = guarantees.keys.firstNotNullOfOrNull { it as? FactoryWorkerGuarantee.FieldPost }

    fun hasWorkerLaw(guarantee: FactoryWorkerGuarantee): Boolean = guarantee in guarantees

    fun workerLaw(scope: CoreContext, guarantee: FactoryWorkerGuarantee): LymTerm? = guarantees[guarantee]?.let(scope::termAt)

    fun creationArguments(scope: CoreContext, system: LymTerm, error: LymTerm, site: EffectProofMethodCreation): List<LymTerm> {
        if (site.ticket != scope.termAt(factorySlot)) throw CoreKernelException("creation changes its factory premise")
        return method.factoryParameters(system, error, accessor).drop(2) +
            listOf(site.ticket, adapter(scope, system, error), scope.termAt(lawSlot), site.capture)
    }

    fun creationCompletion(scope: CoreContext, capture: LymTerm): LymTerm {
        val slot = creationCompletionSlot ?: throw CoreKernelException("method creation needs checked factory completion")
        return LymTerm.App(scope.termAt(slot), capture)
    }

    fun adapter(scope: CoreContext, system: LymTerm, error: LymTerm): LymTerm =
        adapterSlot?.let(scope::termAt) ?: method.capturedWorker(system, error, accessor)
}

internal sealed interface LinkedRegistryStep {
    fun registry(scope: CoreContext): LymTerm
    fun growth(scope: CoreContext): LymTerm
}

/** Evidence supplied by the actual entry or normal return, in its original binder scope. */
private class ReceivedCallback(
    private val depth: Int, private val signature: LinkedCallbackReceiptSignature, private val handle: LymTerm,
    private val registry: LymTerm, private val growth: LymTerm, private val receipt: LymTerm, val layers: Int,
    values: ((LName) -> LName)?,
) : LinkedRegistryStep {
    private val contract = ReturnedClosureContract(signature, layers, values = values)
    fun signature(scope: CoreContext) = signature.weaken(scope.size - depth)
    fun handle(scope: CoreContext) = handle.weaken(scope.size - depth)
    override fun registry(scope: CoreContext) = registry.weaken(scope.size - depth)
    override fun growth(scope: CoreContext) = growth.weaken(scope.size - depth)
    fun fullReceipt(scope: CoreContext) = receipt.weaken(scope.size - depth)
    fun receipt(scope: CoreContext) = contract.normal(registry, handle, receipt).weaken(scope.size - depth)
    fun post(scope: CoreContext) = contract.post(registry, handle, receipt).weaken(scope.size - depth)
}

internal sealed class IssuedWorker(private val handleSlot: Int) : LinkedRegistryStep {
    fun handle(scope: CoreContext): LymTerm = scope.termAt(handleSlot)
    override fun registry(scope: CoreContext): LymTerm = scope.termAt(handleSlot + 1)
    override fun growth(scope: CoreContext): LymTerm = scope.termAt(handleSlot + 2)
    fun selection(scope: CoreContext): LymTerm = scope.termAt(handleSlot + 3)
}

private class IssuedMethod(
    val target: LName, val origin: SirEffectTerminator.BindMethod?, val capture: LymTerm, val scopeDepth: Int,
) : IssuedWorker(scopeDepth)

private class CallbackFactoryProof(
    val signature: LinkedCallbackReceiptSignature, val operands: List<LymTerm>, val worker: LymTerm, val ticket: LymTerm,
    val selection: LymTerm, val capture: LymTerm,
) {
    fun indices(result: LymTerm, table: LymTerm, base: LymTerm, policy: LymTerm? = null): List<LymTerm> {
        val (system, error, carrier, argument, returns) = signature.indices
        return listOf(system, error, carrier, result, table, base) + listOfNotNull(policy) +
            listOf(operands[2], argument, returns, operands[4], operands[5], ticket, worker)
    }
}

private class IssuedCallback(
    private val scopeDepth: Int, val receiptSlot: Int?, private val signature: LinkedCallbackReceiptSignature,
    private val admitted: EffectProofCallbackCreation?, private val creation: EffectProofCallbackCreation?,
) : IssuedWorker(scopeDepth + 1) {
    val target get() = creation?.origin?.instance
    fun creationAt(scope: CoreContext) = creation?.map { it.weaken(scope.size - scopeDepth) }
    fun signature(scope: CoreContext): LinkedCallbackReceiptSignature = signature.weaken(scope.size - scopeDepth)
    fun wrapped(scope: CoreContext): LymTerm = scope.termAt(scopeDepth)
    fun invokes(scope: CoreContext): LymTerm = scope.termAt(scopeDepth + 5)
    fun admittedAt(scope: CoreContext): EffectProofCallbackCreation? = admitted?.map { it.weaken(scope.size - scopeDepth) }
}

internal class SelectedCallback(
    val call: EffectProofInvocation.Named, private val signature: LinkedCallbackReceiptSignature, private val operands: List<LymTerm>,
) {
    fun lift(theorem: LName, arguments: List<LymTerm>): LymTerm =
        applyConstant(theorem, signature.levels, signature.indices + operands + arguments)
}

internal class LinkedMethodInvocation(
    val callee: EffectCallBinding, val instance: EffectCallInstance, val sourceArguments: List<LymTerm>, val dataArguments: List<LymTerm>,
    val worker: LymTerm, val invokeArguments: List<LymTerm>,
    val selection: LymTerm, val workerArguments: List<LymTerm>,
    private val requested: FactoryWorkerGuarantee?,
    private val workerLaw: (FactoryWorkerGuarantee) -> LymTerm?,
) {
    val lawAtEntry: LymTerm? get() = requested?.let(workerLaw)

    val normalAtEntry: LymTerm? get() = workerLaw(FactoryWorkerGuarantee.NORMAL)

    fun fieldPostAtEntry(ordinal: Int): LymTerm? = workerLaw(FactoryWorkerGuarantee.FieldPost(ordinal))
}

internal fun CoreContext.termAt(slot: Int): LymTerm = bound(size - 1 - slot)
