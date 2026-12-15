package lymc.installation

import java.util.Collections
import java.util.IdentityHashMap
import lymc.core.LName
import lymc.core.LymTerm
import lymc.sir.AdaptedEffectCallback
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallInstance
import lymc.sir.RegisteredEffectCallback
import lymc.sir.SirEffectTerminator
import lymc.sir.VirtualEffectCall

/** Closed operands can be shared across paths. Open operands must refer to the same worker context. */
internal fun CheckedEffectValueType.sameOperand(other: CheckedEffectValueType): Boolean =
    type == other.type && (type.maxLooseBVarIndex < 0 || context == other.context)

/** A request carries its complete checked layout. Its operands and normal edge live on the SIR site. */
internal sealed class CheckedHeapRequest(val receiver: CheckedEffectValueType) {
    class Allocation(instance: CheckedEffectValueType) : CheckedHeapRequest(instance)
    class Field(receiver: CheckedEffectValueType) : CheckedHeapRequest(receiver)
    class ArraySlot(receiver: CheckedEffectValueType, val index: CheckedEffectValueType) : CheckedHeapRequest(receiver)
    class IndexedSlot(receiver: CheckedEffectValueType, val index: CheckedEffectValueType) : CheckedHeapRequest(receiver)
    /** Both allocation and snapshot use the backing array, without projecting an index. */
    class IndexedStorage(receiver: CheckedEffectValueType, val contents: CheckedEffectValueType) : CheckedHeapRequest(receiver)

    fun sameLayout(other: CheckedHeapRequest): Boolean = receiver.sameOperand(other.receiver) && when (this) {
        is Allocation -> other is Allocation
        is Field -> other is Field
        is ArraySlot -> other is ArraySlot && index.sameOperand(other.index)
        is IndexedSlot -> other is IndexedSlot && index.sameOperand(other.index)
        is IndexedStorage -> other is IndexedStorage && contents.sameOperand(other.contents)
    }
}

internal sealed interface CheckedMethodBinding {
    data object Direct : CheckedMethodBinding
    class Virtual(val call: VirtualEffectCall) : CheckedMethodBinding
}

internal sealed interface CheckedInvocationSite

internal data class CheckedEffectInvocationSite(
    val binding: SirEffectTerminator.BindMethod?,
    val escapingType: LymTerm.Const?,
    val typeArguments: Map<Int, LymTerm> = emptyMap(),
    val instantiatedArguments: List<CheckedEffectValueType> = emptyList(),
    val instantiatedResult: CheckedEffectValueType? = null,
    val callbackArguments: Map<Int, CheckedCallbackSource> = emptyMap(),
    val nominalParameterOrigins: Map<Int, Int> = emptyMap(),
    val fieldCallbacks: Set<CheckedCallbackSource> = emptySet(),
) : CheckedInvocationSite

internal data class CheckedVirtualInvocationSite(
    val call: VirtualEffectCall,
    val binding: SirEffectTerminator.BindMethod?,
    val nominalAdmission: CheckedNominalAdmission?,
) : CheckedInvocationSite

/** One dispatch decision per invocation, including calls through a previously bound handle. */
internal class CheckedEffectCalls private constructor(
    val boundSignatures: Map<LName, EffectBoundMethod>,
    val bindings: Map<SirEffectTerminator.BindMethod, CheckedMethodBinding>,
    val invocations: Map<SirEffectTerminator.Invocation, CheckedInvocationSite>,
    val callbackBindings: Map<EffectCallInstance, RegisteredEffectCallback>,
    val callbackAdapters: Map<Int, AdaptedEffectCallback>,
    val callbackSites: Set<SirEffectTerminator.BindFunction>,
    val callbackInvocations: Map<SirEffectTerminator.InvokeCallback, CheckedCallbackInvocation>,
) {
    val hasVirtualCalls = invocations.values.any { it is CheckedVirtualInvocationSite }
    val hasVirtualBindings = bindings.values.any { it is CheckedMethodBinding.Virtual }
    val directSites get() = invocations.asSequence().filter { it.value is CheckedEffectInvocationSite }.map { it.key }
    val virtualCalls get() = invocations.values.asSequence().filterIsInstance<CheckedVirtualInvocationSite>()

    fun direct(site: SirEffectTerminator.Invocation) = invocations[site] as? CheckedEffectInvocationSite
    fun virtual(site: SirEffectTerminator.Invocation) = invocations[site] as? CheckedVirtualInvocationSite

    class Builder(private val reject: (String) -> Nothing) {
        private val bindings = IdentityHashMap<SirEffectTerminator.BindMethod, CheckedMethodBinding>()
        private val invocations = linkedMapOf<SirEffectTerminator.Invocation, CheckedInvocationSite>()
        private val callbackSites = mutableSetOf<SirEffectTerminator.BindFunction>()
        private val callbackInvocations = linkedMapOf<SirEffectTerminator.InvokeCallback, CheckedCallbackInvocation>()

        fun bind(site: SirEffectTerminator.BindMethod, virtual: VirtualEffectCall?) {
            val binding = if (virtual == null) CheckedMethodBinding.Direct else CheckedMethodBinding.Virtual(virtual)
            if (bindings.putIfAbsent(site, binding) != null) {
                reject(if (virtual == null) "reused method binding site" else "reused virtual binding site")
            }
        }

        fun bind(site: SirEffectTerminator.BindFunction) {
            if (!callbackSites.add(site)) reject("reused callback binding site")
        }

        fun record(site: SirEffectTerminator.InvokeCallback, call: CheckedCallbackInvocation) {
            if (callbackInvocations.putIfAbsent(site, call) != null) reject("reused callback invocation site")
        }

        fun record(site: SirEffectTerminator.Invocation, call: CheckedVirtualInvocationSite) {
            val previous = invocations.putIfAbsent(site, call) ?: return
            if (previous !is CheckedVirtualInvocationSite || previous.binding !== call.binding || previous.call !== call.call) {
                reject("reused virtual call changes its installed slot or binding")
            }
            if (previous.nominalAdmission != call.nominalAdmission) {
                invocations[site] = previous.copy(nominalAdmission = null)
            }
        }

        fun record(site: SirEffectTerminator.Invocation, call: CheckedEffectInvocationSite) {
            val previous = invocations.putIfAbsent(site, call) ?: return
            if (previous !is CheckedEffectInvocationSite || previous.binding !== call.binding ||
                previous.escapingType != call.escapingType || previous.callbackArguments != call.callbackArguments ||
                previous.fieldCallbacks != call.fieldCallbacks) {
                reject("reused call changes its installed binding or exception edge")
            }
            if (previous.typeArguments != call.typeArguments || previous.instantiatedArguments.size != call.instantiatedArguments.size ||
                call.instantiatedArguments.indices.any { !previous.instantiatedArguments[it].sameOperand(call.instantiatedArguments[it]) }) {
                reject("reused call changes its checked instantiated argument types")
            }
            if (call.instantiatedResult?.let { previous.instantiatedResult?.sameOperand(it) != true } ?: (previous.instantiatedResult != null)) {
                reject("reused call changes its checked instantiated result type")
            }
            // Only a parameter origin present on every incoming path can discharge a receiver obligation.
            if (previous.nominalParameterOrigins != call.nominalParameterOrigins) {
                invocations[site] = previous.copy(nominalParameterOrigins = previous.nominalParameterOrigins.filter { (position, origin) ->
                    call.nominalParameterOrigins[position] == origin
                })
            }
        }

        fun finish(
            methods: Map<LName, EffectBoundMethod>, callbacks: Map<EffectCallInstance, RegisteredEffectCallback>,
            adapters: Map<Int, AdaptedEffectCallback>,
        ) = CheckedEffectCalls(Collections.unmodifiableMap(methods), Collections.unmodifiableMap(bindings),
            Collections.unmodifiableMap(invocations), Collections.unmodifiableMap(callbacks),
            Collections.unmodifiableMap(adapters), Collections.unmodifiableSet(callbackSites), Collections.unmodifiableMap(callbackInvocations))
    }
}

/** The listed cases have no runtime arm because their contradiction has been checked. */
internal class CheckedMatchOccurrence(val subject: CheckedEffectValueType, val excluded: List<LName>)

/** Checked value occurrences retained by the installed worker, without its proof construction state. */
internal class CheckedEffectValues(
    val pureCalls: Map<SirEffectTerminator, CheckedCallSite>,
    val callbackViews: Map<LName, Int>,
    val applications: Map<SirEffectTerminator.Evaluate, List<CheckedEffectApplication>>,
    val decisions: Map<SirEffectTerminator.Selection, CheckedEffectDecision>,
    val openReplies: Map<SirEffectTerminator, List<CheckedEffectValueType>>,
    val openFinalizerReplies: Map<SirEffectTerminator.Cleanup, List<CheckedEffectValueType>>,
    val openStates: Map<SirEffectTerminator, List<List<CheckedEffectValueType>>>,
    val matches: Map<SirEffectTerminator.Match, List<CheckedMatchOccurrence>>,
    val constructions: Map<EffectConstructionSite, List<CheckedEffectValueType>>,
    val projections: Map<SirEffectTerminator.Evaluate, List<CheckedEffectValueType>>,
    val stableFields: Map<SirEffectTerminator.Evaluate, CheckedEffectStableFieldRead>,
    val nominalUpcasts: Map<SirEffectTerminator.Evaluate, CheckedNominalUpcast>,
    val lambdas: Map<SirEffectTerminator.Evaluate, List<CheckedPureExpression>>,
    val erasedObservations: Set<SirEffectTerminator.Evaluate>,
)
