package lymc.installation

import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

/** Use the same checked entry premises for a named worker and its factory adapter. */
internal class LinkedMeasuredFieldInvocation(
    kernel: LymKernel, private val outer: CoreContext, source: LinkedCallReference,
    admission: CheckedFieldCallbackAdmission, accessor: (LName) -> LName,
) {
    private val packetScope = outer.extend("argument", source.argumentType)
    private val underPacket = source.weaken(1)
    private val selectedScope = packetScope.extend("issued", linkedNormalRegistryType(underPacket.system, underPacket.error,
        underPacket.table, source.universe))
    private val underRegistry = source.weaken(2)
    private val prepared = selectedScope.extend("issuedGrowth", linkedNormalRegistryGrowth(underRegistry.system, underRegistry.error,
        underRegistry.table, underRegistry.base, bound(0), source.universe))
    private val underSelection = source.weaken(3)
    private val values = underSelection.arguments.decode(bound(2), accessor).values
    val field = listOf(admission).at(kernel, prepared, values, underSelection.system, underSelection.error,
        underSelection.table, underSelection.universe).single()
    private val worker = MeasuredFieldNormalScope(kernel, prepared, underSelection.system, underSelection.error, underSelection.table,
        bound(1), values.last(), field, source.universe, accessor)

    val context: CoreContext get() = worker.context
    val call = source.weaken(context.size - outer.size)
    val packet: LymTerm get() = bound(worker.added + 2)
    val issued: LymTerm get() = bound(worker.added + 1)
    val issuedGrowth: LymTerm get() = bound(worker.added)
    val entry: MeasuredFieldNormalEntry get() = worker.entry

    fun type(): LymTerm = close(worker.conclusion(LymTerm.App(call.resultFamily, packet), call.invoke(packet)), LymTerm::Pi)

    fun proof(term: LymTerm): LymTerm = close(term, LymTerm::Lam)

    private fun close(term: LymTerm, binder: (String?, LymTerm, LymTerm) -> LymTerm): LymTerm =
        (0 until context.size - outer.size).fold(term) { body, index ->
            val parameter = checkNotNull(context.lookup(index))
            binder(parameter.nameHint, parameter.type, body)
        }
}

/** Specialize the completed-body law at the actual arguments of a registered callback worker. */
internal class LinkedMeasuredFieldCompletionInvocation(
    kernel: LymKernel, private val outer: CoreContext, source: LinkedCallReference,
    checked: CheckedMeasuredFieldCompletion, accessor: (LName) -> LName,
) {
    private val packetScope = outer.extend("argument", source.argumentType)
    private val underPacket = source.weaken(1)
    private val selectedScope = packetScope.extend("issued", linkedNormalRegistryType(underPacket.system, underPacket.error,
        underPacket.table, source.universe))
    private val underRegistry = source.weaken(2)
    private val prepared = selectedScope.extend("issuedGrowth", linkedNormalRegistryGrowth(underRegistry.system, underRegistry.error,
        underRegistry.table, underRegistry.base, bound(0), source.universe))
    private val underSelection = source.weaken(3)
    private val arguments = underSelection.arguments.decode(bound(2), accessor)
    private val field = listOf(checked.field).at(kernel, prepared, arguments.values, underSelection.system, underSelection.error,
        underSelection.table, underSelection.universe).single()
    val entry = MeasuredFieldCompletionScope(kernel, prepared, underSelection.system, underSelection.error, underSelection.table,
        bound(1), arguments.values.last(), field, checked.modelAt(underSelection.instance, arguments), accessor)

    val context: CoreContext get() = entry.context
    val call = source.weaken(context.size - outer.size)
    val packet: LymTerm get() = context.termAt(outer.size)
    val issued: LymTerm get() = context.termAt(outer.size + 1)
    val issuedGrowth: LymTerm get() = context.termAt(outer.size + 2)

    fun type(): LymTerm = close(linkedCheckedCompletion(call, LymTerm.App(call.resultFamily, packet),
        call.invoke(packet), entry.before, entry.post), LymTerm::Pi)

    fun proof(term: LymTerm): LymTerm = close(term, LymTerm::Lam)

    private fun close(term: LymTerm, binder: (String?, LymTerm, LymTerm) -> LymTerm): LymTerm =
        (0 until context.size - outer.size).fold(term) { body, index ->
            val parameter = checkNotNull(context.lookup(index))
            binder(parameter.nameHint, parameter.type, body)
        }
}
