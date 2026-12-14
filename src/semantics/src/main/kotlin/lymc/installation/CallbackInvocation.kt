package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.sir.EffectCallPacketArguments

/**
 * One conditional law for an actual function parameter. The surrounding
 * arguments stay fixed. Only the data and evidence of this call are quantified.
 * Exit, termination and footprint proofs use the same packet and handle.
 */
internal class CallbackInvocation(
    scope: CoreContext, workers: CheckedLinkedWorkers, private val parameter: Int,
) {
    private val first = workers.body.context.size - workers.body.arguments.workerDomains.size
    private val handle = first + parameter
    private val typeSlots = workers.body.typeSlots
    private val slot = scope.size
    private val shape = checkNotNull(workers.body.arguments.callbackShapeAt(parameter,
        (first until handle).map(scope::termAt), typeSlots.map(scope::termAt)))
    private val domains = shape.parameterTypes + shape.requirements.map { it.proposition }
    val entered = domains.fold(scope) { at, domain -> at.extend(null, domain) }
    val system = workers.systemAt(entered)
    val error = workers.errorAt(entered)
    val decoded = arguments(entered, domains.indices.reversed().map(::bound))
    val program: LymTerm
    val reply: LymTerm

    init {
        val opened = shape.weaken(domains.size)
        val packet = opened.pack(decoded.workerOperands.drop(parameter))
        reply = opened.resultAt(packet)
        program = opened.invoke(workers.body.workUniverse, system, error, entered.termAt(handle), packet)
    }

    private fun arguments(context: CoreContext, supplied: List<LymTerm>): EffectCallPacketArguments {
        val count = parameter + shape.parameterTypes.size
        return EffectCallPacketArguments(typeSlots.map(context::termAt),
            (first until handle).map(context::termAt) + supplied, 0, count, count)
    }

    fun quantify(statement: LymTerm): LymTerm = domains.foldRight(statement, LymTerm::Pi)

    fun actual(scope: CoreContext, site: EffectProofInvocation.Callback, accessor: (LName) -> LName): EffectCallPacketArguments {
        if (site.parameter != parameter || site.handle != scope.termAt(handle)) {
            throw CoreKernelException("callback contract needs the actual parameter handle")
        }
        val values = site.actualArguments
        val supplied = if (shape.requirements.isEmpty()) values else
            values + shape.weaken(scope.size - slot).unpack(site.argument, accessor).drop(values.size)
        return arguments(scope, supplied)
    }

    fun apply(scope: CoreContext, actual: EffectCallPacketArguments): LymTerm =
        actual.workerOperands.drop(parameter).fold(scope.termAt(slot), LymTerm::App)
}
