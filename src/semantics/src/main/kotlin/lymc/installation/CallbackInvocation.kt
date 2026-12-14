package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.sir.EffectCallPacketArguments
import lymc.sir.SirAccessPath
import lymc.sir.SirDeclaredAccess

/** Callback paths are encoded in the closure type, including selector
 * names as text. Track them as real dependencies of the public interface. */
internal fun CheckedEffectInterface.callbackPaths(): List<SirAccessPath> =
    arguments.callbackParameters.flatMap { (position, shape) ->
        val access = shape.bounds?.access((0 until position).reversed().map(::bound))
        access?.reads.orEmpty() + access?.modifies.orEmpty()
    }

internal fun CheckedEffectInterface.callbackAccessPolicies(
    resolve: (List<LymTerm>, SirDeclaredAccess) -> CheckedAccessPolicy,
): Map<Int, CheckedAccessPolicy> = buildMap {
    for ((parameter, shape) in arguments.callbackParameters.toSortedMap()) {
        val contract = shape.bounds?.access((0 until parameter).reversed().map(::bound)) ?: continue
        if (contract.reads == null && contract.modifies == null) continue
        put(parameter, resolve(arguments.parameterTypes.take(parameter) + shape.parameterTypes, contract))
    }
}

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
    private val domains = shape.callArguments().workerDomains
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
            (first until handle).map(context::termAt) + supplied, 0, count, count + shape.entryObservations.size)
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

    fun matches(scope: CoreContext, value: LymTerm) = value == scope.termAt(handle)

    fun applyTo(scope: CoreContext, operands: List<LymTerm>): LymTerm =
        operands.fold(scope.termAt(slot), LymTerm::App)

    fun apply(scope: CoreContext, actual: EffectCallPacketArguments): LymTerm =
        applyTo(scope, actual.workerOperands.drop(parameter))
}

/** The address predicates in a callback receipt and in a caller's frame
 * argument must describe precisely the same invocation, including captures. */
internal class CallbackAccess(
    scope: CoreContext, workers: CheckedLinkedWorkers, calls: LinkedWorkerCalls, parameter: Int,
    val policy: CheckedAccessPolicy,
) {
    val invocation = CallbackInvocation(scope, workers, parameter)
    val law: LymTerm

    init {
        val at = invocation.entered
        val signature = listOf(invocation.system, invocation.error, invocation.reply, calls.tableAt(at), calls.baseAt(at))
        val types = invocation.decoded.generics
        val data = invocation.decoded.values
        val boundary = policy.boundary
        law = invocation.quantify(boundary.invocationLaw(workers.body.workUniverse, signature, invocation.program,
            data, types))
    }
}
