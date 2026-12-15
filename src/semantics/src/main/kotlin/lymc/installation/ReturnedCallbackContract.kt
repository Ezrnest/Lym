package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectCallbackType
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapReceiver

/** The signature is opened first at the factory call and again at each
 * invocation. Heap cells and entry proofs belong only to the latter. */
internal class ReturnedInvocation(
    val declaration: EffectCallbackType.Shape, private val generics: List<LymTerm>, private val prefix: List<LymTerm>,
    val positions: Map<SirHeapReceiver.Parameter, CheckedNominalClass>,
) {
    val prefixSize get() = prefix.size
    val proof get() = if (declaration.bounds?.terminating == true) RunProof.Completion else RunProof.Exit
    val shape by lazy(LazyThreadSafetyMode.NONE) {
        checkNotNull(EffectCallbackType.shape(declaration.handleType().instantiateArguments(generics + prefix)))
    }

    fun map(transform: (LymTerm) -> LymTerm) = ReturnedInvocation(declaration, generics.map(transform), prefix.map(transform), positions)

    fun decode(packet: LymTerm, accessor: (LName) -> LName): EffectCallPacketArguments {
        val count = prefix.size + declaration.parameterTypes.size
        return EffectCallPacketArguments(generics, prefix + shape.unpack(packet, accessor), 0, count, count + declaration.entryObservations.size)
    }
}

internal class ReturnedRun(
    val signature: LinkedCallbackReceiptSignature, val invocation: ReturnedInvocation, val workerType: LymTerm, val property: LymTerm,
) {
    val indices get() = signature.indices + property
    fun map(transform: (LymTerm) -> LymTerm) = ReturnedRun(
        LinkedCallbackReceiptSignature(signature.levels, signature.indices.map(transform)), invocation.map(transform),
        transform(workerType), transform(property))

    fun completes(base: LymTerm, program: LymTerm): LymTerm =
        applyConstant(completesReturningClosure, signature.levels, indices + listOf(base, program))

    fun post(before: LymTerm): LymTerm = applyConstant(completedClosureSelection, signature.levels, indices + before)
}

internal data class IssuedRun(val run: ReturnedRun, val handle: LymTerm, val registry: LymTerm, val receipt: LymTerm) {
    fun map(transform: (LymTerm) -> LymTerm) =
        IssuedRun(run.map(transform), transform(handle), transform(registry), transform(receipt))

    fun carry(later: LymTerm, growth: LymTerm): IssuedRun {
        val carried = applyConstant(carrySelectedClosure, run.signature.levels,
            run.indices + listOf(registry, later, handle, receipt, growth))
        return copy(registry = later, receipt = carried)
    }
}

/** The existential worker in the receipt is abstract. Its property mentions
 * the public packet, the caller's arguments and the invocation's own entry. */
internal class ReturnedRunBuilder(
    val kernel: LymKernel, val admissions: NominalCompletionAdmissions, val layouts: HeapObservationLayouts,
    val accessor: (LName) -> LName, val record: (SirHeapPost) -> Unit,
) {
    fun open(scope: CoreContext, system: LymTerm, error: LymTerm, table: LymTerm, universe: CoreLevel,
             template: LymTerm, parameters: List<LymTerm>, arguments: EffectCallPacketArguments): ReturnedRun {
        val declaration = EffectCallbackType.shape(template)?.takeIf { it.hasRunContract }
            ?: throw CoreKernelException("a returned callback needs a checked public contract")
        // Use the authored domains. Specializing a type variable at a nominal
        // class must not add new admission binders to the public statement.
        val positions = (parameters + declaration.parameterTypes).mapIndexedNotNull { index, type ->
            admissions.layoutOf(type)?.let { SirHeapReceiver.Parameter(index) to it }
        }.toMap()
        val call = ReturnedInvocation(declaration, arguments.generics, arguments.values, positions)
        val shape = call.shape
        val signature = linkedCallbackNormalSignature(system, error, table, shape, universe)
        val worker = applyConstant(closureWorkerType, signature.levels, listOf(system, error, shape.argumentType, shape.resultFamily))
        val registry = linkedNormalRegistryType(system, error, table, universe).weaken(1)
        val domain = shape.argumentType.weaken(2)
        val entered = scope.extend("worker", worker).extend("issued", registry).extend("argument", domain)
        val opened = call.map { it.weaken(3) }
        val entry = returnedInvocationEntry(this, entered, signature.weaken(3), opened)
        val property = LymTerm.Lam("worker", worker, LymTerm.Lam("issued", registry, LymTerm.Pi("argument", domain, entry)))
        return ReturnedRun(signature, call, worker, property)
    }

    fun at(scope: CoreContext, call: LinkedCallReference, source: CheckedEffectInterface, packet: LymTerm): ReturnedRun {
        val levels = source.universeParameters.zip(call.instance.universeArguments).toMap()
        // Open projections of the actual packet before building heap reads.
        // Subsequent calls can then rewrite these same reads in sequence.
        val arguments = call.arguments.decode(packet, accessor).map { kernel.whnf(scope, it) }
        return open(scope, call.system, call.error, call.table, call.universe,
            source.returnType.instantiateLevels(levels), source.arguments.parameterTypes, arguments)
    }

    fun law(scope: CoreContext, call: LinkedCallReference, source: CheckedEffectInterface): LymTerm {
        val under = call.weaken(1)
        val run = at(scope.extend("argument", call.argumentType), under, source, bound(0))
        return LymTerm.Pi("argument", call.argumentType, run.completes(under.base, under.invoke(bound(0))))
    }
}

internal class ReturnedRunGoal(
    val context: CoreContext, val proposition: LymTerm, val requirements: LinkedWorkerRequirements, val prove: () -> LymTerm,
)

/** Only the bare factory has the extra completion and unchanged-heap
 * guarantee. Its body law is specialized to the checked unpacking adapter. */
internal fun returnedRunGoal(
    kernel: LymKernel, worker: CheckedLinkedWorkers, source: CheckedEffectInterface, accessor: (LName) -> LName,
    admissions: NominalCompletionAdmissions, layouts: HeapObservationLayouts, record: (SirHeapPost) -> Unit,
): ReturnedRunGoal {
    val body = worker.body
    val creation = checkNotNull(worker.directlyReturnedCallback())
    val target = creation.origin.instance
    val builder = ReturnedRunBuilder(kernel, admissions, layouts, accessor, record)
    val requirements = LinkedWorkerRequirements(listOf(target), emptyList(), callbacks = listOf(target), callbackCreationLaws = true)
    val completion = LinkedFactoryCompletionPremises({ linkedFactoryCreationCompletes(it, accessor) }) { _, _ -> null }
    val calls = LinkedWorkerCalls.prepare(body.context, worker, requirements, accessor, factoryCompletion = completion) { scope, call, callee ->
        returnedWorkerLaw(builder, scope, call, callee.sourceInterface, creation.adapter.shape.bounds?.terminating == true)
    }
    val context = calls.context
    val depth = context.size - body.context.size
    val first = body.context.size - body.arguments.workerDomains.size
    val arguments = body.arguments.decodeOperands((first until body.context.size).map(context::termAt), body.typeSlots.map(context::termAt))
    val run = builder.open(context, worker.systemAt(context), worker.errorAt(context), calls.tableAt(context), calls.universe,
        source.returnType, source.arguments.parameterTypes, arguments)
    val program = applyConstant(worker.sir.name, worker.sir.workerUniverses, (context.size - 1 downTo depth).map(::bound))
    return ReturnedRunGoal(context, run.completes(calls.baseAt(context), program), requirements) {
        val step = worker.entry(depth).checkedStep() as EffectProofStep.Bind
        val site = checkNotNull(step.callbackCreation)
        val operands = site.adapter.factoryOperands
        val callee = worker.callee(target.target).sourceInterface
        val positions = admissions.parameters(callee.arguments, callee.contract).keys
        val checked = checkedReturnedWorker(kernel, context, calls, site, run, accessor, positions)
        applyConstant(nativeFactoryCompletesReturningClosure, run.signature.levels,
            run.indices + listOf(calls.baseAt(context), operands[2], operands[4], operands[5], site.ticket,
                site.adapter.worker, calls.callbackSelection(context, target), site.capture,
                calls.callbackCreationCompletion(context, step), checked))
    }
}

private fun checkedReturnedWorker(
    kernel: LymKernel, scope: CoreContext, calls: LinkedWorkerCalls, site: EffectProofCallbackCreation,
    run: ReturnedRun, accessor: (LName) -> LName, positions: Set<SirHeapReceiver.Parameter>,
): LymTerm {
    val (system, error) = run.signature.indices
    val table = calls.tableAt(scope)
    val universe = calls.universe
    val registry = scope.extend("issued", linkedNormalRegistryType(system, error, table, universe))
    var inner = registry.extend("issuedGrowth", linkedNormalRegistryGrowth(system.weaken(1), error.weaken(1), table.weaken(1),
        calls.baseAt(registry), bound(0), universe))
    val worker = LymTerm.App(site.adapter.worker, site.capture)
    var type: LymTerm = LymTerm.App(LymTerm.App(run.property.weaken(2), worker.weaken(2)), bound(1))
    // Packet, invocation entry and growth. The remaining binders contain
    // exactly the current object positions and entry observations.
    repeat(3) {
        val binder = kernel.whnf(inner, type) as LymTerm.Pi
        inner = inner.extend(binder.nameHint, binder.domain)
        type = binder.codomain
    }
    val (call, law) = calls.registeredLaw(inner, site.origin.instance)
    val packed = LymTerm.App(site.adapter.unpack.weaken(5), bound(2))
    val data = call.arguments.decode(packed, accessor)
    val at = linkedNormalStateRegistry(call.system, call.error, call.table, bound(1), universe, accessor)
    val joined = applyConstant(concatenateNormalRegistryGrowth, call.rank,
        linkedNormalRegistryIndices(call.system, call.error, call.table, universe) +
            listOf(call.base, bound(4), at, bound(3), bound(0)))
    var checked = (data.workerOperands + listOf(bound(1), joined)).fold(law, LymTerm::App)
    // Captures can be reordered, repeated or omitted. Instantiate each
    // position on the worker side using the declared receiver it denotes.
    val inputs = run.invocation.map { it.weaken(inner.size - scope.size) }.decode(bound(2), accessor).values
    val declared = run.invocation.positions.keys.toList()
    val order = positions.filter { it.projections.isEmpty() }.map { path ->
        val operand = data.values[path.index]
        val domain = kernel.infer(inner, operand)
        val index = declared.indexOfFirst { parameter ->
            val input = inputs[parameter.index]
            kernel.isTypeDefEq(inner, domain, kernel.infer(inner, input)) && kernel.isDefEq(inner, domain, operand, input)
        }
        if (index < 0) throw CoreKernelException("a returned callback needs its captured receiver in the public entry")
        index
    }
    val start = inner.size
    repeat(2 * declared.size) {
        val binder = kernel.whnf(inner, type) as? LymTerm.Pi
            ?: throw CoreKernelException("a returned callback needs the positions of its actual object inputs")
        inner = inner.extend(binder.nameHint, binder.domain)
        type = binder.codomain
    }
    checked = checked.weaken(inner.size - start)
    for (index in order) {
        checked = LymTerm.App(LymTerm.App(checked, inner.termAt(start + 2 * index)), inner.termAt(start + 2 * index + 1))
    }
    return (0 until inner.size - scope.size).fold(checked) { rest, index ->
        val parameter = checkNotNull(inner.lookup(index))
        LymTerm.Lam(parameter.nameHint, parameter.type, rest)
    }
}
