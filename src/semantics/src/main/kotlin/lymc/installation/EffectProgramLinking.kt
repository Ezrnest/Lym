package lymc.installation

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.substituteConstants
import lymc.core.termDependencies
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.AdaptedEffectCallback
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallOperands
import lymc.sir.EffectCallPacketArguments
import lymc.sir.EffectCore
import lymc.sir.RegisteredEffectCallback
import lymc.sir.SirEffectFunction
import lymc.sir.SirFieldPostKind
import lymc.sir.preludeText

private val rank = listOf(level(0))
private val listRank = listOf(level(1))
private val handleLevels = List(3) { level(0) }
private val naturalType = LymTerm.Const(CorePrelude.NAT)
private val successor = LymTerm.Const(CorePrelude.NAT.child("Succ"))
private val stringType = LymTerm.Const(LName("lym.core.String"))
private val callable = LName("lym.program.semantics.callable")
private val factorySelectionsAtCode = callable.child("linkedFactorySelectionsAtCode")

// A handler may catch every raised error. The linked table still carries those
// errors between rows, independently of the public bound on escaping errors.
private val CheckedEffectProgram.linkedError get() = sir.coreErrorType ?: LymTerm.Const(CorePrelude.NOTHING)

internal fun CheckedEffectProgram.logicalEntryType(): LymTerm? {
    // Registration of a recursive group or a loop must close its code over
    // the static prefix. A direct root receives that prefix from its caller.
    if (sir.arguments.typeParameters.isNotEmpty() && (recursiveGroup != null || partialLoops.isNotEmpty())) return null
    return logicalEntryType(sourceInterface, linkedError)
}

private fun logicalEntryType(source: CheckedEffectInterface, error: LymTerm): LymTerm? {
    val arguments = source.arguments
    if (source.universeParameters.isNotEmpty() || arguments.entryObservations.any { it.field == null }) return null
    // Use the signed domains, including their source names for named arguments.
    // Replace only the codomain after the last hidden premise.
    var type = source.type
    val prefix = List(arguments.declarationDomains.size) {
        val binder = type as LymTerm.Pi
        type = binder.codomain
        binder
    }
    val result = applyConstant(linkedComputationFamily, rank, listOf(CorePrelude.unitType(), error, type))
    return prefix.foldRight(result) { binder, tail -> LymTerm.Pi(binder.nameHint, binder.domain, tail) }
}

/** Only the signed computation supplies the table's error type in a thin
 * interface. The full domain, result and ambient arguments are checked again. */
internal fun ImportedEffectCall.logicalEntryType(declared: LymTerm, exception: (LName) -> Boolean): LymTerm? {
    var result = declared
    repeat(sourceInterface.arguments.declarationDomains.size) {
        result = (result as? LymTerm.Pi)?.codomain ?: return null
    }
    val (head, arguments) = result.constantApplication() ?: return null
    if (head.name != linkedComputationFamily || arguments.size != 3) return null
    val error = arguments[1] as? LymTerm.Const ?: return null
    if (error.levels.isNotEmpty() || error.name != CorePrelude.NOTHING && !exception(error.name)) return null
    return logicalEntryType(sourceInterface, error)
}

/** The same checked dispatch image supplies registration terms to execution and proof checking. */
internal class EffectDispatchImage(
    val entry: CheckedEffectProgram,
    private val publication: LymKernel,
    implementation: LymKernel,
    private val findProgram: (LName) -> CheckedEffectProgram?,
    private val findAccessor: (LName) -> LName?,
) {
    val kernel = implementation.copy()
    val system = CorePrelude.unitType()
    val error = entry.linkedError
    val ambient = listOf(system, error)
    val table: LymTerm
    val key: LymTerm
    val shape: LymTerm
    private val rows: List<EffectDeploymentRow>
    private val deployment: List<EffectDeployment>
    private val targets: List<EffectNamedRow>
    private val entryLoops: List<EffectGroupLoop>
    private val entryRecursion: EffectRecursiveRow?
    private val lookup: LymTerm
    private val sites: LymTerm
    private val factories: Map<BoundFactoryKey, IssuedFactory>
    private val callbackFactories: Map<EffectCallInstance, IssuedCallbackFactory>
    private val adapterFactories: Map<AdaptedEffectCallback, IssuedCallbackFactory>
    private val closedStaticWorkers = mutableMapOf<LName, LymTerm>()

    init {
        val entries = linkedMapOf<LName, EffectNamedRow>()
        val pending = mutableSetOf<LName>()
        val codeRows = mutableListOf<EffectDeploymentRow>()
        val stages = mutableListOf<EffectDeployment>()
        val preparedCallbacks = mutableMapOf<EffectCallInstance, CallbackFactoryRow>()
        fun callbackTypes(program: CheckedEffectProgram, dependencies: List<EffectNamedRow>): Map<EffectCallInstance, LymTerm> {
            if (program.calls.callbackBindings.isEmpty()) return emptyMap()
            val named = dependencies.associateBy { it.program.name }
            return program.calls.callbackBindings.mapValues { (instance, callback) ->
                val target = instance.target
                if (instance.typeArguments.isNotEmpty()) {
                    reject("the closed Core dispatch image cannot register generic effect callbacks in '${program.sir.name}'")
                }
                val destination = named[target]?.takeIf { callback.signature.instance == instance }
                    ?: reject("callback '$target' needs its checked named dependency")
                if (!destination.program.sourceInterface.noThrow || destination.program.normalExits == null) {
                    reject("callback '$target' needs its checked #nothrow proof")
                }
                val row = preparedCallbacks.getOrPut(instance) {
                    val code = callback.code(system, error, destination.code, ::accessor)
                    val operands = callback.factoryOperands(system, error, destination.code, ::accessor)
                    CallbackFactoryRow(callback, destination, code, operands,
                        applyConstant(EffectBoundMethod.factory, rank, operands))
                }
                if (row.target !== destination || row.callback.signature.parameterTypes != callback.signature.parameterTypes ||
                    row.callback.signature.returnType != callback.signature.returnType ||
                    row.callback.owner != callback.owner || row.callback.ordinal != callback.ordinal) {
                    reject("callback '$target' changes its checked adapter signature")
                }
                row.type
            }
        }
        fun declareLoops(
            program: CheckedEffectProgram, dependencies: List<EffectNamedRow>, callbacks: Map<EffectCallInstance, LymTerm>,
        ): List<EffectGroupLoop> {
            if (program.partialLoops.isEmpty()) return emptyList()
            val batch = recursiveGroup(codeRows.size, listOf(program), mapOf(program.sir.name to dependencies), callbacks)
            codeRows.addAll(batch.members)
            stages.add(batch)
            return batch.members.filterIsInstance<EffectGroupLoop>()
        }
        fun programAt(name: LName): CheckedEffectProgram {
            val program = (if (name == entry.sir.name) entry else findProgram(name))
                ?: reject("no installed effectful declaration '$name'")
            if (program.sir.arguments.typeParameters.isNotEmpty() || program.calls.invocations.values.any { it is CheckedEffectInvocationSite && it.typeArguments.isNotEmpty() } ||
                program.calls.callbackBindings.keys.any { it.typeArguments.isNotEmpty() }) {
                reject("the closed Core dispatch image cannot register generic effect calls in '$name'")
            }
            val carrier = program.sir.coreErrorType
            if (carrier != null && carrier != error) {
                reject("Core tracing '$name' requires a different error carrier from this entry")
            }
            return program
        }

        fun declare(name: LName): EffectNamedRow {
            entries[name]?.let { return it }
            val program = programAt(name)
            val group = program.recursiveGroup
            val unit = group?.members?.first() ?: name
            if (!pending.add(unit)) reject("cyclic direct computation dependency at '$name'")
            if (group == null) {
                val dependencies = program.directTargets.map(::declare)
                val callbacks = callbackTypes(program, dependencies)
                val factoryTypes = methodFactoryTypes(program) + callbacks.values +
                    program.calls.callbackAdapters.values.map { it.factoryType(rank.single(), system, error) }
                val loops = declareLoops(program, dependencies, callbacks)
                val row = namedRow(codeRows.size, program, dependencies, factoryTypes, loops)
                entries[name] = row
                codeRows.add(row)
                stages.add(EffectDeployment.Single(row))
            } else {
                val members = group.members.map(::programAt)
                for (member in members) {
                    if (member.recursiveGroup !== group) reject("inconsistent checked recursive group at '${member.sir.name}'")
                }
                val dependencies = members.associate { member -> member.sir.name to member.directTargets.map(::declare) }
                val callbacks = buildMap {
                    for (member in members) putAll(callbackTypes(member, dependencies.getValue(member.sir.name)))
                }
                val batch = recursiveGroup(codeRows.size, members, dependencies, callbacks)
                for (row in batch.members.filterIsInstance<EffectRecursiveRow>()) entries[row.program.sir.name] = row
                codeRows.addAll(batch.members)
                stages.add(batch)
            }
            pending.remove(unit)
            return entries.getValue(name)
        }

        entryRecursion = if (entry.recursiveGroup != null) declare(entry.sir.name) as EffectRecursiveRow else null
        targets = entry.directTargets.map(::declare)
        entryLoops = if (entryRecursion == null) {
            val callbacks = callbackTypes(entry, targets)
            declareLoops(entry, targets, callbacks)
        } else emptyList()
        rows = codeRows.toList()
        deployment = stages.toList()
        // A provider and a caller may bind the same method through different checked reply conventions.
        val boundMethods = (listOf(entry) + entries.values.map { it.program })
            .flatMap { it.calls.boundSignatures.values }.associateBy(::factoryKey)
        val boundRows = boundMethods.values.mapIndexed { index, method ->
            val name = method.signature.name
            val program = programAt(name)
            if (program.virtualMethod?.slot != method.allocationSlot || program.nominalOwner != method.signature.nominalOwner ||
                program.sir.parameterTypes != method.signature.parameterTypes || program.sir.returnType != method.returnType ||
                program.executionTargets.isNotEmpty() || program.sir.arguments.requirements != method.signature.arguments.requirements ||
                program.calls.boundSignatures.isNotEmpty() || program.partialLoops.isNotEmpty()) {
                reject("no installed leaf instance method '$name' for this factory")
            }
            if (method.allocationSlot != null && program.sir.coreErrorType != null) {
                reject("virtual slot '$name' needs a reference adapter for its checked normal exits")
            }
            val parameters = method.factoryParameters(system, error, ::accessor)
            val adapter = method.capturedWorker(system, error, ::accessor, installedWorker = program.sir.name)
            val definition = applyConstant(callable.child("boundWorkerCode"), rank, parameters + adapter)
            BoundMethodRow(name, rows.size + index, method, program, definition, parameters, adapter)
        }
        val callbackRows = (listOf(entry) + entries.values.map { it.program })
            .flatMap { it.calls.callbackBindings.keys }.distinct().map { it to preparedCallbacks.getValue(it) }
        // An adapter has its own checked capture and worker, even when its
        // source handle arrives as a parameter rather than a named function.
        val adapters = (listOf(entry) + entries.values.map { it.program })
            .flatMap { it.calls.callbackAdapters.values }.distinct()
        val adapterRows = adapters.map { adapter ->
            val operands = adapter.factoryOperands(rank.single(), system, error)
            val worker = adapter.worker(rank.single(), system, error)
            applyConstant(RegisteredEffectCallback.boundWorkerCode, rank, operands + worker)
        }
        val element = applyConstant(EffectCore.publishedCode, rank, ambient)
        table = coreList(element, listRank, rows.map { it.code } + boundRows.map { it.code } +
            callbackRows.map { it.second.code } + adapterRows)
        key = linking("CodeKey", system, error, table)
        lookup = linking("tableEntry", system, error, table)
        sites = linking("tableSite", system, error, table)
        shape = applyConstant(LName("lym.program.semantics.tableShape"), rank, ambient + table)
        factories = boundRows.associate { row ->
            val slot = CorePrelude.natLiteral(BigInteger.valueOf(row.index.toLong()))
            val binding = linking("boundTableEntry", system, error, table, slot, LymTerm.Const(LName("lym.core.True.intro")))
            val operands = row.parameters + listOf(table, row.worker, slot, binding)
            val ticket = applyConstant(callable.child("boundWorkerFactory"), rank, operands)
            kernel.checkTerm(CoreContext.empty, ticket, row.method.factoryType(system, error, ::accessor))
            factoryKey(row.method) to IssuedFactory(ticket, row, operands)
        }
        callbackFactories = callbackRows.mapIndexed { index, (target, row) ->
            val callback = row.callback
            val code = row.target.code
            val slot = natural(rows.size + boundRows.size + index)
            val binding = codeBinding(slot)
            val worker = callback.worker(system, error, code, ::accessor)
            val ticket = if (callback.captureCount == 0) {
                val parameters = callback.factoryParameters(system, error, code, ::accessor)
                val operands = parameters + listOf(key, lookup, sites, callback.owner, callback.ordinal,
                    callback.unpack(::accessor), slot, binding)
                applyConstant(LName("lym.program.linking.registeredCallbackFactory"), rank, operands)
            } else applyConstant(RegisteredEffectCallback.boundWorkerFactory, rank,
                row.operands + listOf(table, worker, slot, binding))
            kernel.checkTerm(CoreContext.empty, ticket, row.type)
            target to IssuedCallbackFactory(ticket) {
                applyConstant(factorySelectionsAtCode, rank, row.operands + listOf(table, worker, slot, binding))
            }
        }.toMap()
        adapterFactories = adapters.mapIndexed { index, adapter ->
            val slot = natural(rows.size + boundRows.size + callbackRows.size + index)
            val operands = adapter.factoryOperands(rank.single(), system, error) +
                listOf(table, adapter.worker(rank.single(), system, error), slot, codeBinding(slot))
            val ticket = applyConstant(RegisteredEffectCallback.boundWorkerFactory, rank, operands)
            kernel.checkTerm(CoreContext.empty, ticket, adapter.factoryType(rank.single(), system, error))
            adapter to IssuedCallbackFactory(ticket) { applyConstant(factorySelectionsAtCode, rank, operands) }
        }.toMap()
    }

    fun run(arguments: List<LymTerm>, visibleNames: Set<LName>): ComputationExecution {
        val context = CoreContext.empty
        val inputs = java.util.List.copyOf(arguments)
        val domains = entry.sir.arguments.declarationDomains
        if (inputs.size != domains.size) reject("wrong number of source arguments and precondition proofs")
        val inputChecker = publication.copy()
        for ((position, argument) in inputs.withIndex()) {
            checkInput(entry.sir.name, argument, visibleNames)
            val domain = domains[position]
            val type = domain.instantiateArguments(inputs.subList(0, position))
            inputChecker.checkTerm(context, argument, type)
        }
        val body = body(inputs)
        val linked = linked(body.result, body.program)
        kernel.checkTerm(context, linked, applyConstant(linkedComputationFamily, rank, ambient + body.result))
        val access = if (entry.dataAccess == null) null else checkEffectLinkAccess(this, body)
        val normal = if (entry.normalExits == null) null else
            checkEffectLinkNormalExits(this, body, checkRegisteredAccess = access == null)
        val scope = ComputationScope(kernel, entry.sir.name, rank, system, error, visibleNames)
        return ComputationMachine.linked(OpenComputationDefinition(scope, linked, body.result), initial = null, dataAccess = access, normalExits = normal)
    }

    fun openBody(): EffectLinkBody {
        val context = entry.sir.arguments.declarationDomains.fold(CoreContext.empty) { scope, domain ->
            scope.extend("argument", domain)
        }
        return body((context.size - 1 downTo 0).map(::bound), context)
    }

    fun logicalEntry(
        name: LName, type: LymTerm, external: Collection<CheckedModule>,
        imports: LymEnvironment = publication.environment,
    ): LogicalEffectEntry {
        val body = openBody()
        val domains = entry.sir.arguments.declarationDomains
        // A separately pinned worker supplies code, never a new public computation equation.
        val request = if (external.isNotEmpty()) null else initialRequest(body)?.let { linked(body.result, it) }?.takeUnless { reflected ->
            termDependencies(reflected, null).any { it == entry.sir.name || findProgram(it) != null }
        }
        val value = request ?: linked(body.result, body.program)
        val raw = domains.foldRight(value, LymTerm::Lam)
        val declaration = UncheckedDeclaration(name, type, raw)
        return if (external.isEmpty()) LogicalEffectEntry(declaration, exposesRequest = request != null)
        else closeDeployment(kernel, imports, publication.environment, declaration, external)
    }

    // Keep the observable request and any immediate return under its actual reply binder.
    private fun initialRequest(body: EffectLinkBody): LymTerm? {
        val (head, operands) = kernel.whnf(body.context, body.program).constantApplication() ?: return null
        if (head.name != EffectCore.perform) return null
        val continuation = kernel.whnf(body.context, operands.last()) as? LymTerm.Lam ?: return null
        val replyScope = body.context.extend("reply", continuation.domain)
        val reply = kernel.whnf(replyScope, continuation.body)
        val next = if (reply.constantApplication()?.first?.name == EffectCore.done) {
            LymTerm.Lam(continuation.domain, reply)
        } else continuation
        val request = applyConstant(head.name, head.levels, operands.dropLast(1) + next)
        val type = applyConstant(EffectCore.computation, rank, ambient + body.result)
        if (!kernel.isDefEq(body.context, type, request, body.program)) {
            reject("the reflected request differs from the checked worker")
        }
        return request
    }

    private fun body(arguments: List<LymTerm>, context: CoreContext = CoreContext.empty): EffectLinkBody {
        val inputsAtEntry = entry.sir.arguments.declarationOperands(arguments)
        val result = entry.sir.returnType.instantiateArguments(inputsAtEntry.generics + inputsAtEntry.values)
        val issued = mutableMapOf<Int, IssuedRow>()
        fun registeredAt(row: EffectDeploymentRow, depth: Int): LymTerm {
            val ready = issued.getValue(row.index)
            return ready.value.weaken(depth - ready.depth)
        }

        // A stage contributes one continuation binder regardless of how many code rows it publishes.
        val prepared = deployment.mapIndexed { depth, stage ->
            when (stage) {
                is EffectDeployment.Single -> {
                    val row = stage.row
                    val capture = EffectCallOperands.pack(row.captureTypes,
                        row.dependencies.map { registeredAt(it, depth) } + tickets(row.program) +
                            row.loops.map { registeredAt(it, depth) })
                    val slot = natural(row.index)
                    issued[row.index] = IssuedRow(depth + 1, bound(0))
                    PreparedRegistration.Single(row, slot, codeBinding(slot), capture)
                }
                is EffectDeployment.Group -> {
                    val captures = stage.dependencies.map { registeredAt(it, depth) } +
                        stage.factories.map { factories.getValue(it).ticket } +
                        stage.callbacks.map { callbackFactories.getValue(it).ticket } +
                        stage.adapters.map { adapterFactories.getValue(it).ticket }
                    prepareGroup(stage, captures, depth + 1, issued)
                }
            }
        }
        val depth = prepared.size
        val inputs = inputsAtEntry.map { it.weaken(depth) }
        var program = if (entryRecursion == null) {
            applyWorker(entry.sir, entryWorkerArguments(inputs) { registeredAt(it, depth) })
        } else {
            val row = entryRecursion
            val packed = entry.sir.arguments.pack(inputs.declarationOperands, ::accessor)
            applyConstant(EffectCore.callRegistered, rank, ambient +
                listOf(row.signature.argument, row.signature.family, row.code, registeredAt(row, depth), packed))
        }
        val registrations = ArrayList<EffectRegistration>(prepared.size)
        val imageArguments = ambient + listOf(key, lookup, sites)
        for (index in prepared.indices.reversed()) {
            val step = prepared[index]
            val next = LymTerm.Lam(step.readyType, program)
            val reply = result.weaken(index)
            val (install, operands) = when (step) {
                is PreparedRegistration.Group -> {
                    registrations.add(EffectRegistration.Group(
                        step.environment, step.group, step.slots, step.bindings, step.members, next))
                    "installGroupMembers" to listOf(step.environment, reply, step.group, step.slots, step.bindings, next)
                }
                is PreparedRegistration.Single -> {
                    val (row, slot, binding, capture) = step
                    registrations.add(EffectRegistration.Single(row, slot, binding, capture, next))
                    "installLinkedName" to listOf(row.code, reply, slot, binding, capture, next)
                }
            }
            program = linking(install, *(imageArguments + operands).toTypedArray())
        }
        return EffectLinkBody(context, inputsAtEntry, result, program, registrations.asReversed(), targets, entryLoops, entryRecursion?.index, issued)
    }

    private fun prepareGroup(
        stage: EffectDeployment.Group, captures: List<LymTerm>, replyDepth: Int, issued: MutableMap<Int, IssuedRow>,
    ): PreparedRegistration.Group {
        val environment = stage.environment
        var nextId: LymTerm = bound(0)
        val handles = stage.members.map { row ->
            val signature = row.signature
            val handle = applyConstant(EffectCore.function.child("intro"), handleLevels,
                listOf(system, signature.argument, signature.family, nextId))
            nextId = LymTerm.App(successor, nextId)
            handle
        }
        val reserve = LymTerm.Lam(naturalType,
            EffectCallOperands.pack(stage.fields, captures.map { it.weaken(1) } + handles))
        val memberType = linking("RecursiveMember", system, error, environment)
        val memberTypes = ambient + listOf(environment)
        val bindingTypes = ambient + listOf(key, lookup, sites, environment)
        var members = coreList(memberType, listRank, emptyList())
        var slots = coreList(naturalType, rank, emptyList())
        var bindings = applyConstant(LName("lym.program.linking.GroupBindings.empty"), rank, bindingTypes)
        for (row in stage.members.asReversed()) {
            val slot = natural(row.index)
            bindings = applyConstant(LName("lym.program.linking.GroupBindings.cons"), rank,
                bindingTypes + listOf(row.member, members, slot, slots, codeBinding(slot), bindings))
            members = listCons(memberType, listRank, row.member, members)
            slots = listCons(naturalType, rank, slot, slots)
        }
        val group = linking("RecursiveGroup.intro", system, error, environment, members, reserve)
        val issuedParameters = memberTypes + group.weaken(1)
        for ((position, row) in stage.members.withIndex()) {
            val registered = applyConstant(preludeName("lym.program.linking.registeredGroupMember"), rank,
                issuedParameters + listOf(bound(0), natural(position), LymTerm.Const(LName("lym.core.True.intro"))))
            val projection = when (row) {
                is EffectRecursiveRow -> "registeredMemberName"
                is EffectGroupLoop -> "memberHandle"
            }
            val ready = applyConstant(preludeName("lym.program.linking.$projection"), rank,
                issuedParameters + listOf(row.member, registered))
            issued[row.index] = IssuedRow(replyDepth, ready)
        }
        val readyType = linking("RegisteredGroup", system, error, environment, group)
        return PreparedRegistration.Group(readyType, environment, group, slots, bindings, stage.members)
    }

    private fun codeBinding(slot: LymTerm): LymTerm =
        linking("boundTableEntry", system, error, table, slot, LymTerm.Const(LName("lym.core.True.intro")))

    fun linked(result: LymTerm, program: LymTerm): LymTerm = linking("linkEntry", system, error, result, table, program)

    fun accessor(projection: LName): LName = findAccessor(projection)
        ?: reject("missing checked '$projection' projection")

    /** The entry and its deployed laws see the same erased prefix, captures, observations and proofs. */
    fun entryWorkerArguments(
        inputs: EffectCallPacketArguments, registered: (EffectDeploymentRow) -> LymTerm,
    ): List<LymTerm> {
        val captures = targets.map(registered) + tickets(entry) + entryLoops.map(registered)
        return workerPrefix(entry.sir, targets, captures, inputs.generics) + inputs.declarationOperands
    }

    fun linkedPremises(
        program: CheckedEffectProgram, requirements: LinkedWorkerRequirements, base: LymTerm,
        directLaw: (LName) -> LymTerm, loopSelection: (Int) -> LymTerm, depth: Int = 0,
        returnedClosure: (LName) -> LymTerm,
    ): List<LymTerm> =
        listOf(table.weaken(depth), base) + requirements.calls.flatMap { call ->
            if (call in requirements.returnedCalls) listOf(directLaw(call.target), returnedClosure(call.target)) else listOf(directLaw(call.target))
        } + requirements.factories.flatMap { target ->
            val method = program.calls.boundSignatures.getValue(target)
            val factory = factories.getValue(factoryKey(method))
            val selection = applyConstant(factorySelectionsAtCode, rank, factory.bindingOperands)
            buildList {
                val needsAdapter = method.needsAbstractAdapter(program.sir.coreErrorType)
                if (needsAdapter) add(factory.row.worker.weaken(depth))
                add(selection.weaken(depth))
                if (target in requirements.factoryNormals) {
                    when {
                        method.outcomeCarrier != null -> add(capturedFactoryNormalLaw(factory.row, base))
                        method.allocationSlot != null -> add(virtualFactoryNormalLaw(factory.row, base))
                    }
                }
                if (needsAdapter && method.allocationSlot == null && target in requirements.factoryAccess &&
                    factory.row.program.accessPolicy != null) {
                    add(capturedFactoryAccessLaw(factory.row, base))
                }
                if (method.outcomeCarrier != null) {
                    for (ordinal in requirements.factoryPosts[target].orEmpty()) {
                        add(capturedFactoryFieldPostLaw(factory.row, base, ordinal))
                    }
                }
            }
        } + requirements.callbacks.map { target -> callbackFactories.getValue(target).selection.weaken(depth) } +
            requirements.callbackAdapters.map { adapterFactories.getValue(program.calls.callbackAdapters.getValue(it)).selection.weaken(depth) } +
            requirements.loops.map(loopSelection)

    private fun capturedFactoryAccessLaw(row: BoundMethodRow, base: LymTerm): LymTerm {
        val method = row.method
        val access = row.program.dataAccess ?: reject("bound target '${row.name}' needs its checked access certificate")
        if (access !is CheckedEffectAccess.Worker || access.linked != null || access.virtualAdmissions.isNotEmpty()) {
            reject("bound target '${row.name}' needs leaf access evidence")
        }
        val boundary = access.policy.boundary
        val actuals = method.sourceArgumentsFromCapture(bound(1), bound(0), ::accessor)
        val selectorTypes = boundary.selectorTypesAt(emptyList(), actuals.take(method.signature.parameterTypes.size))
        val frozen = selectorTypes.indices.reversed().map(::bound)
        val depth = 2 + frozen.size
        val source = actuals.map { it.weaken(frozen.size) }
        val world = system.weaken(depth)
        val failure = error.weaken(depth)
        val operands = method.workerArguments(world, failure, source)
        val worker = applyConstant(row.program.sir.name, emptyList(), operands)
        val terms = boundary.at(rank.single(), world, source.take(method.signature.parameterTypes.size), frozen)
        val parameters = listOf(world, failure, method.returnType.weaken(depth), table.weaken(depth), base.weaken(depth))
        val certificate = applyConstant(access.theorem, emptyList(), operands + frozen)
        val law = linkPortableWorkerAccess(rank, parameters, worker, terms, certificate, frozen.isNotEmpty())
        val proof = if (method.outcomeCarrier == null) law else applyConstant(callable.child("linkedWorkerCaptureAccess"), rank,
            parameters + listOf(worker, terms.reads, terms.writes, terms.pre, law))
        val selectors = selectorTypes.mapIndexed { index, type -> type.weaken(index) }.foldRight(proof, LymTerm::Lam)
        return LymTerm.Lam(method.captureType, LymTerm.Lam(method.factoryArgumentType(bound(0), ::accessor), selectors))
    }

    private fun capturedFactoryNormalLaw(row: BoundMethodRow, base: LymTerm): LymTerm {
        val method = row.method
        val source = method.sourceArgumentsFromCapture(bound(1), bound(0), ::accessor)
        val worker = applyConstant(row.program.sir.name, emptyList(), method.workerArguments(system.weaken(2), error.weaken(2), source))
        val parameters = listOf(system, error, method.returnType, table, base).map { it.weaken(2) }
        val proof = applyConstant(callable.child("linkedWorkerCaptureNormal"), rank, parameters + worker)
        return LymTerm.Lam(method.captureType, LymTerm.Lam(method.factoryArgumentType(bound(0), ::accessor), proof))
    }

    private fun capturedFactoryFieldPostLaw(row: BoundMethodRow, base: LymTerm, ordinal: Int): LymTerm {
        val method = row.method
        val checked = row.program.postconditions[ordinal]
        check(checked.linked == null) { "a checked bound factory targets a leaf field contract" }
        val condition = checked.condition
        val oldType = condition.field.type.takeIf { condition.claim.kind == SirFieldPostKind.OLD }
        val depth = if (oldType == null) 2 else 3
        val old = oldType?.let { bound(0) }
        val capture = bound(depth - 1)
        val packet = bound(depth - 2)
        val source = method.sourceArgumentsFromCapture(capture, packet, ::accessor)
        val world = system.weaken(depth)
        val failure = error.weaken(depth)
        val result = method.returnType.weaken(depth)
        val operands = method.workerArguments(world, failure, source)
        val worker = applyConstant(row.program.sir.name, emptyList(), operands)
        val terms = nominalFieldPostConditions(world, failure, result, condition.at(source), old)
        val parameters = listOf(world, failure, result, table.weaken(depth), base.weaken(depth))
        val certificate = applyConstant(checked.theorem, emptyList(), operands + listOfNotNull(old))
        val law = linkPortableFieldPost(parameters, worker, terms, certificate)
        val layouts = applyConstant(LName("lym.program.semantics.nativeHeapLayouts"), rank, listOf(world.weaken(1)))
        val proof = applyConstant(callable.child("linkedWorkerCaptureExit"), rank,
            parameters + listOf(worker, terms.pre, terms.post, LymTerm.Lam(failure, layouts), law))
        val fieldLaw = if (oldType == null) proof else LymTerm.Lam("old", oldType, proof)
        return LymTerm.Lam(method.captureType, LymTerm.Lam(method.factoryArgumentType(bound(0), ::accessor), fieldLaw))
    }

    private fun virtualFactoryNormalLaw(row: BoundMethodRow, base: LymTerm): LymTerm {
        val normal = row.program.normalExits as? CheckedEffectNormal.Portable
            ?: reject("virtual slot '${row.name}' needs a checked portable #nothrow proof for its installed worker")
        val method = row.method
        val capture = bound(1)
        val packet = bound(0)
        val source = method.sourceArgumentsFromCapture(capture, packet, ::accessor)
        val workerArguments = method.workerArguments(system.weaken(2), error.weaken(2), source)
        val certificate = applyConstant(normal.theorem, emptyList(), workerArguments)
        val worker = LymTerm.App(LymTerm.App(row.worker.weaken(2), capture), packet)
        val result = method.factoryResultFamily(bound(0), ::accessor).body
        val parameters = listOf(system.weaken(2), error.weaken(2), result, table.weaken(2), base.weaken(2))
        val proof = linkPortableWorkerNormal(parameters, worker, certificate)
        return LymTerm.Lam(method.captureType, LymTerm.Lam(method.factoryArgumentType(bound(0), ::accessor), proof))
    }

    private fun factoryKey(method: EffectBoundMethod) = BoundFactoryKey(method.signature.instance, method.allocationSlot,
        method.signature.workerCarrier, method.signatureFamily(::accessor))

    private fun tickets(program: CheckedEffectProgram): List<LymTerm> =
        program.calls.boundSignatures.values.map { factories.getValue(factoryKey(it)).ticket } +
            program.calls.callbackBindings.keys.map { callbackFactories.getValue(it).ticket } +
            program.calls.callbackAdapters.values.map { adapterFactories.getValue(it).ticket }

    private fun methodFactoryTypes(program: CheckedEffectProgram): List<LymTerm> =
        program.calls.boundSignatures.values.map { it.factoryType(system, error, ::accessor) }

    private fun namedRow(
        index: Int, program: CheckedEffectProgram, dependencies: List<EffectNamedRow>, factoryTypes: List<LymTerm>,
        loops: List<EffectGroupLoop>,
    ): EffectCodeRow {
        val sir = program.sir
        val fields = dependencies.map { it.readyType } + factoryTypes + loops.map {
            EffectCore.functionHandle(system, it.signature.family)
        }
        val environment = EffectCallOperands.argumentType(fields)
        val family = sir.arguments.resultFamily(sir.returnType, ::accessor)
        val parameter = family.domain
        val owner = preludeText(program.name.value)
        val signature = computation("Signature.intro", parameter, family)
        val specification = computation("CodeSpec.intro", environment, LymTerm.Lam(environment, signature))
        val captures = EffectCallOperands.unpack(fields, bound(0), ::accessor)
        val inputs = sir.arguments.unpack(bound(0), ::accessor)
        val prefix = workerPrefix(sir, dependencies, captures)
        val adapter = LymTerm.Lam(environment, LymTerm.Lam(parameter,
            applyWorker(sir, prefix.map { it.weaken(1) } + inputs)))
        val code = applyConstant(EffectCore.publishedCode.child("intro"), rank,
            ambient + listOf(owner, CorePrelude.natLiteral(BigInteger.ZERO), specification, adapter))
        return EffectCodeRow(program, index, code, owner, registeredName(parameter, family, code), adapter, prefix, family,
            dependencies, loops, fields)
    }

    private fun recursiveGroup(
        first: Int, programs: List<CheckedEffectProgram>, memberDependencies: Map<LName, List<EffectNamedRow>>,
        callbacks: Map<EffectCallInstance, LymTerm>,
    ): EffectDeployment.Group {
        val dependencies = memberDependencies.values.flatten().distinctBy { it.index }
        val methods = programs.flatMap { it.calls.boundSignatures.values }.associateBy(::factoryKey)
        val named = programs.filter { it.recursiveGroup != null }.associate { program ->
            program.sir.name to RecursiveSignature(program.sir.arguments.resultFamily(program.sir.returnType, ::accessor))
        }
        val iterations = programs.flatMap { it.partialLoops }.associate { loop ->
            loop.name to loop.operands(ambient::get)
        }
        val signatures = named + iterations.mapValues { (_, operands) -> RecursiveSignature(operands.resultFamily) }
        val adapters = programs.flatMap { it.calls.callbackAdapters.values }
        val fields = dependencies.map { it.readyType } + methods.values.map { it.factoryType(system, error, ::accessor) } + callbacks.values +
            adapters.map { it.factoryType(rank.single(), system, error) } + signatures.values.map { signature -> EffectCore.functionHandle(system, signature.family) }
        val environment = EffectCallOperands.argumentType(fields)
        val values = EffectCallOperands.unpack(fields, bound(0), ::accessor)
        val names = dependencies.mapIndexed { index, row -> row.index to values[index] }.toMap()
        val tickets = methods.keys.mapIndexed { index, name -> name to values[dependencies.size + index] }.toMap()
        val callbackOffset = dependencies.size + methods.size
        val callbackTickets = callbacks.keys.mapIndexed { index, name -> name to values[callbackOffset + index] }.toMap()
        val adapterOffset = callbackOffset + callbacks.size
        val adapterTickets = adapters.mapIndexed { index, adapter -> adapter to values[adapterOffset + index] }.toMap()
        val peers = signatures.keys.zip(values.drop(adapterOffset + adapters.size)).toMap()
        val members = ArrayList<EffectRecursiveRow>(named.size)
        val loops = ArrayList<EffectGroupLoop>(iterations.size)
        for (program in programs) {
            val sir = program.sir
            val exterior = memberDependencies.getValue(sir.name)
            val captures = exterior.map { names.getValue(it.index) } +
                program.calls.boundSignatures.values.map { tickets.getValue(factoryKey(it)) } +
                program.calls.callbackBindings.keys.map(callbackTickets::getValue) +
                program.calls.callbackAdapters.values.map(adapterTickets::getValue) +
                program.recursiveTargets.map(peers::getValue)
            val localLoops = program.partialLoops.map { peers.getValue(it.name) }
            val signature = named[sir.name]
            if (signature != null) {
                val inputs = sir.arguments.unpack(bound(0), ::accessor)
                val prefix = workerPrefix(sir, exterior, captures + localLoops)
                val adapter = LymTerm.Lam(environment, LymTerm.Lam(signature.argument,
                    applyWorker(sir, prefix.map { it.weaken(1) } + inputs)))
                val owner = preludeText(program.name.value)
                val member = linking("RecursiveMember.intro", system, error, environment, owner,
                    signature.argument, signature.family, adapter)
                val code = linking("memberCode", system, error, environment, member)
                members.add(EffectRecursiveRow(program, first + members.size, code, owner,
                    registeredName(signature.argument, signature.family, code), signature, member, adapter, prefix))
            }

            // The group captures registered handles. Each invocation still supplies the loop's lexical values and carried state.
            for ((position, loop) in program.partialLoops.withIndex()) {
                val loopPrefix = workerPrefix(sir, exterior, captures + localLoops.take(position))
                val self = peers.getValue(loop.name)
                val operands = iterations.getValue(loop.name)
                val loopSignature = signatures.getValue(loop.name)
                val adapter = LymTerm.Lam(environment,
                    loop.registeredBody(system, error, self, loop.step(loopPrefix, ::accessor), loop.again(operands), operands))
                val loopMember = linking("RecursiveMember.intro", system, error, environment, preludeText(loop.name.value),
                    loopSignature.argument, loopSignature.family, adapter)
                val loopCode = linking("memberCode", system, error, environment, loopMember)
                loops.add(EffectGroupLoop(program, first + named.size + loops.size, loopCode,
                    loopSignature, loopMember, loop.name, loopPrefix + self, loop.ordinal))
            }
        }
        return EffectDeployment.Group(members + loops, dependencies, methods.keys.toList(), callbacks.keys.toList(), adapters, fields, environment)
    }

    private fun applyWorker(program: SirEffectFunction, arguments: List<LymTerm>): LymTerm {
        val head = LymTerm.Const(program.name)
        val closed = if (program.staticCalls.isEmpty()) head else closedStaticWorkers.getOrPut(program.name) {
            val declaration = checkNotNull(kernel.environment.lookup(program.name))
            // Publish the actual deployment after delta-reducing precisely its checked static edges.
            // No private effect symbols are required to use the resulting computation equation.
            val leaves = program.staticCalls.associateWith { checkNotNull(kernel.environment.lookup(it)) }
            val worker = checkNotNull(declaration.value).substituteConstants(leaves)
            if (!kernel.isDefEq(CoreContext.empty, declaration.type, head, worker)) {
                reject("closed static worker '${program.name}' changes its checked computation")
            }
            worker
        }
        return arguments.fold(closed, LymTerm::App)
    }

    private fun workerPrefix(
        program: SirEffectFunction, dependencies: List<EffectNamedRow>, captures: List<LymTerm>,
        generics: List<LymTerm> = emptyList(),
    ): List<LymTerm> {
        if (generics.size != program.arguments.typeParameters.size) reject("unbound static arguments for '${program.name}'")
        val types = if (program.coreErrorType == null) ambient else listOf(system)
        val capabilities = dependencies.zip(captures).flatMap { (row, captured) -> capability(row, captured) }
        return types + generics + capabilities + captures.drop(dependencies.size)
    }

    private fun registeredName(argument: LymTerm, family: LymTerm, code: LymTerm): LymTerm =
        applyConstant(EffectCore.registeredName, rank, ambient + listOf(argument, family, code))

    private fun capability(row: EffectNamedRow, name: LymTerm): List<LymTerm> =
        listOf(row.code, CorePrelude.eqRefl(stringType, row.owner), name)

    private fun reject(message: String): Nothing = throw CoreKernelException("execution entry '${entry.sir.name}': $message")
}

internal class EffectLinkBody(
    val context: CoreContext, val inputs: EffectCallPacketArguments, val result: LymTerm, val program: LymTerm,
    val registrations: List<EffectRegistration>, private val calls: List<EffectNamedRow>, val loops: List<EffectGroupLoop>,
    val entrySlot: Int?, private val issuedRows: Map<Int, IssuedRow>,
) {
    val stagesBySlot: Map<Int, Int> = buildMap {
        registrations.forEachIndexed { index, stage ->
            when (stage) {
                is EffectRegistration.Single -> put(stage.row.index, index)
                is EffectRegistration.Group -> stage.members.forEach { put(it.index, index) }
            }
        }
    }

    fun names(replies: List<LymTerm>): Map<Int, LymTerm> =
        issuedRows.mapValues { (_, issued) -> issued.value.instantiateArguments(replies.take(issued.depth)) }

    fun targetSlots(required: List<LName>): List<Int> {
        val rows = calls.associateBy { it.program.name }
        return required.map { rows.getValue(it).index }
    }

    fun continuation(index: Int, extraBinders: Int, replies: List<LymTerm>): LymTerm {
        check(replies.size == index)
        // The source arguments and each actual registration reply are in the same outer telescope.
        val arguments = List(context.size) { position -> bound(context.size + extraBinders - 1 - position) }
        return registrations[index].next.instantiateArguments(arguments + replies)
    }
}

internal sealed interface EffectRegistration {
    val next: LymTerm.Lam

    class Single(
        val row: EffectCodeRow, val slot: LymTerm, val binding: LymTerm,
        private val capture: LymTerm, override val next: LymTerm.Lam,
    ) : EffectRegistration {
        fun environment(replies: List<LymTerm>): LymTerm = capture.instantiateArguments(replies)
    }

    class Group(
        val environment: LymTerm, val group: LymTerm, val slots: LymTerm, val bindings: LymTerm,
        val members: List<EffectGroupRow>, override val next: LymTerm.Lam,
    ) : EffectRegistration
}

internal sealed interface EffectDeploymentRow {
    val index: Int
    val code: LymTerm
}

internal sealed interface EffectNamedRow : EffectDeploymentRow {
    val program: CheckedEffectProgram
    val owner: LymTerm
    val readyType: LymTerm
    val adapter: LymTerm
    val resultFamily: LymTerm.Lam
    /** Hidden arguments of the same worker as [adapter], open under its capture binder. */
    val workerPrefix: List<LymTerm>
}

internal class EffectCodeRow(
    override val program: CheckedEffectProgram, override val index: Int, override val code: LymTerm,
    override val owner: LymTerm, override val readyType: LymTerm, override val adapter: LymTerm,
    override val workerPrefix: List<LymTerm>,
    override val resultFamily: LymTerm.Lam,
    val dependencies: List<EffectNamedRow>, val loops: List<EffectGroupLoop>, val captureTypes: List<LymTerm>,
) : EffectNamedRow

internal class EffectRecursiveRow(
    override val program: CheckedEffectProgram, override val index: Int, override val code: LymTerm,
    override val owner: LymTerm, override val readyType: LymTerm, override val signature: RecursiveSignature,
    override val member: LymTerm, override val adapter: LymTerm, override val workerPrefix: List<LymTerm>,
) : EffectNamedRow, EffectGroupRow {
    override val name: LName get() = program.sir.name
    override val resultFamily: LymTerm.Lam get() = signature.family
}

internal sealed interface EffectGroupRow : EffectDeploymentRow {
    val name: LName
    val program: CheckedEffectProgram
    val signature: RecursiveSignature
    val member: LymTerm
}

internal class EffectGroupLoop(
    override val program: CheckedEffectProgram,
    override val index: Int, override val code: LymTerm,
    override val signature: RecursiveSignature, override val member: LymTerm,
    override val name: LName, val workerPrefix: List<LymTerm>, val ordinal: Int,
) : EffectGroupRow

internal data class RecursiveSignature(val family: LymTerm.Lam) {
    val argument: LymTerm get() = family.domain
}

private sealed interface EffectDeployment {
    class Single(val row: EffectCodeRow) : EffectDeployment
    class Group(
        val members: List<EffectGroupRow>, val dependencies: List<EffectNamedRow>, val factories: List<BoundFactoryKey>,
        val callbacks: List<EffectCallInstance>, val adapters: List<AdaptedEffectCallback>,
        val fields: List<LymTerm>, val environment: LymTerm,
    ) : EffectDeployment
}

private sealed interface PreparedRegistration {
    val readyType: LymTerm

    data class Single(val row: EffectCodeRow, val slot: LymTerm, val binding: LymTerm, val capture: LymTerm) :
        PreparedRegistration {
        override val readyType: LymTerm get() = row.readyType
    }

    class Group(
        override val readyType: LymTerm, val environment: LymTerm, val group: LymTerm, val slots: LymTerm, val bindings: LymTerm,
        val members: List<EffectGroupRow>,
    ) : PreparedRegistration
}

internal class IssuedRow(val depth: Int, val value: LymTerm)

private data class BoundFactoryKey(
    val target: EffectCallInstance, val allocationSlot: LName?, val workerCarrier: LymTerm?, val signature: LymTerm,
)

private class BoundMethodRow(
    val name: LName, val index: Int, val method: EffectBoundMethod, val program: CheckedEffectProgram,
    val code: LymTerm, val parameters: List<LymTerm>, val worker: LymTerm,
)

private class IssuedFactory(val ticket: LymTerm, val row: BoundMethodRow, val bindingOperands: List<LymTerm>)

private class CallbackFactoryRow(
    val callback: RegisteredEffectCallback, val target: EffectNamedRow, val code: LymTerm,
    val operands: List<LymTerm>, val type: LymTerm,
)

private class IssuedCallbackFactory(val ticket: LymTerm, select: () -> LymTerm) {
    val selection: LymTerm by lazy(select)
}

private fun natural(value: Int): LymTerm = CorePrelude.natLiteral(BigInteger.valueOf(value.toLong()))

internal fun coreList(type: LymTerm, levels: List<CoreLevel>, values: List<LymTerm>): LymTerm =
    values.foldRight(applyConstant(LName("lym.core.List.nil"), levels, listOf(type))) { value, later ->
        listCons(type, levels, value, later)
    }

private fun listCons(type: LymTerm, levels: List<CoreLevel>, value: LymTerm, tail: LymTerm): LymTerm =
    applyConstant(LName("lym.core.List.cons"), levels, listOf(type, value, tail))

private fun linking(name: String, vararg arguments: LymTerm): LymTerm =
    applyConstant(preludeName("lym.program.linking.$name"), rank, arguments.toList())

private fun computation(name: String, vararg arguments: LymTerm): LymTerm =
    applyConstant(preludeName("lym.program.computation.$name"), rank, arguments.toList())
