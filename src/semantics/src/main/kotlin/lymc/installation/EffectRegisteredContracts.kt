package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.weaken
import lymc.sir.EffectCallInstance
import lymc.sir.EffectCallPacketArguments

private val rank = listOf(level(0))
private val semantics = LName("lym.program.semantics")
private val callable = semantics.child("callable")
private val workerDataAccessWithEntry = semantics.child("workerDataAccessWithEntry")
private val linkedWorkerExistingNormal = callable.child("linkedWorkerExistingNormal")
private val linkedWorkerInvokeAccess = callable.child("linkedWorkerInvokeAccess")
private val linkedWorkerInvokeRequests = callable.child("linkedWorkerInvokeRequests")

internal class RegisteredCode(val row: EffectNamedRow, val capture: LymTerm)

/** Instantiate installed contracts using the names and captures from this registration prefix. */
internal class EffectRegisteredContracts(
    private val image: EffectDispatchImage,
    private val scope: CoreContext,
    private val rows: Map<Int, RegisteredCode>,
    private val names: Map<Int, LymTerm>,
    private val base: LymTerm,
    private val select: (Int) -> LymTerm,
    private val groupAt: (Int) -> LinkedGroupDeployment,
) {
    private val normalLaws = mutableMapOf<Int, LymTerm>()
    private val returnedClosureLaws = mutableMapOf<Int, LymTerm>()
    private val measuredFieldLaws = mutableMapOf<Int, LymTerm>()
    private val purityLaws = mutableMapOf<Int, LymTerm>()
    private val accessLaws = mutableMapOf<Int, LymTerm>()
    private val fieldPostLaws = mutableMapOf<Pair<Int, Int>, LymTerm>()
    private val groupNormalLaws = mutableMapOf<Set<Int>, GroupNormalLink>()
    private val slotsByName by lazy { rows.values.associate { it.row.program.name to it.row.index } }

    fun reference(index: Int): LinkedCallReference {
        val row = named(index)
        val sir = row.program.sir
        val source = row.program.sourceInterface
        val arguments = source.arguments
        val family = row.resultFamily
        return LinkedCallReference(image.system, image.error, image.table, base, family.domain,
            family, row.code, names.getValue(index), EffectCallInstance(sir.name), arguments, source.returnType, level(0),
            callbackParameters = normalCallbackParameters(arguments), nominalAdmissions = row.program.nominalNormalAdmissions(),
            fieldAdmissions = row.program.fieldCallbackNormalAdmissions(), returnedMeasuredField = row.program.returnedMeasuredField)
    }

    fun normal(index: Int): LymTerm = normalLaws.getOrPut(index) {
        val row = named(index)
        val checked = row.program.normalExits ?: reject(row, "missing checked #nothrow proof")
        when (checked) {
            is CheckedEffectNormal.Portable -> withPublicNominalReceipts(reference(index),
                invocationLaw(index, checked.theorem, null, ::normal, ::linkPortableWorkerNormal, linkedWorkerInvokeNormal))
            is CheckedEffectNormal.Linked -> {
                val call = reference(index)
                if (call.callbackParameters.isEmpty() && !call.hasEntryAdmissions) {
                    invocationLaw(index, checked.theorem, checked.requirements, ::normal, ::linkPortableWorkerNormal, linkedWorkerInvokeNormal)
                } else {
                    normalWithReceipts(index, call, checked)
                }
            }
            is CheckedEffectNormal.Group -> {
                val group = groupAt(index)
                val admitted = normalGroupMembers(index, group)
                val laws = groupNormalLaws.getOrPut(admitted) { GroupNormalLink(image, scope, base, group, admitted, this) }
                val call = reference(index)
                val member = row as EffectRecursiveRow
                if (call.callbackParameters.isNotEmpty()) {
                    return@getOrPut abstractReceiptCall(scope, call) { binding ->
                        laws.statefulInvocation(member, binding.packet, binding.scope.size - scope.size,
                            binding.registry, binding.growth, binding.receipts)
                            ?: reject(row, "callback parameters need a linked group proof")
                    }
                }
                val packed = bound(0)
                val law = laws.statefulInvocation(member, packed, 1, base.weaken(1), registrySame(base.weaken(1)), emptyList()) ?: run {
                    val invoked = invokeArguments(call.weaken(1), capturedWorker(index).weaken(1), packed)
                    applyConstant(linkedWorkerInvokeNormal, rank,
                        invoked + listOf(select(index).weaken(1), laws.statelessWorker(member, packed, checked.member)))
                }
                withPublicNominalReceipts(call, LymTerm.Lam("argument", call.argumentType, law))
            }
        }
    }

    /** A proof that holds for every entry also holds at entries satisfying the public admissions. */
    private fun withPublicNominalReceipts(call: LinkedCallReference, law: LymTerm): LymTerm {
        if (!call.hasEntryAdmissions) return law
        return abstractReceiptCall(scope, call) { binding ->
            listOf(binding.packet, checkNotNull(binding.before), binding.growth)
                .fold(law.weaken(binding.scope.size - scope.size), LymTerm::App)
        }
    }

    private fun normalWithReceipts(index: Int, reference: LinkedCallReference, checked: CheckedEffectNormal.Linked): LymTerm =
        abstractReceiptCall(scope, reference) { binding ->
            val depth = binding.scope.size - scope.size
            val call = reference.weaken(depth).copy(base = binding.registry)
            val worker = capturedWorker(index).weaken(depth)
            val row = named(index)
            val arguments = call.arguments.decode(binding.packet, image::accessor)
            val certificate = applyConstant(checked.theorem, emptyList(), certificateArguments(row, arguments, depth))
            val premises = receiptPremises(row, checked.requirements, binding)
            val selectHere = selectionAfterGrowth(index, binding.scope, call.base, binding.growth)
            val before = binding.before
            if (before != null) {
                val same = registrySame(call.base)
                val checkedAdmissions = checked.requirements.nominalAdmissions.isNotEmpty() || checked.requirements.fieldAdmissions.isNotEmpty()
                val receipts = binding.receipts.takeIf { checkedAdmissions }.orEmpty()
                val child = (premises + listOf(before, same) + receipts).fold(certificate, LymTerm::App)
                val selected = LymTerm.App(LymTerm.App(selectHere, before), same)
                return@abstractReceiptCall applyConstant(linkedWorkerInvokeNormalAt, call.rank,
                    invokeArguments(call, worker, binding.packet, atBase = false) +
                        listOf(before, selected, child))
            }
            val child = (premises + binding.receipts).fold(certificate, LymTerm::App)
            applyConstant(linkedWorkerInvokeNormal, call.rank, invokeArguments(call, worker, binding.packet) + listOf(selectHere, child))
        }

    private fun receiptPremises(row: EffectNamedRow, requirements: LinkedWorkerRequirements, binding: ReceiptCall): List<LymTerm> =
        workerPremises(row, requirements, binding.registry,
            dependencyLaw = { normalAfterGrowth(it, binding.scope, binding.registry, binding.growth) },
            returnedClosure = { returnedClosureAfterGrowth(it, binding.scope, binding.registry, binding.growth) },
            loopLaw = { selectionAfterGrowth(it, binding.scope, binding.registry, binding.growth) })

    private fun registrySame(registry: LymTerm): LymTerm = applyConstant(sameNormalRegistry, rank,
        linkedNormalRegistryIndices(image.system, image.error, image.table, level(0)) + registry)

    fun normalAfterGrowth(index: Int, context: CoreContext, registry: LymTerm, growth: LymTerm): LymTerm {
        val depth = context.size - scope.size
        val previous = reference(index).weaken(depth)
        val law = normal(index).weaken(depth)
        if (previous.callbackParameters.isEmpty() && !previous.hasEntryAdmissions) {
            val call = previous.weaken(1)
            val packet = bound(0)
            val result = LymTerm.App(call.resultFamily, packet)
            val transported = applyConstant(linkedWorkerNormalAfterGrowth, call.rank,
                listOf(call.system, call.error, result, call.table, call.base, registry.weaken(1), call.invoke(packet),
                    LymTerm.App(law.weaken(1), packet), growth.weaken(1)))
            return LymTerm.Lam("argument", previous.argumentType, transported)
        }
        return carryReceiptLaw(context, previous, registry, growth, law)
    }

    private fun carryReceiptLaw(
        context: CoreContext, previous: LinkedCallReference, registry: LymTerm, growth: LymTerm, law: LymTerm,
    ): LymTerm {
        return abstractReceiptCall(context, previous.copy(base = registry)) { binding ->
            val added = binding.scope.size - context.size
            val call = previous.weaken(added)
            val joined = applyConstant(semantics.child("concatenateGrowth"), call.rank,
                linkedNormalRegistryIndices(call.system, call.error, call.table, call.universe) +
                    listOf(call.base, registry.weaken(added), binding.registry, growth.weaken(added), binding.growth))
            (listOf(binding.packet, binding.before ?: binding.registry, joined) + binding.receipts).fold(law.weaken(added), LymTerm::App)
        }
    }

    fun returnedClosure(index: Int): LymTerm = returnedClosureLaws.getOrPut(index) {
        val row = named(index)
        val checked = row.program.returnedClosure ?: reject(row, "missing its returned callback evidence")
        val reference = reference(index)
        fun prove(binding: ReceiptCall?): LymTerm {
            val context = binding?.scope ?: scope.extend("argument", reference.argumentType)
            val depth = context.size - scope.size
            val call = reference.weaken(depth).let { if (binding == null) it else it.copy(base = binding.registry) }
            val packet = binding?.packet ?: bound(0)
            val arguments = call.arguments.decode(packet, image::accessor)
            val worker = capturedWorker(index).weaken(depth)
            val certificate = applyConstant(checked.theorem, emptyList(), certificateArguments(row, arguments, depth))
            val selection: LymTerm
            val child: LymTerm
            if (binding == null) {
                selection = select(index).weaken(depth)
                child = applyPremises(certificate, call, row, checked.requirements, depth, ::normal)
            } else {
                selection = selectionAfterGrowth(index, context, call.base, binding.growth)
                val premises = receiptPremises(row, checked.requirements, binding)
                child = (premises + binding.receipts).fold(certificate, LymTerm::App)
            }
            val signature = call.returnedClosureSignature(image.kernel, context, packet, image::accessor, checked.depth)
            val measured = call.returnedFieldGuarantee(image.kernel, context, packet, image::accessor)
            val post = ReturnedClosureContract(signature, checked.depth, measured?.property()).observation()
            return applyConstant(callable.child("linkedWorkerInvokeExitPostFrom"), call.rank,
                invokeArguments(call, worker, packet) + listOf(selection, post, child))
        }
        if (reference.callbackParameters.isEmpty()) LymTerm.Lam("argument", reference.argumentType, prove(null))
        else abstractReceiptCall(scope, reference, ::prove)
    }

    fun returnedClosureAfterGrowth(index: Int, context: CoreContext, registry: LymTerm, growth: LymTerm): LymTerm {
        val depth = context.size - scope.size
        val reference = reference(index).weaken(depth)
        if (reference.callbackParameters.isNotEmpty()) {
            return carryReceiptLaw(context, reference, registry, growth, returnedClosure(index).weaken(depth))
        }
        val call = reference.weaken(1)
        val packet = bound(0)
        val argumentsScope = context.extend("argument", reference.argumentType)
        val layers = named(index).program.returnedClosureDepth
        val signature = call.returnedClosureSignature(image.kernel, argumentsScope, packet, image::accessor, layers)
        val law = LymTerm.App(returnedClosure(index).weaken(depth + 1), packet)
        val measured = call.returnedFieldGuarantee(image.kernel, argumentsScope, packet, image::accessor)
        val contract = ReturnedClosureContract(signature, layers, measured?.property())
        val carried = applyConstant(contract.growthLaw, signature.levels,
            contract.indices + listOf(call.base, registry.weaken(1), call.invoke(packet), law, growth.weaken(1)))
        return LymTerm.Lam("argument", reference.argumentType, carried)
    }

    fun measuredFieldNormal(index: Int): LymTerm = measuredFieldLaws.getOrPut(index) {
        val row = named(index)
        val checked = row.program.measuredFieldNormal ?: reject(row, "missing checked measured callback body")
        val measured = LinkedMeasuredFieldInvocation(image.kernel, scope, reference(index), checked.field, image::accessor)
        val depth = measured.context.size - scope.size
        val call = measured.call
        val arguments = call.arguments.decode(measured.packet, image::accessor)
        val entry = measured.entry
        val program = capturedWorker(index).weaken(depth)
        val indices = certificateArguments(row, arguments, depth) + listOf(call.table, measured.issued,
            entry.point.handle, entry.before, entry.growth, entry.point.available, entry.point.prior)
        val body = applyConstant(checked.theorem, emptyList(), indices)
        val registry = linkedNormalStateRegistry(call.system, call.error, call.table, entry.before, call.universe, image::accessor)
        val growth = applyConstant(concatenateNormalRegistryGrowth, call.rank,
            linkedNormalRegistryIndices(call.system, call.error, call.table, call.universe) +
                listOf(call.base, measured.issued, registry, measured.issuedGrowth, entry.growth))
        val selected = LymTerm.App(LymTerm.App(select(index).weaken(depth), entry.before), growth)
        val law = applyConstant(linkedWorkerInvokeNormalAt, call.rank,
            invokeArguments(call, program, measured.packet, atBase = false) + listOf(entry.before, selected, body))
        measured.proof(law)
    }

    private fun selectionAfterGrowth(index: Int, context: CoreContext, registry: LymTerm, growth: LymTerm): LymTerm {
        val selected = select(index).weaken(context.size - scope.size)
        return carryWorkerSelection(image.kernel, context, selected, registry, growth)
    }

    private class ReceiptCall(
        val scope: CoreContext,
        val packet: LymTerm,
        val registry: LymTerm,
        val growth: LymTerm,
        val receipts: List<LymTerm>,
        val before: LymTerm? = null,
    )

    private fun abstractReceiptCall(
        start: CoreContext, reference: LinkedCallReference, prove: (ReceiptCall) -> LymTerm,
    ): LymTerm {
        if (reference.hasEntryAdmissions) {
            val call = reference.weaken(1)
            val packetScope = start.extend("argument", reference.argumentType)
            val arguments = call.arguments.decode(bound(0), image::accessor).values
            val fields = call.fieldAdmissions.at(image.kernel, packetScope, arguments, call.system, call.error, call.table, call.universe)
            val entry = LinkedNominalEntry(call.system, call.error, call.table, call.base, call.universe, image::accessor,
                call.nominalAdmissions, arguments, fields)
            val context = entry.open(packetScope)
            val added = entry.binders.size
            val body = prove(ReceiptCall(context, bound(added), entry.currentRegistry, entry.growth, entry.receipts, entry.before))
            return LymTerm.Lam("argument", reference.argumentType, entry.close(body))
        }
        val count = reference.callbackParameters.size
        var type = linkedInvocationNormalType(reference, image::accessor)
        var context = start
        repeat(3 + count) {
            val binder = type as LymTerm.Pi
            context = context.extend(binder.nameHint, binder.domain)
            type = binder.codomain
        }
        val receipts = (count - 1 downTo 0).map(::bound)
        var proof = prove(ReceiptCall(context, bound(count + 2), bound(count + 1), bound(count), receipts))
        repeat(3 + count) { index ->
            val binder = checkNotNull(context.lookup(index))
            proof = LymTerm.Lam(binder.nameHint, binder.type, proof)
        }
        return proof
    }

    fun purity(index: Int): LymTerm = purityLaws.getOrPut(index) {
        val row = named(index)
        val checked = row.program.purity ?: reject(row, "missing checked #pure proof")
        invocationLaw(index, checked.theorem, checked.linked, ::purity,
            { parameters, program, certificate -> linkPortableWorkerRequests(parameters, program, certificate, rank.single()) },
            linkedWorkerInvokeRequests, listOf(forbiddenRequests(image.system, rank.single())))
    }

    private fun invocationLaw(
        index: Int, theorem: LName, requirements: LinkedWorkerRequirements?, dependencyLaw: (Int) -> LymTerm,
        portable: (List<LymTerm>, LymTerm, LymTerm) -> LymTerm, rule: LName, policy: List<LymTerm> = emptyList(),
    ): LymTerm {
        val row = named(index)
        val reference = reference(index)
        val call = reference.weaken(1)
        val packed = bound(0)
        val worker = capturedWorker(index).weaken(1)
        val result = LymTerm.App(call.resultFamily, packed)
        val arguments = call.arguments.decode(packed, image::accessor)
        val certificate = applyConstant(theorem, emptyList(), certificateArguments(row, arguments, 1))
        val child = if (requirements == null) {
            portable(lawParameters(call, result), LymTerm.App(worker, packed), certificate)
        } else {
            applyPremises(certificate, call, row, requirements, 1, dependencyLaw)
        }
        val proof = applyConstant(rule, rank, invokeArguments(call, worker, packed) + policy + listOf(select(index).weaken(1), child))
        return LymTerm.Lam("argument", reference.argumentType, proof)
    }

    fun access(index: Int): LymTerm = accessLaws.getOrPut(index) {
        val row = named(index)
        val checked = row.program.dataAccess ?: reject(row, "missing checked #reads/#modifies proof")
        if (checked.virtualAdmissions.isNotEmpty()) reject(row, "needs checked access receipts for its actual virtual receiver parameters")
        val access = linkedInvocationAccess(reference(index), row.program, image::accessor)
        val call = access.call
        val depth = access.depth
        val packed = access.packet
        val frozen = access.frozen
        val worker = capturedWorker(index).weaken(depth)
        val program = LymTerm.App(worker, packed)
        val terms = access.terms
        val limits = listOf(terms.reads, terms.writes)
        val growth = access.growth
        val context = access.context(scope)
        val selected = if (growth == null) select(index).weaken(depth) else selectionAfterGrowth(index, context, call.base, growth)
        val child = when (checked) {
            is CheckedEffectAccess.Worker -> {
                val certificate = applyConstant(checked.theorem, emptyList(), certificateArguments(row, access.arguments, depth) + frozen)
                val requirements = checked.linked
                if (requirements == null) {
                    linkPortableWorkerAccess(call.rank, access.parameters, program, terms, certificate, frozen.isNotEmpty())
                } else {
                    val specialized = if (growth == null) {
                        applyPremises(certificate, call, row, requirements, depth, ::access)
                    } else {
                        val premises = workerPremises(row, requirements, call.base,
                            dependencyLaw = { accessAfterGrowth(it, context, call.base, growth) },
                            returnedClosure = { returnedClosureAfterGrowth(it, context, call.base, growth) },
                            loopLaw = { selectionAfterGrowth(it, context, call.base, growth) })
                        (premises + requirements.callbackAccess.map(access.receipts::getValue)).fold(certificate, LymTerm::App)
                    }
                    if (requirements.requiresWorkerSelection) LymTerm.App(specialized, selected) else specialized
                }
            }
            is CheckedEffectAccess.Group -> {
                val members = groupAt(index).members.filterIsInstance<EffectRecursiveRow>()
                if (members.map { it.name } != checked.identity.members ||
                    members.any { it.program.recursiveGroup !== checked.identity } || frozen.isNotEmpty()) {
                    reject(row, "requires its original registered access group")
                }
                val ambient = if (row.program.sir.coreErrorType == null) image.ambient else listOf(image.system)
                val arguments = ambient + members.map { reference(it.index).handle() } + image.table + base +
                    members.map { select(it.index) }
                applyConstant(checked.theorem, emptyList(), arguments.map { it.weaken(depth) } + packed)
            }
        }
        val proof = applyConstant(linkedWorkerInvokeAccess, rank, invokeArguments(call, worker, packed) + limits +
            listOf(terms.pre, selected, child))
        val allocation = (checked as? CheckedEffectAccess.Worker)?.allocation
        if (allocation == null) return@getOrPut access.close(proof)
        val actual = certificateArguments(row, access.arguments, depth)
        val fresh = applyConstant(linkedInvokeFreshReply, rank, invokeArguments(call, worker, packed) +
            listOf(selected, checkNotNull(terms.allocatedResult), allocation.workerLaw(access, actual)))
        access.close(access.claims.introduce(listOf(proof, fresh)))
    }

    private fun accessAfterGrowth(index: Int, context: CoreContext, registry: LymTerm, growth: LymTerm): LymTerm {
        val depth = context.size - scope.size
        val previous = reference(index).weaken(depth)
        val request = linkedInvocationAccess(previous.copy(base = registry), named(index).program, image::accessor)
        val call = request.call
        val prior = previous.base.weaken(request.depth)
        val law = (request.arguments.workerOperands + request.frozen)
            .fold(access(index).weaken(depth + request.depth), LymTerm::App)
        val later = request.growth
        val transported = if (later == null) {
            val (reads, writes, pre) = request.terms
            val prefix = listOf(call.system, call.error, request.result, call.table, prior, call.base)
            val invoke = call.invoke(request.packet)
            val grew = growth.weaken(request.depth)
            val claims = invocationAccessClaims(call.copy(base = prior), request.result, request.packet, request.terms)
            val bound = applyConstant(linkedWorkerAccessAfterGrowth, call.rank,
                prefix + listOf(reads, writes, invoke, pre, claims.member(law, 0), grew))
            val fresh = request.terms.allocatedResult?.let {
                applyConstant(freshReplyAfterGrowth, call.rank, prefix + listOf(invoke, it, claims.member(law, 1), grew))
            }
            request.claims.introduce(listOfNotNull(bound, fresh))
        } else {
            val joined = applyConstant(concatenateNormalRegistryGrowth, call.rank,
                linkedNormalRegistryIndices(call.system, call.error, call.table, call.universe) +
                    listOf(prior, registry.weaken(request.depth), call.base, growth.weaken(request.depth), later))
            (listOf(call.base, joined) + request.receipts.values).fold(law, LymTerm::App)
        }
        return request.close(transported)
    }

    fun checkAccess(index: Int) {
        val row = named(index)
        if (row.program.dataAccess == null) reject(row, "missing checked #reads/#modifies proof")
        val expected = linkedInvocationAccessType(reference(index), row.program, image::accessor)
        image.kernel.checkTerm(scope, access(index), expected)
    }

    fun fieldPosts(index: Int, requirements: LinkedFieldPostRequirements): LymTerm {
        val row = named(index)
        val bundle = registeredFieldPostBundle(reference(index), row.program, requirements, image::accessor)
        val proofs = bundle.clauses.zip(bundle.laws).map { (clause, law) ->
            fieldPostLaws.getOrPut(index to clause) {
                val checked = row.program.postconditions[clause]
                val worker = capturedWorker(index).weaken(law.depth)
                val declaration = applyConstant(checked.theorem, emptyList(),
                    certificateArguments(row, law.arguments, law.depth) + listOfNotNull(law.old))
                val linked = checked.linked
                val child = if (linked == null) {
                    linkPortableFieldPost(law.parameters, LymTerm.App(worker, law.packed), law.terms, declaration)
                } else {
                    applyPremises(declaration, law.call, row, linked.worker, law.depth) { dependency ->
                        fieldPosts(dependency, linked)
                    }
                }
                law.close(linkInvokedFieldPost(invokeArguments(law.call, worker, law.packed), law.terms,
                    select(index).weaken(law.depth), child))
            }
        }
        return bundle.introduce(proofs, if (bundle.hasNormal) normal(index) else null)
    }

    fun capturedWorker(index: Int): LymTerm =
        rows.getValue(index).let { LymTerm.App(it.row.adapter, it.capture) }

    fun normalCertificate(index: Int, theorem: LName, packed: LymTerm, depth: Int): LymTerm {
        val row = named(index)
        val arguments = row.program.sir.arguments.decode(packed, image::accessor)
        return applyConstant(theorem, emptyList(), certificateArguments(row, arguments, depth))
    }

    fun slotOf(name: LName): Int = slotsByName.getValue(name)

    private fun normalGroupMembers(index: Int, group: LinkedGroupDeployment): Set<Int> = buildSet {
        val byName = group.members.associateBy { it.name }
        val pending = ArrayDeque(listOf(group.members.single { it.index == index }))
        while (pending.isNotEmpty()) {
            val row = pending.removeFirst()
            if (!add(row.index)) continue
            row.normalCondition()?.calls?.peers?.mapTo(pending, byName::getValue)
        }
    }

    private fun certificateArguments(row: EffectNamedRow, arguments: EffectCallPacketArguments, depth: Int): List<LymTerm> {
        val capture = rows.getValue(row.index).capture
        val prefix = row.workerPrefix.map { it.instantiateArguments(listOf(capture)).weaken(depth) }
        val ambient = if (row.program.sir.coreErrorType == null) 2 else 1
        return prefix.take(ambient) + arguments.generics + prefix.drop(ambient) + arguments.declarationOperands
    }

    private fun applyPremises(
        certificate: LymTerm, call: LinkedCallReference, row: EffectNamedRow, requirements: LinkedWorkerRequirements, depth: Int,
        dependencyLaw: (Int) -> LymTerm,
    ): LymTerm = workerPremises(row, requirements, call.base, { dependencyLaw(it).weaken(depth) },
        { returnedClosure(it).weaken(depth) }, { select(it).weaken(depth) }, { measuredFieldNormal(it).weaken(depth) })
        .fold(certificate, LymTerm::App)

    private fun workerPremises(
        row: EffectNamedRow, requirements: LinkedWorkerRequirements, registry: LymTerm,
        dependencyLaw: (Int) -> LymTerm, returnedClosure: (Int) -> LymTerm, loopLaw: (Int) -> LymTerm,
        measuredField: (Int) -> LymTerm = ::measuredFieldNormal,
    ): List<LymTerm> {
        val dependencies = when (row) {
            is EffectCodeRow -> row.dependencies.associate { it.program.name to it.index }
            is EffectRecursiveRow -> row.program.directTargets.associateWith(::slotOf)
        }
        val loops = when (row) {
            is EffectCodeRow -> row.loops
            is EffectRecursiveRow -> groupAt(row.index).members.filterIsInstance<EffectGroupLoop>().filter { it.program === row.program }
        }.associateBy { it.ordinal }
        return image.linkedPremises(row.program, requirements, registry, directLaw = { target ->
            val dependency = dependencies[target] ?: reject(row, "no registered dependency '$target' for checked contract")
            if (requirements.measuredCalls.any { it.target == target }) measuredField(dependency) else dependencyLaw(dependency)
        }, loopSelection = { ordinal ->
            val loop = loops[ordinal] ?: reject(row, "no registered loop $ordinal for checked contract")
            loopLaw(loop.index)
        }, returnedClosure = { target -> returnedClosure(dependencies.getValue(target)) })
    }

    private fun named(index: Int): EffectNamedRow = rows[index]?.row
        ?: throw CoreKernelException("registered contract needs an installed worker certificate at code slot $index")

    private fun reject(row: EffectNamedRow, detail: String): Nothing =
        throw CoreKernelException("registered contract '${row.program.sir.name}': $detail")
}

internal fun linkPortableWorkerNormal(parameters: List<LymTerm>, program: LymTerm, certificate: LymTerm): LymTerm =
    applyConstant(linkedWorkerExistingNormal, rank, parameters + listOf(program, certificate))

internal fun linkPortableWorkerAccess(
    rank: List<CoreLevel>, parameters: List<LymTerm>, program: LymTerm, terms: AccessBoundaryTerms,
    certificate: LymTerm, hasFrozenSelectors: Boolean,
): LymTerm {
    val limits = listOf(terms.reads, terms.writes)
    val portable = if (hasFrozenSelectors) certificate else applyConstant(workerDataAccessWithEntry, rank,
        parameters.take(3) + limits + listOf(program, terms.pre, certificate))
    return applyConstant(linkedWorkerExistingAccess, rank, parameters + limits + listOf(program, terms.pre, portable))
}

private fun lawParameters(call: LinkedCallReference, result: LymTerm): List<LymTerm> =
    listOf(call.system, call.error, result, call.table, call.base)

private fun invokeArguments(call: LinkedCallReference, worker: LymTerm, packed: LymTerm, atBase: Boolean = true): List<LymTerm> {
    return listOf(call.system, call.error, call.table) + listOfNotNull(call.base.takeIf { atBase }) +
        listOf(call.argumentType, call.resultFamily, call.handle(), worker, packed)
}
