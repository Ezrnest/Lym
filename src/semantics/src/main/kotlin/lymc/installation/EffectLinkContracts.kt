package lymc.installation

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.termDependencies
import lymc.core.trustedAxiomsOf
import lymc.core.weaken
import lymc.signature.preludeMember
import lymc.sir.SirFieldPostKind

private val semantics = LName("lym.program.semantics")
private val liveState = semantics.child("LiveState")
private val callable = semantics.child("callable")
private val selectedWorkerFrom = callable.child("SelectedWorkerFrom")
private val linking = LName("lym.program.linking")
private val rank = listOf(level(0))

internal fun checkEffectLinkAccess(image: EffectDispatchImage, body: EffectLinkBody): CheckedLinkedAccess {
    val access = checkNotNull(image.entry.dataAccess)
    if (access is CheckedEffectAccess.Worker && access.linked?.callbackAccess?.isNotEmpty() == true) {
        throw CoreKernelException("standalone access checking for '${image.entry.sir.name}' needs registered callback arguments")
    }
    if (access.virtualAdmissions.isNotEmpty()) {
        throw CoreKernelException("standalone access checking for '${image.entry.sir.name}' needs its actual virtual receiver receipts")
    }
    val boundary = access.policy.boundary
    val entry = EffectEntryProof(image, body, boundary.selectors)
    val context = entry.context
    val frozen = (boundary.selectors.size downTo 1).map(::bound)
    val terms = boundary.at(rank.single(), image.system, entry.arguments.take(image.entry.sir.arguments.parameterTypes.size), frozen)
    val required = LymTerm.App(terms.pre, entry.heapAt(context))
    val facts = context.extend("entryFacts", required)
    fun onEntry(grant: LymTerm) = apply(callable.child("entryPlaces"),
        listOf(image.system, entry.heapAt(facts), grant.weaken(1)))
    val reads = onEntry(terms.reads)
    val writes = onEntry(terms.writes)
    val linked = entry.linkedAt(facts)
    val result = entry.resultAt(facts)
    val cursor = apply(semantics.child("entryCursor"), image.ambient + listOf(result, linked, entry.beforeAt(facts)))
    val proposition = apply(semantics.child("EntryDataBound"), image.ambient + listOf(result, linked, reads, writes, cursor))
    val proof = entry.fromRegistrations(facts, linking.child("entryDataInstallLinkedName"), listOf(reads, writes),
        groupRule = linking.child("entryDataInstallGroupMembers")) { placed ->
        val extra = placed.scope.size - context.size
        val source = entry.arguments.map { it.weaken(extra) }
        val frozenHere = frozen.map { it.weaken(extra) }
        val slot = body.entrySlot
        val law = if (slot != null) {
            // The access law binds worker arguments individually, then entry
            // selectors. It packs the arguments for the invocation internally.
            (source + frozenHere).fold(placed.contracts.access(slot), LymTerm::App)
        } else {
            check(access is CheckedEffectAccess.Worker)
            val certificate = applyConstant(access.theorem, emptyList(), placed.workerArguments(source) + frozenHere)
            val requirements = access.linked
            if (requirements == null) {
                val local = AccessBoundaryTerms(terms.reads.weaken(extra), terms.writes.weaken(extra), terms.pre.weaken(extra))
                linkPortableWorkerAccess(rank, placed.lawParameters, placed.worker(source), local, certificate, frozenHere.isNotEmpty())
            } else {
                placed.premises(requirements, placed.contracts::access).fold(certificate, LymTerm::App)
            }
        }
        listOf(placed.state, placed.same, bound(extra - 1)).fold(law, LymTerm::App)
    }
    val checked = checkLinkProof(image.kernel, facts, proposition, proof)
    return CheckedLinkedAccess(checked.proposition, checked.proof, checked.axioms)
}

internal fun checkEffectLinkNormalExits(
    image: EffectDispatchImage, body: EffectLinkBody, checkRegisteredAccess: Boolean = false,
): CheckedLinkedNormalExits {
    val normal = checkNotNull(image.entry.normalExits)
    if (normalCallbackParameters(image.entry.sourceInterface.arguments).isNotEmpty()) {
        throw CoreKernelException("standalone normal-exit checking for '${image.entry.sir.name}' needs registered callback arguments")
    }
    if (image.entry.nominalNormalAdmissions().isNotEmpty()) {
        throw CoreKernelException("standalone normal-exit checking for '${image.entry.sir.name}' needs admitted nominal arguments")
    }
    if (image.entry.fieldCallbackNormalAdmissions().isNotEmpty()) {
        throw CoreKernelException("standalone normal-exit checking for '${image.entry.sir.name}' needs checked callback field receipts")
    }
    val entry = EffectEntryProof(image, body)
    val context = entry.context
    val proposition = apply(semantics.child("EntryNormalExits"), image.ambient + listOf(body.result, image.linked(body.result, body.program)))
    val proof = entry.fromRegistrations(context, linking.child("entryNormalInstallLinkedName"), emptyList(),
        groupRule = linking.child("entryNormalInstallGroupMembers")) { placed ->
        // Even a root without a data range can deploy a callee that promises one.
        if (checkRegisteredAccess) {
            for (registration in body.registrations) {
                val rows = when (registration) {
                    is EffectRegistration.Single -> listOf(registration.row)
                    is EffectRegistration.Group -> registration.members.filterIsInstance<EffectRecursiveRow>()
                }
                for (row in rows) if (row.program.dataAccess != null) placed.contracts.checkAccess(row.index)
            }
        }
        val source = entry.arguments.map { it.weaken(placed.scope.size - context.size) }
        val slot = body.entrySlot
        val law = if (slot != null) {
            LymTerm.App(placed.contracts.normal(slot), image.entry.sir.arguments.pack(source, image::accessor))
        } else {
            val certificate = applyConstant(normal.theorem, emptyList(), placed.workerArguments(source))
            when (normal) {
                is CheckedEffectNormal.Portable -> linkPortableWorkerNormal(placed.lawParameters, placed.worker(source), certificate)
                is CheckedEffectNormal.Linked -> placed.premises(normal.requirements, placed.contracts::normal).fold(certificate, LymTerm::App)
                is CheckedEffectNormal.Group -> error("a conditional group certificate needs actual group deployment")
            }
        }
        LymTerm.App(LymTerm.App(law, placed.state), placed.same)
    }
    val checked = checkLinkProof(image.kernel, body.context, proposition, LymTerm.Lam("before", entry.stateType, proof))
    return CheckedLinkedNormalExits(checked.proposition, checked.proof, checked.axioms)
}

internal fun checkEffectLinkPurity(image: EffectDispatchImage, body: EffectLinkBody): CheckedLinkedPurity {
    val purity = checkNotNull(image.entry.purity)
    val entry = EffectEntryProof(image, body)
    val context = entry.context
    val parameters = entry.parametersAt(context)
    val proposition = apply(linking.child("EntryNameInstallRequests"), parameters + listOf(body.program.weaken(1), entry.beforeAt(context)))
    val proof = entry.fromRegistrations(context, linking.child("entryRequestsInstallLinkedName"), emptyList()) { placed ->
        val source = entry.arguments.map { it.weaken(placed.scope.size - context.size) }
        val worker = placed.worker(source)
        val certificate = applyConstant(purity.theorem, emptyList(), placed.workerArguments(source))
        val requirements = purity.linked
        val law = if (requirements == null) {
            linkPortableWorkerRequests(placed.lawParameters, worker, certificate, rank.single())
        } else {
            placed.premises(requirements, placed.contracts::purity).fold(certificate, LymTerm::App)
        }
        val workerRequests = LymTerm.App(LymTerm.App(law, placed.state), placed.same)
        apply(linking.child("entryNamesInstalled"), entry.parametersAt(placed.scope) + listOf(worker, placed.state, workerRequests))
    }
    val checked = checkLinkProof(image.kernel, body.context, LymTerm.Pi("before", entry.stateType, proposition),
        LymTerm.Lam("before", entry.stateType, proof))
    return CheckedLinkedPurity(checked.proposition, checked.proof, checked.axioms)
}

/** Close the field law across the entry's actual name issuance and factory bindings. */
internal fun checkLinkedFieldPostcondition(
    image: EffectDispatchImage, body: EffectLinkBody, certified: CheckedEffectFieldPost,
): CheckedLinkedFieldPostcondition {
    val condition = certified.condition
    val old = condition.claim.kind == SirFieldPostKind.OLD
    val entry = EffectEntryProof(image, body, if (old) listOf(condition.field.type) else emptyList())
    val context = entry.context
    val terms = nominalFieldPostConditions(image.system, image.error, entry.resultAt(context), condition.at(entry.arguments),
        if (old) bound(1) else null)
    val required = LymTerm.App(terms.pre, entry.heapAt(context))
    val facts = context.extend("entryFacts", required)
    val post = terms.post.weaken(1)
    val result = entry.resultAt(facts)
    val exit = apply(LName("lym.program.computation.Exit"), listOf(image.error, result))
    val proposition = apply(semantics.child("EntryExitLawAt"), image.ambient + listOf(result,
        entry.linkedAt(facts), exit, LymTerm.Lam(exit, bound(0)), post, entry.beforeAt(facts)))
    val proof = entry.fromRegistrations(facts, linking.child("entryExitInstallLinkedName"), listOf(post)) { placed ->
        val extra = placed.scope.size - context.size
        val source = entry.arguments.map { it.weaken(extra) }
        val oldValue = if (old) listOf(bound(extra + 1)) else emptyList()
        val certificate = applyConstant(certified.theorem, emptyList(), placed.workerArguments(source) + oldValue)
        val requirements = certified.linked
        val law = if (requirements == null) {
            val local = NominalFieldPostConditions(terms.pre.weaken(extra), terms.post.weaken(extra))
            linkPortableFieldPost(placed.lawParameters, placed.worker(source), local, certificate)
        } else {
            placed.premises(requirements.worker) { index ->
                placed.contracts.fieldPosts(index, requirements)
            }.fold(certificate, LymTerm::App)
        }
        listOf(placed.state, placed.same, bound(extra - 1)).fold(law, LymTerm::App)
    }
    val checked = checkLinkProof(image.kernel, facts, proposition, proof)
    return CheckedLinkedFieldPostcondition(condition.claim, checked.proposition, checked.proof, checked.axioms)
}

/** Close the installed worker's premises with the registration prefix of the same dispatch image. */
private class EffectEntryProof(
    private val image: EffectDispatchImage, private val body: EffectLinkBody, selectors: List<LymTerm> = emptyList(),
) {
    private val checker = image.kernel
    private val live = listOf(image.system, image.key, image.shape)
    private val heapField = image.accessor(liveState.child("heap"))
    val stateType = apply(semantics.child("EntryState"), image.ambient + image.table)
    val context = selectors.fold(body.context) { scope, type -> scope.extend("frozen", type) }.extend("before", stateType)
    val arguments = body.arguments.map { it.weaken(context.size - body.context.size) }

    fun beforeAt(scope: CoreContext): LymTerm = bound(scope.size - context.size)
    fun heapAt(scope: CoreContext): LymTerm = apply(heapField, live + beforeAt(scope))
    fun resultAt(scope: CoreContext): LymTerm = body.result.weaken(scope.size - body.context.size)
    fun parametersAt(scope: CoreContext): List<LymTerm> = image.ambient + listOf(resultAt(scope), image.table)
    fun linkedAt(scope: CoreContext): LymTerm = image.linked(resultAt(scope), body.program.weaken(scope.size - body.context.size))

    private fun state(scope: CoreContext, issued: IssuedRegistration): LymTerm =
        apply(liveState.child("intro"), live + listOf(reference(scope, issued.registry), heapAt(scope)))

    inner class PlacedWorker(val scope: CoreContext, private val issued: List<IssuedRegistration>) {
        private val last = issued.lastOrNull()
        val state = last?.let { state(scope, it) } ?: beforeAt(scope)
        val base = last?.let { reference(scope, it.registry) }
            ?: apply(image.accessor(liveState.child("table")), live + state)
        val same = apply(semantics.child("RegistryGrowth").child("same"), live + base)
        val lawParameters = parametersAt(scope) + base
        private val replies = repliesAt(scope, issued)
        private val names = body.names(replies)
        private val capabilities = image.capabilities(body.targets, names)
        private val groups by lazy {
            buildMap {
                for ((index, stage) in body.registrations.withIndex()) {
                    if (stage !is EffectRegistration.Group) continue
                    val group = stage.group.instantiateArguments(replies.take(index))
                    val actual = issued[index]
                    val registered = reference(scope, actual.ready)
                    val parameters = image.ambient + listOf(stage.environment, group, registered)
                    put(index, LinkedGroupDeployment(stage.members, stage.environment, group,
                        apply(linking.preludeMember("registeredGroupStart"), parameters),
                        apply(linking.preludeMember("registeredGroupCapture"), parameters),
                        registered, reference(scope, actual.registry), reference(scope, actual.evidence), growth[index]))
                }
            }
        }
        val contracts by lazy {
            val rows = buildMap {
                for ((index, stage) in body.registrations.withIndex()) {
                    when (stage) {
                        is EffectRegistration.Single -> put(stage.row.index, RegisteredCode(stage.row, stage.environment(replies.take(index))))
                        is EffectRegistration.Group -> {
                            val capture = groups.getValue(index).capture
                            for (row in stage.members.filterIsInstance<EffectNamedRow>()) put(row.index, RegisteredCode(row, capture))
                        }
                    }
                }
            }
            EffectRegisteredContracts(image, scope, rows, names, base, ::selection) { slot ->
                groups.getValue(body.stagesBySlot.getValue(slot))
            }
        }
        private val growth = MutableList<LymTerm>(issued.size) { same }.also { suffix ->
            for (index in issued.lastIndex - 1 downTo 0) {
                val middle = issued[index + 1]
                suffix[index] = apply(semantics.child("concatenateGrowth"), live + listOf(
                    reference(scope, issued[index].registry), reference(scope, middle.registry), base,
                    reference(scope, middle.growth), suffix[index + 1]))
            }
        }

        fun workerArguments(source: List<LymTerm>): List<LymTerm> =
            image.workerArguments(image.entry, capabilities, body.loops.map { names.getValue(it.index) }, source)

        fun premises(requirements: LinkedWorkerRequirements, direct: (Int) -> LymTerm): List<LymTerm> {
            val targets = requirements.calls.map { it.target }
            val slots = targets.zip(body.targetSlots(targets)).toMap()
            val loops = body.loops.associateBy { it.ordinal }
            return image.linkedPremises(image.entry, requirements, base, { direct(slots.getValue(it)) },
                { selection(loops.getValue(it).index) }, returnedClosure = { contracts.returnedClosure(slots.getValue(it)) })
        }

        fun worker(source: List<LymTerm>): LymTerm = applyConstant(image.entry.sir.name, emptyList(), workerArguments(source))

        fun selection(index: Int): LymTerm {
            val stage = body.stagesBySlot.getValue(index)
            val def = body.registrations[stage]
            val issuedHere = issued[stage]
            val evidence = reference(scope, issuedHere.evidence)
            val initial = when (def) {
                is EffectRegistration.Single -> apply(callable.child("selectedWorkerFromBoundName"), image.ambient + listOf(image.table,
                    def.row.code, def.environment(replies.take(stage)), names.getValue(index), reference(scope, issuedHere.registry), evidence))
                is EffectRegistration.Group -> {
                    val position = def.members.indexOfFirst { it.index == index }
                    val member = CorePrelude.natLiteral(BigInteger.valueOf(position.toLong()))
                    LymTerm.App(LymTerm.App(evidence, member), LymTerm.Const(LName("lym.core.True.intro")))
                }
            }
            if (stage == issued.lastIndex) return initial
            return carryWorkerSelection(checker, scope, initial, base, growth[stage])
        }
    }

    fun fromRegistrations(
        root: CoreContext, rule: LName, parameters: List<LymTerm>, groupRule: LName? = null,
        terminal: (PlacedWorker) -> LymTerm,
    ): LymTerm {
        fun prove(scope: CoreContext, issued: List<IssuedRegistration>): LymTerm {
            val index = issued.size
            val stage = body.registrations.getOrNull(index) ?: return terminal(PlacedWorker(scope, issued))
            val replies = repliesAt(scope, issued)
            val before = issued.lastOrNull()?.let { state(scope, it) } ?: beforeAt(scope)
            val local = parameters.map { it.weaken(scope.size - root.size) }
            val entry = parametersAt(scope)
            val continuation = body.continuation(index, scope.size - body.context.size, replies)
            val step = when (stage) {
                is EffectRegistration.Single -> {
                    val operands = listOf(stage.slot, stage.binding, stage.environment(replies), continuation, before)
                    apply(rule, entry + stage.row.code + local + operands)
                }
                is EffectRegistration.Group -> apply(groupRule ?: reject("linked contract has no recursive group registration law"),
                    entry + local + listOf(stage.environment, stage.group.instantiateArguments(replies), stage.slots, stage.bindings,
                        continuation, before))
            }
            val later = checker.whnf(scope, checker.infer(scope, step)) as? LymTerm.Pi
                ?: reject("registration law lacks a continuation")
            var after = scope
            var rest = later.domain
            val registrationBinders = if (stage is EffectRegistration.Group) 5 else 4
            repeat(registrationBinders) {
                val binder = checker.whnf(after, rest) as? LymTerm.Pi
                    ?: reject("registration continuation lacks its checked reply evidence")
                after = after.extend(binder.nameHint, binder.domain)
                rest = binder.codomain
            }
            val issuedHere = IssuedRegistration(scope.size, scope.size + 1, scope.size + 2, scope.size + 3)
            var tail = prove(after, issued + issuedHere)
            repeat(registrationBinders) { offset ->
                val binder = checkNotNull(after.lookup(offset))
                tail = LymTerm.Lam(binder.nameHint, binder.type, tail)
            }
            return LymTerm.App(step, tail)
        }
        return prove(root, emptyList())
    }

    private fun repliesAt(scope: CoreContext, issued: List<IssuedRegistration>): List<LymTerm> =
        issued.map { reference(scope, it.ready) }

    private fun reject(message: String): Nothing =
        throw CoreKernelException("execution entry '${image.entry.sir.name}' linked certificate: $message")
}

private data class IssuedRegistration(val ready: Int, val registry: Int, val growth: Int, val evidence: Int)
internal data class CheckedLinkProof(val proposition: LymTerm, val proof: LymTerm, val axioms: Set<LName>)

internal fun carryWorkerSelection(
    checker: LymKernel, scope: CoreContext, selected: LymTerm, registry: LymTerm, growth: LymTerm,
): LymTerm {
    val type = checker.infer(scope, selected).constantApplication()
        ?.takeIf { it.first.name == selectedWorkerFrom && it.second.size == 8 }
        ?: throw CoreKernelException("registration did not yield an exact worker selection")
    return applyConstant(callable.child("selectedWorkerAfterGrowth"), type.first.levels,
        type.second + listOf(registry, selected, growth))
}

internal fun checkLinkProof(checker: LymKernel, scope: CoreContext, claim: LymTerm, evidence: LymTerm): CheckedLinkProof {
    var proposition = claim
    var proof = evidence
    repeat(scope.size) { index ->
        val binder = checkNotNull(scope.lookup(index))
        proposition = LymTerm.Pi(binder.nameHint, binder.type, proposition)
        proof = LymTerm.Lam(binder.nameHint, binder.type, proof)
    }
    checker.checkTerm(CoreContext.empty, proof, proposition)
    val axioms = checker.environment.trustedAxiomsOf(termDependencies(proposition, proof))
    return CheckedLinkProof(proposition, proof, axioms)
}
private fun reference(scope: CoreContext, slot: Int): LymTerm = bound(scope.size - 1 - slot)
private fun apply(name: LName, args: List<LymTerm>) = applyConstant(name, rank, args)
