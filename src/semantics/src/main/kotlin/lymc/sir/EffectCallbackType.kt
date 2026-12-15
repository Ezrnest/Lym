package lymc.sir

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.max
import lymc.core.normalize
import lymc.core.substituteParams
import lymc.core.succ
import lymc.core.weaken
import lymc.core.withoutInnerBinders

/** Source callback signatures are independent of the ambient machine and code registry. */
object EffectCallbackType {
    val handle = LName("lym.program.computation.ClosureHandle")
    val nonthrowingIdentity = LName("lym.program.computation.nonthrowingHandleIdentity")
    val certified = LName("lym.program.computation.CallbackReturns")
    val ensures = LName("lym.program.computation.CallbackEnsures")

    /** A contract is part of the checked handle type, independent of the runtime registry. */
    fun withPost(bound: LymTerm, clause: LymTerm): LymTerm = apply(ensures, emptyList(), listOf(bound, clause))

    /** A pure view may forget only value clauses over an unchanged nonthrowing packet. */
    fun forgetValuePosts(type: LymTerm, local: LymTerm): LymTerm? {
        val shape = shape(type) ?: return null
        var index = shape.errorType
        if (index == publicError) return null
        while (index != publicError) {
            val (levels, operands) = index.callbackApplication(ensures, 2) ?: return null
            if (levels.isNotEmpty()) return null
            index = operands.first()
        }
        return apply(nonthrowingIdentity, listOf(shape.argumentUniverse, shape.resultUniverse),
            listOf(shape.errorType, shape.argumentType, shape.resultFamily, local))
    }

    /** Recover the exact operand, checking the complete operation, including both ranks. */
    internal fun valueViewLocal(types: CoreTypeQueries, scope: CoreContext, term: LymTerm): LymTerm.BVar? {
        val local = term.callbackApplication(nonthrowingIdentity, 4)?.second?.last() as? LymTerm.BVar ?: return null
        return local.takeIf { forgetValuePosts(types.whnf(scope, types.infer(scope, it)), it) == term }
    }

    private fun LymTerm.contractLayer(): List<LymTerm>? =
        (callbackApplication(ensures, 2) ?: callbackApplication(CallbackHeapContract.state, 2))
            ?.takeIf { it.first.isEmpty() }?.second

    private fun LymTerm.stateClause(): Boolean = callbackApplication(CallbackHeapContract.state, 2) != null

    private fun LymTerm.boundsLayer(): List<LymTerm>? =
        callbackApplication(CallbackBounds.family, 2)?.takeIf { it.first.isEmpty() }?.second

    private fun LymTerm.withoutGuards(): LymTerm {
        var index = CallbackGuards.inputs(boundsLayer()?.first() ?: this).body
        while (true) index = CallbackGuards.split(index)?.first ?: return index
    }

    private fun LymTerm.withoutBounds(): LymTerm {
        val raw = withoutGuards()
        return raw.callbackApplication(certified, 1)?.second?.single() ?: raw
    }

    fun exceptionBound(index: LymTerm): LymTerm {
        var current = index.withoutBounds()
        while (true) current = current.contractLayer()?.first() ?: return current
    }

    fun hasPosts(index: LymTerm): Boolean = index.withoutBounds().contractLayer() != null

    fun hasContract(index: LymTerm): Boolean =
        index.contractLayer() != null || index.boundsLayer() != null || CallbackGuards.split(index) != null ||
            CallbackGuards.inputs(index).paths.isNotEmpty() ||
            index.callbackApplication(certified, 1) != null

    val packet = LName("lym.core.Sigma")
    internal val publicError = LymTerm.Const(CorePrelude.NOTHING)
    val runtimeError = LymTerm.Const(LName("lym.core.RuntimeException"))

    /** Keep the admitted roots distinct. Their common nominal ancestor can admit unrelated failures. */
    fun errorBound(declared: List<LName>): LymTerm = declared.distinct().sorted().fold<LName, LymTerm>(runtimeError) { prior, name ->
        apply(CorePrelude.RESULT, listOf(level(0), level(0)), listOf(prior, LymTerm.Const(name)))
    }

    // A public bound alone never establishes a normal exit. The registry must supply a receipt
    // for the actual binding, even when its checked worker has a stronger guarantee.
    fun supportsBound(error: LymTerm): Boolean {
        var root = exceptionBound(error)
        if (root == publicError) return true
        while (root != runtimeError) {
            val (levels, pair) = root.callbackApplication(CorePrelude.RESULT, 2) ?: return false
            if (levels != listOf(level(0), level(0)) || (pair[1] as? LymTerm.Const)?.levels?.isEmpty() != true) return false
            root = pair[0]
        }
        return true
    }
    internal val callClosure = LName("lym.program.computation.callClosureIn")
    private val unit = LymTerm.Const(CorePrelude.UNIT.child("unit"))

    private data class Cell(val domain: LymTerm, val rest: LymTerm.Lam, val levels: List<CoreLevel>)

    /**
     * Open a checked packet abstraction over its source binders. Replace later projections
     * first because their types can mention earlier ones. No part of the packet itself may
     * escape: in particular a reply can depend on the data but never on hidden evidence.
     */
    private inline fun openPacketBody(body: LymTerm, count: Int, projections: () -> List<LymTerm>): LymTerm? {
        body.withoutInnerBinders(1)?.let { return it.weaken(count) }
        val fields = projections()
        var opened = body.weaken(count, under = 1)
        for (index in fields.indices.reversed()) {
            val projection = fields[index].weaken(count, under = 1)
            opened = CoreOccurrenceSpecialization(projection, bound(count - index), 0)(opened)
        }
        return opened.withoutInnerBinders(1)
    }

    internal class Packet private constructor(
        val type: LymTerm, val rank: CoreLevel, private val cells: List<Cell>,
        /** Each proposition is open over the data and its preceding proofs. */
        val requirements: List<EffectRequirement>,
    ) {
        val parameterTypes: List<LymTerm> = cells.map(Cell::domain)

        fun observations(paths: List<EffectEntryPath>): List<EffectEntryObservation> {
            val count = cells.size - paths.size
            return paths.mapIndexed { index, path ->
                if (path.parameter !in 0 until count) throw CoreKernelException("invalid callback entry receiver")
                val cell = cells[count + index]
                EffectEntryObservation(path.parameter, path.projection, cell.domain, cell.levels.first().succ())
            }
        }

        fun weakenAmbient(count: Int): Packet = if (count == 0 || type.maxLooseBVarIndex < 0) this else
            transform({ term, depth -> term.weaken(count, depth) })

        fun transform(
            term: (LymTerm, Int) -> LymTerm, level: (CoreLevel) -> CoreLevel = { it },
        ): Packet = Packet(term(type, 0), level(rank), cells.mapIndexed { depth, cell ->
            Cell(term(cell.domain, depth), term(cell.rest, depth) as LymTerm.Lam, cell.levels.map(level))
        }, requirements.mapIndexed { index, premise ->
            premise.copy(proposition = term(premise.proposition, cells.size + index))
        })

        fun unpack(value: LymTerm, accessor: (LName) -> LName, includeProofs: Boolean = true): List<LymTerm> {
            val arguments = ArrayList<LymTerm>(cells.size + requirements.size)
            var remaining = value
            if (cells.isNotEmpty()) {
                val first = accessor(packet.child("first"))
                val second = accessor(packet.child("second"))
                for (cell in cells) {
                    val type = cell.domain.instantiateArguments(arguments)
                    val rest = cell.rest.instantiateArguments(arguments)
                    val operands = listOf(type, rest, remaining)
                    arguments.add(apply(first, cell.levels, operands))
                    remaining = apply(second, cell.levels, operands)
                }
            }
            if (includeProofs && requirements.isNotEmpty()) {
                arguments.addAll(proofs(refinements(requirements, arguments), remaining, accessor))
            }
            return arguments
        }

        fun dataResult(family: LymTerm.Lam): LymTerm? = openPacketBody(family.body, cells.size) {
            weakenAmbient(1).unpack(bound(0), RecordFieldBinding.Companion::accessorName, includeProofs = false)
        }

        fun pack(arguments: List<LymTerm>): LymTerm {
            require(arguments.size == cells.size + requirements.size)
            var evidence: LymTerm = unit
            for ((index, refinement) in refinements(requirements, arguments.subList(0, cells.size)).withIndex()) {
                evidence = refinement.pack(evidence, arguments[cells.size + index])
            }
            return cells.indices.reversed().fold(evidence) { tail, index ->
                val prefix = arguments.subList(0, index)
                val cell = cells[index]
                apply(packet.child("intro"), cell.levels, listOf(cell.domain.instantiateArguments(prefix),
                    cell.rest.instantiateArguments(prefix), arguments[index], tail))
            }
        }

        fun checkedConstructorArguments(
            value: LymTerm, operands: (LymTerm, LymTerm, Int) -> List<LymTerm>, reject: (String) -> Nothing,
        ): List<LymTerm> = buildList {
            var tail = value
            for (cell in cells) {
                val (type, rest, actual, suffix) = operands(tail, LymTerm.Const(packet.child("intro"), cell.levels), 4)
                if (type != cell.domain.instantiateArguments(this) || rest != cell.rest.instantiateArguments(this)) {
                    reject("callback packet changes the type of a carried argument")
                }
                add(actual)
                tail = suffix
            }
            // Retain the checked witnesses for matching guarded calls. SIR
            // contains only the data prefix of this list.
            val proofs = ArrayDeque<LymTerm>(requirements.size)
            for (refinement in refinements(requirements, this).asReversed()) {
                val (data, predicate, prior, witness) = operands(tail, refinement.constructor, 4)
                proofs.addFirst(witness)
                if (data != refinement.data || predicate != refinement.predicate) {
                    reject("callback packet changes a static precondition")
                }
                tail = prior
            }
            if (tail != unit) reject("callback packet needs a canonical end")
            addAll(proofs)
        }

        companion object {
            private fun proofs(
                layers: List<EffectValueRefinement>, tail: LymTerm, accessor: (LName) -> LName,
            ): List<LymTerm> {
                val result = ArrayDeque<LymTerm>(layers.size)
                var remaining = tail
                for (index in layers.indices.reversed()) {
                    result.addFirst(layers[index].property(remaining, accessor))
                    if (index > 0) remaining = layers[index].value(remaining, accessor)
                }
                return result
            }

            private fun boundProofs(layers: List<EffectValueRefinement>) =
                proofs(layers.map { it.weaken(1) }, bound(0), RecordFieldBinding.Companion::accessorName)

            /** A proof refines the packet terminator, never a runtime argument. */
            private fun refinements(
                requirements: List<EffectRequirement>, arguments: List<LymTerm>? = null,
            ): List<EffectValueRefinement> {
                if (requirements.isEmpty()) return emptyList()
                val layers = ArrayList<EffectValueRefinement>(requirements.size)
                for ((index, premise) in requirements.withIndex()) {
                    val previous = layers.lastOrNull()?.type ?: CorePrelude.unitType()
                    val open = arguments?.let { premise.proposition.instantiateArgumentsUnder(it, index) }
                        ?: premise.proposition
                    val goal = open.withoutInnerBinders(index)?.weaken(1)
                        ?: open.instantiateArguments(boundProofs(layers), addedBinders = 1)
                    layers.add(EffectValueRefinement(previous, LymTerm.Lam(premise.name, previous, goal)))
                }
                return layers
            }

            fun read(type: LymTerm, rank: CoreLevel): Packet? {
                val cells = mutableListOf<Cell>()
                var cursor = type
                var currentRank = rank
                while (true) {
                    val (levels, operands) = cursor.callbackApplication(packet, 2) ?: break
                    if (levels.size != 2) return null
                    val (domain, tail) = operands
                    val rest = tail as? LymTerm.Lam ?: return null
                    val (fieldRank, tailRank) = levels
                    if (rest.domain != domain || !fieldRank.max(tailRank).equivalentTo(currentRank)) return null
                    cells.add(Cell(domain, rest, levels))
                    cursor = rest.body
                    currentRank = tailRank
                }
                if (!currentRank.equivalentTo(level(0))) return null
                val predicates = ArrayDeque<LymTerm.Lam>()
                while (cursor != CorePrelude.unitType()) {
                    val (levels, operands) = cursor.callbackApplication(EffectValueRefinement.family, 2) ?: return null
                    if (levels != listOf(level(1))) return null
                    val (prior, predicate) = operands
                    if (predicate !is LymTerm.Lam || predicate.domain != prior) return null
                    predicates.addFirst(predicate)
                    cursor = prior
                }
                val layers = ArrayList<EffectValueRefinement>(predicates.size)
                val requirements = predicates.mapIndexed { index, predicate ->
                    val goal = openPacketBody(predicate.body, index) { boundProofs(layers) } ?: return null
                    layers.add(EffectValueRefinement(predicate.domain, predicate))
                    EffectRequirement(predicate.nameHint, goal)
                }
                return Packet(type, rank, cells, requirements)
            }

            fun of(parameters: List<Pair<CoreBinding, CoreLevel>>, requirements: List<EffectRequirement>): Packet {
                require(requirements.none { it.runtime != null })
                // Every source parameter adds a cell, including a parameter of type Unit.
                val cells = ArrayDeque<Cell>()
                var domain: LymTerm = refinements(requirements).lastOrNull()?.type ?: CorePrelude.unitType()
                var packetRank = level(0)
                for ((parameter, rank) in parameters.asReversed()) {
                    val rest = LymTerm.Lam(parameter.nameHint, parameter.type, domain)
                    val levels = listOf(rank, packetRank)
                    cells.addFirst(Cell(parameter.type, rest, levels))
                    domain = apply(packet, levels, listOf(parameter.type, rest))
                    packetRank = rank.max(packetRank)
                }
                return Packet(domain, packetRank, cells.toList(), requirements.toList())
            }
        }
    }

    /** One authored reply family for the bound handle and every use of its argument packet. */
    internal class Signature(
        parameters: List<Pair<CoreBinding, CoreLevel>>,
        private val result: LymTerm,
        private val resultRank: CoreLevel,
        requirements: List<EffectRequirement> = emptyList(),
        observations: List<EffectEntryObservation> = emptyList(),
    ) {
        val layout = Packet.of(parameters + observations.map { CoreBinding(null, it.type) to effectPayloadUniverse(it.sort) }, requirements)
        private val count = parameters.size

        fun family(accessor: (LName) -> LName): LymTerm.Lam {
            val body = result.withoutInnerBinders(count)?.weaken(1)
                ?: result.instantiateArguments(layout.weakenAmbient(1).unpack(bound(0), accessor, includeProofs = false).take(count),
                    addedBinders = 1)
            return LymTerm.Lam("arguments", layout.type, body)
        }

        fun shape(accessor: (LName) -> LName, errorType: LymTerm): Shape =
            Shape(layout, family(accessor), resultRank, errorType, result)

        fun handleType(accessor: (LName) -> LName, errorType: LymTerm = publicError): LymTerm =
            apply(handle, listOf(layout.rank, resultRank), listOf(layout.type, family(accessor), errorType))
    }

    /** Authored shape of an already checked handle type. It expresses no registration or contract proof. */
    class Shape internal constructor(private val layout: Packet, val resultFamily: LymTerm.Lam,
        val resultUniverse: CoreLevel, val errorType: LymTerm,
        private val dataResult: LymTerm?,
    ) {
        val hasSupportedBound: Boolean get() = supportsBound(errorType)
        val certifiedResult: Boolean get() = errorType.withoutGuards().callbackApplication(certified, 1) != null
        val bounds: CallbackBounds? get() = errorType.boundsLayer()?.let { CallbackBounds.decode(it[1], parameterTypes) }

        /** Open each proposition over the same telescope as this packet and the actual reply. */
        private fun clauses(): List<Pair<Boolean, LymTerm>> = buildList {
            var current = errorType.withoutBounds()
            while (true) {
                val (rest, clause) = current.contractLayer() ?: break
                var goal = clause
                repeat(layout.parameterTypes.size + requirements.size + 1) {
                    goal = (goal as? LymTerm.Pi)?.codomain
                        ?: throw CoreKernelException("a callback postcondition needs its full invocation telescope")
                }
                add(current.stateClause() to goal)
                current = rest
            }
        }

        fun valuePosts(): List<SirValuePost> = clauses().mapNotNull { (heap, goal) ->
            if (heap) null else SirValuePost(goal)
        }

        val observesHeap: Boolean get() = clauses().any { it.first }

        /** Captures and outer parameters precede the callback data in a lifted worker. */
        fun contractPosts(prefix: List<LymTerm>): List<SirEffectPost> = clauses().map { (heap, goal) ->
            if (heap) CallbackHeapContract.decode(goal, prefix, parameterTypes.size, entryObservations.size + requirements.size)
            else SirValuePost(goal)
        }

        val argumentType: LymTerm get() = layout.type
        val argumentUniverse: CoreLevel get() = layout.rank
        val payloadUniverse: CoreLevel get() = argumentUniverse.max(resultUniverse)
        private val inputs = CallbackGuards.inputs(errorType.boundsLayer()?.first() ?: errorType)
        val entryObservations = layout.observations(inputs.paths)
        val parameterTypes: List<LymTerm> = layout.parameterTypes.dropLast(entryObservations.size)
        val workerRequirements: List<EffectRequirement> get() = layout.requirements
        val requirements: List<EffectRequirement> = CallbackGuards.open(inputs.body, layout.parameterTypes,
            layout.requirements, parameterTypes.size)
        fun callArguments(): EffectArgumentTelescope =
            EffectArgumentTelescope(parameterTypes, requirements, entryObservations = entryObservations)
        val independentResult: LymTerm? get() = resultFamily.body.withoutInnerBinders(1)

        fun handleType(): LymTerm =
            apply(handle, listOf(argumentUniverse, resultUniverse), listOf(argumentType, resultFamily, errorType))

        internal fun withResult(body: LymTerm): Shape? =
            layout.shape(LymTerm.Lam(resultFamily.nameHint, resultFamily.domain, body), resultUniverse, errorType)

        fun weaken(count: Int, under: Int = 0): Shape = if (count == 0) this else
            transform({ term, depth -> term.weaken(count, under + depth) })

        internal fun instantiate(arguments: List<LymTerm>, under: Int = 0): Shape =
            if (arguments.isEmpty()) this else transform({ term, depth ->
                term.instantiateArgumentsUnder(arguments, under + depth)
            })

        internal fun atUniverses(substitution: Map<Int, CoreLevel>): Shape = if (substitution.isEmpty()) this else
            transform({ term, _ -> term.instantiateLevels(substitution) }, { it.substituteParams(substitution).normalize() })

        private fun transform(
            term: (LymTerm, Int) -> LymTerm, level: (CoreLevel) -> CoreLevel = { it },
        ): Shape = Shape(layout.transform(term, level), term(resultFamily, 0) as LymTerm.Lam,
            level(resultUniverse), term(errorType, 0), dataResult?.let { term(it, parameterTypes.size) })

        fun pack(arguments: List<LymTerm>): LymTerm = layout.pack(arguments)

        internal fun unpack(packet: LymTerm, accessor: (LName) -> LName): List<LymTerm> = layout.unpack(packet, accessor)

        fun resultAt(packet: LymTerm): LymTerm = resultFamily.body.instantiateArguments(listOf(packet))

        /** Type inference and erasure know the inputs before call-site evidence is available. */
        fun resultFor(arguments: List<LymTerm>): LymTerm =
            independentResult ?: dataResult?.instantiateArguments(arguments) ?: resultAt(pack(arguments))

        /** Rebuild the source packet from this public view without changing any carried value. */
        fun repackFrom(
            source: Shape, types: CoreTypeQueries, scope: CoreContext, accessor: (LName) -> LName,
        ): LymTerm.Lam? {
            if (source.parameterTypes.size != parameterTypes.size || inputs.paths != source.inputs.paths) return null
            // A view whose caller may execute both sets of checks must retain
            // the published order, checker instances and failure payloads.
            val offeredChecks = source.requirements.mapNotNull { it.runtime }
            val requestedChecks = requirements.mapNotNull { it.runtime }
            if (offeredChecks.isNotEmpty() && requestedChecks.isNotEmpty() && offeredChecks != requestedChecks) return null
            val actualBound = exceptionBound(source.errorType)
            if (actualBound != publicError && !types.isTypeDefEq(scope, actualBound, exceptionBound(errorType))) return null
            val local = scope.extend("arguments", argumentType)
            val target = weaken(1)
            val actual = source.weaken(1)
            val publicFields = target.layout.unpack(bound(0), accessor)
            val dataCount = layout.parameterTypes.size
            val fields = publicFields.take(dataCount).toMutableList()
            for (position in 0 until dataCount) {
                val prefix = fields.subList(0, position)
                val from = actual.layout.parameterTypes[position].instantiateArguments(prefix)
                val to = target.layout.parameterTypes[position].instantiateArguments(prefix)
                if (!types.isTypeDefEq(local, from, to)) return null
            }
            // Match on the instantiated proposition. A source may need only a
            // subset of the public facts, in a different order or under other names.
            for (requirement in actual.requirements) {
                val goal = requirement.proposition.instantiateArguments(fields)
                val evidence = target.requirements.indices.firstOrNull { index ->
                    val prefix = publicFields.subList(0, dataCount + index)
                    types.isTypeDefEq(local, goal, target.requirements[index].proposition.instantiateArguments(prefix))
                } ?: return null
                fields.add(publicFields[dataCount + evidence])
            }
            val packed = actual.pack(fields)
            val result = target.resultAt(bound(0))
            if (!types.isTypeDefEq(local, actual.resultAt(packed), result)) return null
            if (bounds?.admits(source.bounds) == false) return null
            if (target.observesHeap && !types.isTypeDefEq(scope, source.errorType.withoutBounds(), errorType.withoutBounds())) return null
            if (hasPosts(target.errorType)) {
                // Relate predicates after reordering the evidence, including dependencies on
                // preceding proofs. A view can forget clauses, but cannot create new ones.
                val exit = local.extend("result", result)
                val offered = actual.valuePosts().map { it.proposition.instantiateArgumentsUnder(fields, 1) }
                for (post in target.valuePosts()) {
                    val needed = post.proposition.instantiateArgumentsUnder(publicFields, 1)
                    if (offered.none { types.isTypeDefEq(exit, it, needed) }) return null
                }
            }
            return LymTerm.Lam("arguments", argumentType, packed)
        }

        internal fun invocationHead(universe: CoreLevel): LymTerm.Const =
            LymTerm.Const(callClosure, listOf(universe, argumentUniverse, resultUniverse))

        private fun invocationOperands(system: LymTerm, error: LymTerm, handle: LymTerm): List<LymTerm> =
            listOf(system, error, errorType, argumentType, resultFamily, handle)

        fun invoke(universe: CoreLevel, system: LymTerm, error: LymTerm, handle: LymTerm, packet: LymTerm): LymTerm =
            (invocationOperands(system, error, handle) + packet).fold(invocationHead(universe) as LymTerm, LymTerm::App)

        fun checkedInvocationArguments(
            invocation: List<LymTerm>, system: LymTerm, error: LymTerm, handle: LymTerm,
            operands: (LymTerm, LymTerm, Int) -> List<LymTerm>, reject: (String) -> Nothing,
        ): List<LymTerm> {
            if (invocation.dropLast(1) != invocationOperands(system, error, handle)) {
                reject("callback invocation changes the checked handle or signature")
            }
            return layout.checkedConstructorArguments(invocation.last(), operands, reject)
        }
    }

    /** The caller weak-head normalizes the handle type in its checked Core scope. */
    fun shape(type: LymTerm): Shape? {
        val (levels, arguments) = type.callbackApplication(handle, 3) ?: return null
        if (levels.size != 2) return null
        val (argument, family, error) = arguments
        val result = family as? LymTerm.Lam ?: return null
        if (result.domain != argument) return null
        val (argumentUniverse, resultUniverse) = levels
        val layout = Packet.read(argument, argumentUniverse) ?: return null
        return layout.shape(result, resultUniverse, error)
    }

    private fun Packet.shape(result: LymTerm.Lam, resultUniverse: CoreLevel, error: LymTerm): Shape? {
        val authored = if (requirements.isEmpty() || result.body.withoutInnerBinders(1) != null) null
            else {
                val count = CallbackGuards.inputs(error.boundsLayer()?.first() ?: error).paths.size
                dataResult(result)?.withoutInnerBinders(count) ?: return null
            }
        return Shape(this, result, resultUniverse, error, authored)
    }

    fun callable(
        parameters: List<Pair<CoreBinding, CoreLevel>>, result: LymTerm, resultRank: CoreLevel,
        errorType: LymTerm, requirements: List<EffectRequirement> = emptyList(),
        observations: List<EffectEntryObservation> = emptyList(), accessor: (LName) -> LName,
    ): LymTerm = Signature(parameters, result, resultRank, requirements, observations).handleType(accessor, errorType)

    private fun LymTerm.callbackApplication(name: LName, arity: Int): Pair<List<CoreLevel>, List<LymTerm>>? {
        val arguments = ArrayDeque<LymTerm>(arity)
        var term = this
        repeat(arity) {
            val application = term as? LymTerm.App ?: return null
            arguments.addFirst(application.argument)
            term = application.function
        }
        val head = term as? LymTerm.Const ?: return null
        return if (head.name == name) head.levels to arguments else null
    }

    private fun apply(name: LName, levels: List<CoreLevel>, arguments: List<LymTerm>): LymTerm =
        arguments.fold(LymTerm.Const(name, levels) as LymTerm, LymTerm::App)
}
