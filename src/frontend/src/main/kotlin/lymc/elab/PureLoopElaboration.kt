package lymc.elab

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.weaken
import lymc.frontend.ast.AssignStmt
import lymc.frontend.ast.Invariant
import lymc.frontend.ast.Stmt
import lymc.frontend.ast.VarStmt
import lymc.frontend.ast.WhileStmt
import lymc.signature.preludeName
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectValuePacket
import lymc.sir.EffectValueRefinement
import lymc.sir.RecordFieldBinding
import lymc.sir.SirLoopLayout
import lymc.sir.SirValue

/** A pure block's local versions, elaborated to ordinary lets and a checked Prelude loop call. */
internal class PureLoopElaboration(
    private val kernel: CoreTypeQueries,
    private val terms: LogicTerms,
    private val generics: Int,
) {
    private class Local(val name: String, val type: LymTerm, val depth: Int, val parameterGroups: ApplicationGroups?) {
        fun typeAt(scope: LogicScope): LymTerm = type.weaken(scope.bindings.size - depth)
    }

    private val names = mutableMapOf<String, Local>()
    private val versions = mutableMapOf<Local, Int>()

    fun statement(frame: BlockFrame<PureValue>, statement: Stmt): Boolean {
        when (statement) {
            is VarStmt -> {
                val scope = frame.scope
                val explicit = statement.type?.let { terms.localTypeAnnotation(it, scope) }
                val groups = terms.initializerGroups(statement.value, scope, statement.type)
                val initial = terms.programValue(statement.value, scope,
                    explicit ?: terms.localLiteralType(statement.value, scope), generics)
                val type = terms.localInitializerType(initial.term, scope, explicit, statement.value.span)
                if (kernel.isTypeBinding(scope.context, type) || sort(scope, type) == level(0)) {
                    throw LogicDiagnostic(statement.span, "a mutable local needs a data type")
                }
                val local = Local(statement.name, type, scope.bindings.size, groups)
                bind(frame, local, initial)
            }
            is AssignStmt -> {
                val scope = frame.scope
                val local = visible(statement.name, scope)
                    ?: throw LogicDiagnostic(statement.span, "assignment requires a mutable local '${statement.name}'")
                terms.grouping.expect(statement.value, local.parameterGroups?.shape)
                val type = local.typeAt(scope)
                val value = terms.programValue(statement.value, scope, type, generics)
                terms.localInitializerType(value.term, scope, type, statement.value.span)
                bind(frame, local, value)
            }
            is WhileStmt -> whileLoop(frame, statement)
            else -> return false
        }
        return true
    }

    private fun visible(name: String, scope: LogicScope): Local? = names[name]?.takeIf {
        val version = versions.getValue(it)
        scope.local(name)?.let(scope::localPosition) == version ||
            scope.matchedSubject(name) != null && scope.lastNamedPosition(name) == version
    }

    private fun bind(frame: BlockFrame<PureValue>, local: Local, value: PureValue) {
        names[local.name] = local
        versions[local] = frame.scope.bindings.size
        frame.append(local.name, local.typeAt(frame.scope), value, parameterGroups = local.parameterGroups)
    }

    private fun whileLoop(frame: BlockFrame<PureValue>, statement: WhileStmt) {
        val decrease = statement.decreases
            ?: throw LogicDiagnostic(statement.span, "a pure while loop requires #decreases")
        val clauses = statement.contracts.filterIsInstance<Invariant>()
        if (clauses.size != statement.contracts.size) {
            throw LogicDiagnostic(statement.span, "this pure while loop supports #invariant and #decreases")
        }
        val start = frame.scope
        val depth = start.bindings.size
        val accessor = { projection: LName -> terms.effectArgumentAccessor(projection, statement.span) }
        val carried = names.keys.mapNotNull { visible(it, start) }
        val types = carried.map { it.typeAt(start) }
        val sorts = types.map { sort(start, it) }
        fun layout(at: LogicScope): EffectValuePacket =
            EffectValuePacket(types.map { it.weaken(at.bindings.size - depth) }, sorts)

        fun pack(at: LogicScope, locals: PureLoopElaboration): PureValue {
            val values = carried.map { localValue(at, locals.versions.getValue(it)) }
            val packet = layout(at)
            return PureValue(packet.construct(values.map(PureValue::sir)), packet.pack(values.map(PureValue::term)))
        }

        val raw = layout(start)
        val invariants = clauses.takeIf { it.isNotEmpty() }?.let {
            var symbolic = start.extend(null, raw.type)
            val fields = layout(symbolic).unpack(bound(0), accessor)
            for ((local, value) in carried.zip(fields)) symbolic = symbolic.withAlias(local.name, value)
            val propositions = clauses.map { LoopInvariantClause(it.span, terms.proposition(it.expr, symbolic)) }
            CheckedLoopInvariants(propositions, depth) { body -> LymTerm.Lam(raw.type, body) }
        }
        val refinement = invariants?.let { EffectValueRefinement(raw.type, it.predicate, raw.sort) }
        val state = refinement?.type ?: raw.type
        val stateSort = sort(start, state)
        val initialPacket = pack(start, this)
        val initial = if (refinement == null) initialPacket else packRefinement(refinement, initialPacket,
            checkNotNull(checkNotNull(invariants).prove(terms, start, initialPacket.term, initial = true)))

        fun exposeState(target: BlockFrame<PureValue>, stateValue: (LogicScope) -> PureValue, locals: PureLoopElaboration) {
            val at = target.scope
            val shift = at.bindings.size - depth
            val payload = refinement?.weaken(shift)?.let { unwrap(it, stateValue(at), accessor) } ?: stateValue(at)
            val packet = layout(at)
            val fields = packet.project(payload.sir, accessor).zip(packet.unpack(payload.term, accessor), ::PureValue)
            for ((local, value) in carried.zip(fields)) {
                val added = target.scope.bindings.size - at.bindings.size
                locals.bind(target, local, PureValue(weakenProjection(value.sir, added), value.term.weaken(added)))
            }
            if (invariants != null && refinement != null) {
                val exposed = target.scope
                val current = stateValue(exposed).term
                val refined = refinement.weaken(exposed.bindings.size - depth)
                target.scope = invariants.expose(exposed, refined.value(current, accessor), refined.property(current, accessor))
            }
        }

        val stepScope = start.extend(null, state)
        val header = terms.pureBlockFrame(stepScope)
        val iteration = PureLoopElaboration(kernel, terms, generics)
        exposeState(header, { localValue(it, depth) }, iteration)
        val nat = LymTerm.Const(CorePrelude.NAT)
        val measured = terms.expr(decrease.expr, header.scope, nat)
        terms.localInitializerType(measured, header.scope, nat, decrease.span)
        val measureTerm = LymTerm.Lam(state, header.closeTerm(measured, PureValue::term))
        val measure = PureValue(SirValue.Ghost(measureTerm), measureTerm)

        val guard = terms.pureCondition(statement.condition, header.scope, generics)
        val failure = if (guard.isDecision) {
            val type = kernel.whnf(guard.scope.context, kernel.infer(guard.scope.context, guard.subject.term))
            LymTerm.App(LymTerm.Const(not), familyApplication(type).second.single())
        } else CorePrelude.eqType(CorePrelude.boolType(), guard.subject.term, LymTerm.Const(CorePrelude.BOOL.child("false")))
        val exit = EffectValueRefinement(state,
            LymTerm.Lam(state, header.closeTerm(guard.close(failure), PureValue::term)), stateSort)
        val exitSort = sort(start, exit.type)
        val nextAt = { scope: LogicScope ->
            val offset = scope.bindings.size - depth
            val type = state.weaken(offset)
            EffectValueRefinement(type, EffectLoopOperands.decreasing(type, measure.term.weaken(offset),
                localValue(scope, depth).term), stateSort)
        }
        val next = nextAt(header.scope)
        val stepLevels = listOf(sort(header.scope, next.type), exitSort)
        val result = apply(LymTerm.Const(loopStep, stepLevels), listOf(next.type, exit.type.weaken(header.scope.bindings.size - depth)))
        val step = terms.selectPureCondition(guard, statement.condition.span, statement.span, result, generics) { active, branch, expected ->
            val (_, types) = familyApplication(kernel.whnf(branch.context, expected))
            if (!active) {
                val at = exit.weaken(branch.bindings.size - depth)
                val value = localValue(branch, depth)
                val stopped = terms.implicitEvidence(branch, at.goal(value.term))
                    ?: throw LogicDiagnostic(statement.condition.span, "loop exit needs evidence that its guard is false")
                constructor(loopStep, "exit", stepLevels, types, listOf(packRefinement(at, value, stopped)))
            } else {
                terms.pureBlock(statement.body, branch, null, generics, tailPosition = false, imperative = iteration,
                    finish = { scope ->
                        val payload = pack(scope, iteration)
                        val following = if (refinement == null) payload else {
                            val evidence = checkNotNull(invariants).prove(terms, scope, payload.term)
                                ?: throw LogicDiagnostic(statement.span, "the loop back edge needs an invariant on its actual next state")
                            packRefinement(refinement.weaken(scope.bindings.size - depth), payload, evidence)
                        }
                        val edge = nextAt(scope)
                        val decreased = terms.implicitEvidence(scope, edge.goal(following.term))
                            ?: throw LogicDiagnostic(decrease.span, "the loop back edge needs a strict decrease on its actual next state")
                        val shift = scope.bindings.size - branch.bindings.size
                        constructor(loopStep, "next", stepLevels, types.map { it.weaken(shift) },
                            listOf(packRefinement(edge, following, decreased)))
                    }).value
            }
        }

        if (kernel.environment.lookup(runner) == null) throw LogicPendingDeclaration(runner, statement.span)
        val arguments = listOf(measure, lambda(state, header, step), initial)
        val levels = listOf(stateSort, exitSort)
        val generics = listOf(state, exit.type)
        val invocation = PureValue(SirValue.Call(runner, levels, generics, arguments.map(PureValue::sir)),
            apply(LymTerm.Const(runner, levels), generics + arguments.map(PureValue::term)))
        frame.append(null, exit.type, invocation, SirLoopLayout(carried.size, invariants != null, guard.initializers.size))
        fun finalResult(at: LogicScope) = exit.weaken(at.bindings.size - depth)
        exposeState(frame, { at -> unwrap(finalResult(at), localValue(at, depth), accessor) }, this)
        val final = frame.scope
        frame.scope = final.withFact(finalResult(final).property(localValue(final, depth).term, accessor))
    }

    private fun lambda(type: LymTerm, header: BlockFrame<PureValue>, body: PureValue): PureValue {
        val value = header.bindings.foldRight(body, terms::programLet)
        return PureValue(SirValue.Lambda(listOf(type), value.sir), LymTerm.Lam(type, value.term))
    }

    private fun unwrap(refinement: EffectValueRefinement, value: PureValue, accessor: (LName) -> LName): PureValue {
        val family = EffectValueRefinement.family
        val field = family.child("value")
        return PureValue(SirValue.Projection(RecordFieldBinding(family, field, accessor(field)),
            refinement.constructor.levels, listOf(refinement.data, refinement.predicate), value.sir),
            refinement.value(value.term, accessor))
    }

    private fun weakenProjection(value: SirValue, added: Int): SirValue =
        if (value is SirValue.Projection && added != 0) SirValue.Projection(value.field, value.universes,
            value.genericArguments.map { it.weaken(added) }, weakenProjection(value.receiver, added))
        else value

    private fun packRefinement(refinement: EffectValueRefinement, value: PureValue, proof: LymTerm): PureValue =
        constructor(EffectValueRefinement.family, "intro", refinement.constructor.levels,
            listOf(refinement.data, refinement.predicate), listOf(value, PureValue(SirValue.Proof(proof), proof)))

    private fun constructor(
        family: LName, name: String, levels: List<CoreLevel>, types: List<LymTerm>, fields: List<PureValue>,
    ): PureValue {
        val constructor = family.child(name)
        return PureValue(SirValue.Constructor(family, constructor, levels, types, fields.map(PureValue::sir)),
            apply(LymTerm.Const(constructor, levels), types + fields.map(PureValue::term)))
    }

    private fun sort(scope: LogicScope, type: LymTerm): CoreLevel =
        (kernel.whnf(scope.context, kernel.infer(scope.context, type)) as LymTerm.Sort).level

    private fun localValue(scope: LogicScope, index: Int): PureValue =
        PureValue(SirValue.Local(index), scope.valueAt(index))

    private companion object {
        val loopStep = LName("lym.program.control.LoopStep")
        val runner = preludeName("lym.program.loop.runCheckedWhileStep")
        val not = LName("lym.logic.Not")

        fun apply(head: LymTerm, arguments: List<LymTerm>): LymTerm = arguments.fold(head, LymTerm::App)
    }
}
