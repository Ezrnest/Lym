package lymc.elab

import lymc.core.CoreBinding
import lymc.core.CoreConstructorView
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CorePrelude
import lymc.core.CoreRecursor
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.prop
import lymc.core.sameStructure
import lymc.core.succ
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.elab.proof.Equality
import lymc.elab.proof.IndexGuard
import lymc.elab.proof.constructorGuard

internal data class FixedIndexResult(val body: LymTerm, val proofs: List<LymTerm>)

/** The result is checked in the telescope of fresh indices followed by the subject.
 * Each extra premise has a reflexive witness at the original call site. */
internal class FixedIndexMotive(
    private val kernel: CoreTypeQueries,
    private val outer: CoreContext,
    private val written: List<LymTerm>,
    generalized: Collection<Int>,
    private val subject: LymTerm,
    private val expected: LymTerm,
    private val visible: (LName) -> Boolean,
) {
    private val arity = written.size + 1
    private val unique = written.indices.filter { i ->
        (written[i] !is LymTerm.BVar || i in generalized) &&
            written.indices.none { j -> i != j && written[i].sameStructure(written[j]) }
    }

    private fun guards(scope: CoreContext): List<IndexGuard> = buildList {
        var local = scope
        val dependent = mutableListOf<Int>()
        fun bind(guard: IndexGuard) {
            add(guard)
            local = local.extend(null, guard.type)
        }
        for ((i, original) in written.withIndex()) {
            val index = bound(written.size - i + size)
            // A repeated variable imposes equality between its two slots. An
            // independent variable must still range over every constructor.
            val endpoint = if (original is LymTerm.BVar) {
                val prior = (0 until i).firstOrNull { written[it].sameStructure(original) } ?: continue
                bound(written.size - prior + size)
            } else original.weaken(arity + size)
            val carrier = kernel.infer(outer, original)
            val lifted = carrier.weaken(arity + size)
            val level = (kernel.whnf(outer, kernel.infer(outer, carrier)) as LymTerm.Sort).level
            val proof = CorePrelude.eqRefl(carrier, original, level)
            val actual = kernel.infer(local, index)
            val type = if (kernel.isTypeDefEq(local, actual, lifted) &&
                kernel.isTypeDefEq(local, kernel.infer(local, endpoint), lifted)) {
                CorePrelude.eqType(lifted, index, endpoint, level)
            } else {
                if (original !is LymTerm.BVar) dependent.add(i)
                dependentEquation(local, i, index, actual, endpoint, level, proof, this)
            }
            if (type != null) bind(IndexGuard(type, proof))
            else carrierEquations(local, index, actual, endpoint, level, proof, this)?.forEach(::bind)
        }
        // These predicates depend on the indices alone. Check them in that
        // telescope and only then put them after the transported equalities.
        for (i in dependent) {
            val index = bound(written.size - i)
            val guard = constructorGuard(kernel, outer, written[i], scope, index, visible) ?: continue
            kernel.checkTerm(scope, guard.type, prop())
            kernel.checkTerm(outer, guard.proof, guard.type.instantiateArguments(written + subject))
            add(guard.copy(type = guard.type.weaken(size)))
        }
    }

    /** The next index may have type Code<i> while its written endpoint has type
     * Code<on>. Move the endpoint back along the earlier guard i == on. Both
     * the general equation and its reflexive application must typecheck. */
    private fun dependentEquation(
        scope: CoreContext, position: Int, index: LymTerm, carrier: LymTerm, endpoint: LymTerm,
        level: CoreLevel, proof: LymTerm, earlier: List<IndexGuard>,
    ): LymTerm? {
        fun checked(candidate: LymTerm): LymTerm? = try {
            kernel.checkTerm(scope, candidate, carrier)
            val equation = CorePrelude.eqType(carrier, index, candidate, level)
            kernel.checkTerm(outer, proof, equation.instantiateArguments(written + subject + earlier.map { it.proof }))
            equation
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null) throw error
            null
        }

        checked(endpoint)?.let { return it }
        // A constructor may itself receive the earlier index as a parameter.
        // Rebase explicit arguments before attempting transport under a guard.
        val original = written[position]
        if (original !is LymTerm.BVar) {
            val prior = (0 until position).map { written[it] to bound(written.size - it + earlier.size) }
            val rebased = CoreOccurrenceSpecialization(prior, arity + earlier.size)(original)
            if (!rebased.sameStructure(endpoint)) checked(rebased)?.let { return it }
        }
        if (!visible(CorePrelude.EQ_REC)) return null
        val transports = mutableListOf<LymTerm>()
        var current = carrier
        for (slot in earlier.indices.reversed()) {
            val evidence = bound(earlier.lastIndex - slot)
            val equality = Equality.read(kernel.infer(scope, evidence)) ?: continue
            val family = current.abstractOccurrences(equality.left) ?: continue
            transports.add(equality.transport(evidence, LymTerm.Lam(equality.carrier, family),
                fromRight = true, resultLevel = level))
            current = family.instantiateArguments(listOf(equality.right))
        }
        if (transports.isEmpty()) return null
        return checked(transports.foldRight(endpoint) { move, value -> LymTerm.App(move, value) })
    }

    /** In Slot<i, j> the equality for j may itself use the proof for i.
     * Abstracting i alone would then leave that proof at the old endpoint.
     * Guard the whole carrier before transporting the written value. At the
     * original indices both guards must be witnessed by reflexivity. */
    private fun carrierEquations(
        scope: CoreContext, index: LymTerm, carrier: LymTerm, endpoint: LymTerm, level: CoreLevel,
        proof: LymTerm, earlier: List<IndexGuard>,
    ): List<IndexGuard>? {
        if (!visible(CorePrelude.EQ_REC)) return null
        val sort = LymTerm.Sort(level)
        val actual = kernel.infer(scope, endpoint)
        val path = Equality(sort, carrier, actual, level.succ())
        val guard = path.proposition()
        val inputs = written + subject + earlier.map { it.proof }
        val same = CorePrelude.eqRefl(sort, carrier.instantiateArguments(inputs), path.level)
        val move = path.copy(left = carrier.weaken(1), right = actual.weaken(1))
            .transport(bound(0), LymTerm.Lam(sort, bound(0)), fromRight = true, resultLevel = level)
        val value = LymTerm.App(move, endpoint.weaken(1))
        val comparison = CorePrelude.eqType(carrier.weaken(1), index.weaken(1), value, level)
        return try {
            kernel.checkTerm(scope, guard, prop())
            kernel.checkTerm(outer, same, guard.instantiateArguments(inputs))
            kernel.checkTerm(scope.extend(null, guard), comparison, prop())
            kernel.checkTerm(outer, proof, comparison.instantiateArguments(inputs + same))
            listOf(IndexGuard(guard, same), IndexGuard(comparison, proof))
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null) throw error
            null
        }
    }

    fun build(scope: CoreContext, binders: List<CoreBinding>): FixedIndexResult? {
        check(scope.size == outer.size + arity && binders.size == arity)
        val guards = guards(scope)
        if (guards.isEmpty()) return null
        val replacements = buildList {
            add(subject to bound(0))
            for (i in unique) add(written[i] to bound(written.size - i))
        }
        val direct = CoreOccurrenceSpecialization(replacements, arity)(expected)
        val sort = kernel.whnf(outer, kernel.infer(outer, expected)) as LymTerm.Sort
        val constructors = constructorIndices(direct)

        fun checked(candidate: () -> LymTerm): LymTerm? = try {
            val result = candidate()
            kernel.checkTerm(scope, result, sort)
            result.takeIf { kernel.isTypeDefEq(outer, it.instantiateArguments(written + subject), expected) }
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null) throw error
            // An outer local can depend on the written index independently of the subject.
            null
        }

        fun specialize(selected: Map<Int, Projection>, conflict: (LymTerm) -> Unit = {}) = checked {
            val type = binders.foldRight(sort as LymTerm) { binder, rest -> LymTerm.Pi(binder.nameHint, binder.type, rest) }
            val family = resultFamily(outer, type, 0, selected, conflict).weaken(arity)
            (written.size downTo 0).fold(family) { term, i -> LymTerm.App(term, bound(i)) }
        }
        // An eliminator that determines no field would leave even a constant
        // result stuck at an unknown index. Remove conflicting occurrences
        // together and recheck the smaller telescope before accepting it.
        var candidates = constructors
        var projections = candidates.filterValues { it.offsets.isNotEmpty() }
        var projected: LymTerm? = null
        while (projections.isNotEmpty()) {
            val ambiguous = mutableListOf<LymTerm>()
            val trial = specialize(projections, ambiguous::add)
            if (ambiguous.isEmpty()) {
                projected = trial
                break
            }
            candidates = candidates.mapValues { (_, projection) ->
                projection.copy(offsets = projection.offsets.filter { offset ->
                    ambiguous.none { it.sameStructure(projection.constructor.fields[offset]) }
                })
            }
            projections = candidates.filterValues { it.offsets.isNotEmpty() }
        }
        // Even a nullary constructor can be essential. In x == Token.on the right
        // endpoint has type Token<high>, not Token<i> for an arbitrary fresh i.
        // An indexed constructor can already determine earlier slots. Give its
        // eliminator the distinct fresh indices before trying to fix them too.
        val indexed = candidates.filterValues { it.recursor.indexCount != 0 || it.offsets.isNotEmpty() }
        val result = projected ?: checked { direct }
            ?: (if (indexed.size > projections.size) specialize(indexed) else null)
            ?: (if (candidates.size > indexed.size) specialize(candidates) else null)
            ?: return null
        val guarded = guards.foldRight(result.weaken(guards.size)) { guard, body ->
            LymTerm.Pi(guard.type, body)
        }
        return FixedIndexResult(guarded, guards.map { it.proof })
    }

    private data class Projection(
        val recursor: CoreRecursor,
        val levels: Map<Int, CoreLevel>,
        val constructor: CoreConstructorView,
        val offsets: List<Int>,
    )

    /** Keep constructor identities even when no field occurs outside the complete
     * index or scrutinee. Never guess which of two equal fields to use. */
    private fun constructorIndices(direct: LymTerm): Map<Int, Projection> {
        val candidates = buildMap {
            for (i in written.indices) {
                if (written[i] is LymTerm.BVar) continue
                val carrier = kernel.whnf(outer, kernel.infer(outer, written[i]))
                val (head, _) = familyApplication(carrier)
                val data = head?.let { kernel.environment.lookupInductive(it.name) } ?: continue
                val recursor = data.recursor
                if (recursor.motiveLevelParameter == null ||
                    recursor.blockInductiveNames.size != 1 || !visible(recursor.recursorName)) continue
                val constructor = kernel.constructorView(outer, recursor, written[i]) ?: continue
                put(i, Projection(recursor, data.universeParameters.zip(head.levels).toMap(), constructor, emptyList()))
            }
        }
        return buildMap {
            for ((i, projection) in candidates) {
                val fields = projection.constructor.fields
                val requested = fields.indices.filter { position ->
                    val field = fields[position]
                    val needed = if (field is LymTerm.BVar) direct.usesOuterBinder(field.index + arity)
                        else direct.abstractOccurrences(field.weaken(arity)) != null
                    needed && written.none { it.sameStructure(field) }
                }
                put(i, projection.copy(offsets = requested))
            }
        }
    }

    /** For c : Code<t> abstract t and c together in the rest of the telescope.
     * The fresh domains come from Code.rec after its parameters have been applied. */
    private fun projectionMotive(
        context: CoreContext, binder: LymTerm.Pi, indices: List<LymTerm>, motiveType: LymTerm,
    ): LymTerm {
        if (indices.isEmpty()) return LymTerm.Lam(binder.nameHint, binder.domain, binder.codomain)
        var local = context
        var type = motiveType
        val domains = List(indices.size + 1) {
            val parameter = kernel.whnf(local, type) as LymTerm.Pi
            type = parameter.codomain
            local = local.extend(parameter.nameHint, parameter.domain)
            parameter
        }
        val occurrences = buildList {
            add(bound(0) to bound(0))
            for ((i, index) in indices.withIndex()) {
                if (indices.count { it.sameStructure(index) } == 1) add(index.weaken(1) to bound(indices.size - i))
            }
        }
        val rest = CoreOccurrenceSpecialization(occurrences, indices.size)(binder.codomain)
        return domains.foldRight(rest) { domain, body -> LymTerm.Lam(domain.nameHint, domain.domain, body) }
    }

    /** A later constructor can fix an earlier field: Slot.right(i) has
     * index Code.go(i). Only specialize a repeated written field when every
     * occurrence has the same value in the final branch telescope. */
    private fun projectedFields(
        context: CoreContext, actuals: List<LymTerm>, projections: Map<Int, Projection>, conflict: (LymTerm) -> Unit,
    ): List<Pair<LymTerm, LymTerm>> {
        val groups = mutableListOf<Pair<LymTerm, MutableList<LymTerm>>>()
        for ((i, projection) in projections) {
            val form = kernel.constructorView(context, projection.recursor, actuals[i])
                ?.takeIf { it.name == projection.constructor.name }
                ?: throw CoreKernelException("incompatible constructor at index ${i + 1}")
            for (field in projection.offsets) {
                val writtenField = projection.constructor.fields[field]
                val group = groups.firstOrNull { it.first.sameStructure(writtenField) }
                if (group == null) groups.add(writtenField to mutableListOf(form.fields[field]))
                else group.second.add(form.fields[field])
            }
        }
        return groups.mapNotNull { (original, values) ->
            val first = values.first()
            for (other in values.drop(1)) {
                if (first.sameStructure(other)) continue
                val type = kernel.infer(context, first)
                if (!kernel.isTypeDefEq(context, type, kernel.infer(context, other)) ||
                    !kernel.isDefEq(context, type, first, other)) {
                    conflict(original)
                    return@mapNotNull null
                }
            }
            original to first.weaken(1)
        }
    }

    /** Each selected recursor returns the entire remaining index telescope.
     * Only the matching branch needs to inspect the next constructor. */
    private fun resultFamily(
        context: CoreContext, type: LymTerm, position: Int, projections: Map<Int, Projection>,
        conflict: (LymTerm) -> Unit,
    ): LymTerm {
        val binder = kernel.whnf(context, type) as LymTerm.Pi
        if (position == written.size) {
            val (_, arguments) = familyApplication(kernel.whnf(context, binder.domain))
            val actuals = arguments.takeLast(written.size)
            val replacements = buildList {
                add(subject to bound(0))
                for (i in unique) add(written[i] to actuals[i].weaken(1))
                addAll(projectedFields(context, actuals, projections, conflict))
            }
            val result = CoreOccurrenceSpecialization(replacements, context.size + 1 - outer.size)(expected)
            return LymTerm.Lam(binder.nameHint, binder.domain, result)
        }
        val indexed = context.extend(binder.nameHint, binder.domain)
        val projection = projections[position] ?: return LymTerm.Lam(binder.nameHint, binder.domain,
            resultFamily(indexed, binder.codomain, position + 1, projections, conflict))
        val sort = kernel.whnf(indexed, kernel.infer(indexed, binder.codomain)) as LymTerm.Sort
        val recursor = projection.recursor
        val levels = recursor.universeParameters.map {
            if (it == recursor.motiveLevelParameter) sort.level else projection.levels.getValue(it)
        }
        var term: LymTerm = LymTerm.Const(recursor.recursorName, levels)
        var signature = kernel.infer(context, term)
        fun apply(argument: LymTerm) {
            val input = kernel.whnf(context, signature) as LymTerm.Pi
            kernel.checkTerm(context, argument, input.domain)
            term = LymTerm.App(term, argument)
            signature = input.codomain.instantiateArguments(listOf(argument))
        }
        val (head, arguments) = familyApplication(kernel.whnf(context, binder.domain))
        if (head?.name != recursor.inductiveName || arguments.size != recursor.parameterCount + recursor.indexCount) {
            throw CoreKernelException("incompatible index carrier at position ${position + 1}")
        }
        for (parameter in arguments.take(recursor.parameterCount)) apply(parameter)
        val indices = arguments.drop(recursor.parameterCount)
        val motiveType = (kernel.whnf(context, signature) as LymTerm.Pi).domain
        apply(projectionMotive(context, binder, indices, motiveType))
        for (case in recursor.constructorCases) {
            val selected = case.constructorName == projection.constructor.name
            var branchType = (kernel.whnf(context, signature) as LymTerm.Pi).domain
            var local = context
            val remaining = if (selected) 0 else written.size - position
            val fields = List(case.fieldCount + case.recursiveFields.size + remaining) {
                val field = kernel.whnf(local, branchType) as LymTerm.Pi
                local = local.extend(field.nameHint, field.domain)
                branchType = field.codomain
                field
            }
            val body = if (selected) resultFamily(local, branchType, position + 1, projections, conflict)
                else expected.weaken(local.size - outer.size)
            apply(fields.foldRight(body) { field, rest -> LymTerm.Lam(field.nameHint, field.domain, rest) })
        }
        for (index in indices) apply(index)
        return LymTerm.Lam(binder.nameHint, binder.domain, LymTerm.App(term.weaken(1), bound(0)))
    }
}
