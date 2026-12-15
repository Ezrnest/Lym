package lymc.elab

import lymc.core.CoreBinding
import lymc.core.CoreConstructorView
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CoreRecursor
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.sameStructure
import lymc.core.usesOuterBinder
import lymc.core.weaken

internal data class FixedIndexResult(val body: LymTerm, val proofs: List<LymTerm>)

/** An occurrence shared by two slots cannot determine which fresh index it denotes. */
internal fun List<LymTerm>.uniqueIndexSlots(generalized: Collection<Int>): List<Int> =
    indices.filter { i ->
        (this[i] !is LymTerm.BVar || i in generalized) && indices.none { j -> i != j && this[i].sameStructure(this[j]) }
    }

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
    private val fixed: Set<Int> = emptySet(),
) {
    private val arity = written.size + 1
    private val unique = written.uniqueIndexSlots(generalized).filterNot { it in fixed }

    fun build(scope: CoreContext, binders: List<CoreBinding>): FixedIndexResult? {
        check(scope.size == outer.size + arity && binders.size == arity)
        val guards = FixedIndexGuards(kernel, outer, written, subject, visible).build(scope, fixed)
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
