package lymc.installation

import java.util.IdentityHashMap
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.normalize
import lymc.core.prop
import lymc.core.weaken
import lymc.core.withoutInnerBinders
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.EffectIterationResult
import lymc.sir.EffectRegionOutput
import lymc.sir.EffectRegionResult
import lymc.sir.ReferenceIdentity

private val truth = LName("lym.core.True")
private val alternative = LName("lym.logic.Or")
private val leftCase = alternative.child("inl")
private val rightCase = alternative.child("inr")
internal fun eitherExitFact(first: LymTerm, second: LymTerm): LymTerm =
    applyConstant(alternative, emptyList(), listOf(first, second))

private val and = LName("lym.logic.And")
private val andIntro = and.child("intro")
private val andLeft = and.child("left")
private val andRight = and.child("right")
private val eqSym = preludeName("lym.core.eqSym")
private val eqTrans = preludeName("lym.core.eqTrans")
private val transport = preludeName("lym.core.transport")
private val guardedTrue = preludeName("lym.logic.bool.guardedTrue")
private val guardedFalse = preludeName("lym.logic.bool.guardedFalse")
private val natEqualFalseIff = LName("lym.math.nat.compare.natEqualFalseIff")

internal val addressSeparationReferences = setOf(ReferenceIdentity.comparison, natEqualFalseIff, andLeft, eqSym)

internal val exitObservationReferences = setOf(LName("lym.program.semantics.valueExit"),
    LName("lym.logic.falseElimProp"), truth, truth.child("intro"), and, andIntro, andLeft, andRight,
    guardedTrue, guardedFalse, addressEqualSound, positionUnique, aliasPositionType,
    EffectRegionResult.family.child("rec"), CorePrelude.EQ_REFL, eqSym, eqTrans, transport, alternative, leftCase, rightCase)

internal data class ExitObservation(val ok: LymTerm, val failed: LymTerm) {
    fun predicate(error: LymTerm, result: LymTerm, universe: CoreLevel): LymTerm =
        applyConstant(LName("lym.program.semantics.valueExit"), listOf(universe), listOf(error, result, ok, failed))

    fun map(transform: (LymTerm) -> LymTerm): ExitObservation = ExitObservation(transform(ok), transform(failed))
    fun weaken(count: Int): ExitObservation = map { it.weaken(count) }
}

internal fun anyValue(type: LymTerm): LymTerm.Lam = LymTerm.Lam(type, LymTerm.Const(truth))
internal fun noValue(type: LymTerm): LymTerm.Lam = LymTerm.Lam(type, CorePrelude.falseType())
internal fun normalObservation(error: LymTerm, result: LymTerm): ExitObservation = ExitObservation(anyValue(result), noValue(error))
internal fun observedExit(error: LymTerm, result: LymTerm, failed: Boolean, value: LymTerm, universe: CoreLevel): LymTerm =
    applyConstant(EffectCore.exit.child(if (failed) "failed" else "ok"), listOf(universe), listOf(error, result, value))

/** Data inside the authored result has no effect on the lexical exception destination. */
internal fun excludesPackedFailure(flow: EffectRegionOutput): LymTerm =
    packedExitObservation(flow, normal = null, outward = null, excludeFailure = true)

/** Use the checked control packet destinations to observe the value present on each successful edge. */
internal fun observesPackedSuccess(flow: EffectRegionResult, normal: LymTerm?, outward: LymTerm?): LymTerm =
    packedExitObservation(flow, normal, outward, excludeFailure = false)

private fun packedExitObservation(flow: EffectRegionOutput, normal: LymTerm?, outward: LymTerm?, excludeFailure: Boolean): LymTerm {
    val prop = LymTerm.Sort(level(0))
    fun observe(layout: EffectRegionResult, value: LymTerm, depth: Int): LymTerm {
        val back = layout.loopBack
        if (back != null) return layout.selectLoopBack(prop,
            LymTerm.Lam(layout.withoutLoopBack.type, observe(layout.withoutLoopBack.weaken(1), bound(0), depth + 1)),
            anyValue(back), value, motiveRank = level(1))
        val exit = layout.loopExit
        if (exit != null) return layout.selectLoopExit(prop,
            LymTerm.Lam(layout.withoutLoop.type, observe(layout.withoutLoop.weaken(1), bound(0), depth + 1)),
            anyValue(exit), value, motiveRank = level(1))
        val failure = layout.exceptional
        if (failure != null) {
            val success = if (normal == null && outward == null) anyValue(layout.successful.type) else
                LymTerm.Lam(layout.successful.type, observe(layout.successful.weaken(1), bound(0), depth + 1))
            return layout.selectFailure(prop, success, if (excludeFailure) noValue(failure) else anyValue(failure), value, motiveRank = level(1))
        }
        val result = layout.outward
        if (result == null) return normal?.let { LymTerm.App(it.weaken(depth), value) } ?: LymTerm.Const(truth)
        if (normal == null && outward == null) return LymTerm.Const(truth)
        val local = normal?.let { LymTerm.Lam(layout.normal, LymTerm.App(it.weaken(depth + 1), bound(0))) }
            ?: anyValue(layout.normal)
        val transfer = outward?.let { LymTerm.Lam(result, LymTerm.App(it.weaken(depth + 1), bound(0))) }
            ?: anyValue(result)
        return EffectRegionResult.elimination(layout, prop, local, transfer, value, motiveRank = level(1))
    }
    val observed = when (val layout = flow.weaken(1)) {
        is EffectRegionResult -> observe(layout, bound(0), 1)
        is EffectIterationResult -> EffectRegionResult.elimination(
            layout.exit.split(layout.decreasingState, layout.exit.type), prop, anyValue(layout.decreasingState),
            LymTerm.Lam(layout.exit.type, observe(layout.exit.weaken(1), bound(0), 2)), bound(0), motiveRank = level(1),
        )
    }
    return LymTerm.Lam(flow.type, observed)
}

internal fun solveExitObservation(kernel: LymKernel, scope: CoreContext, proposition: LymTerm, facts: List<LymTerm>): LymTerm =
    ExitObservationProofs(kernel, scope, facts).prove(proposition)

/** Read the declared proposition of a local or an ascribed static proof.
 * Search only uses this as an index. The checked proof term itself, including
 * its ascription, is still supplied to the kernel in every derivation. */
internal fun LymKernel.observationFactType(scope: CoreContext, proof: LymTerm): LymTerm {
    if (proof is LymTerm.Let && proof.body == bound(0)) return proof.type
    if (proof is LymTerm.BVar) scope.lookup(proof.index)?.let { return it.type.weaken(proof.index + 1) }
    return infer(scope, proof)
}

/** Index available facts and reuse comparisons across goals in the same scope. */
internal class ExitObservationProofs(
    private val kernel: LymKernel, private val scope: CoreContext, facts: List<LymTerm>,
    private val includeLocalProofs: Boolean = false,
) {
    private data class Shape(val head: Class<out LymTerm>, val declaration: LName?, val arity: Int)
    private data class Candidate(val proof: LymTerm, val type: LymTerm, val shape: Shape)
    private data class Answer(val type: LymTerm, val proof: LymTerm?)
    private data class EqualityEdge(val from: LymTerm, val to: LymTerm, val proof: LymTerm, val reversed: Boolean)
    private data class EqualityHop(val previous: LymTerm, val edge: EqualityEdge)
    private data class Substitution(
        val type: LymTerm, val universe: CoreLevel, val from: LymTerm, val to: LymTerm, val evidence: LymTerm, val motive: LymTerm.Lam,
    )

    private val queries = kernel.typeQueries()
    private val openedOperands = IdentityHashMap<LymTerm, LymTerm>()
    private val reductions = IdentityHashMap<LymTerm, LymTerm>()
    private val answers = mutableMapOf<Shape, MutableList<Answer>>()
    private inner class Candidates {
        val ordered = mutableListOf<Candidate>()
        val byShape = mutableMapOf<Shape, MutableList<Candidate>>()
        val measured = mutableListOf<LymTerm>()

        fun add(proof: LymTerm, type: LymTerm): Candidate? {
            if (type.constantApplication()?.first?.name == measuredResultAt) measured.add(proof)
            val reduced = reduce(type)
            val shape = shape(reduced)
            val matching = byShape.getOrPut(shape) { mutableListOf() }
            if (matching.any { it.type == reduced }) return null
            val candidate = Candidate(proof, reduced, shape)
            matching.add(candidate)
            ordered.add(candidate)
            return candidate
        }

        fun split(candidate: Candidate) {
            val application = candidate.type.constantApplication() ?: return
            if (application.first.name == CorePrelude.EQ && application.second.size == 3 &&
                application.second.last() == LymTerm.Const(CorePrelude.BOOL.child("true"))) {
                val (first, second) = referenceIdentityOperands(application.second[1]) ?: return
                val proof = applyConstant(addressEqualSound, emptyList(), listOf(first, second, candidate.proof))
                add(proof, CorePrelude.eqType(LymTerm.Const(CorePrelude.NAT), first, second))
                return
            }
            val (left, right) = application.andOperands() ?: return splitConditional(candidate, application)
            val arguments = listOf(left, right, candidate.proof)
            add(applyConstant(andLeft, emptyList(), arguments), left)?.let(::split)
            add(applyConstant(andRight, emptyList(), arguments), right)?.let(::split)
        }

        // A branch that promises False excludes that value of the test.
        // Match only the nondependent conditional accepted by the library
        // lemma. In particular a case-local equality cannot escape its binder.
        private fun splitConditional(candidate: Candidate, application: Pair<LymTerm.Const, List<LymTerm>>) {
            val (head, arguments) = application
            if (head.name != CorePrelude.BOOL.child("rec")) return
            val recursor = kernel.environment.lookupRecursorByName(head.name) ?: return
            if (arguments.size != recursor.fixedArgumentCount + 1) return
            val test = arguments[recursor.targetArgumentOffset]
            val clauses = recursor.constructorCases.mapIndexed { index, case ->
                val branch = arguments[recursor.caseArgumentOffset + index] as? LymTerm.Lam ?: return
                case.constructorName to (branch.body.withoutInnerBinders(1) ?: return)
            }.toMap()
            val positive = clauses[CorePrelude.BOOL.child("true")] ?: return
            val negative = clauses[CorePrelude.BOOL.child("false")] ?: return
            val (lemma, claim) = when {
                reduce(negative) == CorePrelude.falseType() -> guardedTrue to positive
                reduce(positive) == CorePrelude.falseType() -> guardedFalse to negative
                else -> return
            }
            if (!kernel.isProposition(scope, claim)) return
            val rule = applyConstant(lemma, emptyList(), listOf(test, claim))
            val premise = kernel.whnf(scope, kernel.infer(scope, rule)) as? LymTerm.Pi ?: return
            if (!kernel.isTypeDefEq(scope, premise.domain, candidate.type)) return
            val conclusion = premise.codomain.withoutInnerBinders(1) ?: return
            add(LymTerm.App(rule, candidate.proof), conclusion)?.let(::split)
        }
    }

    private val evidence = facts
    private val assumptions = facts.asReversed().map { proof -> proof to lazy(LazyThreadSafetyMode.NONE) {
        kernel.observationFactType(scope, proof)
    } }

    private val reached by lazy(LazyThreadSafetyMode.NONE) {
        Candidates().apply {
            val roots = assumptions.mapNotNull { (proof, type) -> add(proof, type.value) }
            roots.forEach(::split)
            // Eliminate a preservation law only when the reached facts
            // already prove its exact premise. Each rule fires at most once.
            // Dropping the proof binder rules out dependent implications.
            val remaining = ordered.filter { it.type is LymTerm.Pi }.toMutableList()
            while (remaining.isNotEmpty()) {
                val count = ordered.size
                remaining.removeAll { fact ->
                    val rule = fact.type as LymTerm.Pi
                    val conclusion = rule.codomain.withoutInnerBinders(1) ?: return@removeAll true
                    if (!kernel.isProposition(scope, rule.domain)) return@removeAll true
                    val premise = reduce(rule.domain)
                    val proof = byShape[shape(premise)].orEmpty().firstOrNull {
                        it.type == premise || kernel.isTypeDefEq(scope, it.type, premise)
                    }?.proof ?: return@removeAll false
                    add(LymTerm.App(fact.proof, proof), conclusion)?.let(::split)
                    true
                }
                if (ordered.size == count) break
                // A partially applied rule (or one of its conjuncts) may
                // itself require premises. Queue each new fact only once.
                for (i in count until ordered.size) {
                    if (ordered[i].type is LymTerm.Pi) remaining.add(ordered[i])
                }
            }
        }
    }

    private val local by lazy(LazyThreadSafetyMode.NONE) {
        Candidates().apply {
            scope.forEachBinding { index, prefix, binding ->
                // Context validation already inferred this domain at its prefix.
                // Only move proofs into the goal scope, never heap terms just to
                // determine whether they might be proofs.
                if (!kernel.isProposition(prefix, binding.type)) return@forEachBinding
                val reduced = reduce(binding.type.weaken(index + 1))
                if (reached.byShape[shape(reduced)].orEmpty().any { it.type == reduced }) return@forEachBinding
                add(bound(index), reduced)?.let(::split)
            }
        }
    }

    private fun reduce(type: LymTerm): LymTerm = reductions.getOrPut(type) {
        kernel.whnf(scope, type).also { reductions[it] = it }
    }

    private fun shape(type: LymTerm): Shape {
        var head = type
        var arity = 0
        while (head is LymTerm.App) {
            head = head.function
            arity++
        }
        return Shape(head.javaClass, (head as? LymTerm.Const)?.name, arity)
    }

    /** Opening a locally supplied lambda does not require unfolding a predicate or either heap. */
    private fun sameAppliedPredicate(candidate: LymTerm, application: Pair<LymTerm.Const, List<LymTerm>>): Boolean {
        val (head, arguments) = candidate.constantApplication() ?: return false
        if (head != application.first || arguments.size != application.second.size) return false
        return arguments.indices.all { index ->
            val left = arguments[index]
            val right = application.second[index]
            queries.hasSameStructure(left, right) || queries.hasSameStructure(
                openedOperands.getOrPut(left) { left.openLambdaApplication() },
                openedOperands.getOrPut(right) { right.openLambdaApplication() })
        }
    }

    fun prove(goal: LymTerm): LymTerm = findProof(goal)
        ?: throw CoreKernelException("cannot establish the required observation of this exit")

    /** A checked negative identity comparison separates these exact allocation numbers in either order. */
    fun distinctAddresses(first: LymTerm, second: LymTerm): LymTerm? {
        fun forward(left: LymTerm, right: LymTerm): LymTerm? {
            val comparison = applyConstant(ReferenceIdentity.comparison, emptyList(), listOf(left, right))
            val rejected = findProof(CorePrelude.eqType(CorePrelude.boolType(), comparison, LymTerm.Const(CorePrelude.BOOL.child("false")))) ?: return null
            val iff = applyConstant(natEqualFalseIff, emptyList(), listOf(left, right))
            val implications = reduce(kernel.infer(scope, iff)).constantApplication().andOperands() ?: return null
            return LymTerm.App(applyConstant(andLeft, emptyList(), implications + iff), rejected)
        }
        forward(first, second)?.let { return it }
        val reverse = forward(second, first) ?: return null
        val nat = LymTerm.Const(CorePrelude.NAT)
        val equality = CorePrelude.eqType(nat, first, second)
        val symmetric = applyConstant(eqSym, listOf(level(1)), listOf(nat, first.weaken(1), second.weaken(1), bound(0)))
        return LymTerm.Lam(equality, LymTerm.App(reverse.weaken(1), symmetric))
    }

    fun findProof(goal: LymTerm): LymTerm? {
        val shape = shape(goal)
        val previous = answers.getOrPut(shape) { mutableListOf() }
        previous.firstOrNull { it.type == goal }?.let { return it.proof }
        // Conjunctions are split by search. Rewriting the whole tree after a failed leaf
        // would retry every prefix with an expanding set of equivalent observations.
        val atomic = goal.constantApplication().andOperands() == null
        val specialized by lazy(LazyThreadSafetyMode.NONE) {
            if (atomic) substituteReachedEqualities(goal) else null
        }
        val proof = search(goal, shape) { specialized } ?: specialized ?: (if (atomic) specializeFact(goal) else null)
            ?: (if (atomic) applicationEquality(goal) else null)
            ?: (if (atomic) aliasEquality(goal) else null)
            ?: reached.measured.firstNotNullOfOrNull { proveMeasuredValueBridge(kernel, scope, goal, it) }
        previous.add(Answer(goal, proof))
        return proof
    }

    /** Reached equalities need only agree by conversion with the operands
     * of an observation. Rebuild the common application one argument at a
     * time. Each recursive goal concerns a strict subterm of both operands. */
    private fun applicationEquality(goal: LymTerm, argumentProof: (LymTerm) -> LymTerm? = ::findProof): LymTerm? {
        val (equality, terms) = reduce(goal).constantApplication() ?: return null
        if (equality.name != CorePrelude.EQ || terms.size != 3 || equations().isEmpty()) return null
        val rank = equality.levels.singleOrNull() ?: return null
        val (type, left, right) = terms
        val (head, first) = left.constantApplication() ?: return null
        val (other, second) = right.constantApplication() ?: return null
        if (head != other || first.size != second.size || first.isEmpty()) return null
        var function: LymTerm = head
        var proof = CorePrelude.eqRefl(type, left, rank)
        for ((i, from) in first.withIndex()) {
            val to = second[i]
            if (!queries.hasSameStructure(from, to)) {
                val binder = kernel.whnf(scope, kernel.infer(scope, function)) as? LymTerm.Pi ?: return null
                val domain = binder.domain
                if (!queries.isDefEq(scope, domain, from, to)) {
                    val level = (kernel.whnf(scope, kernel.infer(scope, domain)) as? LymTerm.Sort)?.level ?: return null
                    val applied = first.drop(i + 1).fold(LymTerm.App(function.weaken(1), bound(0)) as LymTerm) { term, fixed ->
                        LymTerm.App(term, fixed.weaken(1))
                    }
                    val body = CorePrelude.eqType(type.weaken(1), left.weaken(1), applied, rank)
                    try {
                        // A dependent suffix can cease to typecheck at a variable argument.
                        kernel.checkTerm(scope.extend(null, domain), body, prop())
                    } catch (failure: CoreKernelException) {
                        if (failure.missingDeclaration != null) throw failure
                        return null
                    }
                    val same = argumentProof(CorePrelude.eqType(domain, from, to, level)) ?: return null
                    proof = applyConstant(transport, listOf(level, level(0)),
                        listOf(domain, LymTerm.Lam(domain, body), from, to, same, proof))
                }
            }
            function = LymTerm.App(function, to)
        }
        return proof
    }

    private fun search(goal: LymTerm, originalShape: Shape, specialize: (() -> LymTerm?)? = null): LymTerm? {
        assumptions.firstOrNull { (_, type) -> type.value == goal }?.let { return it.first }
        fun split(operands: List<LymTerm>): LymTerm? {
            val (left, right) = operands
            val first = findProof(left) ?: return null
            val second = findProof(right) ?: return null
            return applyConstant(andIntro, emptyList(), listOf(left, right, first, second))
        }
        val originalConjuncts = goal.constantApplication().andOperands()
        originalConjuncts?.let { split(it)?.let { proof -> return proof } }

        fun quickConversion(type: LymTerm, target: LymTerm): Boolean? =
            try {
                queries.withNormalizationBudget(maxTransformNodes = 4096, maxSteps = 256) {
                    queries.isTypeDefEq(scope, type, target)
                }
            } catch (_: CoreKernelException) {
                null
            }

        // A proof of the named predicate can be reused without exposing its implementation.
        val declaration = originalShape.declaration?.let(kernel.environment::lookup)
        if (declaration?.transparency == CoreTransparency.TRANSPARENT && declaration.value != null) {
            val deferred = mutableListOf<Pair<LymTerm, LymTerm>>()
            for ((proof, type) in assumptions) {
                if (shape(type.value) != originalShape) continue
                when (quickConversion(type.value, goal)) {
                    true -> return proof
                    null -> deferred.add(proof to type.value)
                    false -> Unit
                }
            }
            deferred.firstOrNull { (_, type) -> kernel.isTypeDefEq(scope, type, goal) }?.let { return it.first }
        }

        val reduced = reduce(goal)
        if (reduced == LymTerm.Const(truth)) return LymTerm.Const(truth.child("intro"))
        val shape = shape(reduced)
        val application = reduced.constantApplication()
        val matching = reached.byShape[shape].orEmpty()
        matching.firstOrNull { it.type == reduced }?.let { return it.proof }
        reached.byShape[shape(CorePrelude.falseType())]?.firstOrNull { it.type == CorePrelude.falseType() }?.let {
            return applyConstant(LName("lym.logic.falseElimProp"), emptyList(), listOf(goal, it.proof))
        }
        if (application != null) {
            matching.firstOrNull { sameAppliedPredicate(it.type, application) }?.let { return it.proof }
            val (head, arguments) = application
            if (head.name == CorePrelude.EQ && head.levels.size == 1 && arguments.size == 3) {
                val (type, left, right) = arguments
                if (kernel.isDefEq(scope, type, left, right)) return CorePrelude.eqRefl(type, left, head.levels.single())
            }
        }
        val deferred = mutableListOf<Candidate>()
        fun convert(candidate: Candidate): Boolean = quickConversion(candidate.type, reduced) ?: run {
            deferred.add(candidate)
            false
        }
        matching.firstOrNull(::convert)?.let { return it.proof }
        if (includeLocalProofs) {
            val lexical = local.byShape[shape].orEmpty()
            lexical.firstOrNull { it.type == reduced }?.let { return it.proof }
            lexical.firstOrNull(::convert)?.let { return it.proof }
        }
        fun compatible(candidate: Candidate): Boolean {
            val first = shape.declaration
            val second = candidate.shape.declaration
            // Distinct inductive families at weak head cannot convert.
            return first == null || second == null || first == second ||
                kernel.environment.lookupInductive(first) == null || kernel.environment.lookupInductive(second) == null
        }
        fun otherCandidate(candidate: Candidate): Boolean =
            candidate.shape != shape && compatible(candidate) && convert(candidate)
        reached.ordered.firstOrNull(::otherCandidate)?.let { return it.proof }
        if (includeLocalProofs) local.ordered.firstOrNull(::otherCandidate)?.let { return it.proof }
        deferred.firstOrNull { kernel.isTypeDefEq(scope, it.type, reduced) }?.let { return it.proof }
        if (application != null) {
            val (head, arguments) = application
            if (head.name == CorePrelude.EQ && head.levels.size == 1 && arguments.size == 3) {
                val (type, left, right) = arguments
                val equations = if (includeLocalProofs) matching + local.byShape[shape].orEmpty() else matching
                equalityChain(type, left, right, head.levels, equations, specialize)?.let { return it }
            }
        }
        val disjunction = goal.constantApplication()?.takeIf { (head, args) -> head.name == alternative && args.size == 2 }
        if (disjunction != null) {
            val cases = disjunction.second
            findProof(cases[0])?.let { return applyConstant(leftCase, emptyList(), cases + it) }
            findProof(cases[1])?.let { return applyConstant(rightCase, emptyList(), cases + it) }
        }
        if (reduced is LymTerm.Pi && kernel.isProposition(scope, reduced.domain)) {
            val extended = ExitObservationProofs(kernel, scope.extend(reduced.nameHint, reduced.domain),
                evidence.map { it.weaken(1) } + bound(0), includeLocalProofs)
            val proof = extended.findProof(reduced.codomain) ?: return null
            return LymTerm.Lam(reduced.domain, proof)
        }
        return if (originalConjuncts == null) application.andOperands()?.let(::split) else null
    }

    /** Transport a reached invariant to the branch value, or reduce a goal on a
     * snapshot to the corresponding observation of the current heap. A single
     * equation suffices here. Do not orient a search recursively in both directions. */
    private fun specializeFact(goal: LymTerm): LymTerm? {
        val target = reduce(goal)
        val candidates = reached.byShape[shape(target)].orEmpty()
        val equality = target.constantApplication()?.takeIf { (head, args) ->
            head.name == CorePrelude.EQ && head.levels.size == 1 && args.size == 3
        }
        if (candidates.isEmpty() && equality == null) return null
        for (equation in equations()) {
            val (head, operands) = checkNotNull(equation.type.constantApplication())
            val universe = head.levels.singleOrNull() ?: continue
            val (type, from, to) = operands
            if (from is LymTerm.Const || from == to) continue
            fun transportAcross(body: LymTerm, prove: () -> LymTerm?): LymTerm? {
                // Abstracting a subterm can invalidate dependent arguments.
                try {
                    kernel.checkTerm(scope.extend(null, type), body, prop())
                } catch (failure: CoreKernelException) {
                    if (failure.missingDeclaration != null) throw failure
                    return null
                }
                val evidence = prove() ?: return null
                return applyConstant(transport, listOf(universe, level(0)),
                    listOf(type, LymTerm.Lam(type, body), from, to, equation.proof, evidence))
            }
            for (candidate in candidates) {
                val body = candidate.type.abstractOccurrences(from) ?: continue
                transportAcross(body) {
                    candidate.proof.takeIf { kernel.isTypeDefEq(scope, body.instantiateArguments(listOf(to)), target) }
                }?.let { return it }
            }
            // The reached packet can contain projections through a refinement
            // wrapper. Abstract the requested endpoint instead, before unfolding
            // the predicate, and compare the premise by conversion.
            val motive = goal.abstractOccurrences(to)
            if (motive != null) {
                val premise = motive.instantiateArguments(listOf(from))
                transportAcross(motive) {
                    candidates.firstOrNull { kernel.isTypeDefEq(scope, it.type, premise) }?.proof
                }?.let { return it }
            }
            if (equality == null || to is LymTerm.Const) continue
            val body = target.abstractOccurrences(to) ?: continue
            transportAcross(body) {
                val observed = body.instantiateArguments(listOf(from)).constantApplication() ?: return@transportAcross null
                val (carrier, left, right) = observed.second
                if (kernel.isDefEq(scope, carrier, left, right)) CorePrelude.eqRefl(carrier, left, equality.first.levels.single())
                else null
            }?.let { return it }
        }
        return null
    }

    private fun aliasEquality(goal: LymTerm): LymTerm? {
        val (head, terms) = reduce(goal).constantApplication() ?: return null
        if (head.name != CorePrelude.EQ || terms.size != 3 || head.levels.size != 1) return null
        val (type, left, right) = terms
        val reader = AliasObservation(kernel, scope, head.levels.single(), type, left, right)
        if (!reader.applicable) return null
        for (equation in equations()) {
            val (equality, operands) = checkNotNull(equation.type.constantApplication())
            val level = equality.levels.singleOrNull() ?: continue
            val (domain, from, to) = operands
            if (from is LymTerm.Const || to is LymTerm.Const || from == to) continue
            reader.across(domain, level, from, to, equation.proof)?.let { return it }
            val reverse = applyConstant(eqSym, listOf(level), operands + equation.proof)
            reader.across(domain, level, to, from, reverse)?.let { return it }
        }
        return null
    }

    private fun equations(): List<Candidate> {
        val equality = Shape(LymTerm.Const::class.java, CorePrelude.EQ, 3)
        return reached.byShape[equality].orEmpty() +
            if (includeLocalProofs) local.byShape[equality].orEmpty() else emptyList()
    }

    /** Specialize a proposition by the actual reached value of a request or call. */
    private fun substituteReachedEqualities(goal: LymTerm): LymTerm? {
        val substitutions = mutableListOf<Substitution>()
        var target = goal
        val seen = hashSetOf(target)
        for (equation in equations()) {
            val (head, operands) = checkNotNull(equation.type.constantApplication())
            val universe = head.levels.singleOrNull() ?: continue
            val (type, from, to) = operands
            if (from is LymTerm.Const || from == to) continue
            val body = target.abstractOccurrences(from) ?: continue
            if (to.abstractOccurrences(from) != null) continue
            // Replacing a value inside a dependent argument can change the required type of its evidence.
            try {
                kernel.checkTerm(scope.extend(null, type), body, prop())
            } catch (_: CoreKernelException) {
                continue
            }
            val next = body.instantiateArguments(listOf(to))
            if (!seen.add(next)) continue
            substitutions.add(Substitution(type, universe, from, to, equation.proof, LymTerm.Lam(type, body)))
            target = next
        }
        if (substitutions.isEmpty()) return null
        val evidence = search(target, shape(target)) ?: aliasEquality(target) ?: return null
        return substitutions.asReversed().fold(evidence) { proof, rewrite ->
            val reverse = applyConstant(eqSym, listOf(rewrite.universe),
                listOf(rewrite.type, rewrite.from, rewrite.to, rewrite.evidence))
            applyConstant(transport, listOf(rewrite.universe, level(0)),
                listOf(rewrite.type, rewrite.motive, rewrite.to, rewrite.from, reverse, proof))
        }
    }

    /** Connect reached equalities by their actual endpoints. Build a proof only for the chosen path. */
    private fun equalityChain(
        type: LymTerm, left: LymTerm, right: LymTerm, levels: List<CoreLevel>, candidates: List<Candidate>,
        specialize: (() -> LymTerm?)?, bridgeApplications: Boolean = true,
    ): LymTerm? {
        val edges = mutableMapOf<LymTerm, MutableList<EqualityEdge>>()
        val universe = levels.single().normalize()
        for (candidate in candidates) {
            val (head, arguments) = candidate.type.constantApplication() ?: continue
            if (head.levels.singleOrNull()?.normalize() != universe || arguments.size != 3) continue
            val (domain, first, second) = arguments
            if (first == second || !kernel.isTypeDefEq(scope, type, domain)) continue
            edges.getOrPut(first, ::mutableListOf).add(EqualityEdge(first, second, candidate.proof, false))
            edges.getOrPut(second, ::mutableListOf).add(EqualityEdge(second, first, candidate.proof, true))
        }
        if (edges.isEmpty()) return null
        val comparisons = IdentityHashMap<LymTerm, IdentityHashMap<LymTerm, Boolean>>()
        fun compatible(first: LymTerm, second: LymTerm): Boolean {
            if (queries.hasSameStructure(first, second)) return true
            comparisons[first]?.get(second)?.let { return it }
            comparisons[second]?.get(first)?.let { return it }
            val equal = queries.isDefEq(scope, type, first, second)
            comparisons.getOrPut(first) { IdentityHashMap() }[second] = equal
            return equal
        }
        // An intermediate endpoint, such as a projection of a framed
        // value, need not occur in the conclusion. For this extra hop use
        // only argument equalities already connected by the original facts.
        // This keeps the search finite even with x = f(x).
        fun bridge(first: LymTerm, second: LymTerm): LymTerm? {
            if (first !is LymTerm.App || second !is LymTerm.App) return null
            return applicationEquality(CorePrelude.eqType(type, first, second, universe)) { argument ->
                val (head, args) = checkNotNull(argument.constantApplication())
                equalityChain(args[0], args[1], args[2], head.levels, candidates, null, bridgeApplications = false)
            }
        }
        fun route(convert: Boolean, congruence: Boolean = false): List<EqualityHop>? {
            val traced = mutableMapOf<LymTerm, EqualityHop?>(left to null)
            val pending = ArrayDeque(listOf(left))
            while (pending.isNotEmpty()) {
                val from = pending.removeFirst()
                if (from == right || convert && compatible(from, right)) {
                    return generateSequence(traced[from]) { traced[it.previous] }.toList().asReversed()
                }
                val next = if (convert) edges.asSequence().filter { compatible(from, it.key) }.flatMap { it.value }
                    else edges[from].orEmpty().asSequence()
                for (edge in next) {
                    if (edge.to !in traced) {
                        traced[edge.to] = EqualityHop(from, edge)
                        pending.addLast(edge.to)
                    }
                }
                if (congruence) for (to in edges.keys.asSequence() + right) {
                    if (to in traced || compatible(from, to)) continue
                    val proof = bridge(from, to) ?: continue
                    traced[to] = EqualityHop(from, EqualityEdge(from, to, proof, false))
                    pending.addLast(to)
                }
            }
            return null
        }
        val path = route(convert = false) ?: run {
            // Typed transport of a reached equality can close the goal without unfolding every candidate endpoint.
            specialize?.invoke()?.let { return it }
            route(convert = true) ?: (if (bridgeApplications) route(convert = true, congruence = true) else null)
                ?: return null
        }
        var proof: LymTerm? = null
        for ((previous, edge) in path) {
            val step = if (edge.reversed) applyConstant(eqSym, levels, listOf(type, edge.to, edge.from, edge.proof)) else edge.proof
            proof = proof?.let { applyConstant(eqTrans, levels, listOf(type, left, previous, edge.to, it, step)) } ?: step
        }
        return proof
    }
}

private fun Pair<LymTerm.Const, List<LymTerm>>?.andOperands(): List<LymTerm>? =
    this?.takeIf { (head, arguments) -> head.name == and && head.levels.isEmpty() && arguments.size == 2 }?.second

internal fun proveObservedSelection(
    kernel: LymKernel, scope: CoreContext, code: EffectProofCode, step: EffectProofStep.Elimination,
    goal: (LymTerm) -> LymTerm, facts: List<LymTerm>,
    prove: (CoreContext, (LymTerm) -> LymTerm, EffectProofCode, List<LymTerm>) -> LymTerm,
): LymTerm? {
    val types = facts.map { kernel.observationFactType(scope, it) }
    val depth = types.size
    val proof = proveCheckedEffectSelection(kernel, scope, code, step, { selected ->
        types.indices.reversed().fold(goal(selected).weaken(depth)) { tail, index ->
            LymTerm.Pi(types[index].weaken(index), tail)
        }
    }) { inner, specialize, arm ->
        val domains = types.mapIndexed { index, type -> specialize(type).weaken(index) }
        val under = domains.fold(inner) { at, type -> at.extend("observed", type) }
        val assumptions = List(depth) { bound(depth - 1 - it) }
        val body = prove(under, { specialize(it).weaken(depth) }, arm.weaken(depth), assumptions)
        domains.asReversed().fold(body) { tail, type -> LymTerm.Lam(type, tail) }
    } ?: return null
    return facts.fold(proof, LymTerm::App)
}
