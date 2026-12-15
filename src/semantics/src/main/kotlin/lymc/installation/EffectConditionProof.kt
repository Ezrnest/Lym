package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CorePrelude
import lymc.core.CoreRecursor
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.sameStructure
import lymc.core.type
import lymc.core.weaken
import lymc.sir.EffectCore
import lymc.sir.EffectRegionResult
import lymc.sir.FieldMatchCoverage
import lymc.sir.FieldMatchTelescope
import lymc.sir.applyFieldMatch
import lymc.sir.matchCases

private val normalExitCondition = LName("lym.program.semantics.normalExitCondition")
internal val normalExitConditionWithCalls = LName("lym.program.semantics.normalExitConditionWithCalls")
private val dataAccessCondition = LName("lym.program.semantics.dataAccessCondition")
internal val effectRequestCondition = LName("lym.program.semantics.requestCondition")
private val heapOperation = LName("lym.program.computation.HeapOp")
private val option = LName("lym.core.Option")
private val trueProposition = LName("lym.core.True")
private val conjunction = LName("lym.logic.And")
private val disjunction = LName("lym.logic.Or")
private val placeAddress = LName("lym.program.computation.PlaceAddress")

internal class ProofConjunction(private val clauses: List<LymTerm>) {
    private val tails = clauses.asReversed().runningReduce { rest, first ->
        applyConstant(conjunction, emptyList(), listOf(first, rest))
    }.asReversed()

    val type: LymTerm get() = tails.firstOrNull() ?: LymTerm.Const(trueProposition)

    fun map(transform: (LymTerm) -> LymTerm): ProofConjunction = ProofConjunction(clauses.map(transform))

    fun introduce(proofs: List<LymTerm>): LymTerm =
        (clauses.size - 2 downTo 0).fold(proofs.lastOrNull() ?: LymTerm.Const(trueProposition.child("intro"))) { rest, index ->
            applyConstant(conjunction.child("intro"), emptyList(), listOf(clauses[index], tails[index + 1], proofs[index], rest))
        }

    fun project(index: Int, proof: LymTerm): LymTerm {
        var current = proof
        for (slot in 0 until index) {
            current = applyConstant(conjunction.child("right"), emptyList(), listOf(clauses[slot], tails[slot + 1], current))
        }
        return if (index == clauses.lastIndex) current else
            applyConstant(conjunction.child("left"), emptyList(), listOf(clauses[index], tails[index + 1], current))
    }

    fun projections(proof: LymTerm): List<LymTerm> {
        var remainder = proof
        return clauses.indices.map { index ->
            if (index == clauses.lastIndex) remainder else {
                val arguments = listOf(clauses[index], tails[index + 1], remainder)
                remainder = applyConstant(conjunction.child("right"), emptyList(), arguments)
                applyConstant(conjunction.child("left"), emptyList(), arguments)
            }
        }
    }
}

private enum class EffectCondition(val diagnostic: String) {
    NORMAL_EXIT("cannot prove that this computation has only normal exits"),
    DATA_ACCESS("cannot prove the data access condition for this computation"),
    PURE("cannot prove that this computation issues no heap or registration requests and enters no unverified calls"),
}

/** Supplies a candidate for an open proposition selected by the installer's proof obligation. */
fun interface ScopedProofSearch {
    fun solve(queries: CoreTypeQueries, context: CoreContext, proposition: LymTerm): LymTerm?
}

internal fun proveNormalExitCondition(
    kernel: LymKernel,
    context: CoreContext,
    system: LymTerm,
    error: LymTerm,
    result: LymTerm,
    computation: LymTerm,
    leafSearch: ScopedProofSearch? = null,
    workUniverse: CoreLevel = level(0),
    code: EffectProofCode? = null,
): LymTerm {
    val goal = applyConstant(normalExitCondition, listOf(workUniverse), listOf(system, error, result, computation))
    return proveEffectCondition(kernel, context, goal, EffectCondition.NORMAL_EXIT, code, leafSearch = leafSearch)
}

internal fun proveNormalExitConditionWithCalls(
    kernel: LymKernel, scope: CoreContext, condition: LymTerm, call: ScopedProofSearch,
): LymTerm = proveEffectCondition(kernel, scope, condition, EffectCondition.NORMAL_EXIT) { queries, local, goal ->
    if (goal == LymTerm.Const(trueProposition)) LymTerm.Const(trueProposition.child("intro")) else call.solve(queries, local, goal)
}

internal fun proveDataAccessCondition(
    kernel: LymKernel,
    context: CoreContext,
    system: LymTerm,
    error: LymTerm,
    result: LymTerm,
    reads: LymTerm,
    writes: LymTerm,
    computation: LymTerm,
    workUniverse: CoreLevel = level(0),
    code: EffectProofCode? = null, facts: List<CheckedEffectStaticFact> = emptyList(),
): LymTerm {
    val goal = applyConstant(dataAccessCondition, listOf(workUniverse), listOf(system, error, result, reads, writes, computation))
    return proveEffectCondition(kernel, context, goal, EffectCondition.DATA_ACCESS, code, facts)
}

internal fun forbiddenRequests(system: LymTerm, universe: CoreLevel): LymTerm {
    val operation = applyConstant(heapOperation, listOf(universe), listOf(system.weaken(1), bound(0)))
    return LymTerm.Lam(type(universe), LymTerm.Lam(operation, LymTerm.Const(CorePrelude.FALSE_PROP)))
}

internal fun purityCondition(
    system: LymTerm, error: LymTerm, result: LymTerm, computation: LymTerm, universe: CoreLevel,
): LymTerm = applyConstant(effectRequestCondition, listOf(universe),
    listOf(system, error, result, forbiddenRequests(system, universe), computation))

internal fun provePurityCondition(kernel: LymKernel, context: CoreContext, goal: LymTerm, code: EffectProofCode? = null): LymTerm =
    proveEffectCondition(kernel, context, goal, EffectCondition.PURE, code)

/** Search the introductions exposed by the installed checked condition. */
private fun proveEffectCondition(
    kernel: LymKernel, context: CoreContext, goal: LymTerm, kind: EffectCondition,
    code: EffectProofCode? = null, accessFacts: List<CheckedEffectStaticFact> = emptyList(),
    leafSearch: ScopedProofSearch? = null,
): LymTerm {
    val computationRecursor = kernel.environment.lookupInductive(EffectCore.computation)?.recursor
        ?: throw CoreKernelException("effect condition proof needs the checked Computation recursor")

    fun reject(): Nothing = throw CoreKernelException(kind.diagnostic)

    fun failedAccess(scope: CoreContext, condition: LymTerm): Nothing {
        val (head, arguments) = condition.constantApplication() ?: rejectPermission()
        val computation = when {
            head.name == dataAccessCondition && arguments.size == 6 -> arguments.last()
            head.name == computationRecursor.recursorName && arguments.size == computationRecursor.fixedArgumentCount ->
                arguments[computationRecursor.targetArgumentOffset]
            else -> rejectPermission()
        }
        val application = kernel.whnf(scope, computation).constantApplication()
        if (application?.first?.name == EffectCore.computation.child("invoke")) {
            throw CoreKernelException("cannot prove data access for a registered call without a checked access premise")
        }
        rejectPermission()
    }

    fun prove(
        scope: CoreContext, condition: LymTerm, facts: List<CheckedEffectStaticFact>, source: EffectProofCode? = null,
    ): LymTerm {
        val selection = source?.checkedSelection()
        if (selection != null) {
            val term = checkNotNull(source).computation
            val family = LymTerm.Lam(kernel.infer(scope, term), condition.abstractOccurrences(term) ?: condition.weaken(1))
            proveCheckedEffectSelection(kernel, scope, source, selection, { selected -> LymTerm.App(family, selected) }) { inner, specialize, arm ->
                prove(inner, LymTerm.App(specialize(family), arm.computation), facts.map { it.map(specialize) }, arm)
            }?.let { return it }
        }
        val reduced = kernel.whnf(scope, condition)
        fun solveLeaf() = leafSearch?.solve(kernel.typeQueries(), scope, reduced) ?: reject()
        if (reduced is LymTerm.Pi) {
            val inner = scope.extend(reduced.nameHint, reduced.domain)
            return LymTerm.Lam(reduced.nameHint, reduced.domain, prove(inner, reduced.codomain, facts.underBinders(1)))
        }
        val (head, arguments) = reduced.constantApplication() ?: return solveLeaf()
        if (head.name == trueProposition && arguments.isEmpty()) {
            return if (leafSearch == null) LymTerm.Const(trueProposition.child("intro")) else solveLeaf()
        }
        if (head.name == conjunction && arguments.size == 2) {
            return applyConstant(conjunction.child("intro"), head.levels, arguments + arguments.map { prove(scope, it, facts) })
        }
        if (kind == EffectCondition.DATA_ACCESS) {
            when (head.name) {
                CorePrelude.EQ, disjunction -> return provePlaceMembership(kernel, scope, reduced, facts)
                CorePrelude.FALSE_PROP -> failedAccess(scope, condition)
            }
        }
        // Eliminate the actual guard when a selected computation is still neutral.
        if (head.name != computationRecursor.recursorName ||
            arguments.size != computationRecursor.fixedArgumentCount) return solveLeaf()
        val target = computationRecursor.targetArgumentOffset
        val computation = kernel.whnf(scope, arguments[target])
        val selected = computation.constantApplication() ?: reject()
        val exposed = if (computation === arguments[target]) reduced else applyConstant(head.name, head.levels,
            arguments.mapIndexed { index, argument -> if (index == target) computation else argument })
        return proveEffectSelection(kernel, scope, selected, exposed) { inner, specialize ->
            prove(inner, specialize(exposed), facts.map { it.map(specialize) })
        } ?: reject()
    }

    val proof = prove(context, goal, accessFacts, code)
    kernel.checkTerm(context, proof, goal)
    return proof
}

/** Prove a condition in the same telescope as a supported elimination. */
internal fun proveEffectSelection(
    kernel: LymKernel, scope: CoreContext, selection: Pair<LymTerm.Const, List<LymTerm>>, goal: LymTerm,
    prove: (CoreContext, (LymTerm) -> LymTerm) -> LymTerm,
): LymTerm? = proveEffectSelectionCases(kernel, scope, selection, goal) { inner, _, _, specialize ->
    prove(inner, specialize)
}

/** Specialize the whole bind goal when the prefix selects a branch that is still neutral. */
internal fun proveEffectBindSelection(
    kernel: LymKernel, scope: CoreContext, code: EffectProofCode, prefix: EffectProofCode, goal: () -> LymTerm,
    prove: (CoreContext, (LymTerm) -> LymTerm, EffectProofCode) -> LymTerm,
): LymTerm? {
    val checked = prefix.checkedSelection()
    if (checked != null) {
        // The ordinary prefix proof enters a known branch directly, including after this specialization.
        if (checked.knownConstructor(kernel, scope) != null) return null
        val recursor = kernel.environment.lookupRecursorByName(checked.application.first.name) ?: return null
        if (checked.observesSubject || recursor.indexCount > 0) {
            val family = goal().abstractOccurrences(prefix.computation) ?: return null
            return proveCheckedEffectSelection(kernel, scope, prefix, checked, { selected ->
                family.instantiateArguments(listOf(selected))
            }) { inner, _, branch ->
                val added = inner.size - scope.size
                // Change only the selected computation. An indexed constructor can have
                // a different type from the outer subject, which must stay in scope.
                val specialize = CoreOccurrenceSpecialization(prefix.computation, branch.computation, added)
                prove(inner, specialize, code.withSelectedPrefix(branch, specialize))
            }
        }
        return proveEffectSelectionCases(kernel, scope, checked.application, goal(), checked) { inner, _, _, specialize ->
            prove(inner, specialize, code.specialize(specialize))
        }
    }
    val structural = prefix.structuralApplication(kernel, scope) ?: return null
    return proveEffectSelection(kernel, scope, structural, goal()) { inner, specialize ->
        prove(inner, specialize, code.specialize(specialize))
    }
}

internal fun EffectProofStep.Selection.knownConstructor(
    kernel: LymKernel, scope: CoreContext,
): Pair<LName, List<LymTerm>>? {
    fun find(term: LymTerm): Pair<LName, List<LymTerm>>? {
        val (constructor, arguments) = term.constantApplication() ?: return null
        val arm = arms[constructor.name] ?: return null
        val recursor = kernel.environment.lookupRecursorByName(application.first.name) ?: return null
        if (arguments.size != recursor.parameterCount + arm.fieldCount) return null
        return constructor.name to arguments.drop(recursor.parameterCount)
    }
    // Signed decisions supply their checked arms, without exposing decision implementation terms.
    // Other selections may reduce to a constructor; reduction can also compact a constructor to a native literal.
    return find(subject) ?: if (runtimeGuard == null) find(kernel.whnf(scope, subject)) else null
}

internal fun proveCheckedEffectSelection(
    kernel: LymKernel, scope: CoreContext, code: EffectProofCode, step: EffectProofStep.Elimination,
    goal: (LymTerm) -> LymTerm,
    prove: (CoreContext, (LymTerm) -> LymTerm, EffectProofCode) -> LymTerm,
): LymTerm? {
    val source = step as? EffectProofStep.Selection
    source?.knownConstructor(kernel, scope)?.let { (case, fields) ->
        return prove(scope, { it }, code.selectUnder(case, 0, fields))
    }
    val (head, arguments) = step.application
    val selected = applyConstant(head.name, head.levels, arguments)
    val observedSort = source?.observedSubjectSort
    if (source != null && observedSort != null) {
        val elimination = effectCaseElimination(kernel, scope, step.application, source) ?: return null
        val recursor = elimination.recursor
        val domain = elimination.domain
        val equality = CorePrelude.eqType(domain.weaken(1), source.subject.weaken(1), bound(0), observedSort)
        val selecting = arguments.take(recursor.fixedArgumentCount).mapIndexed { index, argument ->
            if (index == recursor.targetArgumentOffset) bound(1) else argument.weaken(2)
        }
        val calculation = applyConstant(head.name, head.levels, selecting + bound(0))
        // Change the selected computation and its indexed result together. The original
        // subject still occurs in the evidence supplied to each branch, including descent.
        val result = source.observedResultType
        val selectedGoal = goal(selected).abstractOccurrences(selected) ?: return null
        val family = if (result == null) {
            selectedGoal.weaken(2, under = 1).instantiateArguments(listOf(calculation))
        } else {
            val atSubject = CoreOccurrenceSpecialization(source.subject, bound(1), 2)(result)
            // Replace the abstract computation binder with the two binders of the motive.
            CoreOccurrenceSpecialization(listOf(bound(0) to calculation, result.weaken(1) to atSubject), 1)(selectedGoal)
        }
        val motive = LymTerm.Lam(domain, LymTerm.Pi(equality, family))
        val cases = elimination.cases(checked = true) ?: return null
        val proofs = cases.map { case ->
            val depth = case.scope.size - scope.size
            val equality = CorePrelude.eqType(domain.weaken(depth), source.subject.weaken(depth), case.specialize(source.subject), observedSort)
            val inner = case.scope.extend("observed", equality)
            val added = inner.size - scope.size
            val specialize: (LymTerm) -> LymTerm = if (result == null) {
                { it.weaken(added) }
            } else CoreOccurrenceSpecialization(result, case.specialize(result).weaken(1), added)
            val arm = code.selectUnder(case.name, added, case.fields.map { it.weaken(1) }, bound(0))
            // The original evaluated subject and its dependent facts stay bound in the outer scope.
            case.close(LymTerm.Lam(equality, prove(inner, specialize, arm)))
        }
        return LymTerm.App(elimination.apply(level(0), motive, proofs), arguments.last())
    }
    return proveEffectSelectionCases(kernel, scope, step.application, goal(selected), source) { inner, case, fields, specialize ->
        val arm = if (source == null) EffectProofCode.structural(specialize(selected))
            else code.select(case, specialize, fields)
        prove(inner, specialize, arm)
    }
}

/** Use one visit per checked arm to build both the public calculation and its correspondence proof. */
internal fun projectCheckedEffectSelection(
    kernel: LymKernel, scope: CoreContext, code: EffectProofCode, step: EffectProofStep.Selection, resultType: LymTerm,
    relation: (publicComputation: LymTerm, actualComputation: LymTerm) -> LymTerm,
    project: (CoreContext, (LymTerm) -> LymTerm, EffectProofCode) -> Pair<LymTerm, LymTerm>,
): Pair<LymTerm, LymTerm>? {
    val elimination = effectCaseElimination(kernel, scope, step.application, step) ?: return null
    val recursor = elimination.recursor
    val argumentCount = recursor.fixedArgumentCount + if (step.observesSubject) 1 else elimination.witnesses.size
    if (recursor.motiveLevelParameter == null || step.application.second.size != argumentCount) return null
    step.knownConstructor(kernel, scope)?.let { (case, fields) ->
        return project(scope, { it }, code.selectUnder(case, 0, fields))
    }
    val resultSort = kernel.whnf(scope, kernel.infer(scope, resultType)) as? LymTerm.Sort ?: return null
    val resultMotive = elimination.motive(resultType)
    val cases = elimination.cases(checked = true) ?: return null
    val projected = cases.map { case -> project(case.scope, case.specialize, code.select(case.name, case.specialize, case.fields)) }
    val computation = elimination.apply(resultSort.level, resultMotive,
        cases.zip(projected) { case, (term, _) -> case.close(term) })
    val proofMotive = elimination.selectionMotive(relation(computation, code.computation), computation, code.computation)
        ?: return null
    val proof = elimination.apply(level(0), proofMotive,
        cases.zip(projected) { case, (_, evidence) -> case.close(evidence) })
    return computation to proof
}

private fun proveEffectSelectionCases(
    kernel: LymKernel, scope: CoreContext, selection: Pair<LymTerm.Const, List<LymTerm>>, goal: LymTerm,
    checked: EffectProofStep.Selection? = null,
    prove: (CoreContext, LName, List<LymTerm>, (LymTerm) -> LymTerm) -> LymTerm,
): LymTerm? {
    val elimination = effectCaseElimination(kernel, scope, selection, checked) ?: return null
    val applied = checked?.appliedArgument
    if (applied != null) {
        val argumentType = instantiateCleanupFamily(applied.family, elimination.guard)
        val property = goal.abstractOccurrences(applied.value) ?: goal.weaken(1)
        val motive = elimination.motive(LymTerm.Pi(argumentType, property))
        val cases = elimination.cases(checked = true) ?: return null
        val proof = elimination.apply(level(0), motive, cases.map { case ->
            val argument = case.specialize(argumentType)
            val inner = case.scope.extend("completed", argument)
            fun specialize(term: LymTerm): LymTerm {
                val abstracted = term.abstractOccurrences(applied.value) ?: return case.specialize(term).weaken(1)
                val family = case.specialize(LymTerm.Lam(argumentType, abstracted)) as LymTerm.Lam
                return instantiateCleanupFamily(family, bound(0), addedBinders = 1)
            }
            case.close(LymTerm.Lam(argument, prove(inner, case.name, case.fields.map { it.weaken(1) }, ::specialize)))
        })
        return LymTerm.App(proof, applied.value)
    }
    val motive = if (elimination.recursor.indexCount == 0) {
        val family = goal.abstractOccurrences(elimination.guard) ?: return null
        LymTerm.Lam(elimination.domain, family)
    } else {
        val selected = applyConstant(selection.first.name, selection.first.levels, selection.second)
        elimination.selectionMotive(goal, selected) ?: return null
    }
    val cases = elimination.cases(checked != null) ?: return null
    return elimination.apply(level(0), motive, cases.map { case ->
        case.close(prove(case.scope, case.name, case.fields, case.specialize))
    })
}

private fun effectCaseElimination(
    kernel: LymKernel, scope: CoreContext, selection: Pair<LymTerm.Const, List<LymTerm>>, checked: EffectProofStep.Selection?,
): EffectCaseElimination? {
    val (head, arguments) = selection
    val recursor = kernel.environment.lookupRecursorByName(head.name) ?: return null
    // Checked selections carry the actual constructor arms from correspondence.
    // The structural fallback has no such program-point evidence.
    if (checked == null) when (recursor.inductiveName) {
        CorePrelude.BOOL, decisionFamily, option, EffectRegionResult.family, EffectCore.exit -> Unit
        else -> return null
    }
    // Eliminating the guard in the whole goal also specializes applications of a function-valued case result.
    if (recursor.caseArgumentOffset != recursor.parameterCount + recursor.blockInductiveNames.size ||
        arguments.size < recursor.fixedArgumentCount || head.levels.size != recursor.universeParameters.size) return null
    val excluded = checked?.indexExclusions.orEmpty()
    if (recursor.indexCount > 0 && (checked == null || checked.appliedArgument != null ||
            checked.observesSubject || excluded.isEmpty() && arguments.size != recursor.fixedArgumentCount)) return null
    val coverage = if (excluded.isEmpty()) null else FieldMatchCoverage(recursor.indexConditions(arguments) ?: return null,
        arguments.drop(recursor.fixedArgumentCount), excluded)
    val guard = arguments[recursor.targetArgumentOffset]
    if (checked != null && (checked.subject != guard ||
        recursor.matchCases.any { it.constructorName !in excluded &&
            checked.arms[it.constructorName]?.fieldCount != it.fieldCount })) return null
    val domain = kernel.whnf(scope, kernel.infer(scope, guard))
    val parameters = arguments.take(recursor.motiveArgumentOffset)
    val indices = arguments.subList(recursor.indexArgumentOffset, recursor.targetArgumentOffset)
    val telescope = if (indices.isEmpty()) null else {
        val family = kernel.environment.lookupInductive(recursor.inductiveName) ?: return null
        val familyHead = domain.constantApplication()?.first ?: return null
        FieldMatchTelescope(family, familyHead, parameters)
    }
    return EffectCaseElimination(kernel, scope, recursor, head.levels, parameters, guard, domain, indices, telescope, coverage)
}

private class EffectEliminationCase(
    val scope: CoreContext,
    val name: LName,
    val fields: List<LymTerm>,
    val specialize: (LymTerm) -> LymTerm,
    private val binders: List<CoreBinding>,
) {
    fun close(term: LymTerm): LymTerm = binders.foldRight(term) { field, body -> LymTerm.Lam(field.nameHint, field.type, body) }
}

private class EffectCaseElimination(
    private val kernel: LymKernel, private val scope: CoreContext,
    val recursor: CoreRecursor, private val levels: List<CoreLevel>, private val parameters: List<LymTerm>,
    val guard: LymTerm, val domain: LymTerm, private val indices: List<LymTerm>, private val telescope: FieldMatchTelescope?,
    private val coverage: FieldMatchCoverage?,
) {
    val witnesses = coverage?.witnesses.orEmpty()
    private val added = indices.size + 1 + witnesses.size

    fun motive(term: LymTerm): LymTerm {
        if (telescope == null) return LymTerm.Lam(domain, term.abstractOccurrences(guard) ?: term.weaken(1))
        val body = term.weaken(added)
        return telescope.motive(coverage?.requireConditions(body) ?: body)
    }

    fun selectionMotive(term: LymTerm, vararg selections: LymTerm): LymTerm? {
        if (telescope == null) return motive(term)
        // Vary the trailing indices and target of each selection as one unit.
        // Even a literal index can occur independently in a permission or another call.
        val replacements = selections.map { selected ->
            var appliedSelection = selected
            for (witness in witnesses.asReversed()) {
                val applied = appliedSelection as? LymTerm.App ?: return null
                if (applied.argument != witness) return null
                appliedSelection = applied.function
            }
            val target = appliedSelection as? LymTerm.App ?: return null
            if (target.argument != guard) return null
            var prefix = target.function
            for (index in indices.asReversed()) {
                val applied = prefix as? LymTerm.App ?: return null
                if (applied.argument != index) return null
                prefix = applied.function
            }
            val fresh = (added - 1 downTo 0).fold(prefix.weaken(added)) { fn, slot -> LymTerm.App(fn, bound(slot)) }
            selected to fresh
        }
        val body = CoreOccurrenceSpecialization(replacements, added)(term)
        return telescope.motive(coverage?.requireConditions(body) ?: body)
    }

    fun apply(motiveLevel: CoreLevel, motive: LymTerm, cases: List<LymTerm>): LymTerm {
        val selectedLevels = levels.mapIndexed { index, actual ->
            if (recursor.universeParameters[index] == recursor.motiveLevelParameter) motiveLevel else actual
        }
        return coverage?.apply(kernel.typeQueries(), scope, recursor, selectedLevels, parameters, motive, cases, indices, guard)
            ?: recursor.applyFieldMatch(selectedLevels, parameters, motive, cases, indices, guard)
    }

    fun cases(checked: Boolean): List<EffectEliminationCase>? {
        val constructorLevels = levels.filterIndexed { index, _ ->
            recursor.universeParameters[index] != recursor.motiveLevelParameter
        }
        return recursor.matchCases.mapNotNull { case ->
            if (coverage != null && case.constructorName in coverage.exclusions) return@mapNotNull null
            if (!checked && (case.recursiveFields.isNotEmpty() || case.fieldCount > 1)) return null
            if (case.recursiveFields.any { it.higherOrderBinders.isNotEmpty() }) return null
            val constructor = applyConstant(case.constructorName, constructorLevels, parameters)
            // A checked arm cannot observe a recursive result. Build its proof
            // in the actual field context, independent of the enclosing motive.
            val binders = ArrayList<CoreBinding>(case.fieldCount)
            var inner = scope
            if (case.fieldCount > 0) {
                var telescope = kernel.infer(scope, constructor)
                repeat(case.fieldCount) {
                    val field = kernel.whnf(inner, telescope) as? LymTerm.Pi ?: return null
                    binders.add(CoreBinding(field.nameHint, field.domain))
                    inner = inner.extend(field.nameHint, field.domain)
                    telescope = field.codomain
                }
            }
            val fields = binders.indices.map { bound(binders.lastIndex - it) }
            val specialize: (LymTerm) -> LymTerm = if (indices.isEmpty()) {
                val instance = fields.fold(constructor.weaken(binders.size), LymTerm::App)
                CoreOccurrenceSpecialization(guard, instance, binders.size)
            } else {
                { it.weaken(binders.size) }
            }
            EffectEliminationCase(inner, case.constructorName, fields, specialize, binders)
        }
    }
}

private fun rejectPermission(): Nothing = throw CoreKernelException("cannot prove the requested read/write permission")

/** A frozen permission can grant exact places, slot ranges and projections of one receiver. */
internal fun provePlaceMembership(
    kernel: LymKernel, scope: CoreContext, condition: LymTerm, facts: List<CheckedEffectStaticFact> = emptyList(),
): LymTerm {
    fun samePlace(left: LymTerm, right: LymTerm): Boolean {
        if (left.sameStructure(right)) return true
        val actual = kernel.whnf(scope, left).constantApplication() ?: return false
        val allowed = kernel.whnf(scope, right).constantApplication() ?: return false
        if (actual.first != allowed.first || actual.second.size != allowed.second.size) return false
        return actual.second.indices.all { i ->
            val a = actual.second[i]
            val b = allowed.second[i]
            a.sameStructure(b) || kernel.whnf(scope, a).sameStructure(kernel.whnf(scope, b))
        }
    }

    fun reflexivity(proposition: LymTerm, exact: Boolean): LymTerm? {
        val (equality, arguments) = proposition.constantApplication() ?: rejectPermission()
        if (equality.name != CorePrelude.EQ || arguments.size != 3 || equality.levels.size != 1) rejectPermission()
        val (type, requested, allowed) = arguments
        val family = kernel.whnf(scope, type).constantApplication() ?: rejectPermission()
        if (family.first.name != placeAddress || family.second.size != 1) rejectPermission()
        return if (if (exact) samePlace(requested, allowed) else kernel.isDefEq(scope, type, requested, allowed)) {
            // The frozen address has already been checked in the source scope.
            CorePrelude.eqRefl(type, allowed, equality.levels.single())
        } else null
    }

    val missed = mutableListOf<Pair<LymTerm.Const, List<LymTerm>>>()
    fun wrap(proof: LymTerm): LymTerm = missed.foldRight(proof) { (head, arguments), tail ->
        applyConstant(disjunction.child("inr"), head.levels, arguments + tail)
    }

    fun find(exact: Boolean): LymTerm? {
        missed.clear()
        var pending = condition
        while (true) {
            val reduced = kernel.whnf(scope, pending)
            val (head, arguments) = reduced.constantApplication() ?: return null
            if (head.name == trueProposition && arguments.isEmpty()) return wrap(LymTerm.Const(trueProposition.child("intro")))
            if (head.name == CorePrelude.EQ) return reflexivity(reduced, exact)?.let(::wrap)
            if (head.name != disjunction || arguments.size != 2) return null
            val member = kernel.whnf(scope, arguments[0])
            val left = when {
                member.constantApplication()?.first?.name == CorePrelude.EQ -> reflexivity(member, exact)
                exact -> null
                else -> proveInsideFrozenSlots(kernel, scope, member, facts) ?: proveInsideFrozenReceiver(kernel, scope, member)
            }
            if (left != null) return wrap(applyConstant(disjunction.child("inl"), head.levels, arguments + left))
            missed += head to arguments
            pending = arguments[1]
        }
    }
    // Look up an exact place before attempting conversion against unrelated projections in the same grant.
    return find(exact = true) ?: find(exact = false) ?: rejectPermission()
}
