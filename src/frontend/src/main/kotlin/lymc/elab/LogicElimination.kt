package lymc.elab

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreOccurrenceSpecialization
import lymc.core.CorePrelude
import lymc.core.CoreRecursor
import lymc.core.CoreRecursorCase
import lymc.core.CoreTypeQueries
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.normalize
import lymc.core.prop
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.core.withoutBinders
import lymc.core.withoutInnerBinders
import lymc.elab.proof.Equality
import lymc.elab.proof.ProofGoal
import lymc.elab.proof.ScopedProofGoal
import lymc.elab.proof.proveConstructorDisjointness
import lymc.frontend.SourceSpan
import lymc.frontend.ast.Expr
import lymc.frontend.ast.Pattern
import lymc.frontend.ast.ProofBlock
import lymc.frontend.ast.ProofCaseBranch
import lymc.frontend.ast.ProofStmt
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.WhenMotive
import lymc.sir.MatchCompanion
import lymc.sir.SirCase
import lymc.sir.SirValue
import lymc.sir.FieldMatchCoverage
import lymc.sir.FieldMatchTelescope
import lymc.sir.IndexedFieldCase
import lymc.sir.applyFieldMatch
import lymc.sir.matchCases

internal class StructuralMatch(val syntax: Expr.When, val subjectPosition: Int, val parameters: RecursiveParameters)

internal sealed interface EffectRegionBody {
    val span: SourceSpan

    data class Source(val expression: Expr) : EffectRegionBody {
        override val span: SourceSpan get() = expression.span
    }

    data class Rows(val continuation: EffectPatternContinuation) : EffectRegionBody {
        override val span: SourceSpan get() = continuation.span
    }
}

internal class EffectPatternContinuation(val span: SourceSpan, val next: (LogicScope) -> EffectPatternDecision)

internal data class EffectPatternBindings(val scope: LogicScope, val shadowed: Set<String>)

internal sealed interface EffectPatternDecision {
    data class Leaf(val body: Expr, val bind: (LogicScope) -> EffectPatternBindings) : EffectPatternDecision

    data class Guard(val condition: Expr, val success: Leaf, val remaining: EffectPatternContinuation) : EffectPatternDecision

    data class Split(
        val position: Int, val span: SourceSpan, val plan: (LogicScope, LymTerm, LymTerm, CoreLevel) -> EffectMatchPlan,
    ) : EffectPatternDecision
}

internal data class EffectMatchCase(
    val constructor: LName, val fields: Int, val scope: LogicScope, val body: EffectRegionBody, val shadowed: Set<String>,
    val instance: LymTerm,
)

internal data class EffectMatchPlan(
    val telescope: FieldMatchTelescope,
    val cases: List<EffectMatchCase>,
    val observesSubject: Boolean,
    val emit: (motive: LymTerm, arms: List<LymTerm>, resultLevel: CoreLevel) -> LymTerm,
    val finish: () -> Unit = {},
)

internal fun Expr.When.observesSubject(): Boolean =
    cases.any { it.pattern is Pattern.Alias || it.alternatives.any { alternative -> alternative is Pattern.Alias } }

/** Use the checked recursor's case telescope to elaborate each source branch. */
internal class LogicElimination(
    private val kernel: CoreTypeQueries,
    private val resolve: (LInductiveClass, String, SourceSpan) -> LName,
    private val canAccessConstructor: (LName) -> Boolean,
    private val canAccessField: (LName) -> Boolean,
    private val canUseEliminator: (LName) -> Boolean,
    private val ghostParametersOf: (LName) -> Set<Int>,
    private val isNominalClass: (LName) -> Boolean,
    private val elaborate: (Expr, LogicScope, LymTerm?) -> LymTerm,
    private val elaborateType: (TypeAst, LogicScope) -> LymTerm,
) {
    private data class MatchedFamily(
        val head: LymTerm.Const,
        val family: LInductiveClass,
        val parameters: List<LymTerm>,
        val indices: List<LymTerm>,
    ) {
        /** Which outer binders can be abstracted individually as index binders of the motive. */
        fun indexBinders(
            depth: Int,
            localPosition: (LymTerm) -> Int? = { (it as? LymTerm.BVar)?.let { local -> depth - 1 - local.index } },
            telescope: List<CoreBinding> = emptyList(),
        ): Map<Int, Int> = buildMap {
            for ((offset, term) in indices.withIndex()) {
                val position = localPosition(term) ?: continue
                val index = depth - 1 - position
                if (parameters.any { it.usesOuterBinder(index) }) continue
                // In Packed<A, Code.left<A>> the second slot is typed over
                // the first. Its checked guard rebases the constructor at the
                // fresh type. Independent repetitions still do not pick a slot.
                fun repeats(other: Int): Boolean {
                    if (other == offset || !indices[other].usesOuterBinder(index)) return false
                    if (other < offset || indices[other] is LymTerm.BVar) return true
                    return telescope.getOrNull(other)?.type?.usesOuterBinder(other - offset - 1) != true
                }
                if (indices.indices.any(::repeats)) continue
                put(position, offset)
            }
        }
    }

    private data class CaseParameter(val position: Int, val name: String?, val contextDepth: Int?)

    private enum class CaseMode(val generated: Boolean = false) {
        VALUE, PROOF, INDUCTION, DESTRUCTURE, TACTIC_CASES(true), TACTIC_INDUCTION(true)
    }
    private sealed interface Condition {
        data object BooleanGuard : Condition
        data object FixedContext : Condition
        data class Decision(val subject: LymTerm) : Condition

        val testsBool: Boolean get() = this !is Decision
    }

    private data class NestedPattern(val subjectName: String, val pattern: Pattern)

    private data class Branch<T>(
        val pattern: Pattern?,
        val span: SourceSpan,
        val hypothesisNames: List<String> = emptyList(),
        val authored: AuthoredRow<T>? = null,
        val order: Int = 0,
        val sourceBody: Expr? = null,
        val hypothesisTypes: List<Expr?> = emptyList(),
        val elaborate: (LogicScope, LymTerm, List<NestedPattern>) -> T,
    )

    private data class RowGuard<T>(val expression: Expr, val evaluate: ((LogicScope) -> T)?) {
        val span: SourceSpan get() = expression.span
    }

    private class AuthoredRow<T>(val guard: RowGuard<T>?, val alternatives: AlternativeBindings?)

    private data class Selection<T>(
        val subjectSpan: SourceSpan,
        val branches: List<Branch<T>>,
        val span: SourceSpan,
        val annotation: WhenMotive? = null,
        val mode: CaseMode = CaseMode.VALUE,
        val condition: Condition? = null,
        val isLocalBinding: Boolean = false,
    )

    private sealed interface ConstructorCoverage<T> {
        val constructorCount: Int
        val hasWildcard: Boolean
    }

    private data class ConstructorBranches<T>(
        val explicit: Map<LName, List<Branch<T>>>, val guardedWildcards: List<Branch<T>>, val fallback: Branch<T>?,
    ) : ConstructorCoverage<T> {
        override val constructorCount: Int get() = explicit.size
        override val hasWildcard: Boolean get() = guardedWildcards.isNotEmpty() || fallback != null

        fun rows(constructor: LName): List<Branch<T>> =
            (explicit[constructor].orEmpty() + guardedWildcards + listOfNotNull(fallback)).sortedBy { it.order }
    }

    private class DefaultCoverage(val span: SourceSpan) {
        var reached = false
    }

    /** The path orders source fields. The position follows the live binder as dependent fields are refined. */
    private data class PatternField(val path: List<Int>, val position: Int, val pattern: Pattern)

    private data class PatternBinding(val name: String, val term: LymTerm, val match: Int?, val ghost: Boolean)

    private data class TypedPatternBinding(val binding: PatternBinding, val type: LymTerm, val proof: Boolean)

    private data class PatternSignature(
        val names: List<String>, val ghosts: List<Boolean>, val telescope: LymTerm, val context: CoreContext,
    )

    private inner class AlternativeBindings(private val outer: LogicScope, private val patterns: Map<Int, SourceSpan>) {
        private val remaining = patterns.keys.toMutableSet()
        private var signature: PatternSignature? = null

        fun admit(branch: Branch<*>, scope: LogicScope, bindings: List<TypedPatternBinding>) {
            remaining.remove(branch.order)
            val pending = bindings.sortedBy { it.binding.name }.mapTo(mutableListOf()) {
                it.copy(type = kernel.whnf(scope.context, it.type))
            }
            val ordered = mutableListOf<TypedPatternBinding>()
            fun mismatch(): Nothing = throw LogicDiagnostic(branch.span, "or-pattern alternatives must have convertible binding types")
            while (pending.isNotEmpty()) {
                val next = pending.indexOfFirst { candidate -> pending.none { dependency ->
                    dependency !== candidate && candidate.type.abstractOccurrences(dependency.binding.term) != null
                } }
                if (next < 0) mismatch()
                ordered += pending.removeAt(next)
            }
            val result: LymTerm = prop()
            val telescope = ordered.foldRight(result) { parameter, tail ->
                LymTerm.Pi(parameter.binding.name, parameter.type,
                    tail.abstractOccurrences(parameter.binding.term) ?: tail.weaken(1))
            }
            val closed = telescope.withoutInnerBinders(scope.bindings.size - outer.bindings.size)
            val current = PatternSignature(ordered.map { it.binding.name }, ordered.map { it.binding.ghost },
                closed ?: telescope, if (closed == null) scope.context else outer.context)
            val previous = signature
            if (previous == null) {
                signature = current
                return
            }
            if (current.names != previous.names || current.ghosts != previous.ghosts) mismatch()
            // Unnamed dependencies can be shared only through the actual common binder ancestry.
            val depth = previous.context.sharedPrefixSize(current.context)
            val priorType = previous.telescope.withoutInnerBinders(previous.context.size - depth) ?: mismatch()
            val currentType = current.telescope.withoutInnerBinders(current.context.size - depth) ?: mismatch()
            val context = when (depth) {
                outer.context.size -> outer.context
                current.context.size -> current.context
                previous.context.size -> previous.context
                else -> scope.bindings.take(depth).fold(CoreContext.empty) { prefix, binding ->
                    prefix.extend(binding.nameHint, binding.type)
                }
            }
            if (!kernel.isTypeDefEq(context, priorType, currentType)) mismatch()
        }

        fun complete() {
            val missing = remaining.firstOrNull() ?: return
            throw LogicDiagnostic(patterns.getValue(missing), "or-pattern alternative is shadowed by an earlier pattern")
        }
    }

    private data class PatternRow<T>(
        val branch: Branch<T>, val fields: List<PatternField>, val bindings: List<PatternBinding> = emptyList(),
        val fallback: DefaultCoverage? = null,
    )

    private data class PatternSplit<T>(
        val field: PatternField, val byConstructor: Map<LName, List<PatternRow<T>>>, val unrestricted: List<PatternRow<T>>,
        val neededPositions: Set<Int>,
    ) : ConstructorCoverage<T> {
        override val constructorCount: Int get() = byConstructor.size
        override val hasWildcard: Boolean get() = unrestricted.isNotEmpty()

        fun rows(constructor: LName): List<PatternRow<T>> =
            (byConstructor[constructor].orEmpty() + unrestricted).sortedBy { it.branch.order }
    }

    private sealed interface PatternDecision<T> {
        data class Leaf<T>(
            val row: PatternRow<T>, val bindings: List<TypedPatternBinding>, val depth: Int, val remaining: List<PatternRow<T>>,
        ) : PatternDecision<T> {
            val shadowed: Set<String> get() = bindings.mapTo(mutableSetOf()) { it.binding.name }

            fun bind(target: LogicScope): LogicScope {
                val entered = target.bindings.size - depth
                return bindings.fold(target) { current, typed ->
                    val binding = typed.binding
                    val term = binding.term.weaken(entered)
                    val bound = current.withAlias(binding.name, term, binding.match, binding.ghost)
                    if (typed.proof) bound.withFact(term) else bound
                }
            }
        }

        data class Split<T>(val coverage: PatternSplit<T>) : PatternDecision<T>
    }

    private data class MatchEmitter<T>(
        val core: (T) -> LymTerm,
        val local: (LogicScope, Int) -> T,
        val select: (Elimination<T>, LogicScope, T) -> T,
    )

    private val logicalMatch = MatchEmitter({ it }, LogicScope::valueAt) { result, scope, term -> result.select(term, scope) }

    private val executableMatch = MatchEmitter(PureValue::term, ::patternOperand) { result, scope, subject ->
        result.programMatch(subject, scope) { patternOperand(scope, it).sir }
    }

    private fun patternOperand(scope: LogicScope, slot: Int): PureValue {
        val term = scope.valueAt(slot)
        val type = kernel.infer(scope.context, term)
        val sir = when {
            kernel.isTypeBinding(scope.context, type) -> SirValue.TypeValue(term)
            isProposition(scope, type) -> SirValue.Proof(term)
            else -> SirValue.Local(slot)
        }
        return PureValue(sir, term)
    }

    private sealed interface CaseGuard {
        val proofs: List<LymTerm>

        class Condition(proof: LymTerm) : CaseGuard {
            override val proofs = listOf(proof)
        }

        class FixedIndices(override val proofs: List<LymTerm>) : CaseGuard
    }

    private data class Motive(
        val term: LymTerm,
        val level: CoreLevel,
        val refinedIndices: Map<Int, Int>,
        val subjectName: String?,
        val subjectPosition: Int?,
        val caseParameters: List<CaseParameter>,
        val guard: CaseGuard? = null,
    )

    private data class InductionGroup(
        val recursor: CoreRecursor,
        val cases: List<CoreRecursorCase>,
        val families: Map<LName, MatchedFamily>,
        val motives: List<Pair<LName, LymTerm>>,
    )

    private sealed interface CaseBody<out T> {
        data class Source<T>(val value: T) : CaseBody<T>
        data class Impossible(val value: PureValue) : CaseBody<Nothing>
    }

    private data class ElaboratedCase<T>(
        val constructor: LName, val scope: LogicScope, val body: CaseBody<T>, val span: SourceSpan,
    )

    private data class Elimination<T>(
        val assemble: ((T) -> LymTerm) -> LymTerm,
        val core: (T) -> LymTerm,
        val family: LName,
        val universes: List<CoreLevel>,
        val parameters: List<LymTerm>,
        val indices: List<LymTerm>,
        val motive: LymTerm,
        val cases: List<ElaboratedCase<T>>,
        val caseParameters: List<CaseParameter>,
        val contradiction: LymTerm? = null,
        val guardProofs: List<LymTerm> = emptyList(),
    ) {
        val term: LymTerm get() = assemble(core)

        fun select(subject: LymTerm, outer: LogicScope, materialize: (T) -> LymTerm = core): LymTerm {
            val selected: LymTerm = LymTerm.App(assemble(materialize), contradiction ?: subject)
            val guarded = guardProofs.fold(selected, LymTerm::App)
            return caseParameters.fold(guarded) { applied, parameter ->
                LymTerm.App(applied, bound(outer.bindings.lastIndex - parameter.position, parameter.name))
            }
        }
    }

    fun match(
        ast: Expr.When,
        scope: LogicScope,
        expected: LymTerm?,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> LymTerm = elaborate,
    ): LymTerm {
        val subject = elaborate(ast.subject, scope, null)
        val selection = match(expressionSelection(ast, scope, ::logicalGuard, elaborateCase), scope, expected, subject, logicalMatch)
        return selection.select(subject, scope)
    }

    private fun logicalGuard(guard: Expr, scope: LogicScope): LymTerm = elaborate(guard, scope, CorePrelude.boolType())

    fun proofMatch(
        statement: ProofStmt.When,
        scope: LogicScope,
        goal: LymTerm,
        prove: (ProofBlock, LogicScope, LymTerm) -> LymTerm,
    ): LymTerm = proofCases(statement.subject, statement.branches, scope, goal, statement.span, CaseMode.PROOF, prove)

    fun induct(
        subject: Expr,
        branches: List<ProofCaseBranch>,
        scope: LogicScope,
        goal: LymTerm,
        where: SourceSpan,
        prove: (ProofBlock, LogicScope, LymTerm) -> LymTerm,
    ): LymTerm {
        val value = elaborate(subject, scope, null)
        val target = matchedFamily(scope, kernel.infer(scope.context, value), subject.span)
        val selection = proofSelection(subject, branches, where, CaseMode.INDUCTION, prove)
        val nested = target.family.nestedRecursor
        val recursor = if (nested != null && needsNestedInduction(target, selection, nested)) nested else target.family.recursor
        if (recursor == target.family.recursor && recursor.blockInductiveNames.size == 1) {
            return match(selection, scope, goal, value, logicalMatch).select(value, scope)
        }
        return groupInduction(selection, scope, target, goal, value, recursor, logicalMatch).select(value, scope)
    }

    /** Both syntaxes use the checked recursor order, including when the selected family is not first. */
    private fun <T> groupInduction(
        selection: Selection<T>, scope: LogicScope, target: MatchedFamily, goal: LymTerm, value: LymTerm,
        recursor: CoreRecursor, emitter: MatchEmitter<T>, companions: List<LymTerm> = emptyList(), charge: () -> Unit = {},
    ): Elimination<T> {
        val where = selection.span
        if (!canUseEliminator(recursor.recursorName)) {
            throw LogicDiagnostic(where, "inaccessible eliminator '${recursor.recursorName}'")
        }
        val names = List(target.indices.size + 1) { null }
        val motiveScope = bindMotive(scope, target, names, where)
        val inductionCases = recursor.inductionCases()
        val owners = (recursor.blockInductiveNames + inductionCases.map { it.inductiveName }).distinct().associateWith {
            charge()
            checkNotNull(kernel.environment.lookupInductive(it))
        }
        val coverage = constructorBranches(selection, target.family, owners.values.toList())
        // Restrict only the selected family. A complete handwritten induction
        // can still establish a stronger claim at every index.
        val fixed = if (target.hasFixedIndex() && target.family.constructors.any { it.name !in coverage.explicit }) {
            fixedIndexMotive(scope, motiveScope, target, value, goal, where)
        } else null
        val primary = fixed ?: selectionMotive(selection, scope, target, motiveScope, names, goal, value)
        val levels = recursorHead(target, primary.level, recursor).levels
        val families = recursor.blockInductiveNames.map { name ->
            MatchedFamily(LymTerm.Const(name, target.head.levels), owners.getValue(name), target.parameters, emptyList())
        } + recursor.inductionContainers(levels).map { head ->
            val element = target.parameters.fold(target.head as LymTerm, LymTerm::App)
            MatchedFamily(head, owners.getValue(head.name), listOf(element), emptyList())
        }
        val byName = families.associateBy { it.family.name }
        if (byName.size != families.size) {
            throw LogicDiagnostic(where, "@induct needs distinct family names to identify nested container cases")
        }
        val motives = if (companions.isEmpty()) {
            inferInductionMotives(selection, scope, target, primary, recursor, families, byName, inductionCases, coverage)
        } else {
            if (companions.size != families.size - 1) {
                val namesNeeded = byName.keys - target.family.name
                throw LogicDiagnostic(where, "expected ${namesNeeded.size} companion motives for $namesNeeded, got ${companions.size}")
            }
            val supplied = companions.iterator()
            families.map { member ->
                val name = member.family.name
                name to if (name == target.family.name) primary.term else supplied.next()
            }
        }
        val group = InductionGroup(recursor, inductionCases, byName, motives)
        return cases(selection, scope, target, primary, null, emitter, coverage, charge, group)
    }

    private fun needsNestedInduction(target: MatchedFamily, selection: Selection<LymTerm>, recursor: CoreRecursor): Boolean {
        val ordinary = target.family.recursor.constructorCases
        val containers = recursor.inductionCases().drop(ordinary.size)
        return selection.branches.any { branch ->
            val pattern = branch.pattern.withoutAlias() as? Pattern.Constructor ?: return@any false
            if (ordinary.none { it.constructorName.value.substringAfterLast('.') == pattern.name } &&
                containers.any { it.constructorName.value.substringAfterLast('.') == pattern.name &&
                    canAccessConstructor(it.constructorName) }) return@any true
            val constructor = resolve(target.family, pattern.name, pattern.span)
            containers.any { it.constructorName == constructor } ||
                ordinary.any { it.constructorName == constructor && branch.hypothesisNames.size > it.recursiveFields.size }
        }
    }

    private fun <T> inferInductionMotives(
        selection: Selection<T>, outer: LogicScope, target: MatchedFamily, primary: Motive, recursor: CoreRecursor,
        families: List<MatchedFamily>, familiesByName: Map<LName, MatchedFamily>,
        cases: List<CoreRecursorCase>, coverage: ConstructorBranches<T>,
    ): List<Pair<LName, LymTerm>> {
        val motives = mutableMapOf(target.family.name to primary.term)
        for (case in cases) for (branch in coverage.explicit[case.constructorName].orEmpty()) {
            if (branch.hypothesisTypes.none { it != null }) continue
            val owner = familiesByName.getValue(case.inductiveName)
            checkHypotheses(branch, case)
            // Read only the constructor fields. No hypothesis is available until the motives have been checked.
            val local = inductionAnnotationScope(outer, owner, case, branch)
            for ((recursive, annotation) in case.recursiveFields.zip(branch.hypothesisTypes)) {
                if (annotation == null) continue
                val family = recursive.nestedSpineIndex?.let { families[recursor.blockInductiveNames.size + it] }
                    ?: familiesByName.getValue(recursive.inductiveName)
                if (family.family.name == target.family.name) continue
                if (recursive.higherOrderBinders.isNotEmpty()) {
                    throw LogicDiagnostic(annotation.span, "infer this induction motive from a direct recursive field")
                }
                val fieldPosition = outer.bindings.size + recursive.fieldOffset
                val candidate = abstractInductionHypothesis(outer, local, family, fieldPosition, annotation)
                val previous = motives.putIfAbsent(family.family.name, candidate)
                if (previous != null &&
                    !kernel.isDefEq(outer.context, kernel.infer(outer.context, candidate), previous, candidate)) {
                    throw LogicDiagnostic(annotation.span, "conflicting induction motive for '${family.family.name}'")
                }
            }
        }
        // Only the conclusion may be shared. A call back to the primary
        // family still needs all the guards and generalized arguments.
        val constant by lazy(LazyThreadSafetyMode.NONE) {
            val selectedArity = target.indices.size + 1
            val premises = primary.guard?.proofs.orEmpty().size + primary.caseParameters.size
            var body = primary.term
            repeat(selectedArity) { body = (body as LymTerm.Lam).body }
            repeat(premises) { body = (body as? LymTerm.Pi ?: return@lazy null).codomain }
            body.withoutInnerBinders(selectedArity + premises)
        }
        return families.map { member ->
            val predicate = motives[member.family.name] ?: run {
                val result = constant ?: run {
                    val hint = if (selection.mode.generated) "supply the companion motives in recursor order"
                        else "annotate a recursive hypothesis with 'with name: proposition'"
                    throw LogicDiagnostic(selection.span, "cannot infer induction motive for '${member.family.name}'; $hint")
                }
                val arity = member.family.indexCount + 1
                bindMotive(outer, member, List(arity) { null }, selection.span).lambda(result.weaken(arity), outer.bindings.size)
            }
            member.family.name to predicate
        }
    }

    private fun inductionAnnotationScope(
        outer: LogicScope, owner: MatchedFamily, case: CoreRecursorCase, branch: Branch<*>,
    ): LogicScope {
        val pattern = checkNotNull(constructorPattern(branch, case, branch.span))
        val constructor = owner.parameters.fold(LymTerm.Const(case.constructorName, owner.head.levels) as LymTerm, LymTerm::App)
        var telescope = kernel.infer(outer.context, constructor)
        var local = outer.enterMatch(case.constructorName)
        repeat(case.fieldCount) { offset ->
            val field = pi(local.context, telescope, branch.span)
            val name = when (val fieldPattern = pattern.args[offset]) {
                is Pattern.Binding -> fieldPattern.name
                is Pattern.Alias -> fieldPattern.name
                else -> null
            }
            local = local.extend(name, field.domain)
            telescope = field.codomain
        }
        return local
    }

    private fun checkInductionAnnotations(
        outer: LogicScope, local: LogicScope, owner: MatchedFamily, case: CoreRecursorCase,
        branch: Branch<*>, fields: List<Int>, hypotheses: List<Int>,
    ) {
        if (branch.hypothesisTypes.none { it != null }) return
        val annotationScope = inductionAnnotationScope(outer, owner, case, branch)
        val replacements = fields.mapIndexed { offset, position -> outer.bindings.size + offset to position }.toMap()
        for ((index, annotation) in branch.hypothesisTypes.withIndex()) {
            if (annotation == null) continue
            val proposition = elaborate(annotation, annotationScope, prop())
            val stated = rebaseBindings(proposition, annotationScope.bindings.size, local.bindings.size, replacements)
            val actual = kernel.infer(local.context, local.valueAt(hypotheses[index]))
            if (!kernel.isTypeDefEq(local.context, stated, actual)) {
                throw LogicDiagnostic(annotation.span, "annotation does not match the generated induction hypothesis")
            }
        }
    }

    private fun abstractInductionHypothesis(
        outer: LogicScope, local: LogicScope, family: MatchedFamily, fieldPosition: Int, annotation: Expr,
    ): LymTerm {
        val outerDepth = outer.bindings.size
        val field = local.valueAt(fieldPosition)
        val fieldType = kernel.whnf(local.context, kernel.infer(local.context, field))
        val (_, arguments) = familyApplication(fieldType)
        val params = arguments.take(family.family.parameterCount)
        val indices = arguments.drop(family.family.parameterCount)
        val actual = family.copy(parameters = params, indices = indices)
        val motiveScope = bindMotive(outer, family, List(family.family.indexCount + 1) { null }, annotation.span)
        val stated = elaborate(annotation, local, prop())
        val arity = indices.size + 1
        val fields = local.bindings.size - outerDepth
        // Preserve an already well-typed motive that only generalizes individual variables.
        // Otherwise abstract complete index expressions together, before dropping the
        // constructor fields. A later index may mention fields of an earlier one.
        val direct = actual.indexBinders(local.bindings.size, local::localPosition).values.toList()
        val telescope = motiveScope.bindings.drop(outerDepth)
        val generalized = actual.indexBinders(local.bindings.size, local::localPosition, telescope)
        val joint = indices.uniqueIndexSlots(generalized.values)
        for (slots in listOf(direct, joint).distinct()) {
            val replacements = buildList {
                add(field to bound(0))
                for (offset in slots) add(indices[offset] to bound(indices.size - offset))
            }
            val abstracted = CoreOccurrenceSpecialization(replacements, arity)(stated)
            val result = abstracted.withoutBinders(fields, under = arity) ?: continue
            try {
                kernel.checkTerm(motiveScope.context, result, prop())
                return motiveScope.lambda(result, outerDepth)
            } catch (error: CoreKernelException) {
                if (error.missingDeclaration != null) throw error
                if (slots == joint) throw LogicDiagnostic(annotation.span,
                    "cannot abstract a motive over the recursive field and its indices: ${error.message}")
            }
        }
        throw LogicDiagnostic(annotation.span, "induction hypothesis depends on a different constructor field")
    }

    fun tacticCases(
        subject: LymTerm, scope: LogicScope, target: LymTerm, where: SourceSpan, induct: Boolean,
        companions: List<LymTerm>?, charge: () -> Unit,
    ): Pair<List<ScopedProofGoal<LogicScope>>, (List<LymTerm>) -> LymTerm> {
        val family = matchedFamily(scope, kernel.infer(scope.context, subject), where)
        if (induct && companions == null && family.family.recursor.blockInductiveNames.size != 1) {
            throw LogicDiagnostic(where, "mutual induction requires all motives; use inductionWith")
        }
        val mode = if (induct) CaseMode.TACTIC_INDUCTION else CaseMode.TACTIC_CASES
        val branches = if (companions == null && family.family.constructors.isEmpty()) emptyList() else listOf(
            Branch(null, where) { local, goal, _ -> ScopedProofGoal(local, ProofGoal(local.context, goal)) },
        )
        val selection = Selection(where, branches, where, mode = mode)
        val deferred = MatchEmitter<ScopedProofGoal<LogicScope>>(
            core = { error("a proof goal needs its checked solution") },
            local = { _, _ -> error("a generated constructor case has no nested patterns") },
            select = { _, _, _ -> error("a generated constructor case has no nested patterns") },
        )
        val plan = if (companions == null) {
            val recursor = family.family.recursor.recursorName
            if (!canUseEliminator(recursor)) throw LogicDiagnostic(where, "inaccessible eliminator '$recursor'")
            match(selection, scope, target, subject, deferred, chargeCase = charge)
        } else {
            val recursor = family.family.nestedRecursor ?: family.family.recursor
            if (recursor == family.family.recursor && recursor.blockInductiveNames.size == 1) {
                throw LogicDiagnostic(where, "no companion motive for '${family.family.name}'; use ordinary induction")
            }
            groupInduction(selection, scope, family, target, subject, recursor, deferred, companions, charge)
        }
        val goals = plan.cases.mapNotNull { (it.body as? CaseBody.Source)?.value }
        return goals to { proofs ->
            val available = proofs.iterator()
            plan.select(subject, scope) { available.next() }
        }
    }

    private fun proofCases(
        scrutinee: Expr,
        cases: List<ProofCaseBranch>,
        scope: LogicScope,
        goal: LymTerm,
        where: SourceSpan,
        mode: CaseMode,
        prove: (ProofBlock, LogicScope, LymTerm) -> LymTerm,
    ): LymTerm {
        val selection = proofSelection(scrutinee, cases, where, mode, prove)
        val subject = elaborate(scrutinee, scope, null)
        return match(selection, scope, goal, subject, logicalMatch).select(subject, scope)
    }

    private fun proofSelection(
        subject: Expr, cases: List<ProofCaseBranch>, where: SourceSpan, mode: CaseMode,
        prove: (ProofBlock, LogicScope, LymTerm) -> LymTerm,
    ): Selection<LymTerm> {
        val branches = cases.mapIndexed { order, branch ->
            if (mode != CaseMode.INDUCTION && branch.inductionHypotheses.isNotEmpty()) {
                throw LogicDiagnostic(branch.span, "proof when only introduces constructor fields")
            }
            proofBranch(branch.pattern, branch.span, branch.inductionHypotheses) { refined, target ->
                prove(branch.proof, refined, target)
            }.copy(order = order, hypothesisTypes = branch.inductionHypothesisTypes)
        }
        return Selection(subject.span, branches, where, mode = mode)
    }

    fun destruct(
        subject: LymTerm,
        pattern: Pattern?,
        scope: LogicScope,
        goal: LymTerm,
        where: SourceSpan,
        prove: (LogicScope, LymTerm) -> LymTerm,
    ): LymTerm {
        val selection = Selection(where, listOf(proofBranch(pattern, where, prove = prove)), where, mode = CaseMode.DESTRUCTURE)
        return match(selection, scope, goal, subject, logicalMatch).select(subject, scope)
    }

    private fun proofBranch(
        pattern: Pattern?,
        where: SourceSpan,
        hypothesisNames: List<String> = emptyList(),
        prove: (LogicScope, LymTerm) -> LymTerm,
    ): Branch<LymTerm> = Branch(pattern, where, hypothesisNames) { scope, goal, nested ->
        val continuation = nested.foldRight(prove) { field, next ->
            { local, target ->
                val subject = checkNotNull(local.local(field.subjectName))
                destruct(subject, field.pattern, local, target, field.pattern.span, next)
            }
        }
        continuation(scope, goal)
    }

    fun programMatch(
        ast: Expr.When,
        scope: LogicScope,
        expected: LymTerm?,
        subject: PureValue,
        localOperand: (Int) -> SirValue,
        elaborateGuard: (Expr, LogicScope) -> PureValue,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> PureValue,
    ): PureValue {
        val selection = match(expressionSelection(ast, scope, elaborateGuard, elaborateCase), scope, expected, subject.term, executableMatch)
        return selection.programMatch(subject, scope, localOperand = localOperand)
    }

    fun effectMatch(
        ast: Expr.When, outer: LogicScope, subject: LymTerm, subjectType: LymTerm, subjectSort: CoreLevel, observesSubject: Boolean,
    ): EffectMatchPlan {
        if (ast.isLocalBinding) throw LogicDiagnostic(ast.span, "this fragment needs unguarded constructor cases")
        val selection = expressionSelection(ast, outer) { body, _, _ -> body }
        val target = matchedFamily(outer, subjectType, ast.subject.span)
        if (ast.motive != null) unsupportedEffectMatch(ast.span)
        val coverage = constructorBranches(selection, target.family)
        val fallback = coverage.fallback?.let { DefaultCoverage(it.span) }
        val usesRows = coverage.explicit.values.any { it.size > 1 } || selection.branches.any { branch ->
            branch.authored != null || (branch.pattern.withoutAlias() as? Pattern.Constructor)?.args.orEmpty()
                .any { it.withoutAlias() is Pattern.Constructor }
        }
        val plan = effectConstructorMatch(ast.span, outer, subject, subjectType, subjectSort, target, observesSubject) { constructor ->
            val rows = coverage.rows(constructor.constructorName)
            if (rows.isEmpty()) return@effectConstructorMatch null
            for (row in rows) constructorPattern(row, constructor, row.span)
            if (usesRows) {
                EffectConstructorArm(rows.first().span) { scope ->
                    val fields = List(constructor.fieldCount) { outer.bindings.size + it }
                    val actual = subject.weaken(scope.bindings.size - outer.bindings.size)
                    val pending = rows.map { row ->
                        rootPatternRow(row, fields, emptyList(), scope, actual, outer.matchDepth,
                            fallback.takeIf { row === coverage.fallback })
                    }
                    EffectRegionBody.Rows(effectPatternRows(pending, scope.bindings.size, ast.span))
                }
            } else {
                val branch = rows.first()
                if (branch === coverage.fallback) fallback?.reached = true
                val pattern = branch.pattern.withoutAlias() as? Pattern.Constructor
                val names = List(constructor.fieldCount) { offset ->
                    caseFieldName(selection, branch, pattern, offset) { null }
                }
                EffectConstructorArm(branch.span, names, (branch.pattern as? Pattern.Alias)?.name) {
                    EffectRegionBody.Source(checkNotNull(branch.sourceBody))
                }
            }
        }
        return plan.copy(finish = { completePatternCoverage(fallback, selection.branches) })
    }

    fun effectBooleanMatch(
        span: SourceSpan, outer: LogicScope, subject: LymTerm, positive: EffectRegionBody, negative: EffectRegionBody,
    ): EffectMatchPlan {
        val type = CorePrelude.boolType()
        val target = matchedFamily(outer, type, span)
        return effectConstructorMatch(span, outer, subject, type, level(1), target, observesSubject = true) { constructor ->
            val body = when (constructor.constructorName) {
                CorePrelude.BOOL.child("true") -> positive
                CorePrelude.BOOL.child("false") -> negative
                else -> error("Bool has an unexpected checked constructor")
            }
            EffectConstructorArm(body.span) { body }
        }
    }

    private data class EffectConstructorArm(
        val span: SourceSpan,
        val names: List<String?> = emptyList(),
        val alias: String? = null,
        val body: (LogicScope) -> EffectRegionBody,
    )

    private fun effectConstructorMatch(
        span: SourceSpan, outer: LogicScope, subject: LymTerm, subjectType: LymTerm, subjectSort: CoreLevel,
        target: MatchedFamily, observesSubject: Boolean, describe: (CoreRecursorCase) -> EffectConstructorArm?,
    ): EffectMatchPlan {
        val (head, family, parameters, indices) = target
        val recursor = family.recursor
        val layouts = recursor.matchCases
        if (subjectSort.normalize() == level(0) || recursor.motiveLevelParameter == null ||
            layouts.isEmpty() || layouts.any { case -> case.recursiveFields.any { it.higherOrderBinders.isNotEmpty() } }) {
            unsupportedEffectMatch(span)
        }
        if (indices.isNotEmpty() && observesSubject) {
            throw LogicDiagnostic(span, "an indexed effectful when cannot bind an equality with the original subject")
        }
        val descriptions = layouts.map(describe)
        val missing = layouts.filterIndexed { i, _ -> descriptions[i] == null }
        val coverage = if (missing.isEmpty()) null else {
            if (missing.size == layouts.size || !target.hasFixedIndex()) missingEffectCase(span, missing.first())
            effectIndexCoverage(span, outer, subject, target, missing)
        }
        val cases = layouts.mapIndexedNotNull { index, constructor ->
            val arm = descriptions[index] ?: return@mapIndexedNotNull null
            var scope = outer.enterMatch(constructor.constructorName)
            if (constructor.fieldCount != 0) {
                val applied = parameters.fold(LymTerm.Const(constructor.constructorName, head.levels) as LymTerm, LymTerm::App)
                var telescope = kernel.infer(scope.context, applied)
                val ghostParameters = ghostParametersOf(constructor.constructorName)
                repeat(constructor.fieldCount) { offset ->
                    val field = pi(scope.context, telescope, arm.span)
                    val sort = kernel.whnf(scope.context, kernel.infer(scope.context, field.domain)) as? LymTerm.Sort
                    val fieldLevel = sort?.level?.normalize()
                    val proof = fieldLevel == level(0)
                    if (fieldLevel == null || kernel.whnf(scope.context, field.domain) is LymTerm.Sort ||
                        !proof && recursor.parameterCount + offset in ghostParameters
                    ) {
                        throw LogicDiagnostic(arm.span, "an effectful when needs data or proof fields")
                    }
                    scope = scope.extend(arm.names.getOrNull(offset), field.domain, isGhost = proof)
                    if (proof) scope = scope.withFact(bound(0))
                    telescope = field.codomain
                }
            }
            if (arm.alias != null) {
                scope = scope.withAlias(arm.alias, subject.weaken(constructor.fieldCount), match = outer.matchDepth)
            }
            val count = constructor.fieldCount
            val inputs = parameters.map { it.weaken(count) } + (count - 1 downTo 0).map(::bound)
            val instance = inputs.fold(LymTerm.Const(constructor.constructorName, head.levels) as LymTerm, LymTerm::App)
            if (observesSubject) {
                val equality = CorePrelude.eqType(subjectType.weaken(count), subject.weaken(count), instance, subjectSort)
                scope = scope.extend(null, equality, isGhost = true).withFact(bound(0), constructorEquation = true)
            }
            val shadowed = arm.names.filterNotNull().toSet() + listOfNotNull(arm.alias)
            EffectMatchCase(constructor.constructorName, count, scope, arm.body(scope), shadowed,
                instance.weaken(if (observesSubject) 1 else 0))
        }
        return EffectMatchPlan(FieldMatchTelescope(family, head, parameters), cases, observesSubject, emit = { motive, arms, resultLevel ->
            val levels = recursorHead(target, resultLevel).levels
            if (coverage == null) recursor.applyFieldMatch(levels, parameters, motive, arms, indices, subject)
            else coverage.apply(kernel, outer.context, recursor, levels, parameters,
                coverage.liftMotive(indices.size + 1, motive), arms, indices, subject)
        })
    }

    private fun missingEffectCase(span: SourceSpan, case: CoreRecursorCase): Nothing =
        throw LogicDiagnostic(span, "missing constructor case '${case.constructorName}'")

    private fun effectIndexCoverage(
        span: SourceSpan, outer: LogicScope, subject: LymTerm, target: MatchedFamily, missing: List<CoreRecursorCase>,
    ): FieldMatchCoverage {
        val fresh = bindMotive(outer, target, List(target.indices.size + 1) { null }, span)
        val guards = FixedIndexGuards(kernel, outer.context, target.indices, subject, canAccessConstructor).build(fresh.context)
        val conditions = guards.map { it.type }
        val exclusions = missing.associate { case ->
            val branch = IndexedFieldCase(kernel, outer.context, case, target.head.levels, target.parameters, target.indices.size, conditions)
            val scope = branch.binders.fold(outer) { current, field -> current.extend(null, field.type) }
            val contradiction = guards.indices.firstNotNullOfOrNull { offset ->
                val witness = bound(guards.lastIndex - offset)
                val type = kernel.whnf(scope.context, kernel.infer(scope.context, witness))
                if (type == CorePrelude.falseType()) witness else contradictEquality(scope, type, witness)
            } ?: missingEffectCase(span, case)
            kernel.checkTerm(scope.context, contradiction, CorePrelude.falseType())
            case.constructorName to branch.close(contradiction)
        }
        return FieldMatchCoverage(conditions, guards.map { it.proof }, exclusions)
    }

    private fun unsupportedEffectMatch(span: SourceSpan): Nothing =
        throw LogicDiagnostic(span, "an effectful when needs a data type with direct recursive fields and no explicit motive")

    private fun effectPatternRows(
        rows: List<PatternRow<Expr>>, depth: Int, span: SourceSpan,
    ): EffectPatternContinuation = EffectPatternContinuation(span) { scope ->
        val entered = scope.bindings.size - depth
        check(entered >= 0) { "a pattern continuation must retain its live field slots" }
        val current = if (entered == 0) rows else rows.map { row ->
            row.copy(bindings = row.bindings.map { it.copy(term = it.term.weaken(entered)) })
        }
        when (val decision = patternDecision(current, scope)) {
            is PatternDecision.Leaf -> {
                val branch = decision.row.branch
                val leaf = EffectPatternDecision.Leaf(checkNotNull(branch.sourceBody)) { target ->
                    EffectPatternBindings(decision.bind(target), decision.shadowed)
                }
                val guard = branch.authored?.guard
                if (guard == null) leaf else EffectPatternDecision.Guard(guard.expression, leaf,
                    effectPatternRows(decision.remaining, scope.bindings.size, span))
            }
            is PatternDecision.Split -> effectPatternSplit(decision.coverage, scope)
        }
    }

    private fun effectPatternSplit(split: PatternSplit<Expr>, planned: LogicScope): EffectPatternDecision.Split {
        val selected = split.field
        val span = selected.pattern.span
        val observesSubject = split.byConstructor.values.any { rows ->
            rows.any { row -> row.fields.any { it.path == selected.path && it.pattern is Pattern.Alias } }
        }
        return EffectPatternDecision.Split(selected.position, span) { outer, subject, type, sort ->
            val target = matchedFamily(outer, type, span)
            effectConstructorMatch(span, outer, subject, type, sort, target, observesSubject) { constructor ->
                val rows = split.rows(constructor.constructorName)
                if (rows.isEmpty()) return@effectConstructorMatch null
                EffectConstructorArm(rows.first().branch.span) { scope ->
                    val fields = List(constructor.fieldCount) { outer.bindings.size + it }
                    val actual = subject.weaken(scope.bindings.size - outer.bindings.size)
                    val pending = rows.map { row -> advancePatternRow(row, selected, fields, planned, scope, emptyMap(), actual) }
                    EffectRegionBody.Rows(effectPatternRows(pending, scope.bindings.size, span))
                }
            }
        }
    }

    // Both branches of a Boolean truth table are closed. Generalizing later
    // parameters here would change the Core term of !b when a new fact mentions b.
    private fun booleanGuard(ast: Expr.If?, expected: LymTerm?): Condition =
        if (ast?.thenBranch is Expr.BoolLiteral && ast.elseBranch is Expr.BoolLiteral && expected == CorePrelude.boolType())
            Condition.FixedContext else Condition.BooleanGuard

    fun conditional(
        ast: Expr.If,
        scope: LogicScope,
        expected: LymTerm?,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> LymTerm = elaborate,
    ): LymTerm {
        val subject = elaborate(ast.condition, scope, CorePrelude.boolType())
        val selected = match(ifSelection(ast, booleanGuard(ast, expected), elaborateCase), scope, expected, subject, logicalMatch)
        return selected.select(subject, scope)
    }

    fun programConditional(
        ast: Expr.If,
        scope: LogicScope,
        expected: LymTerm?,
        subject: PureValue,
        localOperand: (Int) -> SirValue,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> PureValue,
    ): PureValue {
        val selected = match(ifSelection(ast, booleanGuard(ast, expected), elaborateCase), scope, expected, subject.term, executableMatch)
        return selected.programMatch(subject, scope, localOperand = localOperand)
    }

    fun decisionConditional(
        ast: Expr.If,
        scope: LogicScope,
        expected: LymTerm?,
        subject: LymTerm,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> LymTerm,
    ): LymTerm {
        val selected = match(ifSelection(ast, Condition.Decision(subject), elaborateCase), scope, expected, subject, logicalMatch)
        return selected.select(subject, scope)
    }

    fun programGuarded(
        conditionSpan: SourceSpan,
        span: SourceSpan,
        expression: Expr.If?,
        scope: LogicScope,
        expected: LymTerm?,
        subject: PureValue,
        isDecision: Boolean,
        localOperand: (Int) -> SirValue,
        elaborateCase: (Boolean, LogicScope, LymTerm) -> PureValue,
    ): PureValue {
        val selection = conditionSelection(conditionSpan, span,
            if (isDecision) Condition.Decision(subject.term) else booleanGuard(expression, expected), { conditionSpan }, elaborateCase)
        val selected = match(selection, scope, expected, subject.term, executableMatch)
        return selected.programMatch(subject, scope, localOperand = localOperand)
    }

    private fun <T> conditionSelection(
        conditionSpan: SourceSpan,
        span: SourceSpan,
        kind: Condition,
        branchSpan: (Boolean) -> SourceSpan,
        elaborateCase: (Boolean, LogicScope, LymTerm) -> T,
    ): Selection<T> {
        fun branch(constructor: String, positive: Boolean): Branch<T> {
            val location = branchSpan(positive)
            val fields = if (kind is Condition.Decision) listOf(Pattern.Wildcard(location)) else emptyList()
            return Branch(Pattern.Constructor(constructor, fields, location), location) { scope, goal, _ ->
                elaborateCase(positive, scope, goal)
            }
        }
        val (positive, negative) = if (kind is Condition.Decision) "isTrue" to "isFalse" else "true" to "false"
        return Selection(conditionSpan, listOf(branch(positive, true), branch(negative, false)), span, condition = kind)
    }

    private fun <T> ifSelection(
        ast: Expr.If, kind: Condition, elaborateCase: (Expr, LogicScope, LymTerm) -> T,
    ): Selection<T> {
        fun body(positive: Boolean) = if (positive) ast.thenBranch else ast.elseBranch
        return conditionSelection(ast.condition.span, ast.span, kind, { body(it).span }) { positive, scope, goal ->
            elaborateCase(body(positive), scope, goal)
        }
    }

    private fun <T> expressionSelection(
        ast: Expr.When, outer: LogicScope, elaborateGuard: ((Expr, LogicScope) -> T)? = null,
        elaborateCase: (Expr, LogicScope, LymTerm) -> T,
    ): Selection<T> {
        val ordered = ast.cases.any { it.guard != null || it.alternatives.isNotEmpty() }
        if (ordered && ast.isLocalBinding) {
            throw LogicDiagnostic(ast.span, "this fragment needs unguarded constructor cases")
        }
        val branches = buildList {
            for (branch in ast.cases) {
                val patterns = listOf(branch.pattern) + branch.alternatives
                val alternatives = if (branch.alternatives.isEmpty()) null else {
                    val names = checkPatternBindings(branch.pattern, emptyList(), branch.span)
                    for (pattern in patterns) {
                        if (pattern.withoutAlias() !is Pattern.Constructor) {
                            throw LogicDiagnostic(pattern.span, "or-pattern alternatives must be constructor patterns")
                        }
                        if (pattern !== branch.pattern && checkPatternBindings(pattern, emptyList(), pattern.span) != names) {
                            throw LogicDiagnostic(pattern.span, "or-pattern alternatives must introduce the same bindings")
                        }
                    }
                    AlternativeBindings(outer, patterns.mapIndexed { index, pattern -> size + index to pattern.span }.toMap())
                }
                val guard = branch.guard?.let { condition ->
                    RowGuard(condition, elaborateGuard?.let { evaluate -> { scope -> evaluate(condition, scope) } })
                }
                val authored = if (ordered) AuthoredRow(guard, alternatives) else null
                for (pattern in patterns) {
                    add(Branch(pattern, pattern.span, authored = authored, order = size, sourceBody = branch.body) { scope, goal, _ ->
                        elaborateCase(branch.body, scope, goal)
                    })
                }
            }
        }
        return Selection(ast.subject.span, branches, ast.span, ast.motive, isLocalBinding = ast.isLocalBinding)
    }

    private fun <T> match(
        selection: Selection<T>,
        scope: LogicScope,
        expected: LymTerm?,
        subject: LymTerm,
        emitter: MatchEmitter<T>,
        split: PatternSplit<T>? = null,
        chargeCase: () -> Unit = {},
    ): Elimination<T> {
        val subjectType = kernel.infer(scope.context, subject)
        if (selection.condition?.testsBool == true && !kernel.isTypeDefEq(scope.context, subjectType, CorePrelude.boolType())) {
            throw LogicDiagnostic(selection.subjectSpan, "conditional expression needs a Bool value")
        }
        val family = matchedFamily(scope, subjectType, selection.subjectSpan)
        if (selection.condition is Condition.Decision && family.family.name != decisionFamily) {
            throw LogicDiagnostic(selection.subjectSpan, "proposition condition needs an executable Decidable value")
        }
        if (selection.mode == CaseMode.DESTRUCTURE && family.family.constructors.size != 1) {
            throw LogicDiagnostic(selection.span, "destructuring requires a single-constructor inductive subject")
        }
        val coverage = split ?: constructorBranches(selection, family.family)
        val annotation = selection.annotation
        val contradiction = if (split == null && selection.branches.isEmpty()) contradictEquality(scope, subjectType, subject) else null
        if (contradiction != null && annotation == null && expected != null) {
            // The contradiction inhabits False in the actual context. Generalizing the
            // equality endpoints first can invalidate aliases that depend on the original proof.
            val falseType = CorePrelude.falseType()
            val empty = matchedFamily(scope, falseType, selection.subjectSpan)
            val absurd = motive(scope, scope.extend(null, falseType), expected.weaken(1),
                emptyMap(), null, null, emptyList(), selection.span)
            return cases(selection, scope, empty, absurd, null, emitter, coverage, chargeCase)
                .copy(contradiction = contradiction)
        }
        val names = annotation?.binders?.map { it.takeUnless { name -> name == "_" } }
            ?: List(family.indices.size + 1) { null }
        val motiveScope = bindMotive(scope, family, names, annotation?.span ?: selection.span)
        val restrictIndex = family.hasFixedIndex() &&
            (coverage.hasWildcard || coverage.constructorCount < family.family.constructors.size)
        val restrictMotive = selection.mode != CaseMode.DESTRUCTURE
        if (annotation == null && expected != null && restrictMotive && restrictIndex) {
            fixedIndexMotive(scope, motiveScope, family, subject, expected, selection.span, split?.neededPositions.orEmpty())?.let {
                return cases(selection, scope, family, it, null, emitter, coverage, chargeCase)
            }
        }
        val motive = selectionMotive(selection, scope, family, motiveScope, names, expected, subject, split)
        if (contradiction != null) {
            val emptyFamily = matchedFamily(scope, CorePrelude.falseType(), selection.subjectSpan)
            val goal = (family.indices + subject).fold(motive.term, LymTerm::App)
            val absurd = LymTerm.Lam(null, CorePrelude.falseType(), goal.weaken(1))
            val emptyMotive = Motive(absurd, motive.level, emptyMap(), null, null, motive.caseParameters)
            return cases(selection, scope, emptyFamily, emptyMotive, null, emitter, coverage, chargeCase).copy(contradiction = contradiction)
        }
        return cases(selection, scope, family, motive, null, emitter, coverage, chargeCase)
    }

    private data class CaseTelescope(
        val scope: LogicScope, val parameters: List<CaseParameter>, val replacements: Map<Int, Int>,
    ) {
        fun close(body: LymTerm): LymTerm = scope.bindings.takeLast(parameters.size).foldRight(body) { binder, rest ->
            LymTerm.Pi(binder.nameHint, binder.type, rest)
        }
    }

    /** Generalize every later dependent in declaration order. For fixed indices this is
     * done in the original scope so the entire telescope can be specialized in one pass. */
    private fun caseTelescope(
        source: LogicScope, initial: LogicScope, moved: Map<Int, Int>, names: List<String?>, expected: LymTerm?,
        forwarded: Set<Int>,
    ): CaseTelescope {
        val replacements = moved.toMutableMap()
        val parameters = mutableListOf<CaseParameter>()
        var scope = initial
        for ((position, local) in source.bindings.withIndex()) {
            if (position in replacements || replacements.keys.none { dependency ->
                    dependency < position && local.type.usesOuterBinder(position - 1 - dependency)
                }) continue
            val name = source.sourceName(position)
            if (name == null && position !in forwarded) {
                if (!source.usesBinding(position, expected)) continue
                // A constant motive may leave a vacuous scrutinee reference in a recursor binder.
                val reduced = kernel.whnf(source.context, local.type.weaken(source.bindings.size - position))
                if (replacements.keys.none { dependency ->
                        dependency < position && reduced.usesOuterBinder(source.bindings.lastIndex - dependency)
                    }) continue
            }
            val type = source.abstractProgramLocals(local.type, position, replacements.keys)
            val domain = rebaseBindings(type, position, scope.bindings.size, replacements)
            replacements[position] = scope.bindings.size
            scope = scope.extend(name?.takeUnless { it in names }, domain)
            parameters += CaseParameter(position, name, source.contextDepthOf(position))
        }
        return CaseTelescope(scope, parameters, replacements)
    }

    private fun CaseTelescope.rebase(source: LogicScope, type: LymTerm): LymTerm {
        val abstracted = source.abstractProgramLocals(type, source.bindings.size, replacements.keys)
        if (scope === source) return abstracted
        return rebaseBindings(abstracted, source.bindings.size, scope.bindings.size, replacements)
    }

    private fun <T> selectionMotive(
        selection: Selection<T>, scope: LogicScope, family: MatchedFamily, motiveScope: LogicScope,
        names: List<String?>, expected: LymTerm?, subject: LymTerm, split: PatternSplit<T>? = null,
    ): Motive {
        val annotation = selection.annotation
        val generalized = family.indexBinders(scope.bindings.size, scope::localPosition)
        val subjectPosition = if (selection.condition == Condition.FixedContext) null else scope.localPosition(subject)
        val moved = generalized.mapValuesTo(linkedMapOf()) { (_, offset) -> scope.bindings.size + offset }
        if (subjectPosition != null) moved[subjectPosition] = motiveScope.bindings.lastIndex
        val telescope = caseTelescope(scope, motiveScope, moved, names, expected, split?.neededPositions.orEmpty())
        val body = if (annotation == null) {
            val type = expected ?: throw LogicUnsolved(selection.span,
                if (selection.condition != null) "if needs a known result type in this fragment"
                else "when needs a known result type in this fragment")
            telescope.rebase(scope, type)
        } else elaborateType(annotation.result, telescope.scope)
        val result = telescope.close(body)
        val withEvidence = if (selection.condition?.testsBool == true) {
            val actual = subject.weaken(motiveScope.bindings.size - scope.bindings.size)
            val equation = CorePrelude.eqType(CorePrelude.boolType(), actual, bound(0))
            LymTerm.Pi(equation, result.weaken(1))
        } else result
        val inferred = try {
            motive(scope, motiveScope, withEvidence, generalized, subjectPosition?.let { scope.sourceName(it) },
                subjectPosition, telescope.parameters, selection.span)
        } catch (failure: CoreKernelException) {
            if (failure.missingDeclaration != null || annotation != null || expected == null || selection.condition != null) throw failure
            // A variable can be an index and also occur in a fixed parameter.
            // Generalizing a later value without its carrier can make the
            // motive ill typed. Keep a well-typed stronger motive whenever possible.
            return fixedIndexMotive(scope, motiveScope, family, subject, expected, selection.span,
                split?.neededPositions.orEmpty(), constrainCarriers = true) ?: throw failure
        }
        return if (selection.condition?.testsBool == true) {
            inferred.copy(guard = CaseGuard.Condition(CorePrelude.eqRefl(CorePrelude.boolType(), subject)))
        } else inferred
    }

    private fun MatchedFamily.hasFixedIndex(): Boolean =
        indices.any { it !is LymTerm.BVar } || indices.distinct().size != indices.size

    private fun fixedIndexMotive(
        outer: LogicScope,
        scope: LogicScope,
        family: MatchedFamily,
        subject: LymTerm,
        expected: LymTerm,
        span: SourceSpan,
        forwarded: Set<Int> = emptySet(),
        constrainCarriers: Boolean = false,
    ): Motive? {
        val subjectPosition = outer.localPosition(subject)
        val written = subjectPosition?.let { bound(outer.bindings.lastIndex - it) } ?: subject
        val binders = scope.bindings.drop(outer.bindings.size)
        val individual = family.indexBinders(outer.bindings.size, outer::localPosition, binders)
        val fixed = if (constrainCarriers) buildSet {
            for (slot in family.indices.indices) {
                if (family.indices[slot] !is LymTerm.BVar) continue
                for (earlier in 0 until slot) {
                    if (earlier in individual.values && earlier !in this) continue
                    if (!binders[slot].type.usesOuterBinder(slot - 1 - earlier)) continue
                    add(earlier)
                    add(slot)
                }
            }
        } else emptySet()
        if (constrainCarriers && fixed.isEmpty()) return null
        val generalized = individual.filterValues { it !in fixed }
        val moved = generalized.keys.associateWithTo(linkedMapOf()) { it }
        if (subjectPosition != null) moved[subjectPosition] = subjectPosition
        val telescope = caseTelescope(outer, outer, moved, emptyList(), expected, forwarded)
        val resultType = telescope.close(telescope.rebase(outer, expected))
        val result = FixedIndexMotive(kernel, outer.context, family.indices, generalized.values,
            written, resultType, canAccessConstructor, fixed).build(scope.context, binders) ?: return null
        return motive(outer, scope, result.body, generalized,
            subjectPosition?.let { outer.sourceName(it) }, subjectPosition, telescope.parameters, span)
            .copy(guard = CaseGuard.FixedIndices(result.proofs))
    }

    private fun contradictEquality(scope: LogicScope, type: LymTerm, evidence: LymTerm): LymTerm? {
        val context = scope.context
        val equality = Equality.read(kernel.whnf(context, type)) ?: return null
        val (head, arguments) = familyApplication(kernel.whnf(context, equality.carrier))
        if (head == null) return null
        val family = kernel.environment.lookupInductive(head.name) ?: return null
        if (arguments.size != family.familyArity || !canAccessConstructor(family.recursor.recursorName)) return null
        val emptyFamily = kernel.environment.lookupInductive(CorePrelude.FALSE_PROP) ?: return null
        if (!canAccessConstructor(emptyFamily.recursor.recursorName)) return null
        return proveConstructorDisjointness(kernel, context, equality, evidence, family, head.levels, arguments, canAccessConstructor)
    }

    fun eliminateFalse(scope: LogicScope, expected: LymTerm, proof: LymTerm): PureValue {
        val recursor = CorePrelude.FALSE_PROP.child("rec")
        val level = (kernel.whnf(scope.context, kernel.infer(scope.context, expected)) as LymTerm.Sort).level
        val motive = LymTerm.Lam(null, CorePrelude.falseType(), expected.weaken(1))
        val term = LymTerm.App(LymTerm.App(LymTerm.Const(recursor, listOf(level)), motive), proof)
        val sir = SirValue.RecursorCall(recursor, listOf(level), listOf(SirValue.TypeValue(motive), SirValue.Proof(proof)))
        return PureValue(sir, term)
    }

    fun structuralMatch(body: Expr, scope: LogicScope, result: LymTerm, staticCount: Int): StructuralMatch? {
        val syntax = body as? Expr.When ?: return null
        if (syntax.motive != null || syntax.cases.isEmpty()) return null
        val name = (syntax.subject as? Expr.Name)?.value ?: return null
        val local = scope.local(name) as? LymTerm.BVar ?: return null
        val position = scope.bindings.lastIndex - local.index
        if (position !in staticCount until scope.bindings.size) return null
        val binding = scope.bindings[position]
        if (binding.nameHint != name) return null

        val parameters = recursiveParameters(scope, result, staticCount, position) ?: return null
        val target = matchedFamily(parameters.prefix, parameters.subject.type, syntax.subject.span)
        val recursive = target.family.recursor.matchCases.any { case ->
            case.recursiveFields.any { it.inductiveName == target.family.name }
        }
        if (target.family.recursor.blockInductiveNames.size != 1 && !recursive) return null
        if (target.hasFixedIndex() && (!recursive || syntax.cases.size < target.family.constructors.size &&
                syntax.cases.all { it.pattern.withoutAlias() is Pattern.Constructor })) return null
        return StructuralMatch(syntax, position, parameters)
    }

    fun structuralDefinition(
        match: StructuralMatch,
        function: LName,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> LymTerm,
    ): LymTerm {
        val root = match.parameters
        if (match.subjectPosition == root.prefix.bindings.size) {
            val lowered = structuralElimination(match, root.prefix, function, ::logicalGuard, elaborateCase, logicalMatch)
            return root.prefix.lambda(lowered.term)
        }
        val lowered = structuralElimination(match, root.scope, function, ::logicalGuard, elaborateCase, logicalMatch)
        return root.scope.lambda(lowered.select(root.parameter(match.subjectPosition), root.scope))
    }

    fun structuralProgram(
        match: StructuralMatch,
        function: LName,
        elaborateGuard: (Expr, LogicScope) -> PureValue,
        elaborateValue: (Expr, LogicScope, LymTerm?) -> PureValue,
    ): PureValue {
        val root = match.parameters
        val lowered = structuralElimination(match, root.scope, function, elaborateGuard, elaborateValue, executableMatch)
        val subject = PureValue(SirValue.Local(match.subjectPosition), root.parameter(match.subjectPosition))
        return lowered.programMatch(subject, root.scope, structural = true) { SirValue.Local(it) }
    }

    private fun <T> structuralElimination(
        match: StructuralMatch,
        outer: LogicScope,
        function: LName,
        elaborateGuard: (Expr, LogicScope) -> T,
        elaborateCase: (Expr, LogicScope, LymTerm?) -> T,
        emitter: MatchEmitter<T>,
    ): Elimination<T> {
        val root = match.parameters
        val prefix = root.prefix
        val family = matchedFamily(prefix, root.subject.type, match.syntax.subject.span)
        val added = outer.bindings.size - prefix.bindings.size
        val liftedFamily = family.copy(
            parameters = family.parameters.map { it.weaken(added) },
            indices = family.indices.map { it.weaken(added) },
        )
        val motive = structuralMotive(match, family).let { it.copy(term = it.term.weaken(added)) }
        val definition = StructuralSignature(function, prefix.bindings.size, match.subjectPosition - prefix.bindings.size,
            root.subject.type, motive.refinedIndices.mapValues { (_, offset) -> family.family.parameterCount + offset })
        val selection = expressionSelection(match.syntax, outer, elaborateGuard, elaborateCase)
        val coverage = constructorBranches(selection, family.family)
        return cases(selection, outer, liftedFamily, motive, definition, emitter, coverage)
    }

    private fun structuralMotive(match: StructuralMatch, family: MatchedFamily): Motive {
        val root = match.parameters
        val prefix = root.prefix
        val span = match.syntax.span
        val depth = prefix.bindings.size
        val motiveScope = bindMotive(prefix, family, List(family.indices.size + 1) { null }, span)
        val generalized = family.indexBinders(depth)
        val replacements = generalized.mapValuesTo(linkedMapOf()) { (_, offset) -> depth + offset }
        replacements[depth] = motiveScope.bindings.lastIndex
        val body = rebaseBindings(root.resultFamily, depth + 1, motiveScope.bindings.size, replacements)
        val caseParameters = root.otherParameters.map { position ->
            CaseParameter(position, root.scope.sourceName(position), root.scope.contextDepthOf(position))
        }
        return motive(prefix, motiveScope, body, generalized, root.subject.nameHint, null, caseParameters, span)
    }

    private fun Elimination<PureValue>.programMatch(
        subject: PureValue,
        outer: LogicScope,
        structural: Boolean = false,
        localOperand: (Int) -> SirValue,
    ): PureValue {
        val generalized = caseParameters.size + guardProofs.size
        val branches = cases.map { case ->
            val caseBinders = case.scope.bindings.drop(outer.bindings.size).map { it.type }
            val binders = caseBinders.dropLast(generalized)
            val returned = when (val body = case.body) {
                is CaseBody.Source -> body.value.sir
                is CaseBody.Impossible -> body.value.sir
            }
            val body = if (generalized == 0) returned else SirValue.Lambda(caseBinders.takeLast(generalized), returned)
            SirCase(case.constructor, binders, body)
        }
        val input = contradiction?.let { SirValue.Proof(it) } ?: subject.sir
        val selected = SirValue.Match(family, universes, parameters, indices, motive, input, branches, structuralReturn = structural)
        val operands = buildList {
            for (proof in guardProofs) add(SirValue.Proof(proof))
            for (parameter in caseParameters) add(localOperand(parameter.position))
        }
        return PureValue(
            if (operands.isEmpty()) selected else SirValue.Apply(selected, operands),
            select(subject.term, outer),
        )
    }

    private fun matchedFamily(scope: LogicScope, domain: LymTerm, where: SourceSpan): MatchedFamily {
        val (head, arguments) = familyApplication(kernel.whnf(scope.context, domain))
        val family = head?.let { kernel.environment.lookupInductive(it.name) }
        if (head == null || family == null) throw LogicDiagnostic(where, "when needs a checked inductive type")
        if (isNominalClass(head.name)) {
            throw LogicDiagnostic(where, "matching a nominal class requires checked object lowering")
        }
        if (family.recursor.blockInductiveNames.size != 1 && !canUseEliminator(family.recursor.recursorName)) {
            throw LogicDiagnostic(where, "inaccessible eliminator '${family.recursor.recursorName}'")
        }
        if (arguments.size != family.familyArity) throw LogicDiagnostic(where, "when subject type must supply all family arguments")
        return MatchedFamily(head, family, arguments.take(family.parameterCount), arguments.drop(family.parameterCount))
    }

    private fun bindMotive(
        outer: LogicScope,
        target: MatchedFamily,
        names: List<String?>,
        where: SourceSpan,
    ): LogicScope {
        val indexCount = target.family.indexCount
        if (names.size != indexCount + 1) throw LogicDiagnostic(where, "motive needs $indexCount index binders and a subject binder")
        var type = kernel.infer(outer.context, target.head)
        for (parameter in target.parameters) {
            type = pi(outer.context, type, where).codomain.instantiateArguments(listOf(parameter))
        }
        var scope = outer
        for (name in names.take(indexCount)) {
            val binder = pi(scope.context, type, where)
            scope = scope.extend(name, binder.domain)
            type = binder.codomain
        }
        val parameters = target.parameters.map { it.weaken(indexCount) }
        val indices = (indexCount - 1 downTo 0).map { bound(it) }
        val subjectType = (parameters + indices).fold(target.head as LymTerm, LymTerm::App)
        return scope.extend(names.last(), subjectType)
    }

    private fun rebaseBindings(
        term: LymTerm,
        originalDepth: Int,
        newDepth: Int,
        replacements: Map<Int, Int>,
    ): LymTerm = term.instantiateArguments(List(originalDepth) { position ->
        bound(newDepth - 1 - (replacements[position] ?: position))
    })

    private fun LogicScope.sourceName(position: Int): String? =
        bindings[position].nameHint?.takeIf { name -> local(name)?.let(::localPosition) == position }

    private fun motive(
        outer: LogicScope,
        scope: LogicScope,
        result: LymTerm,
        indices: Map<Int, Int>,
        subjectName: String?,
        subjectPosition: Int?,
        caseParameters: List<CaseParameter>,
        where: SourceSpan,
    ): Motive {
        val sort = kernel.whnf(scope.context, kernel.infer(scope.context, result)) as? LymTerm.Sort
            ?: throw LogicDiagnostic(where, "when motive must return a type")
        return Motive(scope.lambda(result, outer.bindings.size), sort.level, indices, subjectName, subjectPosition, caseParameters)
    }

    private fun <T> constructorBranches(
        selection: Selection<T>, family: LInductiveClass, families: List<LInductiveClass> = listOf(family),
    ): ConstructorBranches<T> {
        val branches = linkedMapOf<LName, MutableList<Branch<T>>>()
        val guardedWildcards = mutableListOf<Branch<T>>()
        var fallback: Branch<T>? = null
        for ((index, case) in selection.branches.withIndex()) {
            if (case.authored?.alternatives == null) case.pattern?.let { checkPatternBindings(it, case.hypothesisNames, case.span) }
            val pattern = case.pattern.withoutAlias()
            if (pattern == null || pattern is Pattern.Wildcard) {
                if (case.authored?.guard != null) {
                    guardedWildcards += case
                    continue
                }
                if (index != selection.branches.lastIndex) throw LogicDiagnostic(case.span, "default case must be last")
                if (case.hypothesisNames.isNotEmpty()) throw LogicDiagnostic(case.span, "default case cannot bind induction hypotheses")
                fallback = case
                continue
            }
            if (pattern !is Pattern.Constructor) throw LogicDiagnostic(pattern.span, "expected a constructor case")
            val candidates = if (families.size == 1) emptyList() else families.filter { owner ->
                owner.constructors.any { it.name.value.substringAfterLast('.') == pattern.name && canAccessConstructor(it.name) }
            }
            if (candidates.size > 1) {
                throw LogicDiagnostic(pattern.span, "ambiguous induction case '${pattern.name}'; qualify the constructor")
            }
            val constructor = resolve(candidates.singleOrNull() ?: family, pattern.name, pattern.span)
            if (families.none { owner -> owner.constructors.any { it.name == constructor } }) {
                throw LogicDiagnostic(pattern.span, "'${pattern.name}' is not a constructor of '${family.name}'")
            }
            branches.getOrPut(constructor, ::mutableListOf).add(case)
        }
        return ConstructorBranches(branches, guardedWildcards, fallback)
    }

    private fun constructorPattern(
        branch: Branch<*>?, constructor: CoreRecursorCase, span: SourceSpan,
    ): Pattern.Constructor? {
        val pattern = branch?.pattern.withoutAlias() as? Pattern.Constructor
        if (pattern != null && pattern.args.size != constructor.fieldCount) {
            throw LogicDiagnostic(pattern.span, "wrong number of constructor fields")
        }
        if (branch != null && branch.pattern == null && !canAccessConstructor(constructor.constructorName)) {
            throw LogicDiagnostic(span, "inaccessible constructor '${constructor.constructorName}'")
        }
        return pattern
    }

    private fun caseFieldName(
        selection: Selection<*>, branch: Branch<*>?, pattern: Pattern.Constructor?, offset: Int,
        nested: ((Pattern) -> String)? = null, fieldHint: () -> String?,
    ): String? {
        val field = pattern?.args?.get(offset)
        return when {
            branch != null && branch.pattern == null -> fieldHint() ?: "field$offset"
            field == null || field is Pattern.Wildcard -> null
            field is Pattern.Binding && field.type == null -> field.name
            field is Pattern.Binding -> throw LogicDiagnostic(field.span, "typed case bindings require pattern refinement")
            field is Pattern.Alias && field.pattern is Pattern.Wildcard -> field.name
            selection.mode == CaseMode.VALUE || nested == null ->
                throw LogicDiagnostic(field.span, "nested patterns require pattern refinement")
            else -> nested(field)
        }
    }

    private fun recursorHead(target: MatchedFamily, resultLevel: CoreLevel, recursor: CoreRecursor = target.family.recursor): LymTerm.Const {
        val (head, family) = target
        val familyLevels = family.universeParameters.zip(head.levels).toMap()
        val levels = recursor.universeParameters.map {
            if (it == recursor.motiveLevelParameter) resultLevel else familyLevels.getValue(it)
        }
        return LymTerm.Const(recursor.recursorName, levels)
    }

    private inner class RecursorApplication(
        private val scope: LogicScope, private val span: SourceSpan, head: LymTerm,
        private var telescope: LymTerm = kernel.infer(scope.context, head),
    ) {
        var term: LymTerm = head
            private set

        fun binder(): LymTerm.Pi = pi(scope.context, telescope, span)

        fun copy() = RecursorApplication(scope, span, term, telescope)

        fun caseDomains(count: Int, charge: () -> Unit): List<LymTerm> {
            var context = scope.context
            var remaining = telescope
            return List(count) { earlier ->
                charge()
                val binder = pi(context, remaining, span)
                // Generated case types depend on the parameters and motives, not on earlier case evidence.
                val domain = checkNotNull(binder.domain.withoutInnerBinders(earlier))
                context = context.extend(binder.nameHint, binder.domain)
                remaining = binder.codomain
                domain
            }
        }

        fun apply(argument: LymTerm, binder: LymTerm.Pi = binder(), checkArgument: Boolean = true) {
            if (checkArgument) kernel.checkTerm(scope.context, argument, binder.domain)
            term = LymTerm.App(term, argument)
            telescope = binder.codomain.instantiateArguments(listOf(argument))
        }
    }

    private fun <T> cases(
        selection: Selection<T>,
        outer: LogicScope,
        target: MatchedFamily,
        motive: Motive,
        structural: StructuralSignature?,
        emitter: MatchEmitter<T>,
        coverage: ConstructorCoverage<T>,
        chargeCase: () -> Unit = {},
        group: InductionGroup? = null,
    ): Elimination<T> {
        val (_, family, parameters, indices) = target
        val recursor = group?.recursor ?: family.recursor
        val constructors = group?.cases ?: recursor.constructorCases
        val branches = coverage as? ConstructorBranches<T>
        val split = coverage as? PatternSplit<T>
        val fallback = branches?.fallback?.let { DefaultCoverage(it.span) }

        val recursorHead = recursorHead(target, motive.level, recursor)
        val application = RecursorApplication(outer, selection.span, recursorHead)
        for (parameter in parameters) application.apply(parameter)
        if (group == null) {
            for (name in recursor.blockInductiveNames) {
                if (name == family.name) application.apply(motive.term)
                else {
                    chargeCase()
                    val binder = application.binder()
                    application.apply(MatchCompanion.motive(binder.domain), binder)
                }
            }
        } else {
            for ((name, predicate) in group.motives) {
                try {
                    application.apply(predicate)
                } catch (error: CoreKernelException) {
                    if (error.missingDeclaration != null || name == family.name) throw error
                    throw LogicDiagnostic(selection.span, "invalid companion motive for '$name': ${error.message}")
                }
            }
        }
        val elaboratedCases = ArrayList<ElaboratedCase<T>>(constructors.size)
        val domains = application.caseDomains(constructors.size, chargeCase)
        for ((caseIndex, constructor) in constructors.withIndex()) {
            if (group == null && constructor.inductiveName != family.name) continue
            val owner = group?.families?.getValue(constructor.inductiveName) ?: target
            val primary = owner.family.name == target.family.name
            val caseMotive = if (primary) motive else motive.copy(refinedIndices = emptyMap(),
                subjectName = null, subjectPosition = null, caseParameters = emptyList(), guard = null)
            val sourceRows = branches?.explicit?.get(constructor.constructorName).orEmpty()
            val guardedWildcards = branches?.guardedWildcards.orEmpty()
            val matchingRows = split?.byConstructor?.get(constructor.constructorName).orEmpty()
            val unrestrictedRows = split?.unrestricted.orEmpty()
            val explicit = sourceRows.firstOrNull() ?: matchingRows.firstOrNull()?.branch
            val source = explicit ?: guardedWildcards.firstOrNull() ?: branches?.fallback ?: unrestrictedRows.firstOrNull()?.branch
            val planRows = split != null || selection.mode != CaseMode.DESTRUCTURE && !selection.isLocalBinding &&
                (source?.authored != null || sourceRows.size > 1 || sourceRows.any { row ->
                    (row.pattern.withoutAlias() as? Pattern.Constructor)?.args.orEmpty().any { it.withoutAlias() is Pattern.Constructor }
                })
            if (!planRows && sourceRows.size > 1) throw LogicDiagnostic(sourceRows[1].span, "duplicate constructor case")
            val branch = source.takeUnless { planRows }
            fun missing(): Nothing = throw LogicDiagnostic(selection.span, "missing constructor case '${constructor.constructorName}'")
            if (source == null && caseMotive.guard !is CaseGuard.FixedIndices) missing()
            val span = source?.span ?: selection.span
            val pattern = constructorPattern(branch, constructor, span)
            if (planRows && split == null) for (row in sourceRows) {
                constructorPattern(row, constructor, row.span)
                checkHypotheses(row, constructor)
            }
            val whole = branch?.pattern as? Pattern.Alias
            val hypothesisNames = branch?.hypothesisNames.orEmpty()
            branch?.let { checkHypotheses(it, constructor) }
            val outerDepth = outer.bindings.size
            var scope = outer.enterMatch(constructor.constructorName)
            var expected = domains[caseIndex]
            fun bind(name: String?, contextDepth: Int? = null, isGhost: Boolean = false) {
                chargeCase()
                val binder = pi(scope.context, expected, span)
                scope = scope.extend(name, binder.domain, isContext = contextDepth != null,
                    contextBinderDepth = contextDepth ?: 0, isGhost = isGhost)
                expected = binder.codomain
            }
            val fields = ArrayList<Int>(constructor.fieldCount)
            val fieldNames = mutableSetOf<String>()
            val nested = mutableListOf<NestedPattern>()
            val hypotheses = mutableMapOf<Int, StructuralCall.Hypothesis>()
            val hypothesisPositions = mutableListOf<Int>()
            val recursiveFields = constructor.recursiveFields.associateBy { it.fieldOffset }
            val ghostParameters = ghostParametersOf(constructor.constructorName)
            var hypothesisIndex = 0
            for (offset in 0 until constructor.fieldCount) {
                val projection = (owner.family as? LRecordClass)?.projectionNames?.get(offset)
                val hiddenField = selection.mode.generated && projection != null && !canAccessField(projection)
                if (selection.isLocalBinding && projection != null) {
                    val field = pattern?.args?.get(offset)
                    if (field != null && field !is Pattern.Wildcard && !canAccessField(projection)) {
                        throw LogicDiagnostic(field.span, "inaccessible field '$projection'")
                    }
                }
                val fieldPosition = scope.bindings.size
                val name = if (selection.mode.generated) null else caseFieldName(selection, branch, pattern, offset, nested = { field ->
                    "\$caseField$fieldPosition".also { nested += NestedPattern(it, field) }
                }) { pi(scope.context, expected, span).nameHint }
                if (name != null && !fieldNames.add(name)) throw LogicDiagnostic(span, "duplicate pattern binding '$name'")
                fields += fieldPosition
                bind(name, isGhost = owner.family.parameterCount + offset in ghostParameters)
                if (hiddenField) scope = scope.hideBindings(listOf(fieldPosition))
                else if (selection.mode.generated) scope = scope.withAnonymousProofBinding(fieldPosition)
                val recursive = recursiveFields[offset] ?: continue
                if (structural != null && recursive.inductiveName == family.name && recursive.nestedSpineIndex == null) {
                    hypotheses[fieldPosition] = StructuralCall.Hypothesis(scope.bindings.size, recursive.higherOrderBinders.size)
                }
                val hypothesisName = hypothesisNames.getOrNull(hypothesisIndex++)
                if (hypothesisName != null) fieldNames.add(hypothesisName)
                val inductionPosition = scope.bindings.size
                hypothesisPositions += inductionPosition
                val hidden = selection.mode == CaseMode.TACTIC_CASES || group == null && recursive.inductiveName != family.name
                if (!hidden) {
                    scope = scope.withInductionOrigin(inductionPosition, constructor.constructorName, offset, fieldPosition)
                }
                bind(hypothesisName)
                scope = when {
                    hidden -> scope.hideBindings(listOf(inductionPosition))
                    selection.mode == CaseMode.TACTIC_INDUCTION -> scope.withAnonymousProofBinding(inductionPosition)
                    else -> scope
                }
            }
            for (row in sourceRows) {
                checkInductionAnnotations(outer, scope, owner, constructor, row, fields, hypothesisPositions)
            }
            // Index and condition facts precede the dependent parameters. They can
            // rule out a branch before a handwritten proof introduces its parameters.
            val guardStart = scope.bindings.size
            val guard = caseMotive.guard
            for (ignored in guard?.proofs.orEmpty()) bind(null)
            val parameterStart = scope.bindings.size
            val restoreParameters = split != null || selection.mode == CaseMode.VALUE || selection.mode == CaseMode.DESTRUCTURE ||
                selection.mode.generated
            if (restoreParameters) {
                for (parameter in caseMotive.caseParameters) {
                    bind(parameter.name?.takeUnless { it in fieldNames }, parameter.contextDepth,
                        isGhost = outer.isGhostBinding(parameter.position))
                }
            } else {
                scope = scope.hideBindings(caseMotive.caseParameters.map { it.position })
            }
            if (structural != null) {
                scope = scope.copy(recursion = StructuralCall(structural, motive.caseParameters.size + 1,
                    outer.matchDepth, hypotheses))
            }
            val replacements = mutableMapOf<Int, LymTerm>()
            var constructed: LymTerm? = null
            val constructedDepth = scope.bindings.size
            if (planRows || caseMotive.subjectName != null || caseMotive.subjectPosition != null ||
                caseMotive.refinedIndices.isNotEmpty() || whole != null) {
                val depth = scope.bindings.size
                val shadowed = scope.bindings.drop(outerDepth).mapNotNull { it.nameHint }.toSet()
                val constructorHead: LymTerm = LymTerm.Const(constructor.constructorName, owner.head.levels)
                val supplied = owner.parameters.map { it.weaken(depth - outerDepth) } +
                    fields.map { bound(depth - 1 - it) }
                val subject = supplied.fold(constructorHead, LymTerm::App)
                if (planRows) constructed = subject
                caseMotive.subjectPosition?.let { replacements[it] = subject }
                if (restoreParameters) for ((offset, parameter) in caseMotive.caseParameters.withIndex()) {
                    replacements[parameter.position] = bound(depth - 1 - parameterStart - offset, parameter.name)
                }
                val indicesByPosition = if (caseMotive.refinedIndices.isEmpty()) emptyMap() else {
                    val constructorType = kernel.whnf(scope.context, kernel.infer(scope.context, subject))
                    val (_, arguments) = familyApplication(constructorType)
                    caseMotive.refinedIndices.mapValues { (_, offset) -> arguments[owner.family.parameterCount + offset] }
                }
                val refinements = replacements + indicesByPosition
                if (selection.mode != CaseMode.VALUE) scope = scope.refineAliases(outerDepth, refinements)
                if (restoreParameters) scope = scope.refineFacts(outerDepth, refinements)
                if (caseMotive.refinedIndices.isNotEmpty()) {
                    for ((position, index) in indicesByPosition) {
                        val name = outer.sourceName(position)
                        if (name != null && name !in shadowed) scope = scope.withAlias(name, index)
                    }
                }
                if (caseMotive.subjectName != null && caseMotive.subjectName !in shadowed) {
                    scope = scope.withAlias(caseMotive.subjectName, subject, match = outer.matchDepth)
                }
                if (whole != null) scope = scope.withAlias(whole.name, subject, match = outer.matchDepth)
            }
            var impossible: CaseBody.Impossible? = null
            when (guard) {
                is CaseGuard.FixedIndices -> {
                    for (position in guardStart until parameterStart) {
                        val evidence = bound(scope.bindings.lastIndex - position)
                        scope = scope.withFact(evidence)
                        val type = kernel.whnf(scope.context, kernel.infer(scope.context, evidence))
                        val contradiction = if (type == CorePrelude.falseType()) evidence
                            else contradictEquality(scope, type, evidence) ?: continue
                        if (explicit != null) throw LogicDiagnostic(span, "constructor case '${constructor.constructorName}' is unreachable")
                        impossible = CaseBody.Impossible(eliminateFalse(scope, expected, contradiction))
                        break
                    }
                }
                is CaseGuard.Condition -> {
                    val evidence = bound(scope.bindings.lastIndex - guardStart)
                    scope = scope.withFact(evidence).withBooleanConsequences(kernel, evidence)
                    if (caseMotive.subjectName != null) {
                        val selected = LymTerm.Const(constructor.constructorName, owner.head.levels)
                        scope = scope.withFact(CorePrelude.eqRefl(CorePrelude.boolType(), selected))
                    }
                }
                null -> Unit
            }
            if (selection.condition is Condition.Decision) {
                val evidence = bound(scope.bindings.lastIndex - fields.single())
                scope = scope.withFact(evidence)
                if (constructor.constructorName == decisionFamily.child("isFalse")) {
                    val decision = selection.condition.subject.weaken(scope.bindings.size - outerDepth)
                    scope = scope.withRefutedDecision(kernel, decision, evidence)
                }
            }
            val body = impossible ?: run {
                if (source == null) missing()
                if (planRows) {
                    val subject = checkNotNull(constructed).weaken(scope.bindings.size - constructedDepth)
                    val rows = if (split == null) {
                        checkNotNull(branches).rows(constructor.constructorName)
                            .map { row ->
                                rootPatternRow(row, fields, hypothesisPositions, scope, subject, outer.matchDepth,
                                    fallback.takeIf { row === branches.fallback })
                            }
                    } else {
                        // The motive forwards later dependent fields through this exact case telescope.
                        val forwarded = motive.caseParameters.mapIndexed { offset, parameter ->
                            parameter.position to (parameterStart + offset)
                        }.toMap()
                        split.rows(constructor.constructorName).map { row ->
                            advancePatternRow(row, split.field, fields, outer, scope, forwarded, subject)
                        }
                    }
                    CaseBody.Source(choosePatternRow(rows, scope, expected, selection.mode, emitter))
                } else {
                    if (explicit == null) fallback?.reached = true
                    CaseBody.Source(checkNotNull(branch).elaborate(scope, expected, nested))
                }
            }
            elaboratedCases += ElaboratedCase(constructor.constructorName, scope, body, span)
        }
        if (split == null && !selection.mode.generated) completePatternCoverage(fallback, selection.branches)
        val assemble: ((T) -> LymTerm) -> LymTerm = { materialize ->
            val applied = application.copy()
            val branches = elaboratedCases.iterator()
            for ((index, constructor) in constructors.withIndex()) {
                if (group == null && constructor.inductiveName != family.name) {
                    applied.apply(MatchCompanion.branch(domains[index]))
                    continue
                }
                val case = branches.next()
                val evidence = when (val body = case.body) {
                    is CaseBody.Impossible -> body.value.term
                    is CaseBody.Source -> materialize(body.value)
                }
                try {
                    applied.apply(case.scope.lambda(evidence, outer.bindings.size))
                } catch (error: CoreKernelException) {
                    if (error.missingDeclaration != null || selection.mode.generated || case.body is CaseBody.Impossible) throw error
                    throw LogicDiagnostic(case.span, "invalid branch '${case.constructor}': ${error.message}")
                }
            }
            for (index in indices) applied.apply(index)
            applied.term
        }
        return Elimination(assemble, emitter.core, family.name, recursorHead.levels, parameters, indices, motive.term, elaboratedCases,
            motive.caseParameters, guardProofs = motive.guard?.proofs.orEmpty())
    }

    private fun completePatternCoverage(fallback: DefaultCoverage?, branches: List<Branch<*>>) {
        if (fallback != null && !fallback.reached) throw LogicDiagnostic(fallback.span, "unreachable default '_'")
        branches.mapNotNull { it.authored?.alternatives }.distinct().forEach { it.complete() }
    }

    private fun Pattern?.withoutAlias(): Pattern? = (this as? Pattern.Alias)?.pattern ?: this

    private fun checkHypotheses(branch: Branch<*>, constructor: CoreRecursorCase) {
        if (branch.hypothesisNames.size > constructor.recursiveFields.size) {
            throw LogicDiagnostic(branch.span,
                "constructor '${constructor.constructorName}' has only ${constructor.recursiveFields.size} induction hypotheses")
        }
    }

    private fun <T> rootPatternRow(
        branch: Branch<T>, fields: List<Int>, hypotheses: List<Int>, scope: LogicScope, subject: LymTerm, matchDepth: Int,
        fallback: DefaultCoverage?,
    ): PatternRow<T> {
        val pattern = branch.pattern.withoutAlias() as? Pattern.Constructor
        val bindings = buildList {
            val whole = branch.pattern as? Pattern.Alias
            if (whole != null) add(PatternBinding(whole.name, subject, matchDepth, false))
            for ((name, position) in branch.hypothesisNames.zip(hypotheses)) {
                add(PatternBinding(name, scope.valueAt(position), null, false))
            }
        }
        val pending = pattern?.args.orEmpty().mapIndexed { offset, field -> PatternField(listOf(offset), fields[offset], field) }
        return PatternRow(branch, pending, bindings, fallback)
    }

    private fun <T> advancePatternRow(
        row: PatternRow<T>, selected: PatternField, fields: List<Int>, outer: LogicScope, scope: LogicScope,
        forwarded: Map<Int, Int>, subject: LymTerm,
    ): PatternRow<T> {
        val cell = row.fields.firstOrNull { it.path == selected.path }
        val entered = scope.bindings.size - outer.bindings.size
        val bindings = row.bindings.map { it.copy(term = it.term.weaken(entered)) }.toMutableList()
        val pattern = cell?.pattern.withoutAlias()
        if (cell != null) {
            val alias = cell.pattern as? Pattern.Alias
            if (alias != null && pattern is Pattern.Constructor) {
                bindings += PatternBinding(alias.name, subject, outer.matchDepth, scope.isGhostBinding(cell.position))
            } else {
                fieldBinding(cell, scope)?.let(bindings::add)
            }
        }
        val remaining = row.fields.flatMap { field ->
            if (field.path != selected.path) {
                listOf(field.copy(position = forwarded[field.position] ?: field.position))
            } else if (pattern is Pattern.Constructor) {
                pattern.args.mapIndexed { offset, child -> PatternField(field.path + offset, fields[offset], child) }
            } else emptyList()
        }
        return row.copy(fields = remaining, bindings = bindings)
    }

    private fun fieldBinding(field: PatternField, scope: LogicScope): PatternBinding? {
        val name = when (val pattern = field.pattern) {
            is Pattern.Binding -> {
                if (pattern.type != null) throw LogicDiagnostic(pattern.span, "typed case bindings require pattern refinement")
                pattern.name
            }
            is Pattern.Alias -> pattern.name
            else -> return null
        }
        return PatternBinding(name, scope.valueAt(field.position), null, scope.isGhostBinding(field.position))
    }

    private fun comparePatternPaths(left: List<Int>, right: List<Int>): Int {
        for (index in 0 until minOf(left.size, right.size)) {
            val order = left[index].compareTo(right[index])
            if (order != 0) return order
        }
        return left.size.compareTo(right.size)
    }

    private fun <T> choosePatternRow(
        rows: List<PatternRow<T>>, scope: LogicScope, expected: LymTerm, mode: CaseMode, emitter: MatchEmitter<T>,
    ): T = when (val decision = patternDecision(rows, scope)) {
        is PatternDecision.Leaf -> elaboratePatternLeaf(decision, scope, expected, mode, emitter)
        is PatternDecision.Split -> {
            val split = decision.coverage
            val span = split.field.pattern.span
            val subject = emitter.local(scope, split.field.position)
            val selection = Selection<T>(span, emptyList(), span, mode = if (mode == CaseMode.VALUE) mode else CaseMode.PROOF)
            val result = match(selection, scope, expected, emitter.core(subject), emitter, split)
            emitter.select(result, scope, subject)
        }
    }

    private fun <T> patternDecision(rows: List<PatternRow<T>>, scope: LogicScope): PatternDecision<T> {
        fun refutable(row: PatternRow<T>) = row.fields.any { it.pattern.withoutAlias() is Pattern.Constructor }
        val ordered = rows.first().branch.authored != null
        val unconditional = rows.filter { it.fallback == null && it.branch.authored?.guard == null }
        val overlapCandidates = unconditional.distinctBy { it.branch.authored ?: it.branch }.size > 1
        val firstReady = if (ordered && !overlapCandidates) rows.indexOfFirst { !refutable(it) } else -1
        val inspect = if (firstReady < 0) rows else rows.take(firstReady)
        val selected = inspect.asSequence().flatMap { it.fields.asSequence() }
            .filter { it.pattern.withoutAlias() is Pattern.Constructor }
            .minWithOrNull { left, right -> comparePatternPaths(left.path, right.path) }
        if (selected == null) {
            if (overlapCandidates) {
                val first = unconditional.first()
                val conflict = unconditional.first { (it.branch.authored ?: it.branch) != (first.branch.authored ?: first.branch) }
                throw LogicDiagnostic(conflict.branch.span, "overlapping or duplicate pattern branches")
            }
            val row = if (ordered) rows.first() else unconditional.singleOrNull() ?: rows.single()
            return patternLeaf(row, rows, scope)
        }

        val subject = scope.valueAt(selected.position)
        val family = matchedFamily(scope, kernel.infer(scope.context, subject), selected.pattern.span).family
        val byConstructor = linkedMapOf<LName, MutableList<PatternRow<T>>>()
        val unrestricted = mutableListOf<PatternRow<T>>()
        for (row in rows) {
            val pattern = row.fields.firstOrNull { it.path == selected.path }?.pattern.withoutAlias() as? Pattern.Constructor
            if (pattern == null) {
                unrestricted += row
                continue
            }
            val name = resolve(family, pattern.name, pattern.span)
            val constructor = family.recursor.matchCases.firstOrNull { it.constructorName == name }
                ?: throw LogicDiagnostic(pattern.span, "'${pattern.name}' is not a constructor of '${family.name}'")
            if (pattern.args.size != constructor.fieldCount) throw LogicDiagnostic(pattern.span, "wrong number of constructor fields")
            byConstructor.getOrPut(name, ::mutableListOf).add(row)
        }
        val positions = rows.flatMap { row -> row.fields.map { it.position } }.toSet()
        return PatternDecision.Split(PatternSplit(selected, byConstructor, unrestricted, positions))
    }

    private fun <T> patternLeaf(
        row: PatternRow<T>, rows: List<PatternRow<T>>, scope: LogicScope,
    ): PatternDecision.Leaf<T> {
        val bindings = (row.bindings + row.fields.mapNotNull { fieldBinding(it, scope) }).map { binding ->
            val type = kernel.infer(scope.context, binding.term)
            TypedPatternBinding(binding, type, isProposition(scope, type))
        }
        row.fallback?.reached = true
        val authored = row.branch.authored
        authored?.alternatives?.admit(row.branch, scope, bindings)
        val remaining = if (authored?.guard == null) emptyList() else {
            val tail = rows.dropWhile { it !== row }.drop(1).filterNot { it.branch.authored === authored }
            if (tail.isEmpty()) throw LogicDiagnostic(authored.guard.span, "pattern guard can fail without a matching fallback")
            tail
        }
        return PatternDecision.Leaf(row, bindings, scope.bindings.size, remaining)
    }

    private fun <T> elaboratePatternLeaf(
        leaf: PatternDecision.Leaf<T>, scope: LogicScope, expected: LymTerm, mode: CaseMode, emitter: MatchEmitter<T>,
    ): T {
        val row = leaf.row
        val matched = leaf.bind(scope)
        val guard = row.branch.authored?.guard ?: return row.branch.elaborate(matched, expected, emptyList())
        val subject = checkNotNull(guard.evaluate)(matched)
        // A failed guard resumes the same constructor path with the same field slots.
        val selection = conditionSelection(guard.span, row.branch.span, Condition.FixedContext, { guard.span }) { passed, local, goal ->
            if (passed) row.branch.elaborate(leaf.bind(local), goal, emptyList())
            else choosePatternRow(leaf.remaining, local, goal, mode, emitter)
        }
        val result = match(selection, scope, expected, emitter.core(subject), emitter)
        return emitter.select(result, scope, subject)
    }

    private fun checkPatternBindings(pattern: Pattern, hypothesisNames: List<String>, where: SourceSpan): Set<String> {
        val names = mutableSetOf<String>()
        fun bind(name: String, where: SourceSpan) {
            if (!names.add(name)) throw LogicDiagnostic(where, "duplicate pattern binding '$name'")
        }
        fun visit(node: Pattern) {
            when (node) {
                is Pattern.Binding -> bind(node.name, node.span)
                is Pattern.Constructor -> node.args.forEach(::visit)
                is Pattern.Alias -> {
                    bind(node.name, node.span)
                    visit(node.pattern)
                }
                is Pattern.Wildcard -> Unit
            }
        }
        visit(pattern)
        for (name in hypothesisNames) bind(name, where)
        return names
    }

    private fun pi(context: CoreContext, type: LymTerm, where: SourceSpan): LymTerm.Pi =
        kernel.whnf(context, type) as? LymTerm.Pi ?: throw LogicDiagnostic(where, "invalid recursor telescope")

    private fun isProposition(scope: LogicScope, type: LymTerm): Boolean =
        (kernel.whnf(scope.context, kernel.infer(scope.context, type)) as? LymTerm.Sort)?.level?.normalize() == level(0)
}
