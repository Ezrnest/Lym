package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.core.equivalentTo
import lymc.core.renderDiagnostic
import lymc.core.universeParameterIds
import lymc.frontend.SourceSpan

/** An output slot is never populated by a placeholder Core term, even during an overload trial. */
internal sealed class ContextGoal {
    abstract fun describe(): String
    abstract fun matches(kernel: CoreTypeQueries, scope: CoreContext, candidate: LymTerm): Boolean
    abstract fun sameKey(kernel: CoreTypeQueries, scope: CoreContext, other: ContextGoal): Boolean

    class Exact(val type: LymTerm) : ContextGoal() {
        override fun describe() = type.renderDiagnostic()

        override fun matches(kernel: CoreTypeQueries, scope: CoreContext, candidate: LymTerm) =
            kernel.isTypeDefEq(scope, type, candidate)

        override fun sameKey(kernel: CoreTypeQueries, scope: CoreContext, other: ContextGoal) =
            other is Exact && matches(kernel, scope, other.type)
    }

    class Inputs(
        val family: LRecordClass,
        private val levels: List<CoreLevel?>,
        private val arguments: List<LymTerm?>,
    ) : ContextGoal() {
        override fun describe() = arguments.joinToString(", ", "${family.name}<", ">") { it?.renderDiagnostic() ?: "_" }

        private fun agree(kernel: CoreTypeQueries, scope: CoreContext, actualLevels: List<CoreLevel?>,
                          actualArguments: List<LymTerm?>): Boolean {
            if (levels.size != actualLevels.size || arguments.size != actualArguments.size) return false
            for ((slot, expected) in levels.withIndex()) {
                if (expected != null && !expected.equivalentTo(actualLevels[slot] ?: return false)) return false
            }
            for ((slot, expected) in arguments.withIndex()) {
                if (expected == null) continue
                val value = actualArguments[slot] ?: return false
                val type = kernel.infer(scope, expected)
                if (!kernel.isTypeDefEq(scope, type, kernel.infer(scope, value)) ||
                    !kernel.isDefEq(scope, type, expected, value)) return false
            }
            return true
        }

        override fun matches(kernel: CoreTypeQueries, scope: CoreContext, candidate: LymTerm): Boolean {
            val (head, values) = familyApplication(kernel.whnf(scope, candidate))
            return head?.name == family.name && agree(kernel, scope, head.levels, values)
        }

        override fun sameKey(kernel: CoreTypeQueries, scope: CoreContext, other: ContextGoal) =
            other is Inputs && family.name == other.family.name &&
                levels.indices.all { (levels[it] == null) == (other.levels[it] == null) } &&
                agree(kernel, scope, other.levels, other.arguments)

        /** Constrain a builder from the input portion of its result. Its output is learned only after selection. */
        fun constrain(solver: TelescopeInference, pattern: LymTerm, arity: Int) {
            val (head, operands) = familyApplication(pattern)
            check(head != null && head.name == family.name && arguments.size == operands.size)
            for ((slot, known) in levels.withIndex()) {
                if (known != null) solver.matchLevel(head.levels[slot], known, family.name, arity, slot)
            }
            for ((slot, known) in arguments.withIndex()) {
                if (known != null) solver.match(operands[slot], known, arity)
            }
        }
    }
}

/** With a solver the domain still lives under the callee's binders. Without one it is fully instantiated. */
internal fun dictionaryInputs(
    kernel: CoreTypeQueries, outputs: Map<LName, Set<Int>>, domain: LymTerm, span: SourceSpan,
    solver: TelescopeInference? = null, arity: Int = 0,
): ContextGoal.Inputs? {
    if (outputs.isEmpty()) return null
    val (head, values) = familyApplication(domain)
    val positions = outputs[head?.name ?: return null] ?: return null
    val family = kernel.environment.lookupInductive(head.name) as? LRecordClass ?: return null
    if (values.size != family.parameterCount) return null
    val arguments = values.mapIndexed { slot, pattern ->
        when {
            slot in positions -> null
            solver == null -> pattern
            else -> solver.knownInput(pattern, arity)
                ?: throw LogicUnsolved(span, "cannot infer input ${slot + 1} of lexical context '${family.name}'")
        }
    }
    // A universe used solely to type outputs is itself an output. A shared universe remains an input.
    val inputIds = mutableSetOf<Int>()
    val outputIds = mutableSetOf<Int>()
    for ((slot, binder) in family.parameterBinders.withIndex()) {
        (if (slot in positions) outputIds else inputIds).addAll(binder.type.universeParameterIds())
    }
    val levels = head.levels.mapIndexed { slot, level ->
        val id = family.universeParameters[slot]
        when {
            id in outputIds && id !in inputIds -> null
            solver == null -> level
            else -> solver.knownLevel(level)
        }
    }
    return ContextGoal.Inputs(family, levels, arguments)
}

/** One omitted operand in one overload trial. Reuse a type-only search only in the same scope.
 * A retained program reply extends the context and changes the indices in the evidence. */
internal class ContextLookup(
    private val kernel: CoreTypeQueries, private val outputs: Map<LName, Set<Int>>, private val span: SourceSpan,
    private val search: (LogicScope) -> LexicalContextSearch,
) {
    private class Inferred(
        val scope: LogicScope, val goal: ContextGoal.Inputs, val resolution: LexicalContextResolution, val type: LymTerm,
    )

    private var inferred: Inferred? = null
    val hasOutputs get() = outputs.isNotEmpty()

    fun infer(scope: LogicScope, formal: LymTerm, solver: TelescopeInference, arity: Int): LymTerm? {
        val goal = dictionaryInputs(kernel, outputs, formal, span, solver, arity) ?: return null
        val previous = inferred
        if (previous?.scope === scope && goal.sameKey(kernel, scope.context, previous.goal)) return previous.type
        val result = search(scope).resolve(goal)
        val selected = result.requireCandidate(span, goal::describe)
        val type = kernel.whnf(scope.context, kernel.infer(scope.context, selected.evidence.term))
        inferred = Inferred(scope, goal, result, type)
        return type
    }

    fun resolve(scope: LogicScope, type: LymTerm): LexicalContextResolution {
        val previous = inferred
        if (previous?.scope === scope && kernel.isTypeDefEq(scope.context, previous.type, type)) {
            return previous.resolution
        }
        return search(scope).resolve(type)
    }
}

/** Effectful arguments advance the program point in source order. Only type information is needed
 * to defer a dictionary until a later one has supplied its input. Patterns are in declaration scope. */
internal fun TelescopeInference.collectContextOutputs(
    lookups: Map<Int, ContextLookup>, patterns: Map<Int, LymTerm>, scope: LogicScope, typeCount: Int, final: Boolean,
) {
    val pending = lookups.keys.toMutableSet()
    while (pending.isNotEmpty()) {
        val before = pending.size
        var delayed: LogicUnsolved? = null
        val iterator = pending.iterator()
        while (iterator.hasNext()) {
            val slot = iterator.next()
            val arity = typeCount + slot
            val pattern = patterns.getValue(slot)
            try {
                if (knownInput(pattern, arity) == null) {
                    lookups.getValue(slot).infer(scope, pattern, this, arity)?.let { match(pattern, it, arity) }
                }
                iterator.remove()
            } catch (problem: LogicUnsolved) {
                delayed = problem
            }
        }
        if (pending.size == before) {
            if (!final) return
            if (!inferArgumentSorts()) throw checkNotNull(delayed)
        }
    }
}
