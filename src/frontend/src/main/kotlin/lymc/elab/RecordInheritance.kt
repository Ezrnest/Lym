package lymc.elab

import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.withoutInnerBinders
import lymc.frontend.SourceSpan
import lymc.sir.RecordFieldBinding
import lymc.sir.SirValue

internal const val MAX_SEARCH_DEPTH = 32
internal const val MAX_SEARCH_ATTEMPTS = 256

/**
 * Visit only declared, visible parent edges. The next telescope is instantiated at the
 * actual projected value: later roles may be indexed by earlier ones. A match stops one
 * branch, never its siblings. The caller budgets each edge and owns the resulting evidence.
 */
internal fun <T> walkRecordParents(
    kernel: CoreTypeQueries, scope: LogicScope, root: T, rootType: LymTerm,
    parents: (LRecordClass) -> List<RecordFieldBinding>, term: (T) -> LymTerm,
    project: (T, ResolvedProjection, Int) -> T, accept: (T, LymTerm) -> Boolean,
) {
    fun visit(receiver: T, type: LymTerm, depth: Int) {
        val (head, arguments) = familyApplication(type)
        val record = head?.let { kernel.environment.lookupInductive(it.name) as? LRecordClass } ?: return
        for (binding in parents(record)) {
            val child = project(receiver, ResolvedProjection(binding, head.levels, arguments), depth)
            val actual = kernel.infer(scope.context, term(child))
            if (!accept(child, actual)) visit(child, kernel.whnf(scope.context, actual), depth + 1)
        }
    }
    visit(root, rootType, 0)
}

/** A checked path is lowered in the same order for proofs and executable expressions. */
internal class RecordPath(
    val term: LymTerm, val steps: List<ResolvedProjection> = emptyList(),
    // For a derived member the path stops at its receiver. The declaration is a
    // separate checked call, never a projection from an invented record slot.
    val derived: LogicNameBinding? = null,
) {
    fun project(step: ResolvedProjection) = RecordPath(step.apply(term), steps + step)
    fun programValue(value: PureValue): PureValue =
        PureValue(steps.fold(value.sir) { receiver, step -> step.lower(receiver) }, term)

    // A projection in an effect region consumes an evaluated receiver.
    // Dependent parameters of subsequent steps must cross every new binding.
    fun evaluate(value: PureValue, evaluation: ProgramCallEvaluation, span: SourceSpan, retainLast: Boolean): PureValue {
        val depth = evaluation.scope().bindings.size
        var current = if (steps.isEmpty() || value.sir is SirValue.Local) value else evaluation.retain(value, span)
        for ((index, step) in steps.withIndex()) {
            val projected = step.weaken(evaluation.scope().bindings.size - depth).programValue(current)
            if (index == steps.lastIndex && !retainLast) return projected
            current = evaluation.retain(projected, span)
        }
        return current
    }
}

/** Member lookup and expected-type projection never introduce other lexical dictionaries. */
internal class RecordInheritance(
    private val kernel: CoreTypeQueries,
    private val parents: (LRecordClass, SourceSpan) -> List<RecordFieldBinding>,
    private val direct: (LymTerm, String, SourceSpan) -> ResolvedProjection?,
    private val observe: (String, SourceSpan, ResolvedProjection) -> Unit,
    private val definition: (LymTerm, String) -> LogicNameBinding?,
) {
    private class Candidate(val path: RecordPath, val type: LymTerm, val member: ResolvedProjection?, val origin: String) {
        val declaration get() = member?.field?.projection ?: path.derived?.name
        fun spelling(): String = (listOf(origin) + path.steps.map { it.field.projection.value.substringAfterLast('.') } +
            listOfNotNull(declaration?.value?.substringAfterLast('.'))).filter { it.isNotEmpty() }.joinToString(".")
    }

    private inner class Search(val scope: LogicScope, val span: SourceSpan, val description: String) {
        private val matches = mutableListOf<Candidate>()
        private var remaining = MAX_SEARCH_ATTEMPTS

        private fun descend(value: LymTerm, type: LymTerm, accept: (RecordPath, LymTerm) -> Boolean) {
            walkRecordParents(kernel, scope, RecordPath(value), type, { parents(it, span) }, RecordPath::term,
                { path, edge, depth ->
                    if (depth >= MAX_SEARCH_DEPTH || --remaining < 0) {
                        throw IncompleteInstanceSearch(span, "budget", "parent search budget exhausted for $description")
                    }
                    path.project(edge)
                }, accept)
        }

        fun members(value: LymTerm, type: LymTerm, name: String, origin: String = "") {
            fun accept(path: RecordPath, actual: LymTerm): Boolean {
                val type = kernel.whnf(scope.context, actual)
                val field = direct(type, name, span)
                val target = if (field != null) path else
                    RecordPath(path.term, path.steps, definition(type, name) ?: return false)
                matches.add(Candidate(target, actual, field, origin))
                return true
            }
            // In an interface telescope each earlier role is already a parent.
            if (origin.isNotEmpty() && accept(RecordPath(value), type)) return
            descend(value, type, ::accept)
        }

        fun views(value: LymTerm, owner: LName, target: LymTerm?) {
            val type = kernel.whnf(scope.context, kernel.infer(scope.context, value))
            if (familyApplication(type).first?.name == owner) return
            descend(value, type) { path, actual ->
                val found = if (target == null) familyApplication(kernel.whnf(scope.context, actual)).first?.name == owner
                    else kernel.isTypeDefEq(scope.context, actual, target)
                if (found) matches.add(Candidate(path, actual, null, ""))
                found
            }
        }

        fun commonType(): LymTerm? {
            val first = matches.firstOrNull()?.type ?: return null
            return first.takeIf { matches.all { kernel.isTypeDefEq(scope.context, first, it.type) } }
        }

        fun result(): RecordPath? {
            val first = matches.firstOrNull() ?: return null
            // Compare owners, not proofs (proof irrelevance) or just the common result type.
            fun sameOwner(other: Candidate): Boolean =
                other.declaration == first.declaration &&
                    kernel.isTypeDefEq(scope.context, first.type, other.type) &&
                    kernel.isDefEq(scope.context, first.type, first.path.term, other.path.term)
            if (matches.drop(1).any { !sameOwner(it) }) {
                throw AmbiguousInheritance(span, "ambiguous $description via " + matches.joinToString { it.spelling() })
            }
            val field = first.member ?: return first.path
            observe(field.field.projection.value.substringAfterLast('.'), span, field)
            return first.path.project(field)
        }
    }

    fun member(scope: LogicScope, value: LymTerm, type: LymTerm, name: String, span: SourceSpan): RecordPath? {
        direct(type, name, span)?.let {
            observe(name, span, it)
            return RecordPath(value).project(it)
        }
        definition(type, name)?.let { return RecordPath(value, derived = it) }
        // An explicit super always names an immediate anonymous parent.
        if (name == "super") return null
        val search = Search(scope, span, "inherited member '$name'")
        search.members(value, type, name)
        return search.result()
    }

    fun implicitMember(scope: LogicScope, name: String, span: SourceSpan): RecordPath? {
        scope.interfaceReceiver?.let { slot ->
            val receiver = scope.valueAt(slot)
            return member(scope, receiver, kernel.whnf(scope.context, kernel.infer(scope.context, receiver)), name, span)
        }
        val roots = scope.interfaceParents ?: return null
        if (name == "super") return null
        val search = Search(scope, span, "inherited member '$name'")
        for (slot in roots) {
            val value = scope.valueAt(slot)
            val type = kernel.whnf(scope.context, kernel.infer(scope.context, value))
            search.members(value, type, name, checkNotNull(scope.bindings[slot].nameHint))
        }
        return search.result()
    }

    private fun recordOwner(type: LymTerm): LName? {
        val owner = familyApplication(type).first?.name ?: return null
        return owner.takeIf { kernel.environment.lookupInductive(it) is LRecordClass }
    }

    /** A later operand can determine an earlier parameter before it runs.
     * Only use a parent type independent of the still unavailable result. */
    fun inputHint(scope: LogicScope, formal: LymTerm, span: SourceSpan, actual: LymTerm): LymTerm? {
        val owner = recordOwner(formal) ?: return null
        val search = Search(scope.extend(null, actual), span, "parent '$owner'")
        search.views(bound(0), owner, null)
        return search.commonType()?.withoutInnerBinders(1)
    }

    /** The actual argument must agree on both the carrier and the dictionary. */
    fun inferView(scope: LogicScope, formal: LymTerm, span: SourceSpan, value: LymTerm): RecordPath? {
        val owner = recordOwner(formal) ?: return null
        val search = Search(scope, span, "parent '$owner'")
        search.views(value, owner, null)
        if (search.commonType() == null) return null
        return search.result()
    }

    fun view(scope: LogicScope, value: LymTerm, expected: LymTerm?, span: SourceSpan): RecordPath? {
        if (expected == null || expected is LymTerm.Sort || expected is LymTerm.Pi) return null
        val target = kernel.whnf(scope.context, expected)
        val owner = recordOwner(target) ?: return null
        val search = Search(scope, span, "parent '$owner'")
        search.views(value, owner, target)
        return search.result()
    }
}

internal class AmbiguousInheritance(span: SourceSpan, message: String) : LogicDiagnostic(span, message)
