package lymc.elab

import lymc.core.*
import lymc.frontend.SourceSpan
import lymc.sir.RecordFieldBinding

/** Only the checked result can authorize a decision. A spelling is just an index. */
internal class MemberDecision(
    val member: LName, val receiver: ContextEvidence, val field: RecordFieldBinding?,
    val owner: LymTerm.Const, val parameters: List<LymTerm>, val inputs: List<LymTerm>,
) {
    val function = LymTerm.Const(field?.accessor ?: member, owner.levels)
    val term = (parameters + receiver.term + inputs).fold(function as LymTerm, LymTerm::App)
}

/** Search actual receivers, including their declared parents. In particular two orders
 * on the same carrier need not decide the same relation. */
internal fun selectMemberDecision(
    kernel: CoreTypeQueries, scope: LogicScope, span: SourceSpan, proposition: LymTerm, expected: LymTerm,
    candidates: Map<String, List<LogicNameBinding>>, field: (LName) -> RecordFieldBinding?,
    parents: (LRecordClass) -> List<RecordFieldBinding>,
): MemberDecision? {
    val arguments = familyApplication(proposition).second
    val matches = mutableListOf<MemberDecision>()
    var remaining = MAX_SEARCH_ATTEMPTS
    fun budget(depth: Int) {
        if (depth > MAX_SEARCH_DEPTH || --remaining < 0)
            throw LogicDiagnostic(span, "decision member search exceeded its parent or candidate budget")
    }
    fun inspect(receiver: ContextEvidence, type: LymTerm) {
        val (owner, parameters) = familyApplication(kernel.whnf(scope.context, type))
        if (owner == null) return
        for (binding in candidates[owner.name.value].orEmpty()) {
            budget(0)
            val projection = field(binding.name)
            val function = projection?.accessor ?: binding.name
            val decl = kernel.environment.lookup(function) ?: throw LogicPendingDeclaration(binding.name, span)
            var result = decl.type
            var count = -parameters.size - 1
            while (result is LymTerm.Pi) {
                result = result.codomain
                count++
            }
            if (count !in 0..arguments.size) continue
            val match = MemberDecision(binding.name, receiver, projection, owner, parameters, arguments.takeLast(count))
            try {
                kernel.checkTerm(scope.context, match.term, expected)
                if (matches.none { kernel.isDefEq(scope.context, expected, it.term, match.term) }) matches.add(match)
            } catch (_: CoreKernelException) {
                // A different receiver, index or operand type makes this decision inapplicable.
            }
        }
    }
    val layers = scope.visibleContextBindings().filterNot { scope.isGhostBinding(it.position) }.groupBy { it.depth }
    for (depth in layers.keys.sortedDescending()) {
        val roots = layers.getValue(depth).map { binding ->
            val receiver = ContextEvidence.Local(binding.position, scope.valueAt(binding.position), null)
            receiver to kernel.infer(scope.context, receiver.term)
        }
        for ((receiver, type) in roots) inspect(receiver, type)
        if (matches.isEmpty()) for ((receiver, type) in roots) {
            walkRecordParents<ContextEvidence>(kernel, scope, receiver, type, parents, { it.term },
                { parent, projection, distance -> budget(distance); ContextEvidence.Projected(parent, projection) },
                { parent, actual -> inspect(parent, actual); false })
        }
        if (matches.size > 1) throw LogicDiagnostic(span,
            "ambiguous lexical Decidable from " + matches.joinToString { it.member.value })
        if (matches.isNotEmpty()) return matches.single()
    }
    return null
}
