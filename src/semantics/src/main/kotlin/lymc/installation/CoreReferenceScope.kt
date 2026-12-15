package lymc.installation

import java.util.IdentityHashMap
import lymc.core.CoreRecursor
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.termDependencies
import lymc.sir.CallbackGuards

internal data class CheckedParentViewChain(val source: LName, val target: LName, val receiver: LymTerm)

internal data class CheckedNominalReferenceUse(val owners: List<LName>, val operands: List<LymTerm>)

/** References authorized by the proposition and operands of one checked guard. */
internal class CheckedRuntimeGuardReferences(
    val proposition: Set<LName>, val decisionStatic: List<Set<LName>>, val decisionProjections: Map<LymTerm, LName>,
)

/** Recheck generated references at their actual Core use, including on source-free replay. */
internal fun checkScopedCoreReferences(
    kernel: LymKernel, type: LymTerm, value: LymTerm?, decisions: Map<LName, CheckedDecision>,
    visibleAuthority: (LName) -> Boolean, runtimeGuardEliminations: Map<LymTerm, CheckedRuntimeGuardReferences>,
    checkedCallPacketTypes: Set<LymTerm>, parentViewChain: ((LymTerm) -> CheckedParentViewChain?)?,
    eliminators: Map<LName, CoreRecursor>, inheritedBinders: Set<LymTerm> = emptySet(),
    nominalReference: ((LymTerm) -> CheckedNominalReferenceUse?)? = null,
    staticCallApplications: Map<LymTerm, List<LymTerm>> = emptyMap(), check: (LName) -> Unit,
) {
    val family = if (decisions.isEmpty() && runtimeGuardEliminations.isEmpty()) null
        else checkNotNull(kernel.environment.lookupInductive(decisionFamily))
    val recursor = family?.recursor
    val support = family?.let {
        termDependencies(it.recursor.declaration.type, null) + decisionFamily + it.constructors.map { constructor -> constructor.name }
    }.orEmpty()
    val decisionProjections = IdentityHashMap<LymTerm, LName>().apply {
        for (guard in runtimeGuardEliminations.values) putAll(guard.decisionProjections)
    }
    val pending = ArrayDeque<Pair<LymTerm, Boolean>>()
    pending.addLast(type to false)
    value?.let { pending.addLast(it to false) }
    val seen = IdentityHashMap<LymTerm, Unit>()
    val seenWithSupport = IdentityHashMap<LymTerm, Unit>()
    val checkedNames = hashSetOf<LName>()
    fun checkName(name: LName) {
        if (checkedNames.add(name)) check(name)
    }
    while (pending.isNotEmpty()) {
        val (term, allowSupport) = pending.removeLast()
        if ((if (allowSupport) seenWithSupport else seen).put(term, Unit) != null) continue
        if (term in inheritedBinders) {
            val tail = if (term is LymTerm.Pi) term.codomain else (term as LymTerm.Lam).body
            pending.addLast(tail to allowSupport)
            continue
        }
        if (term.maxLooseBVarIndex < 0 && term.maxUniverseParameterId < 0 && term in checkedCallPacketTypes) continue
        val staticOperands = staticCallApplications[term]
        if (staticOperands != null) {
            staticOperands.forEach { pending.addLast(it to allowSupport) }
            continue
        }
        val identity = nominalReference?.invoke(term)
        if (identity != null) {
            identity.owners.forEach(::checkName)
            identity.operands.forEach { pending.addLast(it to allowSupport) }
            continue
        }
        val decisionProjection = decisionProjections[term]
        if (decisionProjection != null) {
            val (head, arguments) = checkNotNull(term.constantApplication())
            check(head.name == decisionProjection)
            arguments.forEach { pending.addLast(it to allowSupport) }
            continue
        }
        val view = parentViewChain?.invoke(term)
        if (view != null) {
            checkName(view.source)
            checkName(view.target)
            pending.addLast(view.receiver to allowSupport)
            continue
        }
        val call = if (recursor != null || eliminators.isNotEmpty()) (term as? LymTerm.App)?.constantApplication() else null
        // The public callable records this exact application of an authorized
        // default, just as a checked decision elimination does. Check every
        // authored operand and the failure type under normal visibility.
        if (call?.first?.name == CallbackGuards.decision && call.second.size == 4) {
            val (proposition, applied, count, failure) = call.second
            val subject = applied.constantApplication()
            val selected = subject?.first?.name?.let(decisions::get)
            if (subject != null && selected?.authorizes(proposition, subject.second, visibleAuthority) == true) {
                checkName(call.first.name)
                for (operand in listOf(proposition, count, failure) + subject.second) pending.addLast(operand to allowSupport)
                continue
            }
        }
        if (recursor != null && call?.first?.name == recursor.recursorName && call.second.size >= recursor.fixedArgumentCount) {
            val arguments = call.second
            val subject = arguments[recursor.targetArgumentOffset].constantApplication()
            val selected = subject?.first?.name?.let(decisions::get)
            val signed = runtimeGuardEliminations[term]
            val default = subject != null && selected?.authorizes(arguments.first(), subject.second, visibleAuthority) == true
            if (signed != null || default) {
                fun checkSignedType(type: LymTerm, names: Set<LName>) {
                    fun checkSignedName(reference: LName) {
                        if (reference !in names && reference !in support) checkName(reference)
                    }
                    if (parentViewChain == null && eliminators.isEmpty() && nominalReference == null) {
                        termDependencies(type, null).forEach(::checkSignedName)
                    } else {
                        checkScopedCoreReferences(kernel, type, null, emptyMap(), visibleAuthority,
                            emptyMap(), emptySet(), parentViewChain, eliminators, nominalReference = nominalReference,
                            check = ::checkSignedName)
                    }
                }
                if (signed != null) checkName(call.first.name)
                for ((index, argument) in arguments.withIndex()) {
                    val generated = index in recursor.motiveArgumentOffset until recursor.indexArgumentOffset
                    when {
                        index == recursor.targetArgumentOffset -> checkNotNull(subject).second.forEachIndexed { slot, actual ->
                            val template = signed?.decisionStatic?.getOrNull(slot)
                            if (template == null) pending.addLast(actual to allowSupport)
                            else checkSignedType(actual, template)
                        }
                        signed != null && index == 0 -> checkSignedType(argument, signed.proposition)
                        signed != null && generated && argument is LymTerm.Lam -> {
                            checkSignedType(argument.domain, signed.proposition)
                            pending.addLast(argument.body to true)
                        }
                        else -> pending.addLast(argument to (allowSupport || generated))
                    }
                }
                continue
            }
        }
        val eliminator = call?.first?.name?.let(eliminators::get)
        if (eliminator != null && call.second.size in (eliminator.caseArgumentOffset + 1)..eliminator.fixedArgumentCount &&
            call.first.levels.size == eliminator.universeParameters.size
        ) {
            pending.addLast(call.first to allowSupport)
            eliminator.forEachEliminationReferenceRoot(call.first, call.second) { pending.addLast(it to allowSupport) }
            continue
        }
        fun checkReference(name: LName) {
            if (!allowSupport || name !in support) checkName(name)
        }
        when (term) {
            is LymTerm.Const -> checkReference(term.name)
            is LymTerm.Proj -> {
                checkReference(term.structureName)
                checkReference(term.structureName.child(term.fieldName))
            }
            else -> Unit
        }
        term.forEachChild { pending.addLast(it to allowSupport) }
    }
}

/** Motive and branch binders inherit the checked eliminator telescope. All authored operands are still visited. */
private fun CoreRecursor.forEachEliminationReferenceRoot(
    head: LymTerm.Const, arguments: List<LymTerm>, visit: (LymTerm) -> Unit,
) {
    val levels = universeParameters.zip(head.levels).toMap()
    val cases = if (traversalRecursors.isEmpty()) constructorCases else inductionCases()
    var telescope = declaration.type
    for ((index, argument) in arguments.withIndex()) {
        val binder = telescope as? LymTerm.Pi
        val case = cases.getOrNull(index - caseArgumentOffset)
        val motive = index in motiveArgumentOffset until caseArgumentOffset
        if ((!motive && case == null) || binder == null || argument !is LymTerm.Lam) {
            visit(argument)
        } else {
            var expected = binder.domain.instantiateLevels(levels).instantiateArguments(arguments.subList(0, index))
            var branch: LymTerm = argument
            // Motives end in a sort. A case may return a function whose
            // own binders must still be checked in the author's scope.
            val fields = case?.let { it.fieldCount + it.recursiveFields.size }
            var position = 0
            while (expected is LymTerm.Pi && branch is LymTerm.Lam && (fields == null || position < fields)) {
                if (branch.domain != expected.domain) visit(branch.domain)
                expected = expected.codomain
                branch = branch.body
                position++
            }
            visit(branch)
        }
        if (binder != null) telescope = binder.codomain
    }
}
