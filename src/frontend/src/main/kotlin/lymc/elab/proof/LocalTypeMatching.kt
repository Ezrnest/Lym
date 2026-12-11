package lymc.elab.proof

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreTypeQueries
import lymc.core.LymTerm

/** An actual visible binding and its checked type in the selected goal's context. */
internal data class LocalTypeCandidate(val evidence: LymTerm, val type: LymTerm)

internal data class LocalTypeMatch(val evidence: LymTerm, val inferredArguments: List<LymTerm>)

/** Read the selected goal without creating proof obligations or changing its evidence. */
internal class LocalTypeMatcher(
    private val queries: CoreTypeQueries,
    private val context: CoreContext,
    private val evidence: List<LocalTypeCandidate>,
    private val charge: () -> Unit,
) {
    fun exact(type: LymTerm): List<LocalTypeMatch> = evidence.mapNotNull { local ->
        charge()
        if (local.type == type || queries.isTypeDefEq(context, local.type, type)) {
            LocalTypeMatch(local.evidence, emptyList())
        } else null
    }

    fun family(template: LymTerm, explicit: List<LymTerm>, checkedType: LymTerm? = null): List<LocalTypeMatch> {
        charge()
        val applied = explicit.fold(template) { function, argument ->
            charge()
            LymTerm.App(function, argument)
        }
        val type = try {
            if (explicit.isEmpty() && checkedType != null) checkedType else queries.infer(context, applied)
        } catch (error: CoreKernelException) {
            if (error.missingDeclaration != null) throw error
            return emptyList()
        }
        val matcher = RuleApplicationMatcher(queries, context, charge)
        val family = matcher.openFamily(applied, type) ?: return emptyList()
        val pattern = listOf(family)
        return evidence.mapNotNull { local ->
            charge()
            val arguments = matcher.matches(pattern, local.type, full = true).firstNotNullOfOrNull { application ->
                application.checkedArguments(queries, context, local.type, charge)
            }
            arguments?.let { LocalTypeMatch(local.evidence, it) }
        }
    }
}
