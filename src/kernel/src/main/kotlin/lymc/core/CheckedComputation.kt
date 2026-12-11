package lymc.core

class CheckedComputationReturn internal constructor(
    val normal: LymTerm, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: ((LymKernel) -> LymKernel)? = null, entryArgument: Int? = null,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument)

/** Its completed execution also witnesses a reachable exit from the stated cursor. */
class CheckedEntryTermination internal constructor(
    val completion: CheckedComputationReturn, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = 3)

/** Every reachable cursor has the resources required by its current instruction. */
class CheckedEntryEnabledPrefixes internal constructor(
    val witness: CheckedExecutionDerivation, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = 3)

/** Safe partial correctness at the actual entry, for every exit postcondition. */
class CheckedGuardedCallCycle internal constructor(
    val witness: CheckedExecutionPrefix, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = 3)

/** Every reachable cursor has a real successor on this entry's machine. */
class CheckedEntryAdvancingPrefixes internal constructor(
    val witness: CheckedExecutionPrefix, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel, val nontermination: CheckedEntryNontermination,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = 3)

/** All reached cursors obey the supplied permission and all completed outcomes obey the postcondition. */
class CheckedEntryWlp internal constructor(
    val witness: CheckedEntryAdvancingPrefixes, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = 3)

/** Termination is impossible for this exact linked entry and initial state. */
class CheckedEntryNontermination internal constructor(
    proposition: LymTerm, proof: LymTerm, checked: CheckSuccess, withTheory: (LymKernel) -> LymKernel,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = 3)

class CheckedExecutionPrefix internal constructor(
    val steps: Int, val cursor: LymTerm, proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel, entryArgument: Int,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument)

internal class CheckedExecutionFact(proposition: LymTerm, proof: LymTerm, checked: CheckSuccess,
    withTheory: (LymKernel) -> LymKernel,
) : CheckedExecutionDerivation(proposition, proof, checked, withTheory, entryArgument = null)

sealed class CheckedExecutionDerivation(
    val proposition: LymTerm, val proof: LymTerm, val checked: CheckSuccess,
    private val withTheory: ((LymKernel) -> LymKernel)?, private val entryArgument: Int?,
) {
    // The issuing environment and proof are immutable. Each verifier still fingerprints its
    // own reachable declarations, including private bodies and active native rules.
    private val sourceFingerprint by lazy {
        CoreDefinitionFingerprint.computation(checked.environment, listOf(proposition, proof))
    }

    /** Replay the native derivation after restoring its declarations into an independent kernel. */
    fun replay(verifier: LymKernel): CheckSuccess = replay(verifier, proposition)

    fun replay(verifier: LymKernel, expected: LymTerm): CheckSuccess {
        val checker = restoreTheory(verifier)
        return replayIn(checker, expected)
    }

    internal fun restoreTheory(verifier: LymKernel): LymKernel = withTheory?.invoke(verifier) ?: verifier

    internal fun verifyLink(checker: LymKernel) {
        if (checked.environment === checker.environment) return
        val original = sourceFingerprint
        if (original == null || original != CoreDefinitionFingerprint.computation(checker.environment, listOf(proposition, proof))) {
            throw CoreKernelException("computation proof belongs to a different declaration environment")
        }
    }

    internal fun replayIn(checker: LymKernel, expected: LymTerm): CheckSuccess {
        verifyLink(checker)
        if (entryArgument != null && proposition !== expected) {
            // Conversion can forget a source name or an unused argument when two programs reduce to the same body.
            val issuedClaim = proposition.telescope()
            val requestedClaim = expected.telescope()
            if (issuedClaim.parameters.size != requestedClaim.parameters.size) {
                throw CoreKernelException("execution certificate has a different input telescope")
            }
            var scope = CoreContext.empty
            for ((issued, requested) in issuedClaim.parameters.zip(requestedClaim.parameters)) {
                if (!checker.isDefEq(scope, issued.type, requested.type)) {
                    throw CoreKernelException("execution certificate has a different input telescope")
                }
                scope = scope.extend(issued.nameHint, issued.type)
            }
            val issued = issuedClaim.result.applicationSpine()
            val requested = requestedClaim.result.applicationSpine()
            val call = issued.arguments[entryArgument].applicationSpine()
            val other = requested.arguments.getOrNull(entryArgument)?.applicationSpine()
            if (issued.head != requested.head || other == null || call.head != other.head || call.arguments.size != other.arguments.size ||
                call.arguments.indices.any { !checker.isDefEq(scope, call.arguments[it], other.arguments[it]) }) {
                throw CoreKernelException("execution certificate names a different source application")
            }
        }
        return checker.checkTerm(CoreContext.empty, proof, expected)
    }
}

/** An applied pure source entry is the computation returning this exact checked application. */
internal class CheckedComputationApplication private constructor(
    private val kernel: LymKernel, val term: LymTerm, val resultType: LymTerm,
) {
    fun certify(candidate: LymTerm): CheckedComputationReturn {
        val context = CoreContext.empty
        val sort = kernel.whnf(context, kernel.infer(context, resultType)) as? LymTerm.Sort
            ?: throw CoreKernelException("computation result must be a type")
        // Cache the checked normal form before comparing deep results. The second
        // normalization type-checks the submitted candidate and retains its value.
        kernel.normalize(context, resultType, term)
        val normal = kernel.normalize(context, resultType, candidate)
        val proposition = CorePrelude.eqType(resultType, term, normal, sort.level)
        val proof = CorePrelude.eqRefl(resultType, term, sort.level)
        return CheckedComputationReturn(normal, proposition, proof, kernel.checkTerm(context, proof, proposition))
    }

    companion object {
        fun lift(kernel: LymKernel, declaration: LymTerm.Const, arguments: List<LymTerm>): CheckedComputationApplication =
            lift(kernel, declaration.apps(arguments))

        fun lift(kernel: LymKernel, application: LymTerm): CheckedComputationApplication {
            if (application.applicationSpine().head !is LymTerm.Const) throw CoreKernelException("expected a checked code reference")
            return CheckedComputationApplication(kernel, application, kernel.infer(CoreContext.empty, application))
        }
    }
}
