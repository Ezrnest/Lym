package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.firstUniverseParameterOutside
import lymc.signature.CallableSignature
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.NominalAllocationOperand
import lymc.sir.RecordFieldBinding
import lymc.sir.preludeText
import lymc.sir.runtimeRequirementLiteral

/** Issue the decision and failure bindings against the same telescope as the checked work body. */
internal fun checkRuntimeRequirements(
    name: LName,
    signature: CallableSignature,
    domains: List<LymTerm>,
    kernel: LymKernel,
    findDecision: (LName) -> PureCallBinding?,
    findFailure: (LName) -> NominalAllocationOperand?,
    universeParameters: List<Int> = emptyList(),
    findAccessor: (LName) -> RecordFieldBinding? = { null },
    checkDecisionReference: (LName, LymTerm, List<LymTerm>) -> Unit = { _, _, _ -> },
    observationCount: Int = 0,
    prefix: CoreContext = CoreContext.empty,
) {
    if (signature.requirements.none { it.runtime != null }) return
    val parameterCount = signature.explicitParameterCount + observationCount
    if (domains.size != parameterCount + signature.requirements.size) {
        throw CoreKernelException("runtime preconditions of '$name' differ from its checked telescope")
    }
    var scope = domains.take(parameterCount).fold(prefix) { context, type -> context.extend(null, type) }
    for (ordinal in signature.requirements.indices) {
        val requirement = checkNotNull(signature.requirementAt(ordinal, observationCount, domains::get))
        val index = requirement.precedingBinders
        val type = requirement.proposition
        val runtime = requirement.declaration.runtime
        if (runtime != null) {
            fun invalid(message: String): Nothing =
                throw CoreKernelException("runtime precondition ${ordinal + 1} of '$name' $message")
            fun literal(term: LymTerm): LymTerm {
                if (runtimeRequirementLiteral(term, kernel.environment) == null) invalid("has an unsupported runtime literal")
                return term
            }
            fun argument(position: Int): LymTerm {
                if (position !in 0 until index) invalid("refers to an unavailable argument")
                if (position < signature.genericParameterCount || position in signature.ghostParameters) {
                    invalid("refers to an erased argument")
                }
                if (position in signature.explicitParameterCount until parameterCount) invalid("uses an observation as an authored argument")
                return bound(index - 1 - position)
            }
            fun project(root: LymTerm, accessors: List<LName>): LymTerm = accessors.fold(root) { receiver, accessor ->
                kernel.runtimeDecisionProjection(scope, accessor, receiver, findAccessor)?.term
                    ?: invalid("has an invalid decision projection '$accessor'")
            }
            val decision = findDecision(LName(runtime.decision)) ?: invalid("has no checked decision")
            val definition = kernel.environment.lookup(decision.name) ?: invalid("has no decision signature")
            if (decision.signature.genericParameterCount != runtime.decisionStaticArguments.size ||
                decision.signature.requirements.isNotEmpty() ||
                decision.signature.ghostParameters.isNotEmpty() ||
                decision.signature.explicitParameterCount != runtime.decisionStaticArguments.size + runtime.decisionArguments.size ||
                definition.universeParameters.size != runtime.decisionUniverses.size) {
                invalid("has an incompatible decision telescope")
            }
            val head = runtime.decisionHead
            if (head.firstUniverseParameterOutside(universeParameters) != null || runtime.decisionStaticArguments.any {
                    it.maxLooseBVarIndex >= prefix.size + index || it.firstUniverseParameterOutside(universeParameters) != null
                }) invalid("uses a decision instance outside the authored telescope")
            val actuals = runtime.decisionStaticArguments + runtime.decisionArguments.map { operand ->
                when (operand) {
                    is RuntimeDecisionArgument.Parameter -> project(argument(operand.position), operand.projections)
                    is RuntimeDecisionArgument.Observation -> {
                        if (operand.position !in 0 until observationCount) invalid("refers to an unavailable entry observation")
                        val root = bound(index - 1 - signature.explicitParameterCount - operand.position)
                        project(root, operand.projections)
                    }
                    is RuntimeDecisionArgument.Literal -> literal(operand.term)
                }
            }
            checkDecisionReference(head.name, type, actuals)
            val application = actuals.fold(head as LymTerm, LymTerm::App)
            kernel.checkTerm(scope, application, LymTerm.App(LymTerm.Const(decisionFamily), type))

            val allocation = findFailure(LName(runtime.failure.owner)) ?: invalid("has no checked failure constructor")
            if (runtime.failure.arguments.size != allocation.argumentTypes.size) invalid("has the wrong number of failure arguments")
            for ((input, expected) in runtime.failure.arguments.zip(allocation.argumentTypes)) {
                val value = when (input) {
                    is RuntimeRequirementArgument.Parameter -> argument(input.position)
                    is RuntimeRequirementArgument.Literal -> literal(input.term)
                    is RuntimeRequirementArgument.SourceText -> preludeText(input.value)
                }
                kernel.checkTerm(scope, value, expected)
            }
        }
        scope = scope.extend(null, type)
    }
}
