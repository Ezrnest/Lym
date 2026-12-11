package lymc.sir

import lymc.core.LName
import lymc.core.LymTerm
import lymc.signature.CallPhase
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.ParameterField

/**
 * A typed, effect-free entry block with a single normal return.
 * Parameter operands are in declaration order, including type parameters.
 */
class SirFunction(
    val name: LName,
    universeParameters: List<Int>,
    parameterTypes: List<LymTerm>,
    val returnType: LymTerm,
    val returned: SirValue,
    /** The leading binders introduced by the source generic parameter list. */
    genericParameterCount: Int,
    /** A declared success predicate scoped over the parameters and the result binder. */
    val postcondition: LymTerm? = null,
    requirements: List<CallRequirement> = emptyList(),
    contextParameters: List<Int> = emptyList(),
    ghostParameters: List<Int> = emptyList(),
    observedFields: List<ParameterField> = emptyList(),
    isValue: Boolean = false,
) {
    val universeParameters: List<Int> = java.util.List.copyOf(universeParameters)

    /** Each type is scoped over the preceding parameters. The return type sees them all. */
    val parameterTypes: List<LymTerm> = java.util.List.copyOf(parameterTypes)
    val callSignature = CallableSignature(
        CallPhase.PROGRAM, genericParameterCount, this.parameterTypes.size - requirements.size, requirements, contextParameters, ghostParameters,
        observedFields = observedFields,
        isValue = isValue,
    )
    val genericParameterCount: Int get() = callSignature.genericParameterCount
    val contextParameters: List<Int> get() = callSignature.contextParameters
    val ghostParameters: List<Int> get() = callSignature.ghostParameters
}
