package lymc.signature

import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.normalize
import lymc.core.substituteParams
import lymc.core.weaken

/** Source field identity. Installation recovers physical operands from the checked class. */
data class NominalFieldName(val owner: LName, val spelling: String)

/** A field of a specific authored value parameter. */
data class ParameterField(val parameter: Int, val field: NominalFieldName)

enum class CallPhase { LOGIC_ONLY, PROGRAM, EFFECTFUL }

/** A source precondition. Its proposition is the corresponding trailing Core parameter type. */
data class CallRequirement(val name: String?, val isStatic: Boolean, val runtime: RuntimeRequirement? = null) {
    init {
        require(!isStatic || runtime == null) { "a static precondition cannot have a runtime binding" }
    }
}

/** A precondition proposition sees exactly the authored arguments and prior preconditions. */
data class ScopedCallRequirement(val declaration: CallRequirement, val proposition: LymTerm, val precedingBinders: Int)

/** The declaration's executable decision and failure construction for a runtime precondition. */
data class RuntimeRequirement(
    val decision: String,
    val decisionArguments: List<RuntimeDecisionArgument>,
    val failure: RuntimeRequirementFailure,
    val decisionUniverses: List<CoreLevel> = emptyList(),
    /** Erased arguments in the full authored prefix before the current precondition. */
    val decisionStaticArguments: List<LymTerm> = emptyList(),
) {
    val decisionHead: LymTerm.Const get() = LymTerm.Const(LName(decision), decisionUniverses)

    fun staticArgumentsAt(arguments: List<LymTerm>, scopeExtension: Int = 0): List<LymTerm> =
        decisionStaticArguments.map { it.weaken(scopeExtension, arguments.size).instantiateArguments(arguments) }

    fun atUniverses(substitution: Map<Int, CoreLevel>): RuntimeRequirement =
        if (substitution.isEmpty() || decisionUniverses.isEmpty() && decisionStaticArguments.isEmpty()) this else copy(
            decisionUniverses = decisionUniverses.map { it.substituteParams(substitution).normalize() },
            decisionStaticArguments = decisionStaticArguments.map { it.instantiateLevels(substitution) },
        )
}

/** An operand of the signed executable decision. */
sealed interface RuntimeDecisionArgument {
    /** A source telescope slot followed by checked record accessors, in evaluation order. */
    data class Parameter(val position: Int, val projections: List<LName> = emptyList()) : RuntimeDecisionArgument

    /** A slot in the entry observations, followed by checked record accessors. */
    data class Observation(val position: Int, val projections: List<LName> = emptyList()) : RuntimeDecisionArgument

    /** A closed runtime literal in its canonical Core representation. */
    data class Literal(val term: LymTerm) : RuntimeDecisionArgument
}

data class RuntimeRequirementFailure(val owner: String, val arguments: List<RuntimeRequirementArgument>)

sealed interface RuntimeRequirementArgument {
    data class Parameter(val position: Int) : RuntimeRequirementArgument
    data class Literal(val term: LymTerm) : RuntimeRequirementArgument
    /** Authored text constructed by the ordinary Prelude declarations without compact text literals. */
    data class SourceText(val value: String) : RuntimeRequirementArgument
}

internal fun RuntimeRequirement.frozen(): RuntimeRequirement = copy(
    decisionArguments = java.util.List.copyOf(decisionArguments.map { argument ->
        when (argument) {
            is RuntimeDecisionArgument.Parameter -> argument.copy(projections = java.util.List.copyOf(argument.projections))
            is RuntimeDecisionArgument.Observation -> argument.copy(projections = java.util.List.copyOf(argument.projections))
            is RuntimeDecisionArgument.Literal -> argument
        }
    }),
    failure = failure.copy(arguments = java.util.List.copyOf(failure.arguments)),
    decisionUniverses = java.util.List.copyOf(decisionUniverses),
    decisionStaticArguments = java.util.List.copyOf(decisionStaticArguments),
)

/** Source calling convention for a checked Core telescope, which owns the parameter and result types. */
class CallableSignature(
    val phase: CallPhase,
    val genericParameterCount: Int,
    val explicitParameterCount: Int,
    requirements: List<CallRequirement>,
    contextParameters: List<Int> = emptyList(),
    ghostParameters: List<Int> = emptyList(),
    tacticReferenceParameters: List<Int>? = null,
    observedFields: List<ParameterField> = emptyList(),
    val isValue: Boolean = false,
) {
    /** Trailing erased value slots in an ordinary callable, obtained from the caller's current heap. */
    val observedFields: List<ParameterField> = java.util.List.copyOf(observedFields)
    val authoredParameterCount: Int get() = explicitParameterCount - observedFields.size
    /** Zero-based slots in the complete explicit Core telescope. */
    val contextParameters: List<Int> = java.util.List.copyOf(contextParameters)
    /** Ghost context parameters are both lexically supplied and erased. */
    val ghostParameters: List<Int> = java.util.List.copyOf(ghostParameters)
    /** Presence identifies a source tactic. The ordered slots take scoped references from the proof caller. */
    val tacticReferenceParameters: List<Int>? = tacticReferenceParameters?.let { java.util.List.copyOf(it) }
    val requirements: List<CallRequirement> = java.util.List.copyOf(requirements.map { requirement ->
        val runtime = requirement.runtime ?: return@map requirement
        requirement.copy(runtime = runtime.frozen())
    })

    init {
        require(genericParameterCount in 0..explicitParameterCount)
        if (this.observedFields.isNotEmpty()) {
            require(phase == CallPhase.PROGRAM && requirements.isNotEmpty() && this.observedFields.distinct() == this.observedFields)
            require(this.observedFields.all { it.parameter in 0 until authoredParameterCount - genericParameterCount })
            require((authoredParameterCount until explicitParameterCount).all { it in this.ghostParameters })
        }
        require(!isValue || phase == CallPhase.PROGRAM && genericParameterCount == explicitParameterCount &&
            this.requirements.isEmpty()) { "a program value has no ordinary arguments or preconditions" }
        require(this.contextParameters.all { it in genericParameterCount until explicitParameterCount } &&
            this.contextParameters.zipWithNext().all { (earlier, later) -> earlier < later }) { "invalid context parameter slots" }
        require(this.ghostParameters.all { it in genericParameterCount until explicitParameterCount } &&
            this.ghostParameters.zipWithNext().all { (earlier, later) -> earlier < later }) { "invalid ghost parameter slots" }
        val names = this.requirements.mapNotNull { it.name }
        require(names.size == names.toSet().size) { "duplicate precondition name" }
        require(phase != CallPhase.LOGIC_ONLY || this.requirements.all { it.isStatic })
        this.tacticReferenceParameters?.let { references ->
            require(phase == CallPhase.LOGIC_ONLY &&
                references.all { it in genericParameterCount until explicitParameterCount && it !in this.contextParameters } &&
                references.zipWithNext().all { (earlier, later) -> earlier < later }) { "invalid source tactic parameters" }
        }
    }

    internal fun requirementAt(index: Int, observationCount: Int = 0, domainAt: (Int) -> LymTerm): ScopedCallRequirement? {
        val declaration = requirements.getOrNull(index) ?: return null
        val position = explicitParameterCount + observationCount + index
        return ScopedCallRequirement(declaration, domainAt(position), position)
    }

    /** Open the trailing ordered proof binders once the explicit arguments have been opened. */
    internal fun openRequirements(afterArguments: LymTerm, name: LName, observationCount: Int = 0): Pair<List<ScopedCallRequirement>, LymTerm> {
        var remainder = afterArguments
        val scoped = requirements.indices.map { index ->
            val binder = remainder as? LymTerm.Pi
                ?: throw CoreKernelException("callable '$name' has an incomplete precondition telescope")
            remainder = binder.codomain
            checkNotNull(requirementAt(index, observationCount) { binder.domain })
        }
        return scoped to remainder
    }
}
