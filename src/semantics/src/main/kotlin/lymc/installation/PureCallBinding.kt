package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LDeclaration
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.signature.CallPhase
import lymc.signature.CallableSignature
import lymc.signature.proofPlanName
import lymc.signature.proofReferenceName
import lymc.sir.CallableContract
import lymc.sir.EffectCallbackType
import lymc.sir.purePostconditionName

internal sealed interface PureCallBinding {
    val name: LName
    val contract: CallableContract
    val signature: CallableSignature get() = contract.signature
    val parameterTypes: List<LymTerm>
    val returnType: LymTerm
    val nominalOwner: LName?
    val postcondition: LName? get() = contract.ordinaryPostcondition
}

/**
 * Only a theorem equating the result to the view of a particular parameter
 * transfers provenance. A matching ABI or a callable result type cannot do so.
 * The index includes the erased generic prefix.
 */
internal fun PureCallBinding.callbackViewParameter(kernel: LymKernel): Int? {
    var statement = kernel.environment.lookup(postcondition ?: return null)?.type ?: return null
    var scope = CoreContext.empty
    for (type in parameterTypes) {
        statement = (statement as? LymTerm.Pi)?.codomain ?: return null
        scope = scope.extend(null, type)
    }
    val result = statement as? LymTerm.Let ?: return null
    val equality = result.body.constantApplication() ?: return null
    if (equality.first.name != CorePrelude.EQ || equality.second.size != 3) return null
    val view = equality.second.last()
    if (result.body != CorePrelude.eqType(result.type.weaken(1), bound(0), view)) return null
    val local = EffectCallbackType.valueViewLocal(kernel.typeQueries(), scope.extend(null, result.type), view) ?: return null
    return (scope.size - local.index).takeIf { it in parameterTypes.indices && it >= signature.genericParameterCount }
}

/** A checked kernel operation, available to the Prelude's ordinary definitions. */
internal class KernelQuotientCall private constructor(
    private val declaration: LDeclaration,
    override val contract: CallableContract,
    override val parameterTypes: List<LymTerm>,
    override val returnType: LymTerm,
    private val make: Boolean,
) : PureCallBinding {
    override val name: LName get() = declaration.name
    override val nominalOwner: LName? = null

    fun checkedApplication(context: CoreContext, universes: List<CoreLevel>, actuals: List<LymTerm>): CheckedQuotientCall {
        val levels = declaration.universeParameters.zip(universes).toMap()
        val quotient = if (make) {
            returnType.instantiateLevels(levels).instantiateArguments(actuals)
        } else {
            parameterTypes.last().instantiateLevels(levels).instantiateArguments(actuals.dropLast(1))
        }
        return CheckedQuotientCall(name, context, actuals.first(), quotient, if (make) null else actuals[2])
    }

    companion object {
        fun find(kernel: LymKernel, name: LName): KernelQuotientCall? {
            val declaration = kernel.environment.quotientProgramOperation(name) ?: return null
            var type = declaration.type
            val parameters = buildList {
                while (true) {
                    val binder = type as? LymTerm.Pi ?: break
                    add(binder.domain)
                    type = binder.codomain
                }
            }
            val signature = CallableSignature(CallPhase.PROGRAM, 0, parameters.size, emptyList())
            val contract = CallableContract.ordinary(declaration.type, signature, postcondition = null)
            return KernelQuotientCall(declaration, contract, parameters, type, kernel.environment.isQuotientConstructor(declaration))
        }
    }
}

internal fun LymKernel.checkContextParameter(
    name: LName, signature: CallableSignature, index: Int, domain: LymTerm, context: CoreContext,
) {
    if (index in signature.contextParameters && index !in signature.ghostParameters && isErasedRuntimeBinding(context, domain)) {
        throw CoreKernelException("context parameter ${index + 1} of '$name' must be a runtime value")
    }
}

internal fun LymKernel.checkCallableTelescope(
    name: LName, declaredType: LymTerm, signature: CallableSignature,
): Pair<List<LymTerm>, LymTerm> {
    var type = declaredType
    var context = CoreContext.empty
    val tacticReferences = signature.tacticReferenceParameters
    val parameters = buildList {
        fun bind(index: Int) {
            val parameter = type as? LymTerm.Pi
                ?: throw CoreKernelException("callable '$name' has no parameter ${index + 1}")
            checkContextParameter(name, signature, index, parameter.domain, context)
            if (tacticReferences != null && index >= signature.genericParameterCount &&
                isTypeDefEq(context, parameter.domain, LymTerm.Const(proofReferenceName)) != (index in tacticReferences)) {
                throw CoreKernelException("invalid ProofRef parameter ${index + 1} of source tactic '$name'")
            }
            context = context.extend(parameter.nameHint, parameter.domain)
            type = parameter.codomain
            add(parameter.domain)
        }
        repeat(signature.explicitParameterCount, ::bind)
        val (requirements, result) = signature.openRequirements(type, name)
        for (requirement in requirements) {
            if (!isProposition(context, requirement.proposition)) {
                throw CoreKernelException("precondition parameter ${requirement.precedingBinders + 1} of '$name' must be a proposition")
            }
            context = context.extend(requirement.declaration.name, requirement.proposition)
            add(requirement.proposition)
        }
        type = result
    }
    if (tacticReferences != null && !isTypeDefEq(context, type, LymTerm.Const(proofPlanName))) {
        throw CoreKernelException("source tactic '$name' must return lym.proof.plan.ProofPlan")
    }
    return parameters to type
}

/** An installed import supplies a checked signature and a linkage requirement, with no executable body. */
internal class ImportedPureCall private constructor(
    override val name: LName,
    override val contract: CallableContract,
    override val parameterTypes: List<LymTerm>,
    override val nominalOwner: LName?,
    override val returnType: LymTerm,
    val universeParameters: List<Int>,
) : PureCallBinding {
    companion object {
        fun install(
            declaration: LDeclaration, signature: CallableSignature, kernel: LymKernel, nominalOwner: LName?,
            postcondition: LDeclaration?,
        ): ImportedPureCall {
            val (parameters, type) = kernel.checkCallableTelescope(declaration.name, declaration.type, signature)
            if (postcondition != null) {
                if (postcondition.kind != LDeclarationKind.IMPORTED_THEOREM ||
                    postcondition.name != purePostconditionName(declaration.name) ||
                    declaration.universeParameters != postcondition.universeParameters) {
                    throw CoreKernelException("invalid public postcondition of '${declaration.name}'")
                }
                try {
                    checkPurePostconditionType(declaration.name, declaration.universeParameters, parameters, type, postcondition.type)
                } catch (failure: ProgramPostconditionException) {
                    throw CoreKernelException(requireNotNull(failure.message))
                }
            }
            val contract = CallableContract.ordinary(declaration.type, signature, postcondition?.name)
            return ImportedPureCall(declaration.name, contract, java.util.List.copyOf(parameters), nominalOwner, type,
                declaration.universeParameters)
        }
    }
}

/** An imported call's selected signature and actual operands, checked in the caller's Core scope. */
internal class CheckedImportedPureApplication(
    private val target: ImportedPureCall,
    val context: CoreContext,
    operands: List<LymTerm>,
) {
    private val operands = java.util.List.copyOf(operands)

    fun resolvedTypes(levels: List<CoreLevel>): Types = Types(target, operands, target.universeParameters.zip(levels).toMap())

    class Types internal constructor(
        private val target: ImportedPureCall,
        private val operands: List<LymTerm>,
        private val levels: Map<Int, CoreLevel>,
    ) {
        fun parameterType(sourceIndex: Int): LymTerm = target.parameterTypes[sourceIndex].instantiateLevels(levels)
            .instantiateArguments(operands.subList(0, sourceIndex))

        val returnType: LymTerm get() = target.returnType.instantiateLevels(levels).instantiateArguments(operands)
    }
}
