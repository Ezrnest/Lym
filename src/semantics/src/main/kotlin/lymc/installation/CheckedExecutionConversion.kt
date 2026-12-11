package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

/** A selected pure implementation, with a checked equality at the original entry's actual argument telescope. */
class CheckedExecutionConversion private constructor(
    val source: LName, val implementation: CheckedExecutable.Pure, val theorem: LName,
) {
    internal companion object {
        fun check(
            kernel: LymKernel, original: CheckedExecutable.Pure, implementation: CheckedExecutable.Pure, theorem: LName,
            erasedProofParameters: Set<Int>,
        ): CheckedExecutionConversion {
            fun reject(reason: String): Nothing =
                throw CoreKernelException("invalid execution conversion for '${original.name}': $reason")

            val witness = kernel.environment.lookup(theorem)
            if (witness?.kind != LDeclarationKind.CHECKED_THEOREM && witness?.kind != LDeclarationKind.IMPORTED_THEOREM) {
                reject("'$theorem' needs a checked theorem declaration")
            }
            val source = original.program.sir
            val target = implementation.program.sir
            if (listOf(source, target).any { it.genericParameterCount != 0 || it.universeParameters.isNotEmpty() } ||
                checkNotNull(witness).universeParameters.isNotEmpty()) {
                reject("the entry and its theorem need closed generic and universe arguments")
            }
            if (erasedProofParameters.any { it !in source.parameterTypes.indices } ||
                source.parameterTypes.size - erasedProofParameters.size != target.parameterTypes.size) {
                reject("the implementation's parameter count differs from the original entry")
            }

            var scope = CoreContext.empty
            var replacementType = kernel.infer(scope, LymTerm.Const(target.name))
            var replacementIndex = 0
            for ((index, domain) in source.parameterTypes.withIndex()) {
                if (index in erasedProofParameters) {
                    if (!kernel.isProposition(scope, domain)) reject("cannot erase data parameter ${index + 1}")
                    replacementType = replacementType.weaken(1)
                } else {
                    val parameter = kernel.whnf(scope, replacementType) as? LymTerm.Pi
                        ?: reject("implementation omits parameter ${index + 1}")
                    if (!kernel.isTypeDefEq(scope, parameter.domain, domain)) {
                        reject("implementation changes the type of parameter ${index + 1}")
                    }
                    if ((index in source.ghostParameters) != (replacementIndex in target.ghostParameters) &&
                        !kernel.isErasedRuntimeBinding(scope, domain)) {
                        reject("implementation changes the runtime phase of parameter ${index + 1}")
                    }
                    replacementType = parameter.codomain
                    replacementIndex++
                }
                scope = scope.extend(null, domain)
            }
            val result = source.returnType
            if (!kernel.isTypeDefEq(scope, replacementType, result)) reject("implementation changes the result type")
            val sort = kernel.whnf(scope, kernel.infer(scope, result)) as? LymTerm.Sort
                ?: reject("entry needs a checked result type")
            val arguments = source.parameterTypes.indices.map { bound(scope.size - 1 - it) }
            val sourceCall = applyConstant(source.name, emptyList(), arguments)
            val targetCall = applyConstant(target.name, emptyList(), arguments.filterIndexed { index, _ -> index !in erasedProofParameters })
            val expected = CorePrelude.eqType(result, sourceCall, targetCall, sort.level)
            val actual = try {
                kernel.whnf(scope, kernel.infer(scope, applyConstant(theorem, emptyList(), arguments)))
            } catch (failure: CoreKernelException) {
                reject("'$theorem' does not accept the original entry's parameters: ${failure.message}")
            }
            val equation = actual.constantApplication()
            if (equation?.first?.name != CorePrelude.EQ || equation.second.drop(1) != listOf(sourceCall, targetCall) ||
                !kernel.isTypeDefEq(scope, actual, expected)) {
                reject("'$theorem' must equate the selected entries applied to their actual parameters")
            }
            return CheckedExecutionConversion(original.name, implementation, theorem)
        }
    }
}
