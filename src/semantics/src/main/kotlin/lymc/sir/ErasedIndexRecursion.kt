package lymc.sir

import lymc.core.CoreRecursor
import lymc.core.CoreRecursorMotivePolicy
import lymc.core.LymEnvironment
import lymc.core.LymTerm
import lymc.core.bound

/** Constructor field offsets for a singleton whose ordinary field is supplied by its index. */
@ConsistentCopyVisibility
data class ErasedIndexRecursion internal constructor(val indexField: Int, val recursiveField: Int)

/** Recognize the installed declaration independently of the source name or calling convention. */
fun CoreRecursor.erasedIndexRecursion(environment: LymEnvironment): ErasedIndexRecursion? {
    if (motivePolicy != CoreRecursorMotivePolicy.LARGE || blockInductiveNames != listOf(inductiveName) || indexCount != 1) return null
    val family = environment.lookupInductive(inductiveName) ?: return null
    if (family.recursor !== this) return null
    val constructor = family.constructors.singleOrNull() ?: return null
    val case = constructorCases.singleOrNull() ?: return null
    if (case.constructorName != constructor.name || case.inductiveName != family.name || case.fieldCount != 2) return null
    val recursive = case.recursiveFields.singleOrNull() ?: return null
    if (recursive.inductiveName != family.name || recursive.fieldOffset !in 0 until case.fieldCount ||
        recursive.constructorPrefixSize != parameterCount + recursive.fieldOffset || recursive.higherOrderBinders.size != 2 ||
        recursive.indexTerms != listOf(bound(1))) return null

    val arity = parameterCount + case.fieldCount
    var result = constructor.type
    repeat(arity) { result = (result as? LymTerm.Pi)?.codomain ?: return null }
    val indexedFamily = result as? LymTerm.App ?: return null
    val index = indexedFamily.argument as? LymTerm.BVar ?: return null
    var appliedFamily = indexedFamily.function
    for (parameter in parameterCount - 1 downTo 0) {
        val application = appliedFamily as? LymTerm.App ?: return null
        if (application.argument != bound(arity - 1 - parameter)) return null
        appliedFamily = application.function
    }
    if (appliedFamily != LymTerm.Const(family.name, family.levelArguments)) return null
    val indexField = case.fieldCount - 1 - index.index
    if (indexField !in 0 until recursive.fieldOffset) return null
    return ErasedIndexRecursion(indexField, recursive.fieldOffset)
}
