package lymc.installation

import lymc.core.LName
import lymc.sir.SirValue

/** Ordinary worker for a checked recursion whose next index supplies all of the retained data. */
@ConsistentCopyVisibility
data class RuntimeIndexedRecursor internal constructor(
    override val name: LName,
    val indexType: RuntimeValueType,
    override val resultType: RuntimeValueType,
) : RuntimeCallTarget {
    // Applying only the index leaves a closure waiting for the logically required edge.
    val callbackType = RuntimeCallable(indexType, RuntimeCallable(null, resultType))
    val branchType = RuntimeCallable(indexType, RuntimeCallable(callbackType, resultType))
    override val runtimeParameters = listOf(RuntimeParameter(0, indexType), RuntimeParameter(1, branchType))
    override val typeBinders = runtimeTypeParametersOf(listOf(indexType, resultType))
}

class RuntimeIndexedRecursion internal constructor(
    val worker: RuntimeIndexedRecursor,
    val index: SirValue,
    val branch: SirValue.Lambda,
    val branchScope: RuntimeValueScope,
)
