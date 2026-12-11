package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.weaken
import lymc.signature.NominalFieldName
import lymc.sir.NominalFieldOperand
import lymc.sir.nominalTypeHead

/** A terminal field whose receiver is an authored argument or the value of a checked prefix. */
internal data class CheckedFieldPath(val receiverSlot: Int, val field: NominalFieldOperand) {
    fun at(
        typeArguments: List<LymTerm>, arguments: List<LymTerm>, levels: Map<Int, CoreLevel>,
    ): NominalFieldOperand {
        val values = typeArguments + arguments
        return field.mapTerms { it.instantiateLevels(levels).instantiateArguments(values) }
    }
}

internal data class CheckedFieldPrefix(val valueSlot: Int, val path: CheckedFieldPath)

/** Resolves paths in one callable's authored telescope. Prefix slots follow authored arguments in dependency order. */
internal class CheckedFieldPaths(
    private val kernel: LymKernel, parameterTypes: List<LymTerm>, typeParameters: List<CoreBinding>,
    private val resolveField: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand,
) {
    val scope: CoreContext = parameterTypes.fold(typeParameters.fold(CoreContext.empty) { context, binder ->
        context.extend(binder.nameHint, binder.type)
    }) { context, type -> context.extend(null, type) }
    private val domains = parameterTypes.mapIndexed { position, type -> type.weaken(parameterTypes.size - position) }
    private val checkedFields = linkedMapOf<Pair<NominalFieldName, LymTerm>, NominalFieldOperand>()
    private val checkedPrefixes = linkedMapOf<Pair<Int, List<NominalFieldName>>, CheckedFieldPrefix>()

    val fields: Map<Pair<NominalFieldName, LymTerm>, NominalFieldOperand> get() = checkedFields
    val prefixes: List<CheckedFieldPrefix> get() = checkedPrefixes.values.toList()

    fun parameterType(position: Int): LymTerm? = domains.getOrNull(position)?.let { kernel.whnf(scope, it) }

    fun resolve(parameter: Int, path: List<NominalFieldName>): CheckedFieldPath {
        var type = domains.getOrNull(parameter)
            ?: throw CoreKernelException("field contract must start at an authored parameter")
        var receiverSlot = parameter
        for ((index, identity) in path.withIndex()) {
            val field = checkedFields.getOrPut(identity to type) {
                if (nominalTypeHead(kernel.whnf(scope, type))?.name != identity.owner) {
                    throw CoreKernelException("field contract names a different owner at '${identity.owner}.${identity.spelling}'")
                }
                resolveField(scope, identity, type)
            }
            if (index == path.lastIndex) return CheckedFieldPath(receiverSlot, field)
            val prefix = checkedPrefixes.getOrPut(parameter to path.subList(0, index + 1)) {
                CheckedFieldPrefix(domains.size + checkedPrefixes.size, CheckedFieldPath(receiverSlot, field))
            }
            receiverSlot = prefix.valueSlot
            type = field.type
        }
        error("empty access path")
    }
}

internal fun NominalFieldOperand.mapTerms(transform: (LymTerm) -> LymTerm): NominalFieldOperand =
    copy(type = transform(type), addressAccessor = transform(addressAccessor), key = transform(key))
