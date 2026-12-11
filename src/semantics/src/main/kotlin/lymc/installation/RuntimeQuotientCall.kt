package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.sir.SirValue

/** Machine signatures of the checked quotient operations, specialized at the call's actual types. */
sealed interface RuntimeQuotientCall : RuntimeCallTarget {
    val quotientType: RuntimeDataType?

    @ConsistentCopyVisibility
    data class Make internal constructor(
        override val name: LName,
        override val quotientType: RuntimeDataType,
    ) : RuntimeQuotientCall {
        override val runtimeParameters = listOf(RuntimeParameter(2, quotientType.representativeType()))
        override val resultType: RuntimeDataType get() = quotientType
        override val typeBinders = runtimeTypeParametersOf(listOf(quotientType))
    }

    @ConsistentCopyVisibility
    data class Lift internal constructor(
        override val name: LName,
        override val quotientType: RuntimeDataType?,
        val callbackType: RuntimeCallable,
    ) : RuntimeQuotientCall {
        override val runtimeParameters = buildList {
            add(RuntimeParameter(3, callbackType))
            quotientType?.let { add(RuntimeParameter(5, it)) }
        }
        override val resultType: RuntimeValueType get() = callbackType.result
        override val typeBinders = runtimeTypeParametersOf(listOf(callbackType))
    }
}

private fun RuntimeDataType.representativeType(): RuntimeValueType =
    (checkNotNull(variant).constructors.single().fields.single() as RuntimeVariantField.Stored).type

/** Type operands derived from the exact primitive application during source-to-Core correspondence. */
internal class CheckedQuotientCall(
    private val name: LName,
    val context: CoreContext,
    private val carrier: LymTerm,
    private val quotient: LymTerm,
    private val liftResult: LymTerm?,
) {
    fun resolve(
        call: SirValue.Call,
        checker: LymKernel,
        bindings: RuntimeTypeBindings,
        scope: CoreContext,
        typeParameters: Map<Int, Int>,
        specialize: (LymTerm) -> LymTerm = { it },
    ): RuntimeCall {
        fun layout(type: LymTerm): RuntimeValueType? = checker.runtimeType(scope, specialize(type), bindings, typeParameters)
        val quotientType = layout(quotient) as? RuntimeDataType
        fun unsupported(reason: String): Nothing = throw CoreKernelException("call to '$name': $reason")
        val target = if (liftResult == null) {
            RuntimeQuotientCall.Make(name, quotientType ?: unsupported("quotient has no supported runtime layout"))
        } else {
            if (quotientType == null && !checker.isProposition(scope, specialize(carrier))) {
                unsupported("quotient has no supported runtime layout")
            }
            val result = layout(liftResult) ?: unsupported("result has no supported runtime layout")
            RuntimeQuotientCall.Lift(name, quotientType, RuntimeCallable(quotientType?.representativeType(), result))
        }
        return RuntimeCall(target, target.runtimeParameters.map { call.arguments[it.sourceIndex] },
            target.typeBinders.associateWith(::RuntimeTypeParameter))
    }
}
