package lymc.installation

import java.math.BigInteger
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm

/** The retained data of an index known at compile time. */
sealed interface RuntimeConstant {
    val type: RuntimeDataType

    data class Natural(val value: BigInteger) : RuntimeConstant {
        override val type get() = RuntimeDataType(CorePrelude.NAT)
    }

    @ConsistentCopyVisibility
    data class Text internal constructor(override val type: RuntimeDataType, val value: String) : RuntimeConstant

    @ConsistentCopyVisibility
    data class Float64 internal constructor(val bits: Long) : RuntimeConstant {
        override val type get() = RuntimeDataType(CorePrelude.FLOAT64)
    }

    class Constructed internal constructor(
        override val type: RuntimeDataType,
        val constructor: LName,
        fields: List<RuntimeConstant>,
    ) : RuntimeConstant {
        val fields: List<RuntimeConstant> = java.util.List.copyOf(fields)
    }
}

internal fun LymTerm.constantApplication(): Pair<LymTerm.Const, List<LymTerm>>? {
    var head = this
    val operands = ArrayList<LymTerm>()
    while (head is LymTerm.App) {
        operands.add(head.argument)
        head = head.function
    }
    return (head as? LymTerm.Const)?.let { it to operands.asReversed() }
}

internal fun LymKernel.runtimeConstant(
    layout: RuntimeValueType,
    term: LymTerm,
    bindings: RuntimeTypeBindings,
): RuntimeConstant? {
    val type = layout as? RuntimeDataType ?: return null
    val (constructor, operands) = when (val literal = (term as? LymTerm.Literal)?.value) {
        is CoreLiteral.NatValue -> return RuntimeConstant.Natural(literal.value).takeIf { it.type == type }
        is CoreLiteral.TextValue -> {
            val family = environment.lookupInductive(type.name) ?: return null
            if (type.record == null || !environment.isRegisteredText(family)) return null
            return RuntimeConstant.Text(type, literal.value)
        }
        is CoreLiteral.IntValue -> {
            if (type != RuntimeDataType(CorePrelude.INT)) return null
            environment.integerConstructorForm(literal)?.constantApplication() ?: return null
        }
        is CoreLiteral.Float64Value -> {
            val family = environment.lookupInductive(type.name) ?: return null
            if (!environment.isRegisteredFloat64(family)) return null
            return RuntimeConstant.Float64(literal.bits).takeIf { it.type == type }
        }
        is CoreLiteral.ScalarValue -> {
            val fixedWidth = preludeFixedWidthKinds[type.name] ?: return null
            val family = environment.lookupInductive(type.name) ?: return null
            if (type.record == null || !environment.isRegisteredFixedWidth(fixedWidth, family)) return null
            environment.fixedWidthConstructorForm(literal)?.constantApplication() ?: return null
        }
        else -> term.constantApplication() ?: return null
    }
    val family = environment.lookupInductive(type.name) ?: return null
    val retained = runtimeConstructorFields(type, constructor.name, bindings) ?: return null
    val firstField = family.parameterCount + if (type.array?.cons == constructor.name) 1 else 0
    val fields = retained.map { field ->
        val operand = operands.getOrNull(firstField + field.sourceIndex) ?: return null
        runtimeConstant(field.type, operand, bindings) ?: return null
    }
    return RuntimeConstant.Constructed(type, constructor.name, fields)
}
