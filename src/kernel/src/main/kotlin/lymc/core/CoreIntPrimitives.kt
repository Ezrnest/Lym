package lymc.core

import java.math.BigInteger

/** The checked signed-natural view of an arbitrary-precision integer. */
internal class CoreIntPrimitives private constructor(
    private val family: LInductiveClass,
    private val nonNegative: LConstructor,
    private val negativeSuccessor: LConstructor,
    private val naturals: CoreNatPrimitives,
) {
    val type = LymTerm.Const(family.name)
    private val nonNegativeHead = LymTerm.Const(nonNegative.name)
    private val negativeHead = LymTerm.Const(negativeSuccessor.name)
    private val bundleNames = setOf(family.name, nonNegative.name, negativeSuccessor.name, family.recursor.recursorName)

    fun owns(recursor: CoreRecursor): Boolean = recursor === family.recursor

    fun constructor(negative: Boolean): LymTerm.Const = if (negative) negativeHead else nonNegativeHead

    fun constructorView(literal: CoreLiteral.IntValue): LymTermSpine {
        val value = literal.value
        val negative = value.signum() < 0
        val magnitude = if (negative) value.negate().subtract(BigInteger.ONE) else value
        return LymTermSpine(constructor(negative), listOf(CorePrelude.natLiteral(magnitude)))
    }

    fun literalFromConstructor(head: LymTerm.Const, field: LymTerm, exposeNat: (LymTerm) -> LymTerm): LymTerm.Literal? {
        if (head.levels.isNotEmpty() || head.name != nonNegative.name && head.name != negativeSuccessor.name) return null
        val magnitude = naturals.concreteValue(field, exposeNat) ?: return null
        val value = if (head.name == nonNegative.name) magnitude else magnitude.negate().subtract(BigInteger.ONE)
        return integer(value)
    }

    private fun integer(value: BigInteger): LymTerm.Literal = LymTerm.Literal(CoreLiteral.IntValue(value))

    fun overlaps(provisional: Map<LName, LDeclaration>): Boolean = bundleNames.any(provisional::containsKey)

    fun installedIn(declarations: Map<LName, LDeclaration>, inductives: Map<LName, LInductiveClass>): Boolean =
        inductives[family.name] === family && declarations[family.name] === family.declaration &&
            declarations[nonNegative.name] === nonNegative.declaration &&
            declarations[negativeSuccessor.name] === negativeSuccessor.declaration &&
            declarations[family.recursor.recursorName] === family.recursor.declaration

    fun sameRegistration(other: CoreIntPrimitives): Boolean = family === other.family && nonNegative === other.nonNegative &&
        negativeSuccessor === other.negativeSuccessor && naturals.sameRegistration(other.naturals)

    fun sameRules(other: CoreIntPrimitives): Boolean = family.name == other.family.name && nonNegative.name == other.nonNegative.name &&
        negativeSuccessor.name == other.negativeSuccessor.name &&
        naturals.sameRules(other.naturals)

    fun rulesHashCode(): Int = 31 * bundleNames.hashCode() + naturals.rulesHashCode()

    companion object {
        const val RULE_ID = "int.compact.v1"

        fun checkedEnvironment(
            kernel: LymKernel, family: LInductiveClass, nonNegative: LConstructor, negativeSuccessor: LConstructor,
        ): LymEnvironment = kernel.environment.withIntPrimitives(
            register(kernel.environment, family, nonNegative, negativeSuccessor),
        )

        private fun register(
            environment: LymEnvironment, family: LInductiveClass, nonNegative: LConstructor, negativeSuccessor: LConstructor,
        ): CoreIntPrimitives {
            val naturals = environment.natPrimitives ?: throw CoreKernelException("integer view requires a registered natural-number family")
            val registration = CoreIntPrimitives(family, nonNegative, negativeSuccessor, naturals)
            fun validConstructor(constructor: LConstructor): Boolean {
                if (family.constructors.none { it === constructor }) return false
                val type = constructor.type as? LymTerm.Pi ?: return false
                val caseIndex = family.recursor.constructorCaseIndex(constructor.name) ?: return false
                val case = family.recursor.constructorCases[caseIndex]
                return type.domain == naturals.type && type.codomain == registration.type &&
                    case.inductiveName == family.name && case.fieldCount == 1 && case.recursiveFields.isEmpty()
            }
            val recursor = family.recursor
            if (!registration.installedIn(environment.declarationsByName, environment.inductivesByName) || family is LRecordClass ||
                family.origin != LDeclarationOrigin.KERNEL_GENERATED || family.name != CorePrelude.INT ||
                family.type != type(0) || family.universeParameters.isNotEmpty() || family.parameterCount != 0 ||
                family.constructors.size != 2 || nonNegative === negativeSuccessor ||
                !validConstructor(nonNegative) || !validConstructor(negativeSuccessor) ||
                recursor.inductiveName != family.name || recursor.blockInductiveNames != listOf(family.name) ||
                recursor.parameterCount != 0 || recursor.indexCount != 0 || recursor.motivePolicy != CoreRecursorMotivePolicy.LARGE ||
                recursor.motiveLevelParameter == null || recursor.universeParameters != listOf(recursor.motiveLevelParameter) ||
                recursor.constructorCases.size != 2
            ) throw CoreKernelException("invalid checked integer bundle for ${family.name}")
            return registration
        }
    }
}
