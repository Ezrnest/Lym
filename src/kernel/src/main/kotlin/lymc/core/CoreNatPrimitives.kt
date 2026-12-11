package lymc.core

import java.math.BigInteger

/** The exact checked declarations implementing the natural-number literal rules. */
internal class CoreNatPrimitives private constructor(
    private val family: LInductiveClass,
    private val zero: LConstructor,
    private val successor: LConstructor,
) {
    val familyName: LName get() = family.name
    val zeroName: LName get() = zero.name
    val successorName: LName get() = successor.name
    val recursor: CoreRecursor get() = family.recursor
    val type = LymTerm.Const(familyName)
    val zeroLiteral = CorePrelude.natLiteral(0)
    private val zeroHead = LymTerm.Const(zeroName)
    private val successorHead = LymTerm.Const(successorName)

    fun owns(recursor: CoreRecursor): Boolean = this.recursor === recursor

    // These checks use the immutable registration in the term's environment.
    fun isZero(head: LymTerm.Const): Boolean = head.name == zeroName && head.levels.isEmpty()

    fun isSuccessor(head: LymTerm.Const): Boolean = head.name == successorName && head.levels.isEmpty()

    fun constructorView(literal: CoreLiteral.NatValue): LymTermSpine = when {
        literal.packed == 0 -> LymTermSpine(zeroHead, emptyList())
        literal.packed > 0 -> LymTermSpine(successorHead, listOf(CorePrelude.natLiteral(literal.packed - 1)))
        literal.value.signum() == 0 -> LymTermSpine(zeroHead, emptyList())
        else -> LymTermSpine(successorHead, listOf(CorePrelude.natLiteral(literal.value.subtract(BigInteger.ONE))))
    }

    fun intValueOrNegative(term: LymTerm): Int = when (term) {
        is LymTerm.Literal -> (term.value as? CoreLiteral.NatValue)?.intValueOrNegative() ?: -1
        is LymTerm.Const -> if (isZero(term)) 0 else -1
        else -> -1
    }

    fun immediateValue(term: LymTerm): BigInteger? = when (term) {
        is LymTerm.Literal -> (term.value as? CoreLiteral.NatValue)?.value
        is LymTerm.Const -> if (isZero(term)) BigInteger.ZERO else null
        else -> null
    }

    fun successorArgument(term: LymTerm): LymTerm? {
        val application = term as? LymTerm.App ?: return null
        val head = application.function as? LymTerm.Const ?: return null
        return application.argument.takeIf { isSuccessor(head) }
    }

    /** Collect constructor layers before adding to the compact payload once. */
    fun concreteValue(term: LymTerm, expose: (LymTerm) -> LymTerm): BigInteger? {
        var current = term
        var layers = 0L
        while (true) {
            val value = immediateValue(current)
            if (value != null) return if (layers == 0L) value else value.add(BigInteger.valueOf(layers))
            val predecessor = successorArgument(current)
            if (predecessor != null) {
                current = predecessor
                layers++
            } else {
                val exposed = expose(current)
                if (exposed === current) return null
                current = exposed
            }
        }
    }

    fun overlaps(provisional: Map<LName, LDeclaration>): Boolean =
        familyName in provisional || zeroName in provisional || successorName in provisional || recursor.recursorName in provisional

    fun installedIn(declarations: Map<LName, LDeclaration>, inductives: Map<LName, LInductiveClass>): Boolean =
        inductives[familyName] === family && declarations[familyName] === family.declaration &&
            declarations[zeroName] === zero.declaration && declarations[successorName] === successor.declaration &&
            declarations[recursor.recursorName] === recursor.declaration

    fun sameRegistration(other: CoreNatPrimitives): Boolean =
        family === other.family && zero === other.zero && successor === other.successor

    fun sameRules(other: CoreNatPrimitives): Boolean =
        familyName == other.familyName && zeroName == other.zeroName && successorName == other.successorName

    fun rulesHashCode(): Int = 31 * (31 * familyName.hashCode() + zeroName.hashCode()) + successorName.hashCode()

    companion object {
        const val RULE_ID = "nat.compact.v1"

        fun register(environment: LymEnvironment, family: LInductiveClass, zero: LConstructor, successor: LConstructor): CoreNatPrimitives {
            val registered = CoreNatPrimitives(family, zero, successor)
            val expectedRecursiveField = CoreRecursiveField(0, 0, family.name, emptyList())
            val recursor = registered.recursor
            fun constructorCase(name: LName) = recursor.constructorCaseIndex(name)?.let { recursor.constructorCases[it] }
            val zeroCase = constructorCase(zero.name)
            val nextCase = constructorCase(successor.name)
            fun validCase(case: CoreRecursorCase?, fields: Int) = case?.inductiveName == family.name && case.fieldCount == fields
            val nextType = successor.type as? LymTerm.Pi
            if (!registered.installedIn(environment.declarationsByName, environment.inductivesByName) ||
                family.origin != LDeclarationOrigin.KERNEL_GENERATED || family is LRecordClass ||
                family.type != type(0) || family.universeParameters.isNotEmpty() || family.parameterCount != 0 ||
                family.constructors.size != 2 || zero === successor || family.constructors.none { it === zero } ||
                family.constructors.none { it === successor } || zero.type != registered.type ||
                nextType?.domain != registered.type || nextType.codomain != registered.type ||
                recursor.inductiveName != family.name || recursor.blockInductiveNames != listOf(family.name) ||
                recursor.parameterCount != 0 || recursor.indexCount != 0 || recursor.motivePolicy != CoreRecursorMotivePolicy.LARGE ||
                recursor.motiveLevelParameter == null || recursor.universeParameters != listOf(recursor.motiveLevelParameter) ||
                recursor.constructorCases.size != 2 || !validCase(zeroCase, 0) || !validCase(nextCase, 1) ||
                zeroCase?.recursiveFields.orEmpty().isNotEmpty() || nextCase?.recursiveFields != listOf(expectedRecursiveField)
            ) throw CoreKernelException("invalid checked natural-number bundle for ${family.name}")
            return registered
        }
    }
}
