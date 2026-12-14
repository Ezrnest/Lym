package lymc.sir

import java.math.BigInteger
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymEnvironment
import lymc.core.LymTerm
import lymc.signature.NominalFieldName

/** A source field identity and its ordinary checked computation. */
data class RecordFieldBinding(val family: LName, val projection: LName, val accessor: LName, val isGhost: Boolean = false) {
    companion object {
        internal fun accessorName(projection: LName): LName = projection.child("\$accessor")
    }
}

/** A projection from the actual receiver through a signed ordinary accessor. */
data class RuntimeDecisionProjection(
    val field: RecordFieldBinding,
    val universes: List<CoreLevel>,
    val parameters: List<LymTerm>,
    val term: LymTerm,
    val type: LymTerm,
)

/** Closed literal operands use ordinary SIR values. */
fun runtimeRequirementLiteral(term: LymTerm, environment: LymEnvironment): SirValue? = when (term) {
    is LymTerm.Literal -> when (val value = term.value) {
        is CoreLiteral.NatValue -> SirValue.Natural(value.value)
        is CoreLiteral.TextValue -> SirValue.Text(value.value)
        else -> null
    }
    is LymTerm.Const -> (environment.lookup(term.name)?.type as? LymTerm.Const)
        ?.takeIf { term.levels.isEmpty() && it.levels.isEmpty() }
        ?.let { environment.lookupInductive(it.name) }
        ?.takeIf { family -> family.constructors.any { it.name == term.name } }
        ?.let { SirValue.Constructor(it.name, term.name) }
    else -> null
}

/** A source position for a diagnostic. Core binding identity does not depend on it. */
data class SirSourcePoint(val path: String?, val line: Int, val column: Int) {
    override fun toString(): String = "${path?.let { "$it:" }.orEmpty()}$line:$column"
}

/** A lexical boundary that introduces bindings for its body. */
sealed interface SirScope

/** Source while layout accompanying its checked Core encoding. */
data class SirLoopLayout(val carried: Int, val invariant: Boolean, val guardBindings: Int) {
    init { require(carried >= 0 && guardBindings >= 0) }
}

private val unitConstructor = CorePrelude.UNIT.child("unit")

fun SirValue?.isUnitConstructor(): Boolean = this is SirValue.Constructor &&
    family == CorePrelude.UNIT && name == unitConstructor &&
    universes.isEmpty() && genericArguments.isEmpty() && fields.isEmpty()

/** Pure expressions. Call operands are evaluated in declaration order. */
sealed interface SirValue {
    /** A zero-based binder position in the current lexical telescope. */
    data class Local(val index: Int) : SirValue {
        init { require(index >= 0) }
    }

    /** A use of a static binder in a position that needs data. The binder itself is erased. */
    data class IndexUse(val index: Int, val spelling: String, val point: SirSourcePoint? = null) : SirValue {
        init { require(index >= 0) }
    }

    /** The subject of an enclosing case, numbered from the outermost match. */
    data class MatchedValue(val match: Int) : SirValue {
        init { require(match >= 0) }
    }

    /** A recursive computation on a case field, with its remaining source arguments. */
    class RecursiveCall(val match: Int, val field: Int, arguments: List<SirValue> = emptyList()) : SirValue {
        val arguments: List<SirValue> = java.util.List.copyOf(arguments)

        init { require(match >= 0 && field >= 0) }
    }

    data class Natural(val value: BigInteger) : SirValue {
        val family: LName get() = CorePrelude.NAT

        init { require(value.signum() >= 0) }
    }

    /** A literal sequence of UTF-16 code units in the registered Prelude String type. */
    data class Text(val value: String) : SirValue

    /** A proof operand retained in the logical definition. */
    data class Proof(val term: LymTerm) : SirValue

    /** A type or type family operand retained in the logical definition. */
    data class TypeValue(val term: LymTerm) : SirValue

    /** A value supplied to a source position declared as ghost. */
    data class Ghost(val term: LymTerm) : SirValue

    /** Evaluate the initializer once, then bind its value in the body's lexical telescope. */
    class Let(
        val type: LymTerm, val initializer: SirValue, val body: SirValue, val loop: SirLoopLayout? = null,
    ) : SirValue, SirScope

    class Constructor(
        val family: LName,
        val name: LName,
        universes: List<CoreLevel> = emptyList(),
        genericArguments: List<LymTerm> = emptyList(),
        fields: List<SirValue> = emptyList(),
    ) : SirValue {
        val universes: List<CoreLevel> = java.util.List.copyOf(universes)
        val genericArguments: List<LymTerm> = java.util.List.copyOf(genericArguments)
        val fields: List<SirValue> = java.util.List.copyOf(fields)
    }

    class Projection(
        val field: RecordFieldBinding,
        universes: List<CoreLevel>,
        genericArguments: List<LymTerm>,
        val receiver: SirValue,
    ) : SirValue {
        val universes: List<CoreLevel> = java.util.List.copyOf(universes)
        val genericArguments: List<LymTerm> = java.util.List.copyOf(genericArguments)
    }

    /** Read immutable metadata from this nominal reference. */
    data class StableField(val receiver: SirValue, val field: NominalFieldName) : SirValue

    /** View the same object at a checked ancestor type. */
    data class NominalUpcast(val receiver: SirValue, val sourceType: LymTerm, val targetType: LymTerm) : SirValue

    /** Compare the identities of the two actual source references. */
    data class SameRef(val left: SirValue, val right: SirValue) : SirValue

    class Call(
        val name: LName,
        universes: List<CoreLevel>,
        genericArguments: List<LymTerm>,
        arguments: List<SirValue>,
    ) : SirValue {
        val universes: List<CoreLevel> = java.util.List.copyOf(universes)
        val genericArguments: List<LymTerm> = java.util.List.copyOf(genericArguments)
        val arguments: List<SirValue> = java.util.List.copyOf(arguments)
    }

    /** A saturated generated eliminator. One source call may pass further arguments to its result. */
    class RecursorCall(val name: LName, universes: List<CoreLevel>, arguments: List<SirValue>) : SirValue {
        val universes: List<CoreLevel> = java.util.List.copyOf(universes)
        val arguments: List<SirValue> = java.util.List.copyOf(arguments)
    }

    class Lambda(binders: List<LymTerm>, val body: SirValue) : SirValue, SirScope {
        val binders: List<LymTerm> = java.util.List.copyOf(binders)

        init { require(this.binders.isNotEmpty()) }
    }

    class Apply(val function: SirValue, arguments: List<SirValue>) : SirValue {
        val arguments: List<SirValue> = java.util.List.copyOf(arguments)

        init { require(this.arguments.isNotEmpty()) }
    }

    class Match(
        val family: LName,
        universes: List<CoreLevel>,
        parameters: List<LymTerm>,
        indices: List<LymTerm>,
        val motive: LymTerm,
        val subject: SirValue,
        cases: List<SirCase>,
        /** The function's structural match, whose case functions abstract its other value parameters. */
        val structuralReturn: Boolean = false,
    ) : SirValue {
        val universes: List<CoreLevel> = java.util.List.copyOf(universes)
        val parameters: List<LymTerm> = java.util.List.copyOf(parameters)
        val indices: List<LymTerm> = java.util.List.copyOf(indices)
        val cases: List<SirCase> = java.util.List.copyOf(cases)
    }
}

/** The case's telescope follows the checked recursor, including its induction hypotheses. */
class SirCase(val constructor: LName, binders: List<LymTerm>, val body: SirValue) : SirScope {
    val binders: List<LymTerm> = java.util.List.copyOf(binders)
}
