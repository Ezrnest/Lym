package lymc.sir

import java.math.BigInteger
import lymc.core.CoreContext
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.instantiateArguments
import lymc.core.usesOuterBinder
import lymc.signature.preludeName

/** Terms are scoped over the authored telescope. Relational recursion
 * selects one data argument of a monomorphic worker and fixes a closed order. */
sealed interface EffectMeasure {
    fun at(arguments: List<LymTerm>): LymTerm
    fun uses(position: Int, size: Int): Boolean

    /** The closed relations must agree as typed terms, including their domains.
     * The selected slot and evidence are local to each member's telescope. */
    fun sharesOrder(kernel: LymKernel, other: EffectMeasure): Boolean = when (this) {
        is Natural -> other is Natural
        is Relational -> other is Relational && kernel.isDefEq(CoreContext.empty, relation, other.relation)
    }

    data class Natural(val term: LymTerm) : EffectMeasure {
        override fun at(arguments: List<LymTerm>) = term.instantiateArguments(arguments)
        override fun uses(position: Int, size: Int) = term.usesOuterBinder(size - 1 - position)
    }

    data class Relational(val parameter: Int, val relation: LymTerm, val witness: LymTerm) : EffectMeasure {
        override fun at(arguments: List<LymTerm>) = arguments[parameter]
        override fun uses(position: Int, size: Int) = position == parameter
        fun goal(child: LymTerm, parent: LymTerm): LymTerm = LymTerm.App(LymTerm.App(relation, child), parent)
    }
}

/** The declaration order, never the order in which the caller happens to use its handles. */
class EffectRecursionOrder(members: List<LName>) {
    private val width = numeral(members.size)
    private val phases = members.mapIndexed { index, name -> name to members.lastIndex - index }.toMap()

    init {
        require(phases.size == members.size)
    }

    fun relation(caller: LName, callee: LName): Relation =
        if (phases.getValue(callee) < phases.getValue(caller)) Relation.AT_MOST else Relation.SMALLER

    enum class Relation(private val predicate: LName) {
        SMALLER(EffectLoopOperands.less), AT_MOST(preludeName("lym.math.nat.order.natLe"));

        fun goal(child: LymTerm, parent: LymTerm): LymTerm =
            LymTerm.App(LymTerm.App(LymTerm.Const(predicate), child), parent)
    }

    internal fun rank(member: LName, measure: LymTerm): LymTerm =
        apply(phaseRank, measure, width, numeral(phases.getValue(member)))

    /** The kernel checks the closed phase inequality as well as the supplied argument inequality. */
    internal fun rankProof(caller: LName, callee: LName, child: LymTerm, parent: LymTerm, proof: LymTerm): LymTerm {
        val theorem = when (relation(caller, callee)) {
            Relation.SMALLER -> smaller
            Relation.AT_MOST -> later
        }
        return apply(theorem, child, parent, width, numeral(phases.getValue(callee)), numeral(phases.getValue(caller)),
            LymTerm.Const(LName("lym.core.True.intro")), proof)
    }

    companion object {
        val reflexive = LName("lym.math.nat.order.natLeReflexive")
        val weakenStrict = LName("lym.math.nat.order.natLeOfSucc")
        private val phaseRank = preludeName("lym.math.nat.recursion.phaseRank")
        private val smaller = LName("lym.math.nat.recursion.phaseRankOfSmaller")
        private val later = LName("lym.math.nat.recursion.phaseRankOfLater")
        internal val rankReferences = setOf(phaseRank, smaller, later)

        private fun numeral(value: Int): LymTerm = CorePrelude.natLiteral(BigInteger.valueOf(value.toLong()))

        private fun apply(name: LName, vararg arguments: LymTerm): LymTerm =
            arguments.fold(LymTerm.Const(name) as LymTerm, LymTerm::App)
    }
}
