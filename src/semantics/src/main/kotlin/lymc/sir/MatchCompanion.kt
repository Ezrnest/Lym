package lymc.sir

import lymc.core.CoreRecursor
import lymc.core.CoreRecursorCase
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.prop

/** A match selects constructors of its own family, even when the recursor takes the entire block. */
val CoreRecursor.matchCases: List<CoreRecursorCase>
    get() = if (blockInductiveNames.size == 1) constructorCases else constructorCases.filter { it.inductiveName == inductiveName }

/**
 * Ordinary matching never consumes the recursive results of other families.
 * Give them the closed proposition (P : Prop) -> P -> P and its identity proof.
 * Prop fits every permitted motive universe, including a level that can be zero.
 */
object MatchCompanion {
    private val proposition = LymTerm.Pi(null, prop(), LymTerm.Pi(null, bound(0), bound(1)))
    private val identity = LymTerm.Lam(null, prop(), LymTerm.Lam(null, bound(0), bound(0)))

    fun motive(domain: LymTerm): LymTerm = constant(domain, proposition)

    fun branch(domain: LymTerm): LymTerm = constant(domain, identity)

    // Generated motives end in a sort and branches in a motive application. Do
    // not reduce the latter into the Pi binders of the identity proposition.
    private fun constant(domain: LymTerm, body: LymTerm): LymTerm =
        if (domain is LymTerm.Pi) LymTerm.Lam(domain.nameHint, domain.domain, constant(domain.codomain, body)) else body

    /** The kernel has checked the binder types. Check the entire omitted body at the declared arity. */
    fun isMotive(term: LymTerm, indices: Int): Boolean = body(term, indices + 1) == proposition

    fun isBranch(term: LymTerm, layout: CoreRecursorCase): Boolean =
        body(term, layout.fieldCount + layout.recursiveFields.size) == identity

    private fun body(term: LymTerm, arity: Int): LymTerm? {
        var current = term
        repeat(arity) { current = (current as? LymTerm.Lam)?.body ?: return null }
        return current
    }
}
