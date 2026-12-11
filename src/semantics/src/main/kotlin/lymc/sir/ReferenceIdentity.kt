package lymc.sir

import lymc.core.CoreContext
import lymc.core.LName
import lymc.core.LymTerm

/** The two address projections selected from checked reference types. */
class ReferenceIdentity internal constructor(private val leftAddress: LymTerm, private val rightAddress: LymTerm) {
    fun compare(left: LymTerm, right: LymTerm): LymTerm =
        LymTerm.App(LymTerm.App(LymTerm.Const(comparison), LymTerm.App(leftAddress, left)), LymTerm.App(rightAddress, right))

    companion object {
        val comparison = LName("lym.math.nat.compare.natEqual")
    }
}

internal typealias ReferenceIdentityResolver = (CoreContext, LymTerm, LymTerm) -> ReferenceIdentity?
