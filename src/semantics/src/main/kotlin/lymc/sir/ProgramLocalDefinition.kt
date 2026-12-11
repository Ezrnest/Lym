package lymc.sir

import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken

/** The type and initializer of a data local in the context before its binding. */
class ProgramLocalDefinition(private val type: LymTerm, val initializer: LymTerm) {
    /**
     * The bound variable identifies the evaluated slot. Core reduction exposes the
     * checked initializer, weakened under the intervening bindings and this let.
     */
    fun use(index: Int): LymTerm.Let =
        LymTerm.Let(type.weaken(index + 1), bound(index), initializer.weaken(index + 2))
}
