package lymc.core

import kotlinx.collections.immutable.PersistentSet
import kotlinx.collections.immutable.persistentHashSetOf

/** Definitions on one reduction path. Equal guards share memoized subterms across branches. */
internal class UnfoldingGuard private constructor(
    private val names: PersistentSet<LName>, private val hash: Int,
) {
    operator fun contains(name: LName): Boolean = name in names

    fun enter(name: LName): UnfoldingGuard {
        val next = names.add(name)
        if (next.size == names.size) throw CoreKernelException("cyclic transparent definition while unfolding $name")
        return UnfoldingGuard(next, hash + name.hashCode())
    }

    override fun hashCode(): Int = hash
    override fun equals(other: Any?): Boolean =
        this === other || other is UnfoldingGuard && hash == other.hash && names == other.names

    companion object {
        val empty = UnfoldingGuard(persistentHashSetOf(), 0)
    }
}
