package lymc.core

import kotlinx.collections.immutable.PersistentList
import kotlinx.collections.immutable.persistentListOf

/**
 * One typed local binding in a de Bruijn context.
 *
 * The type is semantic. The optional `nameHint` is retained only for rendering
 * and diagnostics, and is intentionally ignored by data-class equality.
 *
 * @property type binding type at this context position.
 */
data class CoreBinding(
    val type: LymTerm,
) {
    /** Source/debug name ignored by data-class equality and hashing. */
    var nameHint: String? = null
        private set

    constructor(nameHint: String?, type: LymTerm) : this(type) {
        this.nameHint = nameHint?.takeIf { it.isNotEmpty() }
    }
}

/**
 * Persistent local typing context.
 *
 * Internally bindings are stored from oldest to newest so `extend` can append to
 * a `PersistentList` without copying the whole context. Kernel lookup remains
 * de Bruijn-style: index `0` is the most recent binder, index `1` the next outer
 * binder, and so on.
 */
class CoreContext private constructor(
    private val bindings: PersistentList<CoreBinding>,
    internal val parent: CoreContext?,
) {
    val size: Int get() = bindings.size

    fun extend(nameHint: String?, type: LymTerm): CoreContext =
        CoreContext(bindings.add(CoreBinding(nameHint, type)), this)

    fun lookup(index: Int): CoreBinding? {
        if (index < 0 || index >= bindings.size) return null
        return bindings[bindings.lastIndex - index]
    }

    /** Visit each binder from the inside out with its original typing scope.
     * The index is relative to this context, the domain to the supplied prefix. */
    fun forEachBinding(visit: (index: Int, prefix: CoreContext, binding: CoreBinding) -> Unit) {
        var scope = this
        for (index in 0 until size) {
            scope = checkNotNull(scope.parent)
            visit(index, scope, bindings[bindings.lastIndex - index])
        }
    }

    /** A capture can be weakened through the binders added to its actual typing context. */
    fun extends(outer: CoreContext): Boolean {
        var current = this
        while (current.size > outer.size) current = checkNotNull(current.parent)
        return current === outer
    }

    /** Compare actual binder ancestry, including branches with identical binding types. */
    fun sharedPrefixSize(other: CoreContext): Int {
        var left = this
        var right = other
        while (left.size > right.size) left = checkNotNull(left.parent)
        while (right.size > left.size) right = checkNotNull(right.parent)
        while (left !== right) {
            left = checkNotNull(left.parent)
            right = checkNotNull(right.parent)
        }
        return left.size
    }

    override fun equals(other: Any?): Boolean =
        other is CoreContext && bindings == other.bindings

    override fun hashCode(): Int =
        bindings.hashCode()

    override fun toString(): String =
        "CoreContext(size=$size)"

    companion object {
        val empty: CoreContext = CoreContext(persistentListOf(), null)
    }
}
