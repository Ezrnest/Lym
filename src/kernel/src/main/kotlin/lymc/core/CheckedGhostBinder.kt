package lymc.core

/** Persistent checked-source stage information carried alongside core binder types. */
internal object CheckedGhostBinder {
    private const val prefix = "\$ghost\$"

    fun mark(name: String): String = prefix + name

    fun isMarked(name: String?): Boolean = name?.startsWith(prefix) == true

    fun displayName(name: String?): String? = name?.removePrefix(prefix)
}
