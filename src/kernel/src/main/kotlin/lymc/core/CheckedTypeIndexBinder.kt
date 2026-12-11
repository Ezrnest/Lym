package lymc.core

/** Preserves a source type index when elaboration gives it a local function binder. */
internal object CheckedTypeIndexBinder {
    private const val prefix = "\$typeIndex\$"

    fun mark(owner: String, name: String): String = "$prefix$owner\$$name"

    fun key(name: String?): String? = name?.takeIf { it.startsWith(prefix) }

    fun displayName(key: String): String = key.substringAfterLast('\$')
}
