package lymc.core

/** Source metadata on an evaluated binding. Conversion and typing ignore it. */
data class CoreBindingOrigin(
    val path: String?,
    val start: CoreSourcePosition,
    val end: CoreSourcePosition,
    val fallback: Boolean,
)

data class CoreSourcePosition(val offset: Int, val line: Int, val column: Int)
