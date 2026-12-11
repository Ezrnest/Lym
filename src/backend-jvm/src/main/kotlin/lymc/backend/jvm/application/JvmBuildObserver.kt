package lymc.backend.jvm.application

enum class JvmBuildPhase {
    JVM_LOWERING, JVM_VERIFICATION, KOTLIN_EMISSION, HOST_COMPILATION, LINKING, OUTPUT
}

/** Allows a caller to measure major JVM build operations at their actual boundaries. */
fun interface JvmBuildObserver {
    /** Return a callback notified when the operation completes or fails. */
    fun started(phase: JvmBuildPhase): (completed: Boolean) -> Unit
}

internal inline fun <T> JvmBuildObserver?.during(phase: JvmBuildPhase, build: () -> T): T {
    val finished = this?.started(phase) ?: return build()
    var completed = false
    try {
        val result = build()
        completed = true
        return result
    } finally {
        finished(completed)
    }
}
