package lymc.toolchain

import java.io.PrintStream
import java.util.concurrent.TimeUnit

/** Coarse compilation phase timings, sent independently of the compiler result. */
class CompilationTimings(private val output: PrintStream) {
    fun started(phase: String): (Boolean) -> Unit {
        output.println("timing $phase started")
        output.flush()
        val start = System.nanoTime()
        return { completed ->
            val elapsed = TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - start)
            val status = if (completed) "finished" else "failed"
            output.println("timing $phase $status ${elapsed}ms")
            output.flush()
        }
    }
}

inline fun <T> CompilationTimings?.measurePhase(phase: String, work: () -> T): T {
    val finished = this?.started(phase) ?: return work()
    var completed = false
    try {
        val result = work()
        completed = true
        return result
    } finally {
        finished(completed)
    }
}
