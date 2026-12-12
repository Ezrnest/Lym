package lymc.toolchain

import com.sun.management.ThreadMXBean
import java.io.PrintStream
import java.lang.management.ManagementFactory
import java.util.concurrent.TimeUnit

/** Coarse compilation phase timings, sent independently of the compiler result. */
class CompilationTimings(private val output: PrintStream) {
    private val allocations = (ManagementFactory.getThreadMXBean() as? ThreadMXBean)?.takeIf {
        it.isThreadAllocatedMemorySupported && it.isThreadAllocatedMemoryEnabled
    }

    fun started(phase: String): (Boolean) -> Unit {
        output.println("timing $phase started")
        output.flush()
        val initialBytes = allocations?.currentThreadAllocatedBytes ?: -1L
        val start = System.nanoTime()
        return { completed ->
            val elapsed = TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - start)
            val status = if (completed) "finished" else "failed"
            val bytes = allocations?.currentThreadAllocatedBytes ?: -1L
            val allocation = if (initialBytes >= 0 && bytes >= initialBytes) " threadBytes=${bytes - initialBytes}" else ""
            output.println("timing $phase $status ${elapsed}ms$allocation")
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
