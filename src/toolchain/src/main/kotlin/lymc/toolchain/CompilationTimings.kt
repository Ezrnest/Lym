package lymc.toolchain

import com.sun.management.OperatingSystemMXBean
import com.sun.management.ThreadMXBean
import java.io.PrintStream
import java.lang.management.ManagementFactory
import java.util.concurrent.TimeUnit

/** Coarse compilation phase timings, sent independently of the compiler result. */
class CompilationTimings(private val output: PrintStream) {
    private val threads = ManagementFactory.getThreadMXBean()
    private val allocations = (threads as? ThreadMXBean)?.takeIf {
        it.isThreadAllocatedMemorySupported && it.isThreadAllocatedMemoryEnabled
    }
    private val cpu = threads.takeIf { it.isCurrentThreadCpuTimeSupported && it.isThreadCpuTimeEnabled }
    private val process = ManagementFactory.getOperatingSystemMXBean() as? OperatingSystemMXBean

    fun started(phase: String): (Boolean) -> Unit {
        output.println("timing $phase started")
        output.flush()
        val initialBytes = allocations?.currentThreadAllocatedBytes ?: -1L
        val initialCpu = cpu?.currentThreadCpuTime ?: -1L
        val initialProcess = process?.processCpuTime ?: -1L
        val start = System.nanoTime()
        return { completed ->
            val elapsed = TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - start)
            val processTime = process?.processCpuTime ?: -1L
            val threadTime = cpu?.currentThreadCpuTime ?: -1L
            val bytes = allocations?.currentThreadAllocatedBytes ?: -1L
            val status = if (completed) "finished" else "failed"
            output.println(buildString {
                append("timing $phase $status ${elapsed}ms")
                if (initialBytes >= 0 && bytes >= initialBytes) append(" threadBytes=${bytes - initialBytes}")
                if (initialCpu >= 0 && threadTime >= initialCpu) append(" threadCpuNs=${threadTime - initialCpu}")
                if (initialProcess >= 0 && processTime >= initialProcess) append(" processCpuNs=${processTime - initialProcess}")
            })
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
