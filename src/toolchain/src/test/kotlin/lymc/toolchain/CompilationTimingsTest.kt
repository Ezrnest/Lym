package lymc.toolchain

import com.sun.management.OperatingSystemMXBean
import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.lang.management.ManagementFactory
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class CompilationTimingsTest {
    @Test fun cpuCountersAreOptionalAndFailuresStillCloseThePhase() {
        val log = ByteArrayOutputStream()
        val timings = CompilationTimings(PrintStream(log))
        assertEquals(42, timings.measurePhase("work") { 42 })
        assertFailsWith<IllegalStateException> { timings.measurePhase("error") { error("stop") } }
        val lines = log.toString().trim().lines()
        assertEquals(4, lines.size)
        assertContains(lines[1], "timing work finished")
        assertContains(lines[3], "timing error failed")
        val threads = ManagementFactory.getThreadMXBean()
        val process = ManagementFactory.getOperatingSystemMXBean() as? OperatingSystemMXBean
        for (line in listOf(lines[1], lines[3])) {
            if (threads.isCurrentThreadCpuTimeSupported && threads.isThreadCpuTimeEnabled && threads.currentThreadCpuTime >= 0) {
                assertContains(line, Regex(" threadCpuNs=[0-9]+"))
            }
            if (process != null && process.processCpuTime >= 0) assertContains(line, Regex(" processCpuNs=[0-9]+"))
        }
    }
}
