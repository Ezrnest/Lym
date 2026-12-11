import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory
import java.nio.file.Files
import java.nio.file.Path
import lymc.compiler.CompilerSession
import lymc.compiler.LymCompiler
import lymc.frontend.SourceFile

/** Source checking through the public compiler API, including the first prelude load. */
fun main(args: Array<String>) = CompilerSession().use { session ->
    val compiler = LymCompiler(repoRoot = Path.of(args[0]), session = session)
    val input = Path.of(args[1])
    val valid = SourceFile(input.fileName.toString(), Files.readString(input))
    val invalid = SourceFile(valid.path, valid.text.replace("@exact(h23)", "@exact(x)"))
    val mx = ManagementFactory.getPlatformMXBean(ThreadMXBean::class.java)
    mx.isThreadAllocatedMemoryEnabled = true
    println("stage,round,ns,thread_bytes")
    for (round in 0..65) {
        val bytes = mx.currentThreadAllocatedBytes
        val start = System.nanoTime()
        val result = compiler.check(valid)
        val elapsed = System.nanoTime() - start
        val allocated = mx.currentThreadAllocatedBytes - bytes
        check(!result.hasErrors) { result.diagnostics.toString() }
        println("source-check,$round,$elapsed,$allocated")
        if (round == 0) {
            val rejected = compiler.check(invalid)
            check(rejected.hasErrors)
        }
    }
}
