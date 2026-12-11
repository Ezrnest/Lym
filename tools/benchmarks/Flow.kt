import java.nio.file.Path
import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory
import lymc.compiler.CompilerSession
import lymc.compiler.LibrarySource
import lymc.compiler.LymCompiler
import lymc.frontend.SourceFile
import lymc.launcher.LymRuntime

fun main(args: Array<String>) = CompilerSession().use { session ->
    val repo = Path.of(args[0]).toAbsolutePath()
    val fixtures = Path.of(args[1])
    val file = SourceFile("Reuse.lym", buildString {
        appendLine("package reuse")
        appendLine("import lym.core.*")
        appendLine("private fun step0(x: Int32): Int32 #total = x + 1")
        for (i in 1 until 20) appendLine("private fun step$i(x: Int32): Int32 #total = step${i-1}(x) + ${i+1}")
        appendLine("public fun first(x: Int32): Int32 #total = step19(x) + 2")
        appendLine("public fun second(x: Int32): Int32 #total = step19(x) - 2")
    })
    val compiler = LymCompiler(repoRoot = repo, session = session, library = LibrarySource(fixtures))
    val check = compiler.check(file)
    val checked = check.requireCheckedProgram()
    val runtime = LymRuntime()
    val mx = ManagementFactory.getPlatformMXBean(ThreadMXBean::class.java)
    mx.isThreadAllocatedMemoryEnabled = true
    fun <T> timed(stage: String, i: Int, fn: () -> T): T {
        val bytes = mx.currentThreadAllocatedBytes
        val t = System.nanoTime()
        val v = fn()
        val ns = System.nanoTime() - t
        println("$stage,$i,$ns,${mx.currentThreadAllocatedBytes-bytes}")
        return v
    }
    println("stage,round,ns,thread_bytes")
    for (i in 0 until 30) {
        val entry = if (i % 2 == 0) "first" else "second"
        val generated = timed("verify-generate",i) { compiler.compileKotlin(checked.entry(entry), verifyIr = true) }
        if (i < 8) {
            val compiled = timed("bytecode",i) { generated.compile() }
            runtime.load(compiled).use { require(it.invoke(listOf("3")) == if (entry == "first") "215" else "211") }
        }
    }
}
