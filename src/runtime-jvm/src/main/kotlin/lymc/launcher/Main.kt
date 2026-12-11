package lymc.launcher

import java.nio.file.InvalidPathException
import java.nio.file.Path
import kotlin.system.exitProcess

fun main(args: Array<String>) {
    val usage = "usage: lym <executable.jar> [-- <argument>...]"
    if (args.contentEquals(arrayOf("--help")) || args.contentEquals(arrayOf("-h"))) {
        println(usage)
        return
    }
    if (args.isEmpty() || args.first().startsWith("-") || args.size > 1 && args[1] != "--") {
        System.err.println(usage)
        exitProcess(2)
    }
    try {
        launchJvmApplication(Path.of(args.first()), args.copyOfRange(minOf(2, args.size), args.size))
    } catch (error: JvmArtifactException) {
        System.err.println("load error: ${error.message}")
        exitProcess(1)
    } catch (error: InvalidPathException) {
        System.err.println("invalid path: ${error.message}")
        exitProcess(1)
    } catch (error: LinkageError) {
        System.err.println("runtime linkage error: ${error.message}")
        exitProcess(1)
    }
}
