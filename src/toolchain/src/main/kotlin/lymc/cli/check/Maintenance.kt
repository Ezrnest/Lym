package lymc.cli.check

import java.io.PrintStream
import java.nio.file.Path
import kotlin.system.exitProcess
import lymc.toolchain.CheckedCompilation
import lymc.toolchain.CompilationSession
import lymc.toolchain.CompilationTimings
import lymc.toolchain.DeclarationWork
import lymc.toolchain.LogicLibraryInput
import lymc.toolchain.ProofInput
import lymc.toolchain.measurePhase
import lymc.toolchain.replaySummary
import lymc.toolchain.verifyProof

private val maintenanceUsage = """
    lym-maintenance prelude [--source-root DIR] [--work | [--source PATH | --package NAME] [--json]] [--cold] [--timings]
    lym-maintenance check-session [--timings] [--proof NAME] [--module NAME] [--source-root DIR] [--library FILE SHA256]... [--next-library FILE SHA256]... SOURCE...
    lym-maintenance replay NAME [--dependencies] [--timings] [--module NAME] [--source-root DIR] [--library FILE SHA256]... SOURCE...
    lym-maintenance export-proof NAME --output FILE [--timings] [--publication SHA256 [--support]] [--module NAME] [--source-root DIR] [--library FILE SHA256]... [--with-worker FILE SHA256]... SOURCE...
    lym-maintenance export-worker NAME --output FILE --publication SHA256 [--timings] [--module NAME] [--source-root DIR] [--library FILE SHA256]... [--with-worker FILE SHA256]... SOURCE...
    lym-maintenance verify-proof NAME FILE SHA256 [--with-proof FILE SHA256]... [--with-worker FILE SHA256]... [--complete] [--materials] [--declarations] [--timings]
""".trimIndent()

internal fun runMaintenance(args: List<String>, out: PrintStream, err: PrintStream): Int = when (args.firstOrNull()) {
    "prelude" -> runPrelude(args.drop(1), out, err)
    "check-session", "replay", "export-proof", "export-worker" ->
        runSourceAction(args.first(), args.drop(1), maintenanceUsage, out, err)
    "verify-proof" -> runProofAudit(args.drop(1), out, err)
    else -> { err.println(maintenanceUsage); 2 }
}

/** A replacement is a complete new selection of pinned libraries in the same session.
 * Report each checked result before changing the selection. Failed checks never become cache hits. */
internal fun reportSession(
    session: CompilationSession, next: List<LogicLibraryInput>, proof: String?, timings: CompilationTimings?, out: PrintStream,
    inspect: (MutableList<DeclarationWork>?) -> CheckedCompilation,
): Int {
    val reports = mutableListOf<Pair<String, String>>()
    fun check(stage: String, prepare: () -> Unit = {}): Int {
        val work = proof?.let { mutableListOf<DeclarationWork>() }
        return logicDiagnostics(reject = { diagnostic, _ ->
            reports += stage to renderCheckReport(diagnostic = diagnostic, declarationWork = work)
            1
        }) {
            val result = timings.measurePhase("session-$stage") {
                prepare()
                inspect(work)
            }
            val summary = proof?.let { timings.measurePhase("proof-$stage") { result.replaySummary(it) } }
            reports += stage to renderCheckReport(result, includeWork = true, replay = summary, declarationWork = work)
            0
        }
    }
    val first = check("first")
    val repeated = if (first == 0) check("repeat") else 0
    val replaced = if (next.isEmpty()) 0 else check("replaced") { session.replaceLibraries(next) }
    out.println(jsonObject(*reports.toTypedArray()))
    return maxOf(first, repeated, replaced)
}

private fun runProofAudit(args: List<String>, out: PrintStream, err: PrintStream): Int =
    logicDiagnostics(reject = { _, message -> err.println(message); 1 }) {
        fun usage(): Int { err.println(maintenanceUsage); return 2 }
        if (args.size < 3 || args.take(3).any { it.startsWith('-') }) return usage()
        val input = ProofInput(Path.of(args[1]), args[2])
        val additions = mutableListOf<ProofInput>()
        val workers = mutableListOf<ProofInput>()
        var complete = false
        var materials = false
        var declarations = false
        var timings: CompilationTimings? = null
        var i = 3
        while (i < args.size) {
            when (val option = args[i++]) {
                "--timings" -> if (timings != null) return usage() else timings = CompilationTimings(err)
                "--complete" -> if (complete) return usage() else complete = true
                "--materials" -> if (materials) return usage() else materials = true
                "--declarations" -> if (declarations) return usage() else declarations = true
                "--with-proof", "--with-worker" -> {
                    if (i + 1 >= args.size) return usage()
                    val inputs = if (option == "--with-worker") workers else additions
                    inputs.add(ProofInput(Path.of(args[i]), args[i + 1]))
                    i += 2
                }
                else -> return usage()
            }
        }
        val report = verifyProof(args.first(), input, additions, complete, timings, workers, declarations)
        out.println("verified proof ${args.first()} publication=${report.publication}")
        if (materials) for (item in report.materials) {
            out.println("interface publication=${item.publication} sha256=${item.sha256} bytes=${item.bytes} " +
                "modules=${item.modules} packages=${item.packages}")
        }
        for ((publication, module, usage) in report.declarations) {
            out.println("declarations publication=$publication module=$module retained=${usage.retained} reached=${usage.reached}")
        }
        out.println("verified=${report.verified.sorted()}")
        out.println("opaque=${report.opaque.sorted()}")
        for ((name, publication) in report.pending.toSortedMap()) out.println("opaque $name publication=$publication")
        out.println("opaqueDefinitions=${report.opaqueDefinitions.sorted()}")
        for ((name, publication) in report.pendingWorkers.toSortedMap()) out.println("pendingWorker $name publication=$publication")
        for ((name, publication) in report.verifiedWorkers.toSortedMap()) out.println("verifiedWorker $name publication=$publication")
        out.println("packageAxioms=${report.packageAxioms.sorted()}")
        out.println("axioms=${report.axioms.sorted()}")
        out.println("reportedAxioms=${report.reportedAxioms.sorted()}")
        for ((name, axioms) in report.issuerClaims.toSortedMap()) out.println("issuer $name axioms=${axioms.sorted()}")
        for (path in report.dependencyPaths.toSortedMap().values) out.println("dependency ${path.joinToString(" -> ")}")
        out.println("kernelRules=${report.kernelRules}")
        0
    }

private fun runPrelude(args: List<String>, out: PrintStream, err: PrintStream): Int =
    logicDiagnostics(reject = { _, message -> err.println(message); 1 }) {
        var sourceRoot: Path? = null
        var source: String? = null
        var packageName: String? = null
        var reportWork = false
        var json = false
        var cold = false
        var timings: CompilationTimings? = null
        val options = args.iterator()
        while (options.hasNext()) {
            when (val option = options.next()) {
                "--work" -> reportWork = true
                "--json" -> json = true
                "--cold" -> cold = true
                "--timings" -> timings = CompilationTimings(err)
                "--source-root", "--source", "--package" -> {
                    val value = if (options.hasNext()) options.next() else ""
                    if (value.isBlank() || value.startsWith('-')) {
                        err.println("missing value for $option")
                        return 2
                    }
                    if (option == "--source-root") {
                        if (sourceRoot != null) {
                            err.println("prelude accepts at most one --source-root")
                            return 2
                        }
                        sourceRoot = Path.of(value)
                    } else {
                        if (source != null || packageName != null) {
                            err.println("prelude takes one --source PATH or --package NAME")
                            return 2
                        }
                        if (option == "--source") source = value else packageName = value
                    }
                }
                else -> { err.println(maintenanceUsage); return 2 }
            }
        }
        val evidence = json || source != null || packageName != null
        if (reportWork && evidence) {
            err.println("use --work with the Prelude module summary")
            return 2
        }
        CompilationSession.forProject(emptyList(), standardLibrary = null, persist = !cold, timings = timings).use { session ->
            if (evidence) {
                val report = session.checkPreludeEvidence(sourceRoot, packageName = packageName, source = source)
                out.println(if (json) report.renderJson() else report.renderText())
            } else {
                val checked = sourceRoot?.let { session.checkPrelude(it) } ?: session.checkPrelude()
                out.printCheckedPackages(checked)
                if (reportWork) out.printCheckWork(checked)
            }
        }
        0
    }

fun main(args: Array<String>) {
    exitProcess(runMaintenance(args.toList(), System.out, System.err))
}
