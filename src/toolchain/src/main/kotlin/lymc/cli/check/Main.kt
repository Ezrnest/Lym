package lymc.cli.check

import java.io.IOException
import java.io.PrintStream
import java.nio.file.InvalidPathException
import java.nio.file.Path
import kotlin.system.exitProcess
import lymc.cli.readTacticBudget
import lymc.elab.LogicDiagnostic
import lymc.elab.sourceDeclarationSpelling
import lymc.core.CoreKernelException
import lymc.core.CoreResourceException
import lymc.core.render
import lymc.frontend.Diagnostic
import lymc.frontend.Severity
import lymc.frontend.TacticLimits
import lymc.toolchain.CompilationSession
import lymc.toolchain.CompilationTimings
import lymc.toolchain.InstalledStandardLibrary
import lymc.toolchain.LogicInputError
import lymc.toolchain.LogicLibraryInput
import lymc.toolchain.LogicObservations
import lymc.toolchain.ProofInput
import lymc.toolchain.ProjectConfigurationException
import lymc.toolchain.discoverProject
import lymc.toolchain.measurePhase

val logicUsage: String = """
    lymc check [--work] [--reads] [--tactic-trace] [--context-trace] [--json] [--cold] [--timings] [--project DIR | SOURCE...]
    lymc publish --output FILE [--cold] [--timings] [--project DIR | SOURCE...]
    lymc lookup NAME [--project DIR | SOURCE]
    lymc goal LINE COLUMN SOURCE [--project DIR]
      Use --source-root DIR for source inputs and --library FILE SHA256 to select a library.
      For check and publish, --with-worker FILE SHA256 supplies code for linked computations.
      Use --tactic-budget GENERATION,OUTPUT,EXECUTION to set source tactic limits.
      --module NAME groups source packages. Querying a goal in a source module uses the first file.
""".trimIndent()

private val publicActions = setOf("check", "publish", "lookup", "goal")

fun isLogicAction(action: String?): Boolean = action in publicActions

fun runLogic(args: List<String>, out: PrintStream, err: PrintStream): Int {
    if (args == listOf("--help") || args == listOf("-h")) { out.println(logicUsage); return 0 }
    val action = args.firstOrNull()
    if (action == null || !isLogicAction(action)) { err.println(logicUsage); return 2 }
    return runSourceAction(action, args.drop(1), logicUsage, out, err)
}

internal fun runSourceAction(action: String, args: List<String>, usage: String, out: PrintStream, err: PrintStream): Int {
    val proofGoal = action == "goal"
    val replay = action == "replay"
    val sessionReport = action == "check-session"
    val exportWorker = action == "export-worker"
    val export = action == "export-proof" || exportWorker
    val named = action == "lookup" || replay || export
    val symbol = if (named) args.firstOrNull() else null
    if (named && (symbol == null || symbol.startsWith("-"))) { err.println(usage); return 2 }
    val line = args.getOrNull(0)?.toIntOrNull() ?: 0
    val column = args.getOrNull(1)?.toIntOrNull() ?: 0
    if (proofGoal && (line <= 0 || column <= 0)) { err.println(usage); return 2 }
    val roots = mutableListOf<Path>()
    val files = mutableListOf<Path>()
    val libraries = mutableListOf<LogicLibraryInput>()
    val workers = mutableListOf<ProofInput>()
    val nextLibraries = mutableListOf<LogicLibraryInput>()
    var sessionProof: String? = null
    var reportWork = false
    var reportReads = false
    var reportTactics = false
    var reportContexts = false
    var diagnosticObservations: LogicObservations? = null
    var reportDependencies = false
    var output: Path? = null
    var expectedPublication: String? = null
    var support = false
    var module: String? = null
    var project: Path? = null
    var json = false
    var cold = false
    var timings: CompilationTimings? = null
    var tacticLimits: TacticLimits? = null
    return logicDiagnostics(reject = { diagnostic, text ->
        if (json) {
            out.println(renderCheckReport(diagnostic = diagnostic, observations = diagnosticObservations))
        } else {
            out.printObservations(diagnosticObservations)
            err.println(text)
        }
        1
    }) {
        val tail = args.drop(when { named -> 1; proofGoal -> 2; else -> 0 }).iterator()
        while (tail.hasNext()) {
            val arg = tail.next()
            when {
                arg == "--source-root" && tail.hasNext() -> roots.add(Path.of(tail.next()))
                arg == "--with-worker" && (action == "check" || action == "publish" || export) && tail.hasNext() -> {
                    val location = Path.of(tail.next())
                    if (!tail.hasNext()) { err.println(usage); return 2 }
                    workers.add(ProofInput(location, tail.next()))
                }
                (arg == "--library" || sessionReport && arg == "--next-library") && tail.hasNext() -> {
                    val location = Path.of(tail.next())
                    if (!tail.hasNext()) { err.println(usage); return 2 }
                    val selection = if (arg == "--library") libraries else nextLibraries
                    selection.add(LogicLibraryInput(location, tail.next()))
                }
                arg == "--proof" && sessionReport && sessionProof == null && tail.hasNext() -> {
                    val name = tail.next()
                    if (name.startsWith('-')) { err.println(usage); return 2 }
                    sessionProof = name
                }
                arg == "--output" && (action == "publish" || export) && output == null && tail.hasNext() -> output = Path.of(tail.next())
                arg == "--publication" && export && expectedPublication == null && tail.hasNext() ->
                    expectedPublication = tail.next()
                arg == "--support" && action == "export-proof" && !support -> support = true
                arg == "--project" && !replay && !export && !sessionReport &&
                    project == null && tail.hasNext() -> {
                    val directory = tail.next()
                    if (directory.startsWith('-')) { err.println(usage); return 2 }
                    project = Path.of(directory)
                }
                arg == "--module" && module == null && tail.hasNext() -> {
                    val name = tail.next()
                    if (name.startsWith('-')) { err.println(usage); return 2 }
                    module = name
                }
                arg == "--work" && action == "check" -> reportWork = true
                arg == "--reads" && action == "check" -> reportReads = true
                arg == "--tactic-trace" && action == "check" -> reportTactics = true
                arg == "--context-trace" && action == "check" -> reportContexts = true
                arg == "--json" && action == "check" -> json = true
                arg == "--cold" && (action == "check" || action == "publish") -> cold = true
                arg == "--timings" && (action == "check" || action == "publish" || replay || export || sessionReport) ->
                    timings = CompilationTimings(err)
                arg == "--tactic-budget" && !replay -> {
                    tacticLimits = try {
                        readTacticBudget(tail, tacticLimits)
                    } catch (failure: IllegalArgumentException) {
                        err.println(failure.message)
                        err.println(usage)
                        return 2
                    }
                }
                arg == "--dependencies" && replay -> reportDependencies = true
                arg.startsWith("-") -> { err.println(usage); return 2 }
                else -> files.add(Path.of(arg))
            }
        }
        if (replay && files.isEmpty()) throw LogicInputError("replay requires local source proofs")
        val useProject = project != null || action == "check" && files.isEmpty()
        val libraryOnly = action == "lookup" && !useProject && files.isEmpty()
        if (libraryOnly && tacticLimits != null) {
            err.println("--tactic-budget requires source inputs or --project for lookup")
            return 2
        }
        val sourceLookup = action == "lookup" && !useProject && files.size == 1
        if (useProject && (!proofGoal && files.isNotEmpty() || roots.isNotEmpty() || module != null && action != "publish") ||
            !libraryOnly && !useProject && files.isEmpty() || proofGoal && module == null && files.size != 1 ||
            libraryOnly && (libraries.isEmpty() || roots.isNotEmpty() || module != null)) { err.println(usage); return 2 }
        val (projectPlan, extension) = timings.measurePhase("inputs") {
            val plan = if (useProject) discoverProject(project ?: Path.of(".")) else null
            plan to plan?.extension?.let { InstalledStandardLibrary.resolve(it) }
        }
        val limits = tacticLimits ?: TacticLimits()
        if (export) {
            val destination = output ?: run { err.println(usage); return 2 }
            if (files.isEmpty()) throw LogicInputError("$action requires local source declarations")
            val receipt = CompilationSession.forSources(libraries, null, workers, timings = timings, tacticLimits = limits).use { session ->
                if (exportWorker) session.exportWorker(checkNotNull(symbol), files, roots, destination, module,
                    expectedPublication ?: throw LogicInputError("export-worker requires --publication SHA256"))
                else session.exportProof(checkNotNull(symbol), files, roots, destination, module, expectedPublication, support)
            }
            out.println("exported ${if (exportWorker) "worker" else "proof"} ${receipt.target}")
            out.println("publication=${receipt.publication}")
            out.println("sha256=${receipt.sha256}")
            return 0
        }
        if (action == "publish") {
            val destination = output ?: run { err.println(usage); return 2 }
            val publication = CompilationSession.forSources(libraries, extension, workers, persist = !cold,
                timings = timings, tacticLimits = limits).use { session ->
                if (projectPlan == null) session.publishInterface(files, roots, destination, module = module)
                else session.publishProjectInterface(projectPlan, destination, module = module)
            }
            out.println("published $destination")
            out.println("publication=${publication.sha256}")
            out.println("sha256=${publication.sha256}")
            return 0
        }
        val observations = when {
            proofGoal -> {
                val source = (project?.resolve(files.first()) ?: files.first()).toRealPath()
                if (projectPlan != null && source !in projectPlan.sources &&
                    projectPlan.sources.none { it.toRealPath() == source }) {
                    throw LogicInputError("proof goal source '$source' is outside the project check scope")
                }
                files[0] = source
                LogicObservations(source = source.toString(), line = line, column = column)
            }
            reportReads || reportTactics || reportContexts -> LogicObservations(
                recordReads = reportReads, recordTactics = reportTactics, recordContexts = reportContexts,
            ).also { diagnosticObservations = it }
            else -> null
        }
        val result = try {
            val check = CompilationSession.forSources(libraries, extension, workers, persist = observations == null && !cold, timings = timings,
                tacticLimits = limits, verifyPrelude = replay)
            check.use { session ->
                if (sessionReport) {
                    return reportSession(session, nextLibraries, sessionProof, timings, out) { work ->
                        session.checkForReport(files, roots, module, work)
                    }
                }
                fun inspect() = when {
                    libraryOnly -> session.checkLibraryFor(checkNotNull(symbol))
                    sourceLookup -> session.lookupSource(files.single(), roots, checkNotNull(symbol), module)
                    projectPlan != null && observations != null -> session.inspectProject(projectPlan, observations)
                    projectPlan != null -> session.checkProject(projectPlan).compilation
                    observations != null -> session.inspect(files, roots, observations, module)
                    module != null -> session.checkModule(module, files, roots)
                    else -> session.check(files, roots)
                }
                inspect()
            }
        } catch (failure: LogicDiagnostic) {
            val goal = observations?.describeGoals()
            if (proofGoal && goal != null) { out.println(goal); return 0 }
            throw failure
        }
        if (json) {
            out.println(renderCheckReport(result, includeWork = reportWork, observations = observations))
            return 0
        }
        if (proofGoal) {
            out.println(observations?.describeGoals() ?: throw LogicInputError("no proof goal at $line:$column"))
        } else if (symbol == null) {
            out.printCheckedPackages(result)
            for (target in result.nativeTargets.values) {
                out.println("checked native target ${target.name}; identity=${target.identity}; source axioms=${target.sourceAxioms.sorted()}")
                for (binding in target.bindings) {
                    out.println("  declares assumption ${binding.assumption} for ${binding.reference.name}; " +
                        "entry=${binding.owner}#${binding.method}; descriptors=${binding.descriptors}; " +
                        "artifact=${binding.artifact}; sha256=${binding.sha256}")
                }
            }
            if (reportWork) out.printCheckWork(result)
            out.printObservations(observations)
        } else {
            val target = if (sourceLookup) checkNotNull(result.sourceLookup) else result.selectExport(symbol)
            val spelling = target.name.sourceDeclarationSpelling()
            val local = if (target.name in target.owner.exports) null else target.owner.localDeclarationEvidence(target.name)
            val audit = if (replay) timings.measurePhase("proof-replay") {
                if (reportDependencies) target.owner.replayDependencies(target.name)
                else {
                    target.owner.replay(target.name)
                    null
                }
            } else null
            if (replay) {
                out.println("replayed $spelling")
                if (audit != null) {
                    out.println("certificates=${audit.certificates.size}")
                    for ((theorem, owner) in audit.certificates) {
                        val publication = result.libraryPublicationOf(owner)
                        out.println(if (publication == null) "certificate $theorem" else "certificate $theorem publication=$publication")
                    }
                    out.println("opaque=${audit.opaqueTheorems.sorted()}")
                    for (axiom in audit.axioms.sorted()) {
                        val publication = result.libraryPublicationOf(axiom) ?: continue
                        out.println("axiom $axiom publication=$publication")
                    }
                }
            } else {
                val effect = target.owner.effectInterfaceOf(target.name)
                    ?: local?.let { target.owner.localEffectDeclarationInterface(target.name) }
                val type = effect?.type ?: local?.type ?: checkNotNull(target.owner.typeOf(target.name))
                val guarantees = buildString {
                    if (effect?.pure == true) append(" #pure")
                    if (effect?.noThrow == true) append(" #nothrow")
                }
                out.println("$spelling : ${type.render()}$guarantees")
                result.origin(target.name)?.let { out.println("source=$it") }
            }
            if (target.name.value != spelling) out.println("identity=${target.name}")
            val axioms = audit?.axioms ?: local?.trustedAxioms ?: checkNotNull(target.owner.axiomsOf(target.name))
            out.println("axioms=${axioms.sorted()}")
        }
        0
    }
}

internal inline fun logicDiagnostics(reject: (Diagnostic, String) -> Int, action: () -> Int): Int = try {
    action()
} catch (failure: LogicDiagnostic) {
    reject(Diagnostic(Severity.ERROR, failure.message.orEmpty(), failure.span), "${failure.span}: ${failure.message}")
} catch (failure: ProjectConfigurationException) {
    reject(failure.diagnostic, failure.diagnostic.toString())
} catch (failure: LogicInputError) {
    val message = failure.message.orEmpty()
    reject(Diagnostic(Severity.ERROR, message, code = "check.input"), message)
} catch (failure: CoreKernelException) {
    val message = failure.message.orEmpty()
    reject(Diagnostic(Severity.ERROR, message, code = "check.kernel"), message)
} catch (failure: CoreResourceException) {
    val message = failure.message.orEmpty()
    reject(Diagnostic(Severity.ERROR, message, code = "check.resource"), message)
} catch (failure: IOException) {
    val message = failure.message.orEmpty()
    reject(Diagnostic(Severity.ERROR, message, code = "check.input"), "source input: $message")
} catch (failure: InvalidPathException) {
    val message = failure.message.orEmpty()
    reject(Diagnostic(Severity.ERROR, message, code = "check.input"), message)
}

fun main(args: Array<String>) {
    exitProcess(runLogic(args.toList(), System.out, System.err))
}
