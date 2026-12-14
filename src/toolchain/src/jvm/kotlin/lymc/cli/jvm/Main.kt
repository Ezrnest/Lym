package lymc.cli.jvm

import java.io.IOException
import java.io.PrintStream
import java.nio.file.Files
import java.nio.file.Path
import kotlin.system.exitProcess
import lymc.backend.jvm.application.GeneratedJvmApplication
import lymc.backend.jvm.application.JvmBuildObserver
import lymc.backend.jvm.application.JvmBuildPhase
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.JvmLinkInput
import lymc.backend.jvm.application.JvmNativeBinding
import lymc.translation.validation.CheckedNativeReference
import lymc.backend.jvm.application.publishJvmInterfaceLibrary
import lymc.cli.check.isLogicAction
import lymc.cli.check.logicUsage
import lymc.cli.check.renderJvmPublication
import lymc.cli.check.runLogic
import lymc.cli.readTacticBudget
import lymc.compiler.backend.KotlinBackendException
import lymc.core.CoreKernelException
import lymc.core.CoreResourceException
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerLibraryToMir
import lymc.erasure.lowerToMir
import lymc.frontend.isLymSourcePath
import lymc.frontend.TacticLimits
import lymc.installation.CheckedExecutable
import lymc.toolchain.CheckedCompilation
import lymc.toolchain.CheckedNativeTarget
import lymc.toolchain.CompilationSession
import lymc.toolchain.CompilationTimings
import lymc.toolchain.InstalledStandardLibrary
import lymc.toolchain.LibraryTargets
import lymc.toolchain.LogicInputError
import lymc.toolchain.LogicLibraryInput
import lymc.toolchain.StandardLibrarySources
import lymc.toolchain.checkExecutionConversion
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedExecutableMir
import lymc.translation.validation.CheckedMir
import lymc.toolchain.ProjectConfigurationException
import lymc.toolchain.discoverProject
import lymc.toolchain.measurePhase

private val usage = "usage: lymc [--module NAME] [--source-root DIR] [--library FILE SHA256]... [--jvm-library JAR SHA256]... " +
    "[--cold] [--timings] [--main NAME] [--convert-to NAME --conversion-proof THEOREM] [--jar FILE | --link-input FILE | --classes DIR | --emit-kotlin DIR] FILE...\n" +
    "       lymc TARGET [--project DIR] [--library FILE SHA256]... [--jvm-library JAR SHA256]... " +
    "[--cold] [--timings] [--jar FILE | --link-input FILE | --classes DIR | --emit-kotlin DIR]\n" +
    "       lymc --project DIR for a project with one run target\n" +
    "       lymc publish-jvm [--module NAME] [--source-root DIR] [--library FILE SHA256]... [--jvm-library JAR SHA256]... " +
    "[--cold] [--timings] [--json] [--main QUALIFIED_NAME]... --interface FILE --jar FILE (SOURCE... | --project DIR)\n" +
    "       add --stdlib-source RELEASE when publishing standard library sources\n" +
    "       lymc link-jvm FILE SHA256 [--jvm-library JAR SHA256]... [--timings] [--jar OUTPUT]\n" + logicUsage

private enum class Output(val option: String) { JAR("--jar"), LINK_INPUT("--link-input"), CLASSES("--classes"), KOTLIN("--emit-kotlin") }

private data class ProjectSelection(val start: Path, val target: String?)

private data class ApplicationSelection(
    val compilation: CheckedCompilation, val executable: CheckedExecutable, val output: Path,
    val nativeTarget: CheckedNativeTarget? = null,
)

private data class EntryConversionRequest(val implementation: String, val theorem: String)

private class ExportRequest(args: List<String>, publishing: Boolean) {
    val module: String?
    val roots: List<Path>
    val files: List<Path>
    val libraries: List<LogicLibraryInput>
    val jvmLibraries: List<JvmLibraryInput>
    val entry: String
    val publicationEntries: List<String>
    val format: Output
    val output: Path?
    val interfaceOutput: Path?
    val project: ProjectSelection?
    val standardLibrary: Path?
    val conversion: EntryConversionRequest?
    val timings: Boolean
    val cold: Boolean
    val json: Boolean
    val tacticLimits: TacticLimits

    init {
        val roots = mutableListOf<Path>()
        val files = mutableListOf<Path>()
        val libraries = mutableListOf<LogicLibraryInput>()
        val jvmLibraries = mutableListOf<JvmLibraryInput>()
        val entries = mutableListOf<String>()
        var module: String? = null
        var destination: Pair<Output, Path>? = null
        var interfaceOutput: Path? = null
        var projectDirectory: Path? = null
        var standardLibrary: Path? = null
        var implementation: String? = null
        var theorem: String? = null
        var timings = false
        var cold = false
        var json = false
        var tacticLimits: TacticLimits? = null
        val options = args.iterator()
        fun argument(option: String): String {
            val value = if (options.hasNext()) options.next() else ""
            require(value.isNotEmpty() && !value.startsWith("-")) { "missing value for $option" }
            return value
        }
        while (options.hasNext()) {
            val option = options.next()
            when (option) {
                "--interface" -> {
                    require(publishing && interfaceOutput == null) { "select one publication interface output" }
                    interfaceOutput = Path.of(argument(option))
                }
                "--main" -> {
                    require(publishing || entries.isEmpty()) { "duplicate --main" }
                    entries.add(argument(option))
                }
                "--convert-to" -> {
                    require(implementation == null) { "duplicate --convert-to" }
                    implementation = argument(option)
                }
                "--conversion-proof" -> {
                    require(theorem == null) { "duplicate --conversion-proof" }
                    theorem = argument(option)
                }
                "--module" -> {
                    require(module == null) { "duplicate --module" }
                    module = argument(option)
                }
                "--stdlib-source" -> {
                    require(publishing && standardLibrary == null) { "select one standard library release for publication" }
                    standardLibrary = Path.of(argument(option))
                }
                "--project" -> {
                    require(projectDirectory == null) { "select one source project" }
                    projectDirectory = Path.of(argument(option))
                }
                "--source-root" -> roots.add(Path.of(argument(option)))
                "--timings" -> timings = true
                "--cold" -> cold = true
                "--tactic-budget" -> tacticLimits = readTacticBudget(options, tacticLimits)
                "--json" -> {
                    require(publishing) { "--json requires publish-jvm or check" }
                    json = true
                }
                "--library" -> libraries.add(LogicLibraryInput(Path.of(argument(option)), argument(option)))
                "--jvm-library" -> jvmLibraries.add(JvmLibraryInput(Path.of(argument(option)), argument(option)))
                "--jar", "--link-input", "--classes", "--emit-kotlin" -> {
                    require(destination == null) { "select one application output" }
                    destination = Output.entries.single { it.option == option } to Path.of(argument(option))
                }
                else -> {
                    require(!option.startsWith("-")) { "unknown option '$option'" }
                    files.add(Path.of(option))
                }
            }
        }
        val implicitProject = !publishing && files.singleOrNull()?.let { path ->
            path == path.fileName && !path.toString().isLymSourcePath() && !Files.isRegularFile(path)
        } == true
        val projectRoot = projectDirectory ?: Path.of(".").takeIf { implicitProject }
        val project = projectRoot?.let { start ->
            if (publishing) {
                require(files.isEmpty() && roots.isEmpty() && standardLibrary == null) {
                    "select a publication project or supply source files"
                }
            } else {
                require(module == null && entries.isEmpty() && roots.isEmpty() && files.size <= 1) {
                    "select a manifest target with --project or supply source files with --main"
                }
            }
            ProjectSelection(start, files.singleOrNull()?.toString())
        }
        if (publishing) {
            require(destination?.first == Output.JAR) { "publish-jvm requires a --jar output" }
            require((project != null || files.isNotEmpty()) && interfaceOutput != null) {
                "publish-jvm requires provider sources or a project and a separate --interface output"
            }
        } else if (project == null) {
            require(files.isNotEmpty()) { "missing source file" }
            require(destination != null || files.size == 1) { "select an output when compiling multiple source files" }
        }
        val format = destination?.first ?: Output.JAR
        require((implementation == null) == (theorem == null)) { "--convert-to and --conversion-proof must be supplied together" }
        require(implementation == null || !publishing && project == null) {
            "execution conversion requires an application built from source files"
        }
        require(format != Output.LINK_INPUT || jvmLibraries.isEmpty()) {
            "select the JVM implementations in link-jvm after writing --link-input"
        }
        this.module = module
        this.roots = roots.toList()
        this.files = if (project == null) files.toList() else emptyList()
        this.libraries = libraries.toList()
        this.jvmLibraries = jvmLibraries.toList()
        this.entry = entries.firstOrNull() ?: "main"
        this.publicationEntries = if (publishing) entries.toList() else emptyList()
        this.format = format
        this.output = destination?.second
        this.interfaceOutput = interfaceOutput
        this.project = project
        this.standardLibrary = standardLibrary
        this.conversion = implementation?.let { EntryConversionRequest(it, checkNotNull(theorem)) }
        this.timings = timings
        this.cold = cold
        this.json = json
        this.tacticLimits = tacticLimits ?: TacticLimits()
    }
}

private class LinkRequest(args: List<String>) {
    val input: Path
    val digest: String
    val libraries: List<JvmLibraryInput>
    val output: Path?
    val timings: Boolean

    init {
        require(args.size >= 2 && !args[0].startsWith("-")) { "link-jvm needs a compiled artifact and its SHA-256" }
        input = Path.of(args[0])
        digest = args[1]
        val options = args.drop(2).iterator()
        val implementations = mutableListOf<JvmLibraryInput>()
        var destination: Path? = null
        var timings = false
        fun argument(option: String): String {
            val value = if (options.hasNext()) options.next() else ""
            require(value.isNotEmpty() && !value.startsWith("-")) { "missing value for $option" }
            return value
        }
        while (options.hasNext()) when (val option = options.next()) {
            "--timings" -> timings = true
            "--tactic-budget" -> throw IllegalArgumentException("--tactic-budget applies to source checking, which link-jvm does not perform")
            "--jar" -> {
                require(destination == null) { "select one executable output" }
                destination = Path.of(argument(option))
            }
            "--jvm-library" -> implementations.add(JvmLibraryInput(Path.of(argument(option)), argument(option)))
            else -> throw IllegalArgumentException("unknown link option '$option'")
        }
        output = destination
        libraries = implementations
        this.timings = timings
    }
}

private fun publicationPath(path: Path): Path {
    val absolute = path.toAbsolutePath().normalize()
    val parent = absolute.parent ?: return absolute
    return if (Files.exists(parent)) parent.toRealPath().resolve(absolute.fileName) else absolute
}

private fun ExportRequest.checkPublicationPaths(interfaceOutput: Path, jarOutput: Path, projectInputs: Collection<Path>) {
    fun sameFile(first: Path, second: Path): Boolean = first == second ||
        (Files.exists(first) && Files.exists(second) && Files.isSameFile(first, second))

    val surface = publicationPath(interfaceOutput)
    val executable = publicationPath(jarOutput)
    require(!sameFile(surface, executable)) { "interface and executable outputs must be different files" }
    val inputs = (files + projectInputs + libraries.map { it.file } + jvmLibraries.map { it.file }).map(::publicationPath)
    for (destination in listOf(surface, executable)) {
        require(inputs.none { sameFile(destination, it) }) { "library output would overwrite an input: $destination" }
    }
}

private fun CheckedExecutable.lowerApplication(timings: CompilationTimings?): CheckedExecutableMir = when (this) {
    is CheckedExecutable.Pure -> {
        val candidate = timings.measurePhase("mir-lowering") { lowerToMir(entry) }
        timings.measurePhase("mir-verification") { CheckedMir.verifyErasure(entry, candidate) }
    }
    is CheckedExecutable.Effect -> {
        val candidate = timings.measurePhase("mir-lowering") { lowerEffectToMir(entry) }
        timings.measurePhase("mir-verification") { CheckedEffectMir.verifyErasure(entry, candidate) }
    }
}

private fun CompilationTimings.jvmObserver(): JvmBuildObserver = JvmBuildObserver { phase ->
    started(phase.name.lowercase().replace('_', '-'))
}

private fun runCompiler(args: List<String>, out: PrintStream, err: PrintStream): Int {
    if (isLogicAction(args.firstOrNull())) return runLogic(args, out, err)
    if (args == listOf("--help") || args == listOf("-h")) { out.println(usage); return 0 }
    if (args.firstOrNull() == "link-jvm") return runLink(args.drop(1), out, err)
    val publishing = args.firstOrNull() == "publish-jvm"
    val request = try {
        ExportRequest(if (publishing) args.drop(1) else args, publishing)
    } catch (failure: IllegalArgumentException) {
        err.println(failure.message)
        err.println(usage)
        return 2
    }

    val timings = if (request.timings) CompilationTimings(err) else null
    val observer = timings?.jvmObserver()
    return compilerDiagnostics(err) {
        val project = request.project
        val (plan, extension) = timings.measurePhase("inputs") {
            val plan = project?.let { discoverProject(it.start) }
            plan to plan?.extension?.let { InstalledStandardLibrary.resolve(it) }
        }
        val installedLibrary = extension?.let { JvmLibraryInput(it.jvmFile, it.jvmDigest) }
        if (publishing) {
            val interfaceOutput = checkNotNull(request.interfaceOutput)
            val output = checkNotNull(request.output)
            val projectInputs = plan?.packages?.values?.flatten().orEmpty() + plan?.projectDependencies?.keys.orEmpty() +
                listOfNotNull(extension?.interfaceFile, extension?.jvmFile)
            request.checkPublicationPaths(interfaceOutput, output, projectInputs)
            val standardLibrary = request.standardLibrary?.let(StandardLibrarySources::open)
            if (standardLibrary != null) {
                require(request.roots.isEmpty()) { "the standard library release supplies its own source root" }
            }
            var trustedAxioms = emptyList<String>()
            lateinit var publicationId: String
            fun publish(): Pair<String, String> {
                var createdJar: Path? = null
                return try {
                    CompilationSession.forProject(request.libraries, extension, persist = !request.cold, timings = timings,
                        tacticLimits = request.tacticLimits).use { session ->
                        fun build(selected: LibraryTargets): String {
                            trustedAxioms = selected.trustedAxioms
                            publicationId = selected.publicationId
                            val entries = selected.programs.values.toList()
                            val classes = selected.publicClasses
                            val templates = selected.nominalTemplates
                            val candidate = timings.measurePhase("mir-lowering") {
                                lowerLibraryToMir(entries, classes, nominalTemplates = templates)
                            }
                            val mir = timings.measurePhase("mir-verification") {
                                CheckedExecutableMir.verifyLibraryErasure(entries, candidate, classes, nominalTemplates = templates)
                            }
                            selected.requirePublishedRuntimeDependencies(mir.program.functions.asSequence().map { it.name } +
                                mir.program.layouts.asSequence().map { it.nominal.owner })
                            return publishJvmInterfaceLibrary(mir, selected.logicSha256, output, request.jvmLibraries, selected.libraryOrigins,
                                availableLibrary = installedLibrary, observer = observer, callableGroups = selected.callableGroups,
                                memberSymbols = selected.memberSymbols, jvmNames = selected.jvmNames,
                                recordJvmNames = selected::recordJvmNames)
                                .also { createdJar = output }
                        }
                        val publication = if (plan == null) {
                            session.publishExecutables(request.files, request.roots, interfaceOutput, request.publicationEntries,
                                request.module, standardLibrary, ::build)
                        } else {
                            session.publishProjectExecutables(plan, interfaceOutput, request.publicationEntries, request.module, ::build)
                        }
                        publication.also { createdJar = null }
                    }
                } finally {
                    createdJar?.let(Files::deleteIfExists)
                }
            }
            val (interfaceDigest, digest) =
                standardLibrary?.publish(publicationPath(interfaceOutput), publicationPath(output), ::publish) ?: publish()
            if (request.json) {
                out.println(renderJvmPublication(interfaceOutput, interfaceDigest, publicationId, output, digest, trustedAxioms))
            } else {
                out.println("Published $interfaceOutput")
                out.println("publication=$publicationId")
                out.println("interface-sha256=$interfaceDigest")
                out.println("Published $output")
                out.println("sha256=$digest")
            }
            return 0
        }
        val (checked, executable, output, nativeTarget) = CompilationSession.forProject(
            request.libraries, extension, persist = !request.cold, timings = timings, tacticLimits = request.tacticLimits,
        ).use { session ->
            if (project != null) {
                val checkedProject = session.checkProject(checkNotNull(plan))
                val target = checkedProject.selectJvmTarget(project.target)
                val output = request.output ?: Path.of("${target.name}.jar")
                ApplicationSelection(checkedProject.compilation, target.executable, output, target.nativeTarget)
            } else {
                val module = request.module
                val checked = if (module == null) session.check(request.files, request.roots)
                    else session.checkModule(module, request.files, request.roots)
                val output = request.output ?: Path.of(request.files.single().fileName.toString().substringBeforeLast('.') + ".jar")
                val conversion = request.conversion?.let {
                    checked.checkExecutionConversion(request.entry, it.implementation, it.theorem)
                }
                if (conversion != null) out.println("Execution conversion verified via ${conversion.theorem}")
                ApplicationSelection(checked, conversion?.implementation ?: checked.executable(request.entry), output)
            }
        }
        val mir = executable.lowerApplication(timings)
        val bindings = nativeTarget?.bindings.orEmpty()
        val nativeBindings = bindings.map { binding ->
            JvmNativeBinding(CheckedNativeReference.from(binding.reference), binding.sha256,
                binding.owner, binding.method, binding.descriptors)
        }
        val nativeArchives = bindings.distinctBy { it.sha256 }.associate { it.sha256 to it.archiveBytes() }
        val digest = if (request.format == Output.LINK_INPUT) {
            val linkInput = GeneratedJvmApplication.compileLinkInput(mir, checked.libraryOrigins, nativeBindings, nativeArchives, observer,
                callableGroups = checked.callableGroups, jvmNames = checked.jvmNames, memberSymbols = checked.memberSymbols)
            timings.measurePhase("output") { linkInput.write(output) }
        } else {
            val application = GeneratedJvmApplication.generate(mir, request.jvmLibraries, checked.libraryOrigins,
                availableLibrary = installedLibrary, nativeBindings = nativeBindings, nativeArchives = nativeArchives, observer = observer,
                callableGroups = checked.callableGroups, jvmNames = checked.jvmNames)
            when (request.format) {
                Output.KOTLIN -> { timings.measurePhase("output") { application.writeSources(output) }; null }
                Output.CLASSES, Output.JAR -> {
                    val compiled = timings.measurePhase("host-compilation") { application.compile() }
                    timings.measurePhase("output") {
                        if (request.format == Output.JAR) compiled.writeJar(output)
                        else { compiled.writeClassDirectory(output); null }
                    }
                }
                Output.LINK_INPUT -> error("deferred linkage was handled before opening implementations")
            }
        }
        nativeTarget?.let { target ->
            out.println("Execution target ${target.name} sha256=${target.identity}")
            for (binding in bindings) out.println("Native binding ${binding.name} (${binding.owner}#${binding.method}, " +
                "sha256=${binding.sha256}) assumes ${binding.assumption}")
            for (axiom in target.sourceAxioms.sorted()) out.println("Source axiom $axiom")
        }
        out.println("Wrote $output")
        digest?.let { out.println("sha256=$it") }
        0
    }
}

private fun runLink(args: List<String>, out: PrintStream, err: PrintStream): Int {
    if (args == listOf("--help") || args == listOf("-h")) { out.println(usage); return 0 }
    val request = try {
        LinkRequest(args)
    } catch (failure: IllegalArgumentException) {
        err.println(failure.message)
        err.println(usage)
        return 2
    }
    val timings = if (request.timings) CompilationTimings(err) else null
    return compilerDiagnostics(err) {
        val linked = timings.measurePhase("linking") { JvmLinkInput.read(request.input, request.digest).link(request.libraries) }
        val output = request.output
        if (output == null) {
            out.println("Checked JVM link for ${request.input}")
        } else {
            val digest = timings.measurePhase("output") { linked.writeJar(output) }
            out.println("Wrote $output")
            out.println("sha256=$digest")
        }
        0
    }
}

private inline fun compilerDiagnostics(err: PrintStream, action: () -> Int): Int {
    try {
        return action()
    } catch (failure: LogicDiagnostic) {
        err.println("${failure.span}: ${failure.message}")
    } catch (failure: ProjectConfigurationException) {
        val diagnostic = failure.diagnostic
        val location = diagnostic.span?.let { "$it: " }.orEmpty()
        err.println("$location${diagnostic.message}")
    } catch (failure: LogicInputError) {
        err.println(failure.message)
    } catch (failure: CoreKernelException) {
        err.println(failure.message)
    } catch (failure: CoreResourceException) {
        err.println(failure.message)
    } catch (failure: KotlinBackendException) {
        err.println("compilation error: ${failure.message}")
    } catch (failure: IllegalArgumentException) {
        err.println("compilation error: ${failure.message}")
    } catch (failure: IOException) {
        err.println("I/O error: ${failure.message}")
    }
    return 1
}

fun main(args: Array<String>) {
    exitProcess(runCompiler(args.toList(), System.out, System.err))
}
