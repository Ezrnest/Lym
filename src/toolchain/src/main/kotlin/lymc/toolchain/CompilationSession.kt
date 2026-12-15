package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.atomic.AtomicReference
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.DeclarationShape
import lymc.elab.sourceDeclarationSpelling
import lymc.frontend.TacticLimits
import lymc.installation.CheckedEffectExecutionEntry
import lymc.installation.CheckedExecutable
import lymc.installation.CheckedModule
import lymc.installation.CheckedProgram
import lymc.installation.ComputationExecution
import lymc.installation.PreludeOrigin
import lymc.installation.RuntimeNominalClassTemplate
import lymc.installation.RuntimeNominalType
import lymc.frontend.project.ProjectPlan

internal data class CheckedDeclaration(val name: LName, val owner: CheckedModule) {
    fun executable(): CheckedExecutable = owner.executableOf(name) ?: throw nonExecutable()

    fun nonExecutable() = LogicInputError("'${name.sourceDeclarationSpelling()}' is not an executable program declaration")
}

/** Count source work and successful cache publications for a module in one check request. */
data class ModuleCheckWork(
    val elaborationAttempts: Int,
    val generatedContractConditions: Int,
    val cachePublications: Int,
    val replayedProofGroups: Int = 0,
)

/** Request-local source work, including retries and work before a diagnostic. No replay authority. */
internal data class DeclarationWork(val module: String, val name: LName?, val replayed: Boolean)

internal data class TrustedInterfacePublication(val module: String, val interfaceSha256: String, val sha256: String)

/** Checked packages and the work performed by this request, including their reached modules. */
class CheckedCompilation internal constructor(
    internal val packages: List<LogicPackage>,
    private val reached: Map<String, LogicPackage>,
    rebuiltModules: List<String>,
    reusedModules: List<String>,
    restoredModules: List<String>,
    importedPackages: List<String>,
    private val libraries: Map<CheckedModule, LibraryOrigin>,
    moduleWork: Map<String, ModuleCheckWork>,
    jvmNames: Map<String, Pair<String, String?>>,
    internal val preludeSourceRoot: Path?,
    internal val sourceLookup: CheckedDeclaration?,
    nativeTargets: Map<String, CheckedNativeTarget>,
    internal val preludeSourceInventory: PreludeSourceInventory?,
) {
    val modules: List<CheckedModule> = java.util.List.copyOf(packages.map { it.module }.distinct())
    internal fun trustedAxioms(): List<String> = modules.flatMap { it.trustedAxioms }.distinct().sorted().map { it.value }
    val rebuiltModules: List<String> = java.util.List.copyOf(rebuiltModules)
    val reusedModules: List<String> = java.util.List.copyOf(reusedModules)
    val restoredModules: List<String> = java.util.List.copyOf(restoredModules)
    val importedPackages: List<String> = java.util.List.copyOf(importedPackages)
    var publishedModules: List<String> = emptyList()
        private set
    internal var artifactRejections: Map<String, ArtifactRestoreRejection> = emptyMap()
        private set
    val rejectedArtifacts: Map<String, ArtifactRestoreFailure>
        get() = java.util.Map.copyOf(artifactRejections.mapValues { it.value.reason })
    var moduleWork: Map<String, ModuleCheckWork> = java.util.Map.copyOf(moduleWork)
        private set
    val nativeTargets: Map<String, CheckedNativeTarget> = java.util.Map.copyOf(nativeTargets)
    /** Module interface identities used to link symbols and their signed constructor entries. */
    val libraryOrigins: Map<String, String> by lazy {
        buildMap {
            for ((module, origin) in libraries) {
                val identity = (origin.moduleInterface ?: origin.file).hex
                for (symbol in module.exports) {
                    put(symbol.value, identity)
                    module.nominalClassOf(symbol)?.opaqueConstructor?.let { put(it.value, identity) }
                }
            }
        }
    }

    /** Application widths for public grouped factories, including erased final evidence. */
    val callableGroups: Map<String, List<Int>> by lazy {
        buildMap {
            for (pkg in reached.values) for (exports in pkg.names.values) for (export in exports) {
                val binding = export.binding
                val shape = binding.sourceShape as? DeclarationShape.Function ?: continue
                // Contracted effect workers already take every group in their primary signature.
                if (shape.parameterGroups.isEmpty() || binding.effectGroupWorker) continue
                val widths = shape.parameterGroups.toMutableList()
                widths[widths.lastIndex] += binding.finalRequirementNames.size
                put(binding.name.value, java.util.List.copyOf(widths))
            }
        }
    }

    /** Non-default method names for imported declarations, including their optional grouped entry. */
    val jvmNames: Map<String, Pair<String, String?>> = java.util.Map.copyOf(jvmNames)

    /** Receiver-qualified declarations have one more name component than their source package. */
    val memberSymbols: Set<String> by lazy {
        buildSet {
            for (pkg in reached.values) for (exports in pkg.names.values) for (export in exports) {
                if (export.binding.member != null) add(export.name.value)
            }
            for (module in reached.values.map(LogicPackage::module).distinct()) for (symbol in module.exports) {
                module.nominalClassOf(symbol)?.opaqueConstructor?.let { add(it.value) }
            }
        }
    }

    internal fun libraryPublicationOf(module: CheckedModule): String? = libraries[module]?.publication?.hex
    private fun libraryOwner(name: LName) = libraries.keys.singleOrNull { name in it.exports }
    internal fun libraryPublicationOf(symbol: LName): String? = libraryOwner(symbol)?.let(::libraryPublicationOf)
    internal fun proofOwnerOrNull(name: LName): CheckedModule? = libraries.keys.singleOrNull { it.ownsPublishedTheorem(name) }
    internal fun proofOwner(name: LName): CheckedModule =
        proofOwnerOrNull(name) ?: throw LogicInputError("missing or ambiguous publication for theorem '$name'")
    internal fun workerPublication(name: LName): Pair<CheckedModule, String> = libraries.workerPublication(name)

    internal fun proofDeclarations(references: Map<CheckedModule, Set<LName>>): List<ProofDeclarations> =
        libraries.map { (owner, origin) ->
            ProofDeclarations(origin.publication.hex, owner.name, owner.publishedCoreUsage(references))
        }.sortedWith(compareBy(ProofDeclarations::publication, ProofDeclarations::module))

    internal fun sourceWorkerOwner(name: LName): CheckedModule? =
        reached.values.map { it.module }.distinct().singleOrNull { it !in libraries && name in it.exports }

    internal fun trustedInterfacePublications(): List<TrustedInterfacePublication> =
        libraries.mapNotNull { (module, origin) ->
            val identity = origin.moduleInterface ?: return@mapNotNull null
            TrustedInterfacePublication(module.name, identity.hex, origin.file.hex)
        }.sortedBy(TrustedInterfacePublication::module)

    internal fun projectSourceDependencies(publication: ProjectPublication): Map<String, CheckedModule> =
        reached.filterKeys(publication::usesSourcePackage).mapValues { it.value.module }

    /** The installed identity of a unique public spelling, including aliases and re-exports. */
    fun declarationName(spelling: String): LName = selectExport(spelling).name

    /** Resolve an exported spelling to its original installed executable. */
    fun executable(entry: String): CheckedExecutable = selectExport(entry).executable()

    fun program(entry: String): CheckedProgram {
        val selected = selectExport(entry)
        return (selected.executable() as? CheckedExecutable.Pure)?.program ?: throw selected.nonExecutable()
    }

    fun effectExecutionEntry(entry: String): CheckedEffectExecutionEntry? {
        val selected = selectExport(entry)
        return selected.owner.effectExecutionEntryOf(selected.name)
    }

    fun effectRun(entry: String, arguments: List<LymTerm> = emptyList()): ComputationExecution {
        val selected = selectExport(entry)
        return selected.owner.effectRunOf(selected.name, arguments)
    }

    internal fun selectExport(symbol: String): CheckedDeclaration {
        val matches = if ('$' in symbol) {
            // An exact identity can disambiguate overloads, but never expands the public view.
            packages.asSequence().flatMap { it.names.values.asSequence().flatten() }
                .filter { it.name.value == symbol }.toList()
        } else {
            val qualifier = qualifyingPackage(symbol, packages.map(LogicPackage::name))
            if (qualifier == null) packages.flatMap { it.names[symbol].orEmpty() }
            else packages.single { it.name == qualifier }.names[symbol.removePrefix("$qualifier.")].orEmpty()
        }
        val found = matches.distinctBy { it.name }
        val binding = found.singleOrNull() ?: throw LogicInputError(
            if (found.isEmpty()) "unknown exported declaration '$symbol'"
            else "ambiguous declaration '$symbol': ${found.joinToString { it.name.value }}"
        )
        return CheckedDeclaration(binding.name, reached.getValue(binding.declaringPackage).module)
    }

    internal fun origin(name: LName): String? {
        for (pkg in reached.values) for ((path, symbols) in pkg.symbolsByFile) {
            if (symbols.any { it.name == name }) return path
        }
        return null
    }

    /** Attach the commit outcome before this result leaves the compilation request. */
    internal fun recordCachePublication(published: List<String>, failures: Map<String, ArtifactRestoreRejection>) {
        publishedModules = java.util.List.copyOf(published)
        artifactRejections = java.util.Map.copyOf(failures)
        if (published.isNotEmpty()) {
            val committed = published.toSet()
            moduleWork = java.util.Map.copyOf(moduleWork.mapValues { (name, work) ->
                if (name in committed) work.copy(cachePublications = 1) else work
            })
        }
    }
}

private fun qualifyingPackage(symbol: String, packages: Iterable<String>): String? =
    packages.asSequence().filter { it.isNotEmpty() && symbol.startsWith("$it.") }.maxByOrNull(String::length)

/** An executable selected from a library and the digest of its logical publication. */
class LibraryExecutable internal constructor(
    val executable: CheckedExecutable, val logicSha256: String, libraryOrigins: Map<String, String> = emptyMap(),
) {
    val libraryOrigins: Map<String, String> = java.util.Map.copyOf(libraryOrigins)
}

/** Checked target roots and dependency identities for one logical module publication. */
class LibraryTargets internal constructor(
    val logicSha256: String, val publicationId: String, programs: Map<String, CheckedExecutable>, publicClasses: List<RuntimeNominalType>,
    nominalTemplates: List<RuntimeNominalClassTemplate>, libraryOrigins: Map<String, String>,
    private val publication: ProjectPublication?, private val sourceDependencies: Map<String, CheckedModule>,
    trustedAxioms: List<String>, val callableGroups: Map<String, List<Int>>,
    val jvmNames: Map<String, Pair<String, String?>>,
    val memberSymbols: Set<String>, internal val moduleName: String,
) {
    val programs: Map<String, CheckedExecutable> = java.util.Collections.unmodifiableMap(LinkedHashMap(programs))
    val publicClasses: List<RuntimeNominalType> = java.util.List.copyOf(publicClasses)
    val nominalTemplates: List<RuntimeNominalClassTemplate> = java.util.List.copyOf(nominalTemplates)
    val libraryOrigins: Map<String, String> = java.util.Map.copyOf(libraryOrigins)
    val trustedAxioms: List<String> = java.util.List.copyOf(trustedAxioms)

    internal var exportedJvmNames: Map<String, Pair<String, String?>> = emptyMap()
        private set

    /** Record only spellings chosen for this publication's checked executable roots. */
    fun recordJvmNames(names: Map<String, Pair<String, String?>>) {
        require(programs.keys.containsAll(names.keys)) { "unexpected JVM export in the public interface" }
        check(exportedJvmNames.isEmpty()) { "JVM export names already recorded" }
        exportedJvmNames = java.util.Map.copyOf(names)
    }

    fun requirePublishedRuntimeDependencies(symbols: Sequence<String>) {
        publication?.requirePublishedDependencies(symbols.map(::LName), sourceDependencies, "JVM implementation")
    }
}

/** The digest of a published logical interface. */
class LibraryInterfacePublication internal constructor(val sha256: String)

/** Reuse the last successful source snapshot. Installed sessions can also recheck persisted candidates. */
class CompilationSession internal constructor(
    private val replayCache: ModuleReplayCache?,
    libraryInputs: List<LogicLibraryInput> = emptyList(),
    private val modules: List<SourceModule> = emptyList(),
    private val standardLibrary: InstalledStandardLibrary? = null,
    private val timings: CompilationTimings? = null,
    // The default for module checks. Explicit cold checks disable the distribution artifact.
    private val bundledPrelude: PreludeOrigin? = null,
    private val tacticLimits: TacticLimits = TacticLimits(),
    private val sharedSourcePrelude: AtomicReference<CheckedModuleSnapshot>? = null,
    workerInputs: List<ProofInput> = emptyList(),
) : AutoCloseable {
    constructor() : this(null, sharedSourcePrelude = checkedSourcePrelude)
    constructor(libraries: List<LogicLibraryInput>) : this(libraries, emptyList())
    constructor(libraries: List<LogicLibraryInput>, modules: List<SourceModule>) :
        this(null, libraries, modules.toList(), sharedSourcePrelude = checkedSourcePrelude)
    constructor(tacticLimits: TacticLimits, libraries: List<LogicLibraryInput> = emptyList(), modules: List<SourceModule> = emptyList()) :
        this(null, libraries, modules.toList(), tacticLimits = tacticLimits, sharedSourcePrelude = checkedSourcePrelude)

    companion object {
        private val checkedSourcePrelude = AtomicReference<CheckedModuleSnapshot>()

        // The CLI's exploded classpath has source resources and no installed replay recipe.
        private val expandedToolchain by lazy {
            BundledPreludeReplay::class.java.protectionDomain.codeSource?.location?.let { location ->
                location.protocol == "file" && Files.isDirectory(Path.of(location.toURI()))
            } == true
        }

        /** No local snapshots, project discovery or execution materials participate in an audit. */
        internal fun forProofAudit(records: List<PublishedLogicLibrary>, timings: CompilationTimings?): CompilationSession =
            CompilationSession(replayCache = null, bundledPrelude = PreludeOrigin.SOURCE, timings = timings,
                sharedSourcePrelude = checkedSourcePrelude.takeIf { expandedToolchain }).apply {
                selectedLibraries = selectLibraries(records)
            }

        fun installed(libraries: List<LogicLibraryInput> = emptyList()): CompilationSession = installed(libraries, emptyList())

        fun installed(libraries: List<LogicLibraryInput>, modules: List<SourceModule>): CompilationSession =
            CompilationSession(ModuleReplayCache.forInstallation(), libraries, modules.toList(), bundledPrelude = PreludeOrigin.PUBLICATION,
                sharedSourcePrelude = checkedSourcePrelude.takeIf { expandedToolchain })

        fun forProject(
            libraries: List<LogicLibraryInput>, standardLibrary: InstalledStandardLibrary?, persist: Boolean = true,
            timings: CompilationTimings? = null, tacticLimits: TacticLimits = TacticLimits(),
            verifyPrelude: Boolean = false,
        ): CompilationSession = forSources(libraries, standardLibrary, emptyList(), persist, timings, tacticLimits, verifyPrelude)

        internal fun forSources(
            libraries: List<LogicLibraryInput>, standardLibrary: InstalledStandardLibrary?, workers: List<ProofInput>,
            persist: Boolean = true, timings: CompilationTimings? = null, tacticLimits: TacticLimits = TacticLimits(),
            verifyPrelude: Boolean = false,
        ): CompilationSession = CompilationSession(
            if (persist) ModuleReplayCache.forInstallation() else null, libraries, standardLibrary = standardLibrary, timings = timings,
            bundledPrelude = when {
                !persist -> null
                verifyPrelude -> PreludeOrigin.SOURCE
                else -> PreludeOrigin.PUBLICATION
            }, tacticLimits = tacticLimits, workerInputs = workers,
            sharedSourcePrelude = checkedSourcePrelude.takeIf { persist && expandedToolchain },
        )
    }

    private class LibrarySelection(
        val inputPaths: Set<Path>,
        val byPackage: Map<String, PublishedLogicLibrary>,
    )

    private val workers = WorkerAttachment.readAll(workerInputs)
    private val workerPaths = workerInputs.map { it.file.toRealPath() }
    private var selectedLibraries = readLibraries(libraryInputs)
    private val libraryInputPaths get() = selectedLibraries.inputPaths
    private val libraries get() = selectedLibraries.byPackage

    private fun readLibraries(inputs: List<LogicLibraryInput>): LibrarySelection =
        selectLibraries(listOfNotNull(standardLibrary?.let { PublishedLogicLibrary.read(it) }) + inputs.map { PublishedLogicLibrary.read(it) })

    private fun selectLibraries(selected: List<PublishedLogicLibrary>): LibrarySelection {
        val inputPaths = linkedSetOf<Path>()
        val moduleOwners = mutableMapOf<String, PublishedLogicLibrary>()
        val byPackage = linkedMapOf<String, PublishedLogicLibrary>()
        fun register(owners: MutableMap<String, PublishedLogicLibrary>, kind: String, name: String, library: PublishedLogicLibrary) {
            val previous = owners.putIfAbsent(name, library) ?: return
            if (previous.fileIdentity != library.fileIdentity || previous.publication != library.publication) {
                library.reject("$kind '$name' is also provided by '${previous.origin}'")
            }
        }
        for (library in selected) {
            inputPaths.add(library.origin)
            for (name in library.contents.modules.keys) register(moduleOwners, "module", name, library)
            for (name in library.contents.packageModules.keys) register(byPackage, "package", name, library)
        }
        return LibrarySelection(inputPaths, byPackage)
    }

    private class Snapshot(
        val sources: Map<String, ParsedLogicSource> = emptyMap(),
        val modules: Map<String, CheckedModuleSnapshot> = emptyMap(),
    )

    /** Private archives capture fresh source submissions and may reuse their checked imports. */
    private fun Map<String, CheckedModuleSnapshot>.archiveDependencies() =
        filterValues { it.library != null || it.bundledPrelude != null }

    private var snapshot = Snapshot()
    private var checking = false
    private var closed = false

    /** Select a new set of pinned library inputs while keeping compatible checked snapshots. */
    @Synchronized fun replaceLibraries(libraries: List<LogicLibraryInput>) {
        check(!closed) { "compilation session is closed" }
        check(!checking) { "compilation session is already checking" }
        selectedLibraries = readLibraries(libraries)
    }

    fun check(
        files: List<Path>, roots: List<Path> = emptyList(), checkpoint: () -> Unit = {},
    ): CheckedCompilation = compile(files, roots, checkpoint, observations = null) { it }

    // Unlike elaborator observations, this records only work already required by a normal cached check.
    internal fun checkForReport(
        files: List<Path>, roots: List<Path>, module: String?, work: MutableList<DeclarationWork>?,
    ): CheckedCompilation = compile(files, roots, {}, observations = null, requestedModule = module, workTrace = work) { it }

    fun checkProject(plan: ProjectPlan, checkpoint: () -> Unit = {}): CheckedProject =
        compileProject(plan, checkpoint, observations = null) { CheckedProject(it, plan) }

    internal fun inspectProject(plan: ProjectPlan, observations: LogicObservations): CheckedCompilation =
        compileProject(plan, {}, observations) { it }

    private fun <T> compileProject(
        plan: ProjectPlan, checkpoint: () -> Unit, observations: LogicObservations?, finish: (CheckedCompilation) -> T,
    ): T {
        checkProjectInputs(plan)
        return compile(plan.sources, plan.roots, checkpoint, observations, project = plan, finish = finish)
    }

    private fun checkProjectInputs(plan: ProjectPlan) {
        plan.extension?.let {
            if (standardLibrary?.version != it.version) {
                projectError("project.extension", "LymStdlib release '${it.version}' is not selected for this compilation", it.span)
            }
        }
    }

    /** Build the packages of the requested files together as one named source module. */
    fun checkModule(
        name: String, files: List<Path>, roots: List<Path> = emptyList(), checkpoint: () -> Unit = {},
    ): CheckedCompilation = compile(files, roots, checkpoint, observations = null, requestedModule = name) { it }

    fun checkPrelude(checkpoint: () -> Unit = {}): CheckedCompilation =
        compile(emptyList(), emptyList(), checkpoint, observations = null, prelude = true) { it }

    /** Use the installed Prelude manifest to check workspace sources under [sourceRoot]. */
    fun checkPrelude(sourceRoot: Path, checkpoint: () -> Unit = {}): CheckedCompilation =
        compile(emptyList(), emptyList(), checkpoint, observations = null, prelude = true, preludeRoot = sourceRoot) { it }

    /** Check the Prelude manifest and report installed evidence for the selected source or package. */
    fun checkPreludeEvidence(
        sourceRoot: Path? = null, packageName: String? = null, source: String? = null, checkpoint: () -> Unit = {},
    ): PreludeEvidenceReport {
        if (source != null && packageName != null) throw LogicInputError("select a Prelude source or a package")
        return compile(emptyList(), emptyList(), checkpoint, observations = null, prelude = true, preludeRoot = sourceRoot) {
            it.preludeEvidence(packageName, source)
        }
    }

    /** Check the selected library package for a qualified export with no source inputs. */
    @Synchronized internal fun checkLibraryFor(symbol: String): CheckedCompilation {
        val owner = qualifyingPackage(symbol, libraries.keys)
            ?: throw LogicInputError("expected a qualified entry from a selected logic library: '$symbol'")
        return compile(emptyList(), emptyList(), {}, observations = null, packages = listOf(owner)) { it }
    }

    fun libraryExecutable(entry: String): LibraryExecutable {
        val checked = checkLibraryFor(entry)
        val selected = checked.selectExport(entry)
        val identity = checked.libraryOrigins[selected.name.value]
            ?: throw LogicInputError("no selected logic publication owns '${selected.name}'")
        val executable = selected.executable()
        // Check the standalone effect entry before returning the library selection.
        if (executable is CheckedExecutable.Effect) executable.entry
        return LibraryExecutable(executable, identity)
    }

    /** A diagnostic query may rebuild its observations in a private request. */
    internal fun inspect(
        files: List<Path>, roots: List<Path>, observations: LogicObservations, requestedModule: String? = null,
    ): CheckedCompilation = compile(files, roots, {}, observations, requestedModule = requestedModule) { it }

    internal fun lookupSource(file: Path, roots: List<Path>, spelling: String, module: String?): CheckedCompilation {
        val source = file.toRealPath()
        return compile(listOf(source), roots, {}, observations = null, requestedModule = module,
            sourceLookup = SourceDeclarationLookup(source.toString(), spelling)) { it }
    }

    @Synchronized fun publishInterface(
        files: List<Path>, roots: List<Path>, output: Path, module: String? = null,
        checkpoint: () -> Unit = {},
    ): LibraryInterfacePublication = publishSurface(files, roots, output, module, checkpoint, project = null)

    private fun auditPublication(checked: CheckedCompilation, contents: LogicLibraryContents, module: String): AuditPublication {
        val used = checked.trustedInterfacePublications().mapTo(hashSetOf()) { it.sha256 }
        return AuditPublication(contents, libraries.values.distinct().filter { it.fileIdentity.hex in used }, module)
    }

    /** The immutable checked Prelude is the only module shared with the issuing request. */
    private fun LogicLibraryCapture.checkPublishedInputs(
        records: List<PublishedLogicLibrary>, target: LName,
    ): CheckedCompilation = forProofAudit(records, timings).use { session ->
        verifiedPrelude?.let { prelude ->
            check(prelude.bundledPrelude == PreludeOrigin.SOURCE && prelude.importProviders.isEmpty() &&
                prelude.library == null && prelude.module.trustedAxioms.isEmpty())
            session.snapshot = Snapshot(modules = mapOf(prelude.module.name to prelude))
        }
        session.checkLibraryFor(target.value)
    }

    @Synchronized internal fun exportProof(
        target: String, files: List<Path>, roots: List<Path>, output: Path, module: String? = null,
        expectedPublication: String? = null, support: Boolean = false,
    ): ProofExportReceipt = publishLibraryInterface(files, roots, output, module, {}, kind = PublicationKind.PROOF) { capture, destination, checked ->
        val selected = if (support) {
            if (expectedPublication == null) throw LogicInputError("--support requires --publication SHA256")
            if (target.isBlank()) throw LogicInputError("expected an exact theorem identity for --support")
            val name = LName(target)
            // Only the defining module can supply a hidden theorem. Evidence export
            // also checks that the original interface actually includes its signature.
            val owner = checked.modules.singleOrNull { name !in it.exports && it.ownsDeclaration(name) }
                ?: throw LogicInputError("expected the exact identity of a local non-exported theorem for --support: '$target'")
            CheckedDeclaration(name, owner)
        } else checked.selectExport(target)
        val attachment = ProofAttachment.create(selected, auditPublication(checked, capture.contents(), selected.owner.name))
        val publication = attachment.publication.hex
        if (expectedPublication != null && expectedPublication != publication) {
            throw LogicInputError("publication mismatch for '${attachment.target}': expected $expectedPublication, got $publication")
        }
        val bytes = attachment.encode()
        timings.measurePhase("proof-preflight") {
            val decoded = ProofAttachment.decode(bytes, destination)
            val imported = capture.checkPublishedInputs(decoded.interfaces.auditLibraries(destination), selected.name)
            decoded.checkForExport(imported, selected.name, support)
        }
        val digest = capture.writeBytes(destination, bytes)
        ProofExportReceipt(attachment.target, publication, digest)
    }

    @Synchronized internal fun exportWorker(
        target: String, files: List<Path>, roots: List<Path>, output: Path, module: String?, expectedPublication: String,
    ): ProofExportReceipt = publishLibraryInterface(files, roots, output, module, {}, kind = PublicationKind.WORKER) { capture, destination, checked ->
        val selected = checked.selectExport(target)
        val contents = capture.contents()
        val surface = contents.modules[selected.owner.name]?.surface
        if (surface == null || selected.name !in surface.workerIdentities) {
            throw LogicInputError("no published linked computation for '${selected.name}'")
        }
        val published = auditPublication(checked, contents, selected.owner.name)
        val publication = published.publication
        if (expectedPublication != publication.hex) {
            throw LogicInputError("publication mismatch for '${selected.name}': expected $expectedPublication, got ${publication.hex}")
        }
        fun encode(name: LName, owner: CheckedModule): ByteArray =
            selectWorker(name, publication, capture.workers.getValue(owner.name), owner.workerEvidenceDeclarations(name)).encode()
        val bytes = encode(selected.name, selected.owner)
        // A local helper or hidden layout may be available only in the issuer's source environment.
        // Commit the output only if the serialized selection is sufficient on the public interface.
        timings.measurePhase("worker-preflight") {
            val records = published.select().auditLibraries(destination)
            val imported = capture.checkPublishedInputs(records, selected.name)
            WorkerVerification(imported::workerPublication, records) { name ->
                if (name == selected.name) WorkerAttachment.decode(bytes, destination)
                else {
                    val owner = checked.sourceWorkerOwner(name)
                    if (owner == null || owner.name !in capture.workers) workers[name]
                    else WorkerAttachment.decode(encode(name, owner), destination)
                }
            }.verify(selected.name)
        }
        val digest = capture.writeBytes(destination, bytes)
        ProofExportReceipt(selected.name, publication.hex, digest)
    }

    @Synchronized fun publishProjectInterface(
        project: ProjectPlan, output: Path, module: String? = null, checkpoint: () -> Unit = {},
    ): LibraryInterfacePublication = publishSurface(emptyList(), emptyList(), output, module, checkpoint, project)

    private fun publishSurface(
        files: List<Path>, roots: List<Path>, output: Path, module: String?, checkpoint: () -> Unit,
        project: ProjectPlan?,
    ): LibraryInterfacePublication = publishLibraryInterface(files, roots, output, module, checkpoint, project = project) { capture, destination, _ ->
        LibraryInterfacePublication(capture.write(destination))
    }

    /** Publish public class layouts and the selected programs. Empty [entries] selects every local public program. */
    @Synchronized fun <T> publishExecutables(
        files: List<Path>, roots: List<Path>, output: Path, entries: List<String> = emptyList(), module: String? = null,
        standardLibrarySources: StandardLibrarySources? = null, build: (LibraryTargets) -> T,
    ): Pair<String, T> = publishExecutableSurface(files, roots, output, entries, module, standardLibrarySources, project = null, build = build)

    @Synchronized fun <T> publishProjectExecutables(
        project: ProjectPlan, output: Path, entries: List<String> = emptyList(), module: String? = null,
        build: (LibraryTargets) -> T,
    ): Pair<String, T> = publishExecutableSurface(emptyList(), emptyList(), output, entries, module, standardLibrarySources = null,
        project = project, build = build)

    private fun <T> publishExecutableSurface(
        files: List<Path>, roots: List<Path>, output: Path, entries: List<String>, module: String?,
        standardLibrarySources: StandardLibrarySources?, project: ProjectPlan?, build: (LibraryTargets) -> T,
    ): Pair<String, T> = publishLibraryInterface(files, roots, output, module, {}, standardLibrarySources, project) { capture, destination, compilation ->
        capture.writePrepared(destination) {
            val bytes = LogicLibraryCodec.encode(capture.contents())
            val selected = compilation.libraryTargets(capture, entries, ArtifactIdentity.content(bytes).hex)
            val target = build(selected)
            LogicLibraryCodec.withJvmNames(bytes, selected.moduleName, selected.exportedJvmNames) to target
        }
    }

    private fun CheckedCompilation.libraryTargets(
        capture: LogicLibraryCapture, entries: List<String>, publicationId: String,
    ): LibraryTargets {
        val explicit = entries.map(::selectExport)
        for ((entry, selection) in entries.zip(explicit)) {
            if (selection.owner !in modules) throw LogicInputError("'$entry' is a re-export of another implementation")
        }
        val owner = explicit.firstOrNull()?.owner ?: modules.singleOrNull()
            ?: throw LogicInputError("select one source module or its public program entries")
        if (explicit.any { it.owner !== owner }) throw LogicInputError("library entries must belong to one source module")
        if (explicit.map { it.name }.toSet().size != explicit.size) throw LogicInputError("duplicate public library entry")

        val names = if (explicit.isEmpty()) owner.exports else explicit.map { it.name }
        val roots = owner.libraryExecutablesOf(names.sorted(), includeRuntimeDecisions = true, includeNominalConstructors = true)
        for (selection in explicit) if (selection.name !in roots) throw selection.nonExecutable()
        val classes = owner.publicRuntimeClasses()
        val templates = owner.publicRuntimeClassTemplates()
        if (roots.isEmpty() && classes.isEmpty() && templates.isEmpty()) {
            throw LogicInputError("module '${owner.name}' has no public executable declarations")
        }
        for (program in roots.values) if (program is CheckedExecutable.Effect) program.entry
        val publication = capture.project
        return LibraryTargets(capture.interfaceIdentity(owner.name), publicationId, roots.mapKeys { it.key.value }, classes, templates, libraryOrigins,
            publication, publication?.let(::projectSourceDependencies).orEmpty(), trustedAxioms(), callableGroups, jvmNames, memberSymbols, owner.name)
    }

    private fun <T> publishLibraryInterface(
        files: List<Path>, roots: List<Path>, output: Path, module: String?, checkpoint: () -> Unit,
        standardLibrarySources: StandardLibrarySources? = null, project: ProjectPlan? = null,
        kind: PublicationKind = PublicationKind.INTERFACE,
        finish: (LogicLibraryCapture, Path, CheckedCompilation) -> T,
    ): T {
        val destination = publicationDestination(output)
        val projectPublication = project?.let { plan ->
            require(files.isEmpty() && roots.isEmpty() && standardLibrarySources == null) {
                "select a publication project or supply source files"
            }
            checkProjectInputs(plan)
            plan.nativeSelections.values.firstOrNull()?.firstOrNull()?.let {
                projectError("project.native-target", "project native targets require an executable target selection", it.span)
            }
            ProjectPublication(plan, libraries.keys).also {
                if (it.packages.isEmpty()) throw LogicInputError("the root project has no named source packages to publish")
            }
        }
        val sources = project?.sources ?: files
        val inputs = (project?.packages?.values?.flatten() ?: files).map { it.toRealPath() } + libraryInputPaths + workerPaths +
            project?.projectDependencies?.keys.orEmpty() + listOfNotNull(standardLibrary?.jvmFile)
        val capture = LogicLibraryCapture(inputs, kind, projectPublication)
        capture.checkOutput(destination)
        val name = module ?: projectPublication?.packages?.first() ?: standardLibrarySources?.let { "LymStdlib" }
        return compile(sources, project?.roots ?: roots, checkpoint, observations = null, publication = capture, requestedModule = name,
            project = project, standardLibrarySources = standardLibrarySources) { compilation ->
            checkpoint()
            check(!closed) { "compilation session is closed" }
            timings.measurePhase("publication") { finish(capture, destination, compilation) }
        }
    }

    /** Publish the public logical interface for source consumers. */
    fun publish(files: List<Path>, roots: List<Path>, output: Path, checkpoint: () -> Unit = {}): String =
        publishInterface(files, roots, output, checkpoint = checkpoint).sha256

    /** Source-free local build state used by compiler replay and mutation fixtures. */
    @Synchronized fun writeLocalBuildSnapshot(
        files: List<Path>, roots: List<Path>, output: Path, checkpoint: () -> Unit = {},
    ): String {
        val destination = publicationDestination(output)
        val capture = LogicLibraryCapture(files.map { it.toRealPath() } + libraryInputPaths, PublicationKind.ARCHIVE)
        capture.checkOutput(destination)
        return compile(files, roots, checkpoint, observations = null, publication = capture) {
            checkpoint()
            check(!closed) { "compilation session is closed" }
            capture.write(destination)
        }
    }

    private fun publicationDestination(output: Path): Path {
        val normalized = output.toAbsolutePath().normalize()
        val parent = normalized.parent ?: throw LogicInputError("expected a library output file: $output")
        return parent.toRealPath().resolve(normalized.fileName)
    }

    @Synchronized private fun <T> compile(
        files: List<Path>, roots: List<Path>, checkpoint: () -> Unit, observations: LogicObservations?,
        publication: LogicLibraryCapture? = null,
        packages: List<String> = emptyList(),
        prelude: Boolean = false,
        requestedModule: String? = null,
        preludeRoot: Path? = null,
        project: ProjectPlan? = null,
        sourceLookup: SourceDeclarationLookup? = null,
        standardLibrarySources: StandardLibrarySources? = null,
        workTrace: MutableList<DeclarationWork>? = null,
        finish: (CheckedCompilation) -> T,
    ): T {
        check(!closed) { "compilation session is closed" }
        check(!checking) { "compilation session is already checking" }
        checking = true
        // A worker audit and a private build archive both need the original declaration submissions.
        val requiresSteps = publication?.requiresSteps == true
        // A deployment is a request-local input. Never restore or publish a module
        // under a source-only key when its linked entry uses a worker attachment.
        val reuse = observations == null && !requiresSteps && workers.isEmpty()
        val artifacts = if (reuse) replayCache?.Request() else null
        // Workspace goals and execution traces need no observations inside the bundled Prelude.
        // Observations never publish a snapshot, even after successfully checking the goal.
        val sharedPrelude = when {
            prelude || preludeRoot != null -> null
            observations == null -> sharedSourcePrelude
            observations.acceptsCheckedPrelude -> checkedSourcePrelude
            else -> null
        }
        try {
            val (result, next, sources) = timings.measurePhase("source-check") {
                checkpoint()
                val sources = timings.measurePhase("source-inputs") {
                    ModuleSources(files, roots, snapshot.sources, checkpoint, libraries.keys, modules, requestedModule,
                        preludeRoot = preludeRoot, project = project, nativeProject = project?.nativeSelections?.isNotEmpty() == true,
                        cacheProofGroups = reuse, standardLibrary = standardLibrarySources)
                }
                val local = when {
                    reuse -> snapshot.modules
                    requiresSteps -> snapshot.modules.archiveDependencies()
                    else -> emptyMap()
                }
                val bootstrap = sources.preludeModule.name
                val shared = sharedPrelude?.get()
                val previous = if (shared == null || bootstrap in local) local else {
                    // Share only the independent checked source module. A persistent client must
                    // derive its provider key under its own toolchain, never inherit another cache's key.
                    val provider = if (artifacts == null) shared else shared.copy(
                        artifactIdentity = artifacts.identity(bootstrap, true, shared.sources, emptyList(), TacticLimits()))
                    local + (bootstrap to provider)
                }
                val writable = sharedPrelude?.takeIf { shared == null && observations == null && replayCache == null }
                val publishPrelude: ((CheckedModuleSnapshot) -> Unit)? = writable?.let { slot ->
                    { installed ->
                        if (installed.bundledPrelude == PreludeOrigin.SOURCE && installed.importProviders.isEmpty() &&
                            installed.module.trustedAxioms.isEmpty() && installed.artifactIdentity == null) {
                            checkpoint()
                            check(!closed) { "compilation session is closed" }
                            // This standalone module has no inputs from the rest of the request.
                            slot.compareAndSet(null, installed)
                        }
                    }
                }
                val bootstrapOrigin = when {
                    observations?.acceptsCheckedPrelude == true -> PreludeOrigin.PUBLICATION
                    bundledPrelude == null || observations != null -> null
                    prelude || requiresSteps || publication?.checksEvidence == true -> PreludeOrigin.SOURCE
                    else -> bundledPrelude
                }
                val driver = ModuleChecker(sources, observations, previous, checkpoint, artifacts, libraries, publication, sourceLookup,
                    bundledPrelude = bootstrapOrigin, tacticLimits = tacticLimits,
                    onPreludeInstalled = publishPrelude, timings = timings, workTrace = workTrace, workers = workers)
                val requested = driver.checkRequested(if (prelude) sources.preludeModule.packages else packages)
                val nativeTargets = project?.let(driver::checkNativeTargets).orEmpty()
                checkpoint()
                check(!closed) { "compilation session is closed" }
                val result = driver.result(requested, nativeTargets, includePreludeInventory = prelude)
                val checked = driver.snapshot()
                if (publication?.checksEvidence == true) {
                    publication.verifiedPrelude = checked[bootstrap]?.takeIf { it.bundledPrelude == PreludeOrigin.SOURCE }
                }
                val next = when {
                    reuse -> Snapshot(sources.snapshot(), checked)
                    requiresSteps -> Snapshot(snapshot.sources,
                        snapshot.modules.filterValues { it.library == null } + checked.archiveDependencies())
                    else -> snapshot
                }
                Triple(result, next, sources)
            }
            fun commit(moveOutput: () -> Unit) {
                fun requireCurrent() {
                    sources.requireCurrent()
                    checkpoint()
                    check(!closed) { "compilation session is closed" }
                }
                if (artifacts == null) {
                    requireCurrent()
                    moveOutput()
                } else {
                    val published = timings.measurePhase("cache-publish") { artifacts.publish(::requireCurrent, moveOutput) }
                    result.recordCachePublication(published, artifacts.failures())
                }
            }
            publication?.commitWith(::commit)
            val completed = finish(result)
            if (publication == null) commit {}
            snapshot = next
            return completed
        } finally {
            try {
                artifacts?.close()
            } finally {
                checking = false
            }
        }
    }

    @Synchronized override fun close() {
        snapshot = Snapshot()
        closed = true
    }
}
