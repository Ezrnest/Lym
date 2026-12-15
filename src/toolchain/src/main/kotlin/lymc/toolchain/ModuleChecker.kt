package lymc.toolchain

import java.io.IOException
import java.nio.file.Path
import lymc.artifact.ArtifactIdentity
import lymc.artifact.jvmRuntime
import lymc.elab.*
import lymc.installation.CheckedModule
import lymc.installation.CheckedExecutable
import lymc.installation.CheckedProgram
import lymc.installation.DecisionBindingException
import lymc.installation.EffectPostconditionException
import lymc.installation.EffectProofs
import lymc.installation.InstallationFileScope
import lymc.installation.InstallationTransaction
import lymc.installation.ModuleInstallation
import lymc.installation.NominalMemberDeclaration
import lymc.installation.NominalMemberScope
import lymc.installation.PreludeOrigin
import lymc.installation.ProgramPostconditionException
import lymc.installation.RecursiveEffectWorker
import lymc.installation.ScopedProofSearch
import lymc.core.LRecordClass
import lymc.core.CoreKernelException
import lymc.core.CorePositivityException
import lymc.core.CorePrelude
import lymc.core.CoreResourceException
import lymc.core.LName
import lymc.core.UncheckedInductiveBlock
import lymc.core.UncheckedRecordClass
import lymc.frontend.SourceSpan
import lymc.frontend.TacticLimits
import lymc.frontend.ast.*
import lymc.frontend.project.ProjectPlan
import lymc.intrinsic.BuiltinIntrinsic
import lymc.intrinsic.FixedWidthInteger
import lymc.intrinsic.FixedWidthIntrinsic
import lymc.intrinsic.IntrinsicOperation
import lymc.intrinsic.ScalarOpcode
import lymc.signature.privatePreludeSpelling
import lymc.signature.preludeName

private val fixedWidthResources = FixedWidthInteger.entries.associateBy { "lym/core/${it.sourceName}.lymx" }
private val fixedWidthIntrinsics = fixedWidthResources.mapValues { (_, kind) ->
    val prefix = "lym.core.${kind.sourceName.lowercase()}"
    buildMap<LName, IntrinsicOperation> {
        fun bind(suffix: String, opcode: ScalarOpcode) {
            put(preludeName(prefix + suffix), FixedWidthIntrinsic(kind, opcode))
        }
        bind("Add", ScalarOpcode.ADD)
        bind("Subtract", ScalarOpcode.SUBTRACT)
        bind("Multiply", ScalarOpcode.MULTIPLY)
        bind("Negate", ScalarOpcode.NEGATE)
        bind("Less", ScalarOpcode.LESS)
        bind("LessEqual", ScalarOpcode.LESS_EQUAL)
        bind("Equal", ScalarOpcode.EQUAL)
        bind("FromIntWrapping", ScalarOpcode.WRAP)
        if (kind == FixedWidthInteger.UINT16) {
            bind("ToNat", ScalarOpcode.TO_EXACT)
            bind("DivRem", ScalarOpcode.DIVREM)
        } else {
            bind("ToInt", ScalarOpcode.TO_EXACT)
            bind("DivRemNonzero", ScalarOpcode.DIVREM)
        }
    }
}

private val preludeIntrinsics = mapOf<String, Map<LName, IntrinsicOperation>>(
    "lym/core/Float64.lymx" to mapOf(
        preludeName("lym.core.float64Zero") to BuiltinIntrinsic.FLOAT64_ZERO,
        preludeName("lym.core.float64Infinity") to BuiltinIntrinsic.FLOAT64_INFINITY,
        LName("lym.core.float64Negate") to BuiltinIntrinsic.FLOAT64_NEGATE,
        preludeName("lym.core.float64Compare") to BuiltinIntrinsic.FLOAT64_COMPARE,
        LName("lym.core.float64Equal") to BuiltinIntrinsic.FLOAT64_VALUE_EQUAL,
        preludeName("lym.core.float64NumericEqual") to BuiltinIntrinsic.FLOAT64_EQUAL,
        LName("lym.core.float64Less") to BuiltinIntrinsic.FLOAT64_LESS,
        LName("lym.core.float64LessEqual") to BuiltinIntrinsic.FLOAT64_LE,
    ),
    "lym/core/Float64Arithmetic.lymx" to mapOf(
        LName("lym.core.float64Add") to BuiltinIntrinsic.FLOAT64_ADD,
        LName("lym.core.float64Subtract") to BuiltinIntrinsic.FLOAT64_SUBTRACT,
        LName("lym.core.float64Multiply") to BuiltinIntrinsic.FLOAT64_MULTIPLY,
        LName("lym.core.float64Divide") to BuiltinIntrinsic.FLOAT64_DIVIDE,
    ),
    "lym/core/Float64Conversions.lymx" to mapOf(
        preludeName("lym.core.float64FromNat") to BuiltinIntrinsic.FLOAT64_FROM_NAT,
        preludeName("lym.core.float64FromInt") to BuiltinIntrinsic.FLOAT64_FROM_INT,
        preludeName("lym.core.float64FromDecimal") to BuiltinIntrinsic.FLOAT64_FROM_DECIMAL,
        preludeName("lym.core.float64TruncateToInt") to BuiltinIntrinsic.FLOAT64_TRUNCATE_TO_INT,
        preludeName("lym.core.float64ToIntExact") to BuiltinIntrinsic.FLOAT64_TO_INT_EXACT,
        preludeName("lym.core.float64ToNatExact") to BuiltinIntrinsic.FLOAT64_TO_NAT_EXACT,
    ),
    "lym/math/int/Arithmetic.lymx" to mapOf(
        preludeName("lym.math.int.intFromDifference") to BuiltinIntrinsic.INT_DIFFERENCE,
    ),
    "lym/math/int/Division.lymx" to mapOf(
        preludeName("lym.math.int.intDivRem") to BuiltinIntrinsic.INT_DIVREM,
    ),
    "lym/math/int/EuclideanDivision.lym" to mapOf(
        LName("lym.math.int.intDivide") to BuiltinIntrinsic.INT_DIVIDE,
        LName("lym.math.int.intRemainder") to BuiltinIntrinsic.INT_REMAINDER,
    ),
    "lym/math/int/TruncatingDivision.lymx" to mapOf(
        preludeName("lym.math.int.intTruncatingDivRem") to BuiltinIntrinsic.INT_TRUNCATING_DIVREM,
    ),
    "lym/math/nat/Arithmetic.lymx" to mapOf(
        LName("lym.math.nat.plus") to BuiltinIntrinsic.NAT_ADD,
        LName("lym.math.nat.times") to BuiltinIntrinsic.NAT_MULTIPLY,
        LName("lym.math.nat.minus") to BuiltinIntrinsic.NAT_SUBTRACT,
        preludeName("lym.math.nat.natMinimum") to BuiltinIntrinsic.NAT_MINIMUM,
    ),
    "lym/math/nat/Division.lym" to mapOf(
        LName("lym.math.nat.natDivide") to BuiltinIntrinsic.NAT_DIVIDE,
        LName("lym.math.nat.natRemainder") to BuiltinIntrinsic.NAT_REMAINDER,
    ),
    "lym/math/nat/compare/Basic.lymx" to mapOf(
        LName("lym.math.nat.compare.natEqual") to BuiltinIntrinsic.NAT_EQUAL,
        preludeName("lym.math.nat.compare.natPredecessor") to BuiltinIntrinsic.NAT_PREDECESSOR,
    ),
    "lym/math/nat/divrem/Basic.lymx" to mapOf(
        preludeName("lym.math.nat.divrem.natDivRemValues") to BuiltinIntrinsic.NAT_DIVREM,
        preludeName("lym.math.nat.divrem.natDivRemSuccValues") to BuiltinIntrinsic.NAT_DIVREM_SUCC,
    ),
    "lym/math/nat/order/Basic.lymx" to mapOf(
        LName("lym.math.nat.order.natLeBool") to BuiltinIntrinsic.NAT_LE,
    ),
    "lym/text/Basic.lymx" to mapOf(
        preludeName("lym.text.textLength") to BuiltinIntrinsic.TEXT_LENGTH,
        preludeName("lym.text.textConcat") to BuiltinIntrinsic.TEXT_CONCAT,
        LName("lym.text.textEqual") to BuiltinIntrinsic.TEXT_EQUAL,
        preludeName("lym.text.textTake") to BuiltinIntrinsic.TEXT_TAKE,
        preludeName("lym.text.textDrop") to BuiltinIntrinsic.TEXT_DROP,
        preludeName("lym.text.textGet") to BuiltinIntrinsic.TEXT_GET,
        preludeName("lym.text.textGetOrNone") to BuiltinIntrinsic.TEXT_GET_OPTION,
        preludeName("lym.text.textSubstring") to BuiltinIntrinsic.TEXT_SUBSTRING,
    ),
) + fixedWidthIntrinsics

internal data class LogicPackage(
    val name: String,
    val module: CheckedModule,
    val names: Map<String, List<Export>>,
    val symbolsByFile: Map<String, List<LogicSymbol>>,
)

internal data class SourceDeclarationLookup(val source: String, val spelling: String)

/** File pins select inputs, publications bind proofs, module interfaces identify executable imports. */
internal data class LibraryOrigin(
    val file: ArtifactIdentity, val publication: ArtifactIdentity, val moduleInterface: ArtifactIdentity?,
)

internal data class CheckedModuleSnapshot(
    val sources: List<LogicSourceRevision>,
    val importProviders: List<CheckedModule>,
    val packages: Map<String, LogicPackage>,
    val artifactIdentity: ArtifactIdentity?,
    val library: LibraryOrigin? = null,
    val bundledPrelude: PreludeOrigin? = null,
    val proofGroups: List<ProofGroupReplay> = emptyList(),
    val sourceInterfaceIdentity: Lazy<ArtifactIdentity?>? = null,
) {
    val module: CheckedModule get() = packages.values.first().module
}

/** Check the requested packages and select an exported ordinary program. */
fun checkApplication(
    files: List<Path>, roots: List<Path>, entry: String, libraries: List<LogicLibraryInput> = emptyList(),
): CheckedProgram = CompilationSession.installed(libraries).use { it.check(files, roots).program(entry) }

private const val quotientSource = "lym/core/Quot.lymx"

internal class ModuleChecker(
    private val sources: ModuleSources,
    private val observations: LogicObservations? = null,
    private val previous: Map<String, CheckedModuleSnapshot> = emptyMap(),
    private val checkpoint: () -> Unit = {},
    private val artifacts: ModuleReplayCache.Request? = null,
    private val libraries: Map<String, PublishedLogicLibrary> = emptyMap(),
    private val publication: LogicLibraryCapture? = null,
    private val sourceLookup: SourceDeclarationLookup? = null,
    private val bundledPrelude: PreludeOrigin? = null,
    private val capturePrelude: ((BundledPreludeReplay) -> Unit)? = null,
    private val tacticLimits: TacticLimits = TacticLimits(),
    private val onPreludeInstalled: ((CheckedModuleSnapshot) -> Unit)? = null,
    private val timings: CompilationTimings? = null,
    private val workTrace: MutableList<DeclarationWork>? = null,
    private val workers: Map<LName, WorkerAttachment> = emptyMap(),
) {
    private val complete = linkedMapOf<String, CheckedModuleSnapshot>()
    private fun installedLibraries(): Map<CheckedModule, LibraryOrigin> =
        complete.values.mapNotNull { snapshot -> snapshot.library?.let { snapshot.module to it } }.toMap()
    private val usedWorkers = hashSetOf<LName>()
    private val installation = if (libraries.isEmpty()) ModuleInstallation() else {
        val verifier = WorkerVerification({ installedLibraries().workerPublication(it) }, libraries.values.distinct()) { name ->
            usedWorkers.add(name)
            workers[name]
        }
        ModuleInstallation(verifier::verify)
    }
    private val reused = linkedSetOf<String>()
    private val restored = linkedSetOf<String>()
    private val imported = linkedSetOf<String>()
    private val active = linkedSetOf<String>()
    private val publishedModuleNames = libraries.values.distinct().flatMapTo(mutableSetOf()) { it.contents.modules.keys }
    private val bootstrapIdentities = mutableMapOf<String, ArtifactIdentity>()
    private val preludeExportPackages by lazy {
        buildMap {
            for (pkg in complete.getValue(sources.preludeModule.name).packages.values) {
                for (overloads in pkg.names.values) for (symbol in overloads) {
                    if (symbol.declaringPackage == pkg.name) put(symbol.name, pkg.name)
                }
            }
        }
    }
    // A fully reused or replayed request never needs elaborator metadata.
    private val pendingSymbols = mutableListOf<Map<String, List<LogicSymbol>>>()
    private val implicitParameters = mutableMapOf<LName, Int>()
    private val primaryConstructors = mutableSetOf<LName>()
    private val dictionaryOutputs = mutableMapOf<LName, Set<Int>>()
    private val jvmNames = mutableMapOf<String, Pair<String, String?>>()
    private val sourceWork = mutableMapOf<String, SourceModuleWork>()
    private val nativeScopes = mutableMapOf<String, LogicModuleScope>()
    private var sourceMatch: CheckedDeclaration? = null

    fun checkRequested(packages: List<String> = emptyList()): List<LogicPackage> {
        val checked = (sources.requested.map { it.packageName.orEmpty() } + packages).distinct().map { check(it) }
        workers.keys.firstOrNull { it !in usedWorkers }?.let { throw LogicInputError("unrelated worker for '$it'") }
        return checked
    }

    fun snapshot(): Map<String, CheckedModuleSnapshot> = complete.toMap()

    fun checkNativeTargets(project: ProjectPlan): Map<String, CheckedNativeTarget> {
        if (project.nativeSelections.isEmpty()) return emptyMap()
        val archives = mutableMapOf<Pair<Path, String>, PinnedNativeArchive>()
        val bindings = mutableMapOf<String, CheckedNativeBinding>()
        val selected = project.nativeSelections.mapValues { (target, selections) ->
            val references = mutableSetOf<LName>()
            val assumptions = mutableSetOf<LName>()
            selections.map { selection ->
                checkpoint()
                fun reject(message: String): Nothing = projectError("project.native-target", message, selection.span)
                val binding = bindings.getOrPut(selection.binding) {
                    checkedNativeBinding(project, selection.binding, selection.span, archives, ::reject)
                }
                if (!references.add(binding.reference.name)) {
                    reject("target '$target' selects multiple native bindings for '${binding.reference.name}'")
                }
                if (!assumptions.add(binding.assumption)) reject("duplicate native equivalence assumption '${binding.assumption}'")
                binding
            }
        }
        val sourceAxioms = complete.values.flatMapTo(sortedSetOf()) { it.module.trustedAxioms }
        val sourceBuild = ArtifactIdentity.build("v0.43 native target source build") {
            jvmRuntime()
            count(complete.size)
            for ((name, snapshot) in complete.toSortedMap()) {
                text(name)
                flag(snapshot.library != null)
                snapshot.library?.file?.let(::hash)
                count(snapshot.sources.size)
                for (revision in snapshot.sources.sortedBy(LogicSourceRevision::path)) {
                    text(revision.path)
                    hash(ArtifactIdentity.parse(revision.digest))
                }
            }
            count(sourceAxioms.size)
            sourceAxioms.forEach { text(it.value) }
        }
        return selected.mapValues { (target, bindings) ->
            val run = project.runTargets.getValue(target)
            val entry = run.checkedEntry(complete.values.asSequence().flatMap { it.packages.values })
            val identity = ArtifactIdentity.build("v0.43 native execution target") {
                hash(sourceBuild)
                text(target)
                path(run.entry.path)
                text(entry.name.value)
                count(bindings.size)
                for (binding in bindings.sortedBy(CheckedNativeBinding::name)) {
                    text(binding.name)
                    text(binding.assumption.value)
                    text(binding.reference.name.value)
                    text(binding.owner)
                    text(binding.method)
                    count(binding.descriptors.size)
                    binding.descriptors.forEach(::text)
                    hash(ArtifactIdentity.parse(binding.sha256))
                }
            }
            CheckedNativeTarget(target, identity.hex, bindings, sourceAxioms)
        }
    }

    private fun checkedNativeBinding(
        project: ProjectPlan, name: String, span: SourceSpan, archives: MutableMap<Pair<Path, String>, PinnedNativeArchive>,
        reject: (String) -> Nothing,
    ): CheckedNativeBinding {
        val packageName = name.substringBeforeLast('.')
        if (packageName !in project.packageOwners) reject("unknown native binding '$name'")
        val module = check(packageName, span).module
        val scope = nativeScopes[packageName] ?: reject("unknown native binding '$name'")
        val spelling = name.substringAfterLast('.')
        val declarations = scope.files.filter { it.packageName == packageName }.flatMap { file ->
            file.nativeBindings.filter { it.name == spelling }.map { file to it }
        }
        val (file, binding) = declarations.singleOrNull()
            ?: reject(if (declarations.isEmpty()) "unknown native binding '$name'" else "duplicate native binding '$name'")
        val elaborator = SourceElaborator(file, scope.imports.getValue(file),
            packageNames = scope.scopes.getValue(packageName).shared,
            declarationSymbols = scope.declarationSymbols.getValue(file))
        val reference = elaborator.checkedLexicalNames(binding.reference) { owner, member ->
            module.hasCheckedFamilyMember(owner, member, elaborator::lexicallyVisible)
        }.singleOrNull()
            ?: reject("native reference '${binding.reference}' must select one visible checked function")
        val executable = complete.values.firstNotNullOfOrNull { it.module.localExecutableOf(reference) } as? CheckedExecutable.Pure
            ?: reject("native reference '${binding.reference}' requires an ordinary checked function with a body")
        if (executable.program.sir.universeParameters.isNotEmpty() || executable.program.sir.genericParameterCount != 0) {
            reject("native reference '${binding.reference}' requires a monomorphic function")
        }
        val assumption = LName("$packageName.${binding.axiom}")
        if (assumption in module.trustedAxioms) reject("duplicate native equivalence assumption '$assumption'")
        val function = try {
            executable.libraryFunction
        } catch (failure: CoreKernelException) {
            reject("invalid native reference '${binding.reference}': ${failure.message}")
        }
        return checkNativeBinding(binding, packageName, function, archives, reject)
    }

    fun result(
        requested: List<LogicPackage>, nativeTargets: Map<String, CheckedNativeTarget>,
        includePreludeInventory: Boolean,
    ): CheckedCompilation {
        return CheckedCompilation(
            requested, complete.values.flatMap { it.packages.values }.associateBy(LogicPackage::name),
            complete.keys.filter { it in sourceWork },
            reused.toList(), restored.toList(),
            imported.toList(),
            installedLibraries(),
            complete.keys.associateWith { name ->
                val work = sourceWork[name]
                ModuleCheckWork(work?.elaborationAttempts ?: 0, work?.generatedContractConditions ?: 0,
                    cachePublications = 0, replayedProofGroups = work?.replayedProofGroups ?: 0)
            },
            jvmNames,
            sources.workspacePrelude,
            sourceMatch,
            nativeTargets,
            if (includePreludeInventory) sources.preludeInventory(complete.getValue(sources.preludeModule.name).sources) else null,
        )
    }

    fun check(name: String, from: SourceSpan? = null): LogicPackage {
        checkpoint()
        val library = libraries[name]
        val claim = library?.contents?.packageModules?.getValue(name)
        val source = if (claim == null) sources.moduleFor(name) else null
        val moduleName = claim?.name ?: checkNotNull(source).name
        if (source != null && moduleName in publishedModuleNames) {
            throw LogicInputError("module '$moduleName' has both a source and a published provider")
        }
        val snapshot = complete[moduleName] ?: run {
            if (!active.add(moduleName)) {
                throw LogicInputError("$from: cyclic logical imports: ${(active.toList() + moduleName).joinToString(" -> ")}")
            }
            try {
                val checked = if (source != null) checkSourceModule(source) else checkPublished(checkNotNull(library), checkNotNull(claim))
                checked.also {
                    if (source?.isPrelude == true) onPreludeInstalled?.invoke(it)
                    complete[moduleName] = it
                    if (claim != null && claim.surface == null) publication?.takeUnless { it.publicOnly }?.record(claim)
                }
            } finally {
                active.remove(moduleName)
            }
        }
        if (source?.isToolchainOwned == true && publication != null) publication.bootstrap[name] = bootstrapIdentity(source)
        return snapshot.packages.getValue(name)
    }

    private fun checkSourceModule(source: LogicSourceModule): CheckedModuleSnapshot {
        // An imported signature cannot supply local evidence, even when the sources match.
        val cached = previous[source.name]?.takeIf {
            (artifacts == null || it.artifactIdentity != null) &&
                (it.bundledPrelude != PreludeOrigin.PUBLICATION || bundledPrelude == PreludeOrigin.PUBLICATION)
        }
        // Bundled Prelude sources and their manifest belong to this session's immutable class loader.
        val measurePrelude = if (source.isPrelude) timings else null
        val bundled = sources.isResourcePrelude(source)
        if (cached?.bundledPrelude != null && bundled) {
            return measurePrelude.measurePhase("prelude-reuse") { reuse(source.name, cached) }
        }
        if (bundled && bundledPrelude != null) {
            val image = measurePrelude.measurePhase("prelude-decode") { BundledPreludeReplay.load(sources, bundledPrelude) }
            if (image != null) return importPrelude(image, bundledPrelude)
        }
        val dependencies = linkedMapOf<String, LogicPackage>()
        fun external(name: String, from: SourceSpan?): Map<String, List<Export>> {
            if (source.isPrelude) throw LogicInputError("$from: Prelude module has no source for package '$name'")
            if (source.isToolchainOwned && !sources.isToolchainPackage(name)) {
                throw LogicInputError("$from: opt-in module '${source.name}' cannot depend on non-toolchain package '$name'")
            }
            return dependencies.getOrPut(name) { check(name, from) }.names
        }
        if (!source.isPrelude) external("lym.core", null)
        val inputs = measurePrelude.measurePhase("prelude-read-parse") {
            val headers = source.packages.associateWith(sources::packageSources)
            parseWithOperatorImports(headers, sources::packageFor, ::external)
        }
        for ((name, files) in inputs) {
            if (files.isEmpty()) throw LogicInputError("module '${source.name}' has no source for package '$name'")
        }
        val programs = inputs.mapValues { (_, files) -> files.map { it.program } }
        val parsed = inputs.values.flatten()
        val revisions = parsed.map { it.revision }
        if (source.isPrelude && programs.values.any { files -> files.any { it.isTrusted } }) {
            throw LogicInputError("trusted Prelude sources require a separate module with explicit imports")
        }
        val plan = measurePrelude.measurePhase("prelude-scope") {
            LogicModuleScope(programs, sources::packageFor, ::external)
        }
        if (plan.files.any { it.nativeBindings.isNotEmpty() }) source.packages.forEach { nativeScopes[it] = plan }
        val providers = dependencies.values.map(LogicPackage::module).distinct()
        val projectPublication = publication?.project
        val capture = publication.takeUnless { source.isToolchainOwned ||
            projectPublication != null && source.packages.none(projectPublication.packages::contains) }
        if (cached != null && cached.sources == revisions && cached.importProviders == providers) {
            findSourceDeclaration(plan, cached.module)
            if (capture != null) captureSource(capture, source, plan, dependencies, cached, emptyList())
            return reuse(source.name, cached)
        }
        val scopes = plan.scopes.values
        scopes.forEach { pendingSymbols.add(it.symbolsByFile) }
        val fileScopes = scopes.flatMap { it.files }
        val resourceOrigins = if (bundled) fileScopes.map { it.origin } else emptyList()
        val quotientOrigin = sources.workspacePrelude?.resolve(quotientSource)?.toString() ?: quotientSource
        val quotientFile = if (source.isPrelude) fileScopes.indexOfFirst { it.origin == quotientOrigin } else -1
        val recursiveGroups = plan.files.map(Program::recursiveEffectGroups)
        val origin = if (source.isPrelude) PreludeOrigin.SOURCE else null
        fun install(poll: () -> Unit, build: InstallationTransaction.(List<InstallationFileScope>) -> Unit): CheckedModule =
            measurePrelude.measurePhase("prelude-install") {
                installModule(source.name, providers, scopes, poll, plan.decisionReexports, origin, build)
            }

        val sourceTacticLimits = if (source.isToolchainOwned) TacticLimits() else tacticLimits
        val imports = if (artifacts != null) providers.map {
            val provider = complete.getValue(it.name)
            provider.sourceInterfaceIdentity?.value ?: checkNotNull(provider.artifactIdentity)
        } else emptyList()
        val identity = artifacts?.identity(source.name, source.isPrelude, revisions, imports, sourceTacticLimits)
        val restoredModule = if (identity != null) {
            restore(source.name, artifacts, identity, fileScopes, recursiveGroups, resourceOrigins, quotientFile, ::install)
        } else null
        val collectSteps = identity != null || capture?.requiresSteps == true || (bundled && capturePrelude != null)
        val steps = if (restoredModule == null && collectSteps) mutableListOf<ModuleReplayStep>() else null
        var checkedGroups: List<ProofGroupReplay> = emptyList()
        val module = if (restoredModule != null) {
            restored.add(source.name)
            restoredModule
        } else {
            val work = SourceModuleWork(source.name, if (source.isToolchainOwned) null else workTrace)
            sourceWork[source.name] = work
            val prelude = complete["<prelude>"]
            val hasGroups = sources.cacheProofGroups && prelude != null && parsed.any { it.proofGroupSources.isNotEmpty() }
            val groupIdentity = if (hasGroups && artifacts != null) {
                artifacts.proofGroupIdentity(source.name, revisions.map { Path.of(it.path).parent }.distinct().sorted(),
                    providers.map(CheckedModule::name), checkNotNull(prelude.artifactIdentity), sourceTacticLimits)
            } else null
            val groups = if (hasGroups) {
                val previousGroups = if (groupIdentity != null) checkNotNull(artifacts).loadProofGroups(groupIdentity)
                    else if (previous["<prelude>"]?.module === prelude.module) cached?.proofGroups.orEmpty() else emptyList()
                ProofGroupWork(previousGroups, parsed.map(ParsedLogicSource::proofGroupSources))
            } else null
            install(checkpoint) { sessions ->
                checkSources(plan, sessions, source.isPrelude, recursiveGroups, steps, work, groups, resourceOrigins, quotientFile,
                    sourceTacticLimits)
            }.also {
                if (identity != null) artifacts.stage(source.name, identity, checkNotNull(steps))
                if (groups != null && artifacts == null) checkedGroups = groups.checked.toList()
                if (groupIdentity != null) groups?.changedRecords()?.let {
                    checkNotNull(artifacts).stageProofGroups(source.name, groupIdentity, it)
                }
            }
        }
        val unavailable = scopes.asSequence().flatMap { it.symbolsByFile.values.asSequence().flatten() }
            .filter { symbol -> symbol.checkedFamilyMemberOf?.let {
                !module.hasCheckedFamilyMember(it, symbol.name) { symbol.visibility != Visibility.PUBLIC }
            } == true }
            .mapTo(mutableSetOf(), LogicSymbol::name)
        plan.requireAvailableImports(unavailable)
        check(module.exports == scopes.flatMapTo(mutableSetOf()) { it.publicNames } - unavailable) {
            "checked exports of '${source.name}' differ from the source interface"
        }
        val exports = plan.exports.mapValues { (_, bindings) -> bindings.withoutUnavailable(unavailable) }
        val packages = exports.mapValues { (name, names) ->
            LogicPackage(name, module, names, plan.scopes.getValue(name).symbolsByFile.withoutUnavailableSymbols(unavailable))
        }
        findSourceDeclaration(plan, module)
        val sourceInterfaceIdentity = if (artifacts != null && !source.isToolchainOwned && parsed.any { it.opaqueEffectBodies.isNotEmpty() }) {
            val opaqueWorkers = parsed.flatMap { file ->
                val symbols = plan.declarationSymbols.getValue(file.program)
                file.opaqueEffectBodies.map { index -> symbols[index].first().name }
            }
            sourceEffectInterfaceIdentity(module, opaqueWorkers, parsed.map(ParsedLogicSource::interfaceRevision), imports)
        } else null
        val snapshot = CheckedModuleSnapshot(revisions, providers, packages, identity, bundledPrelude = origin.takeIf { bundled },
            proofGroups = checkedGroups, sourceInterfaceIdentity = sourceInterfaceIdentity)
        if (bundled && capturePrelude != null) {
            check(module.trustedAxioms.isEmpty()) { "the constructive Prelude cannot publish axioms" }
            val schedule = checkNotNull(steps)
            check(schedule.sourceMismatch(fileScopes, recursiveGroups) == null)
            val claim = PublishedLogicModule(source.name, emptyList(), snapshot.publishedPackages(plan, publicOnly = false), schedule)
            capturePrelude(BundledPreludeReplay(revisions, claim, module.kernelRules.sorted()))
        }
        if (capture != null) captureSource(capture, source, plan, dependencies, snapshot, steps.orEmpty())
        return snapshot
    }

    private fun CheckedModuleSnapshot.publishedPackages(plan: LogicModuleScope, publicOnly: Boolean) =
        packages.mapValues { (name, pkg) ->
            val aliases = pkg.names.flatMap { (spelling, bindings) ->
                bindings.filter { it.declaringPackage != name }.map { LibraryAlias(spelling, it.name, it.declaringPackage) }
            }
            val files = plan.scopes.getValue(name).files
            val publishedFiles = if (publicOnly) listOf(ReplayFileScope(name,
                files.flatMap { it.declarations }.mapNotNull { symbols ->
                    symbols.filter { it.visibility == Visibility.PUBLIC && it.name in module.exports }.takeIf { it.isNotEmpty() }
                }, emptySet(), emptySet())) else files
            PublishedLogicPackage(name, publishedFiles, aliases)
        }

    private fun captureSource(
        capture: LogicLibraryCapture, source: LogicSourceModule, plan: LogicModuleScope,
        dependencies: Map<String, LogicPackage>, snapshot: CheckedModuleSnapshot, steps: List<ModuleReplayStep>,
    ) {
        val module = snapshot.module
        val projectPublication = capture.project
        for (name in snapshot.packages.keys) {
            if (!sources.isPublishablePackage(name)) throw LogicInputError("invalid published package '$name'")
        }
        val packages = snapshot.publishedPackages(plan, capture.publicOnly)
        val externalInterfaces = buildMap {
            for (pkg in dependencies.keys) {
                val provider = libraries[pkg] ?: continue
                if (provider.contents.packageModules.getValue(pkg).surface != null) put(pkg, provider.publication)
            }
        }
        val projection = if (capture.publicOnly) module.publicationProjection(::workerIdentity) else null
        val references = projection?.references()?.toSet().orEmpty()
        projectPublication?.let { project ->
            val sourceOwners = buildMap {
                for (snapshot in complete.values) for (pkg in snapshot.packages.values) {
                    if (project.usesSourcePackage(pkg.name)) put(pkg.name, pkg.module)
                }
            }
            val reexports = packages.values.asSequence().flatMap { it.aliases.asSequence() }.map { it.name }
            project.requirePublishedDependencies(references.asSequence() + reexports, sourceOwners, "public interface")
        }
        val imports = dependencies.keys.filterNotTo(linkedSetOf()) { projectPublication?.usesSourcePackage(it) == true }
        val interfaceImports = if (projection == null) emptySet() else {
            // A published computation can contain Prelude operations introduced by elaboration.
            // Record their checked owner alongside the source imports when restoring the interface.
            // These are derived dependencies. A hash-set iteration order must not affect
            // the publication digest seen by an independent proof or worker exporter.
            val support = references.mapNotNullTo(sortedSetOf()) { preludeExportPackages[it] }
            for (pkg in support) {
                if (imports.add(pkg)) capture.bootstrap[pkg] = bootstrapIdentity(sources.preludeModule)
            }
            (plan.importedPackages + "lym.core" + support).intersect(imports)
        }
        val claim = PublishedLogicModule(source.name, imports.toList(), packages, if (capture.publicOnly) emptyList() else steps,
            projection?.surface, externalInterfaces, interfaceImports)
        if (!capture.publicOnly) {
            claim.validateScope(plan.scopes, visibleExports(dependencies.values))
        }
        claim.validateSourceBindings(module, dependencies.values)
        // Keep the checked order intact until the requested implementation closure is known.
        if (capture.collectWorkers) capture.workers[source.name] = steps
        capture.recordSource(claim, snapshot.sources.map { Path.of(it.path) })
    }

    private fun findSourceDeclaration(plan: LogicModuleScope, module: CheckedModule) {
        val query = sourceLookup ?: return
        val file = plan.files.firstOrNull { it.sourcePath == query.source } ?: return
        val elab = SourceElaborator(file, plan.imports.getValue(file),
            packageNames = plan.scopes.getValue(file.packageName.orEmpty()).shared,
            declarationSymbols = plan.declarationSymbols.getValue(file))
        fun declaredHere(name: LName) = plan.scopes.values.any { name in it.declaredNames }
        fun importedOwner(name: LName) = complete.values.firstOrNull { name in it.module.exports }?.module
        val candidates = elab.checkedLexicalNames(query.spelling) { owner, member ->
            module.hasCheckedFamilyMember(owner, member, elab::lexicallyVisible)
        }
        val name = candidates.singleOrNull() ?: throw LogicInputError(if (candidates.isEmpty()) {
            "unknown declaration '${query.spelling}' in source '${query.source}'"
        } else "ambiguous declaration '${query.spelling}' in source '${query.source}': ${candidates.joinToString()}")
        val owner = if (declaredHere(name)) module else importedOwner(name)
            ?: throw LogicInputError("declaration '$name' has no checked source or interface")
        sourceMatch = CheckedDeclaration(name, owner)
    }

    private fun importPrelude(image: BundledPreludeReplay, origin: PreludeOrigin): CheckedModuleSnapshot {
        val claim = image.module
        fun reject(message: String): Nothing = throw LogicInputError("invalid installed Prelude: $message")
        val packages = timings.measurePhase("prelude-install") {
            val scopes = claim.packages.mapValues { (pkg, spec) -> PackageScopes(pkg, spec.files) }
            val exports = claim.exports(scopes, emptyList(), ::reject)
            val origins = image.revisions.map { it.path }
            claim.steps.sourceMismatch(claim.files)?.let(::reject)
            val module = installModule(claim.name, emptyList(), scopes.values, checkpoint, decisionReexports(exports, scopes), origin) { sessions ->
                replaySteps(sessions, claim.steps, origins, origins.indexOf(quotientSource))
            }
            if (module.trustedAxioms.isNotEmpty() || module.kernelRules.sorted() != image.kernelRules) {
                reject("the installed trust dependencies differ from the publication")
            }
            claim.installedPackages(module, scopes, exports, library = null)
        }
        val identity = artifacts?.identity(claim.name, true, image.revisions, emptyList(), TacticLimits())
        restored.add(claim.name)
        return CheckedModuleSnapshot(image.revisions, emptyList(), packages, identity, bundledPrelude = origin)
    }

    private fun checkPublished(library: PublishedLogicLibrary, claim: PublishedLogicModule): CheckedModuleSnapshot {
        val name = claim.name
        if (publication?.publicOnly == true && claim.surface == null) {
            library.reject("dependency '$name' must be republished as a public interface")
        }
        for (pkg in claim.packages.keys) {
            if (sources.hasSource(pkg)) library.reject("package '$pkg' also has a source provider")
        }
        for ((dependency, expected) in claim.externalInterfaces) {
            val selected = libraries[dependency]
                ?: library.reject("missing external interface for dependency '$dependency' of '$name'")
            if (selected.publication != expected) {
                library.reject("external interface identity differs for dependency '$dependency' of '$name'")
            }
            if (selected.contents.packageModules.getValue(dependency).surface == null) {
                library.reject("external dependency '$dependency' of '$name' needs a public interface")
            }
        }
        val dependencies = claim.imports.associateWith { dependency ->
            if (dependency in library.contents.bootstrap && !sources.isToolchainPackage(dependency)) {
                library.reject("bootstrap package '$dependency' is unavailable")
            }
            val checked = check(dependency)
            library.contents.bootstrap[dependency]?.let { expected ->
                if (bootstrapIdentity(sources.moduleFor(dependency)) != expected) {
                    library.reject("bootstrap package '$dependency' differs from the publication")
                }
            }
            checked
        }
        val modules = dependencies.values.map(LogicPackage::module).distinct()
        // A replacement may reuse all checked declarations yet supply different target names.
        for ((symbol, names) in library.jvmNames(name)) {
            if (jvmNames.putIfAbsent(symbol, names) != null) library.reject("duplicate JVM export '$symbol'")
        }
        val cached = previous[name]
        // A byte-identical publication has the same canonical module interface.
        // Its providers and JVM names still belong to the current request.
        val publicIdentity = cached?.library?.takeIf {
            it.file == library.fileIdentity && it.publication == library.publication
        }?.moduleInterface ?: library.moduleIdentity(name)
        val origin = LibraryOrigin(library.fileIdentity, library.publication, publicIdentity.takeIf { claim.surface != null })
        val identity = if (claim.surface == null) publicIdentity else ArtifactIdentity.build("published interface dependency closure") {
            hash(publicIdentity)
            for (provider in modules) complete.getValue(provider.name).artifactIdentity?.let { hash(it) }
        }
        if (cached != null && cached.artifactIdentity == identity && cached.importProviders == modules) {
            val packages = cached.packages.mapValues { (pkg, old) ->
                val retained = old.symbolsByFile.values.flatten().mapTo(mutableSetOf(), LogicSymbol::name)
                old.copy(symbolsByFile = publishedOrigins(library, claim.packages.getValue(pkg)).mapValues { (_, symbols) ->
                    symbols.filter { it.name in retained }
                })
            }
            return reuse(name, cached.copy(packages = packages, library = origin))
        }
        val scopes = claim.packages.mapValues { (pkg, spec) -> PackageScopes(pkg, spec.files) }
        val visibleImports = if (claim.surface == null) dependencies else dependencies.filterKeys { it in claim.interfaceImports }
        val exports = claim.exports(scopes, visibleImports.values, library::reject)
        val module = try {
            val surface = claim.surface
            val installed = if (surface != null) {
                claim.validateInterfaceSymbols()
                val decisionScopes = if (surface.defaultDecisions.isEmpty()) emptyMap() else {
                    val reexports = decisionReexports(exports, scopes)
                    buildMap {
                        for (scope in scopes.values) for (program in scope.publicNames) {
                            if (program !in surface.defaultDecisions) continue
                            val additional = reexports[program]
                            put(program, if (additional == null) scope.publicNames else scope.publicNames + additional)
                        }
                    }
                }
                installation.installInterface(name, modules, visibleExports(visibleImports.values) + implicitCoreReferences,
                    scopes.values.flatMapTo(linkedSetOf()) { it.publicNames }, surface, checkpoint, publication = publicIdentity.hex,
                    decisionScopes = decisionScopes)
            } else {
                claim.validateScope(scopes, visibleExports(dependencies.values))
                installModule(name, modules, scopes.values, checkpoint, decisionReexports(exports, scopes)) { sessions ->
                    replaySteps(sessions, claim.steps)
                }
            }
            claim.validateSourceBindings(installed, dependencies.values)
            installed
        } catch (failure: IOException) {
            library.reject("invalid scope for '$name' (${failure.message})")
        } catch (failure: CoreKernelException) {
            library.reject("cannot install '$name' (${failure.message})")
        } catch (failure: CorePositivityException) {
            library.reject("cannot install '$name' (${failure.message})")
        } catch (failure: EffectPostconditionException) {
            library.reject("cannot install '$name' (${failure.message})")
        } catch (failure: LogicDiagnostic) {
            library.reject("cannot install '$name' (${failure.message})")
        }
        val checked = claim.installedPackages(module, scopes, exports, library)
        imported.addAll(claim.packages.keys)
        return CheckedModuleSnapshot(emptyList(), modules, checked, identity, origin)
    }

    private fun PublishedLogicModule.exports(
        scopes: Map<String, PackageScopes>, imports: Collection<LogicPackage>, reject: (String) -> Nothing,
    ): Map<String, Map<String, List<Export>>> {
        val own = scopes.mapValues { (pkg, scope) -> ownExports(pkg, scope.symbolsByFile.values.flatten()) }
        val availableBindings = (own.values + imports.map { it.names }).asSequence()
            .flatMap { it.values.asSequence().flatten() }
            .associateBy { it.declaringPackage to it.name }
        return packages.mapValues { (pkg, spec) ->
            val reexports = linkedMapOf<String, MutableList<Export>>()
            for (alias in spec.aliases) {
                val binding = availableBindings[alias.owner to alias.name]
                    ?: reject("'${alias.name}' is unavailable for re-export by '$pkg'")
                reexports.getOrPut(alias.spelling, ::mutableListOf).add(binding.reexportedAs(alias.spelling))
            }
            for ((spelling, bindings) in own.getValue(pkg)) reexports.getOrPut(spelling, ::mutableListOf).addAll(bindings)
            reexports.mapValues { it.value.distinct() }
        }
    }

    private fun PublishedLogicModule.installedPackages(
        module: CheckedModule, scopes: Map<String, PackageScopes>, exports: Map<String, Map<String, List<Export>>>,
        library: PublishedLogicLibrary?,
    ): Map<String, LogicPackage> {
        val public = scopes.values.flatMapTo(mutableSetOf()) { it.publicNames }
        val unavailable = buildSet {
            for (step in steps) {
                val candidate = step.candidate as? DeclarationCandidate.Inductive ?: continue
                val family = candidate.inductive
                if (family is UncheckedRecordClass && module.hasPropOnlyElimination(family.name)) {
                    family.fieldNames.mapTo(this, family.name::child)
                }
                val nested = candidate.optionalNestedRecursorName() ?: continue
                if (!module.hasCheckedFamilyMember(family.name, nested) { nested !in public }) add(nested)
            }
        }
        if (module.exports != public - unavailable) {
            val error = "public declarations of '$name' differ from its interface"
            library?.reject(error) ?: throw LogicInputError(error)
        }
        return packages.mapValues { (pkg, spec) ->
            val files = if (library == null) scopes.getValue(pkg).symbolsByFile else publishedOrigins(library, spec)
            val origins = files.withoutUnavailableSymbols(unavailable)
            pendingSymbols.add(origins)
            LogicPackage(pkg, module, exports.getValue(pkg).withoutUnavailable(unavailable), origins)
        }
    }

    private fun publishedOrigins(library: PublishedLogicLibrary, pkg: PublishedLogicPackage): Map<String, List<LogicSymbol>> =
        pkg.files.mapIndexed { index, file ->
            "${library.origin}!${pkg.name}/$index/${file.origin.substringAfterLast('/')}" to file.declarations.flatten()
        }.toMap()

    private fun Map<String, List<LogicSymbol>>.withoutUnavailableSymbols(names: Set<LName>): Map<String, List<LogicSymbol>> =
        if (names.isEmpty()) this else mapValues { (_, symbols) -> symbols.filter { it.name !in names } }

    private fun installModule(
        name: String, dependencies: List<CheckedModule>, scopes: Collection<PackageScopes>, poll: () -> Unit,
        decisionReexports: Map<LName, Set<LName>> = emptyMap(), prelude: PreludeOrigin? = null,
        build: InstallationTransaction.(List<InstallationFileScope>) -> Unit,
    ): CheckedModule {
        val check: InstallationTransaction.() -> Unit = {
            build(scopes.flatMap { scope ->
                scope.files.map { file ->
                    sourceFile(file.importedNames, scope.declaredNames, decisionReexports, sharedNames = scope.sharedNames)
                }
            })
            for (scope in scopes) for (file in scope.files) for (symbols in file.declarations) {
                if (symbols.size < 2) continue
                val authored = symbols.associate { it.name to it.implicitParameters }
                for (symbol in symbols) registerConstructorParameters(symbol.name, authored)
            }
        }
        return if (prelude != null) installation.installBundledPrelude(name, prelude, poll, check)
        else installation.install(name, dependencies, scopes.flatMapTo(mutableSetOf()) { it.explicitAxioms }, poll, check)
    }

    private fun bootstrapIdentity(source: LogicSourceModule): ArtifactIdentity = bootstrapIdentities.getOrPut(source.name) {
        check(source.isToolchainOwned)
        val snapshot = complete.getValue(source.name)
        ArtifactIdentity.build("logic library bootstrap module") {
            text(source.name)
            count(snapshot.sources.size)
            for (source in snapshot.sources) {
                text(source.path)
                hash(ArtifactIdentity.parse(source.digest))
            }
        }
    }

    private fun reuse(name: String, snapshot: CheckedModuleSnapshot): CheckedModuleSnapshot {
        installation.reuse(snapshot.module)
        for (pkg in snapshot.packages.values) pendingSymbols.add(pkg.symbolsByFile)
        reused.add(name)
        return snapshot
    }

    private fun InstallationTransaction.checkSources(
        plan: LogicModuleScope, scopes: List<InstallationFileScope>, bundled: Boolean,
        recursiveGroups: List<Map<Int, Int>>, steps: MutableList<ModuleReplayStep>?,
        work: SourceModuleWork, groups: ProofGroupWork?, resourceOrigins: List<String>, quotientFile: Int, tacticLimits: TacticLimits,
    ) {
        val pendingEffects = plan.files.flatMap { program ->
            program.declarations.zip(plan.declarationSymbols.getValue(program)).flatMap { (declaration, symbols) ->
                when (declaration) {
                    is FunDecl -> if (declaration.usesEffectWorker) symbols else emptyList()
                    is ClassDecl -> symbols.drop(1)
                    else -> emptyList()
                }
            }
        }.mapTo(hashSetOf()) { it.name }
        // Consume each provider and the current scopes once. All files of this
        // module share the frozen tables, with separate lexical visibility.
        for (files in pendingSymbols) for (declarations in files.values) for (symbol in declarations) {
            implicitParameters[symbol.name] = symbol.implicitParameters
            if (symbol.primaryConstructor) primaryConstructors.add(symbol.name)
            (symbol.sourceShape as? DeclarationShape.Outputs)?.let { dictionaryOutputs[symbol.name] = it.positions }
        }
        pendingSymbols.clear()
        val generics = java.util.Map.copyOf(implicitParameters)
        val primary = java.util.Set.copyOf(primaryConstructors)
        val outputs = java.util.Map.copyOf(dictionaryOutputs)
        val elaborators = plan.files.mapIndexed { file, program ->
            SourceElaborator(
                program, plan.imports.getValue(program), implicitParameters = generics, primaryConstructors = primary,
                dictionaryOutputs = outputs,
                onLookup = { spelling, span, options -> observations?.lookup(spelling, span, options) },
                onGoal = observations?.takeIf { it.observesGoals }?.let { it::goal },
                onTactic = if (bundled) null else observations?.onTactic,
                onContext = if (bundled) null else observations?.onContext,
                bundledPrelude = bundled, packageNames = plan.scopes.getValue(program.packageName.orEmpty()).shared,
                pendingEffectTargets = pendingEffects,
                declarationSymbols = plan.declarationSymbols.getValue(program),
                tacticLimits = tacticLimits,
            )
        }
        val fileScopes = plan.scopes.values.flatMap { it.files }
        val bundledDependencies = if (bundled) plan.scopes.values.flatMapTo(hashSetOf()) { it.declaredNames } else emptySet()
        val pendingDecisions = linkedMapOf<LName, PendingSourceDecision>()
        for ((file, program) in plan.files.withIndex()) {
            val elab = elaborators[file]
            val packageScope = plan.scopes.getValue(program.packageName.orEmpty())
            for ((index, declaration) in program.declarations.withIndex()) {
                val function = declaration as? FunDecl ?: continue
                val proposition = elab.decisionProposition(function) ?: continue
                val symbol = fileScopes[file].declarations[index].first()
                val authorities = packageScope.declaredNames + plan.decisionReexports[symbol.name].orEmpty()
                pendingDecisions[symbol.name] = PendingSourceDecision(symbol, proposition, authorities, elab, function)
            }
        }
        val jobs = plan.files.flatMapIndexed { file, program ->
            val elab = elaborators[file]
            val fileScope = fileScopes[file]
            val visible by lazy(LazyThreadSafetyMode.NONE) {
                val names = fileScope.importedNames.toMutableSet()
                names.addAll(plan.scopes.getValue(program.packageName.orEmpty()).sharedNames)
                fileScope.declarations.asSequence().flatten().mapTo(names) { it.name }
            }
            fun InstallationTransaction.decisions(
                current: LName?, read: ProofGroupReads?, proposition: LName, nominals: Map<Int, LName>, span: SourceSpan,
            ): List<DefaultDecisionCandidate> {
                read?.unsupported()
                val authorities = nominals.values.toSet() + proposition
                val waiting = pendingDecisions.values.firstOrNull { candidate ->
                    candidate.symbol.name != current && candidate.mayMatch(proposition, nominals, authorities, visible) {
                        environment.lookupInductive(it) != null
                    }
                }
                if (waiting != null) throw LogicPendingDeclaration(waiting.symbol.name, span)
                return queryDecisions(proposition, authorities).map { decision ->
                    DefaultDecisionCandidate(decision.program, decision.parameterPositions)
                }
            }
            var groupEnd = 0
            program.declarations.mapIndexedNotNull { index, declaration ->
                if (index < groupEnd) return@mapIndexedNotNull null
                val memberCount = recursiveGroups[file][index] ?: 0
                if (memberCount != 0) groupEnd = index + memberCount
                val count = memberCount.coerceAtLeast(1)
                val names = fileScope.declarations.subList(index, index + count).flatten().map(LogicSymbol::name)
                DeclarationJob(names, declaration.span) job@{
                    if (memberCount != 0) {
                        val declarations = program.declarations.subList(index, index + memberCount).map { it as FunDecl }
                        val checked = scopes[file].declaration {
                            for (offset in declarations.indices) {
                                work.attempt(fileScope.declarations[index + offset].firstOrNull()?.name)
                            }
                            checkRecursiveGroup(elab, declarations, file, index) { proposition, nominals, span ->
                                decisions(null, null, proposition, nominals, span)
                            }
                        }
                        for (step in checked) {
                            pendingDecisions.remove(step.candidate.replayName)
                            work.recordConditions(step)
                        }
                        steps?.addAll(checked)
                        return@job
                    }
                    val current = fileScope.declarations[index].firstOrNull()?.name
                    val proofSource = groups?.source(file, index)
                    val saved = proofSource?.let { groups.previous(it, file, index, fileScope.declarations[index].singleOrNull()) }
                    var freshEffect: DeclarationCandidate.EffectProgram? = null
                    val recovered = saved?.let { group ->
                        restoreProofGroup(group, elab, scopes[file]) {
                            work.attempt(current)
                            freshEffect = elaborateSource(elab, declaration, { proposition, nominals, span ->
                                decisions(current, null, proposition, nominals, span)
                            }) as? DeclarationCandidate.EffectProgram
                            freshEffect
                        }
                    }
                    val step = if (recovered != null) {
                        work.replay(recovered.candidate.replayName)
                        groups.checked.add(checkNotNull(saved))
                        recovered
                    } else {
                        val read = proofSource?.takeUnless { declaration is FunDecl }?.let {
                            ProofGroupReads(elab, it, proofGroupInputs)
                        }
                        val onEquationRead = read?.let { it::equation }
                            ?: current?.let { observations?.equationObserver(declaration.span, it) }
                        var group: ProofGroupReplay? = null
                        scopes[file].declaration(onEquationRead, includeLocalEquations = read != null) {
                            if (freshEffect == null) work.attempt(current)
                            val checked = checkDeclaration(elab, declaration, file, index, file == quotientFile, freshEffect, read) {
                                proposition, nominals, span -> decisions(current, read, proposition, nominals, span)
                            }
                            group = when {
                                proofSource == null -> null
                                (checked.effectProofs?.conditionCount() ?: 0) > 0 -> ProofGroupReplay(proofSource, checked)
                                else -> read?.finish(this, checked)
                            }
                            checked
                        }.also { group?.let { groups?.checked?.add(it) } }
                    }
                    pendingDecisions.remove(step.candidate.replayName)
                    if (recovered == null) work.recordConditions(step)
                    registerPrimitives(step, resourceOrigins)
                    steps?.add(step)
                }
            }
        }
        installInDependencyOrder(jobs, bundledDependencies) { dependency ->
            environment.lookup(dependency) != null || environment.lookupInductive(dependency) != null
        }
    }

    private fun restoreProofGroup(
        group: ProofGroupReplay, elab: SourceElaborator, file: InstallationFileScope,
        elaborateEffect: InstallationTransaction.() -> DeclarationCandidate.EffectProgram?,
    ): ModuleReplayStep? =
        try {
            file.declaration {
                val reads = group.lexical
                if (reads == null) {
                    // Lexical choices, operation graphs and local proof obligations belong to the current source.
                    val candidate = elaborateEffect() ?: return@declaration null
                    replayEffect(candidate, checkNotNull(group.step.effectProofs))
                    group.step.copy(candidate = candidate)
                } else {
                    if (!reads.matches(group.step, this, elab, proofGroupInputs)) return@declaration null
                    installCandidate(group.step.candidate)
                    group.step
                }
            }
        } catch (_: CoreKernelException) {
            null
        } catch (_: CorePositivityException) {
            null
        } catch (_: CoreResourceException) {
            null
        } catch (_: EffectPostconditionException) {
            null
        }

    private val proofGroupInputs by lazy(LazyThreadSafetyMode.NONE) {
        ProofGroupInputs(complete.getValue("<prelude>").module, libraries.values)
    }

    private fun InstallationTransaction.replaySteps(
        sessions: List<InstallationFileScope>, steps: List<ModuleReplayStep>, resourceOrigins: List<String> = emptyList(),
        quotientFile: Int = -1,
    ) {
        steps.forEachSubmission { step, group ->
            sessions[step.file].declaration {
                val candidate = step.candidate
                when {
                    group != null -> replayRecursiveGroup(group)
                    candidate is DeclarationCandidate.EffectProgram ->
                        replayEffect(candidate, checkNotNull(step.effectProofs))
                    candidate is DeclarationCandidate.NominalClass && candidate.members.isNotEmpty() ->
                        replayMembers(candidate, step.memberProofs)
                    else -> installCandidate(candidate, step.file == quotientFile)
                }
            }
            if (group == null) registerPrimitives(step, resourceOrigins)
        }
    }

    private fun InstallationTransaction.registerPrimitives(step: ModuleReplayStep, resourceOrigins: List<String>) {
        val candidate = step.candidate
        if (candidate is DeclarationCandidate.Inductive) {
            when (candidate.inductive.name) {
                CorePrelude.NAT -> bindNaturalLiterals()
                CorePrelude.INT -> bindIntegerLiterals()
            }
        }
        val origin = resourceOrigins.getOrNull(step.file) ?: return
        val name = candidate.replayName
        if (candidate is DeclarationCandidate.Inductive) {
            val fixedWidth = fixedWidthResources[origin]
            if (fixedWidth != null && name.value == "lym.core.${fixedWidth.sourceName}") bindPreludeFixedWidthLiterals(fixedWidth)
            if (origin == "lym/core/Float64.lymx" && name == CorePrelude.FLOAT64) {
                bindPreludeFloat64Literals(logicDeclarationName("lym.core", origin, privatePreludeSpelling(origin, "bitsIsNaN"), Visibility.PRIVATE))
            }
            if (origin == "lym/core/String.lymx" && name.value == "lym.core.String") bindPreludeTextLiterals()
        }
        preludeIntrinsics[origin]?.get(name)?.let { bindPreludeIntrinsic(it, name) }
    }

    private fun restore(
        name: String, request: ModuleReplayCache.Request, identity: ArtifactIdentity, files: List<ReplayFileScope>,
        recursiveGroups: List<Map<Int, Int>>, resourceOrigins: List<String>, quotientFile: Int,
        install: (() -> Unit, InstallationTransaction.(List<InstallationFileScope>) -> Unit) -> CheckedModule,
    ): CheckedModule? {
        val measurePrelude = if (name == sources.preludeModule.name) timings else null
        val steps = measurePrelude.measurePhase("prelude-cache-load") { request.load(name, identity) } ?: return null
        val mismatch = steps.sourceMismatch(files, recursiveGroups)
        if (mismatch != null) return request.reject(name, ArtifactRestoreFailure.DECLARATION_ORDER, mismatch)
        var interrupted = false
        fun poll() {
            try {
                checkpoint()
            } catch (failure: RuntimeException) {
                interrupted = true
                throw failure
            }
        }
        return try {
            install(::poll) { scopes -> replaySteps(scopes, steps, resourceOrigins, quotientFile) }
        } catch (failure: RuntimeException) {
            if (interrupted || (failure !is CoreKernelException && failure !is CorePositivityException &&
                    failure !is CoreResourceException && failure !is EffectPostconditionException && failure !is LogicDiagnostic)) throw failure
            val detail = if (failure is LogicDiagnostic) "${failure.span}: ${failure.message}" else failure.message
            request.reject(name, ArtifactRestoreFailure.INSTALLATION, detail)
        }
    }
}

/** Clients keep the exact checked provider until they are replayed into the current provider environment. */
private fun sourceEffectInterfaceIdentity(
    module: CheckedModule, opaqueWorkers: List<LName>, sources: List<LogicSourceRevision>, imports: List<ArtifactIdentity>,
): Lazy<ArtifactIdentity?> = lazy {
    if (!opaqueWorkers.all(module::hasOpaqueEffectBodyForClients)) return@lazy null
    val surface = try {
        ArtifactIdentity.content(LibraryInterfaceCodec.encode(module.publicationInterface()))
    } catch (_: IOException) {
        return@lazy null
    } catch (_: CoreKernelException) {
        return@lazy null
    }
    ArtifactIdentity.build("v0.43 checked source interface with opaque effects") {
        text(module.name)
        count(sources.size)
        for (source in sources) {
            text(source.path)
            hash(ArtifactIdentity.parse(source.digest))
        }
        count(imports.size)
        imports.forEach(::hash)
        hash(surface)
        count(module.trustedAxioms.size)
        module.trustedAxioms.sorted().forEach { text(it.value) }
    }
}

internal fun InstallationTransaction.replayEffect(candidate: DeclarationCandidate.EffectProgram, proofs: EffectProofs) =
    replayEffectProgram(candidate.sir, candidate.definition, candidate.exported,
        noThrow = candidate.noThrow, access = candidate.access, postconditions = candidate.postconditions,
        proofs = proofs, loopWorkers = candidate.loopWorkers, terminating = candidate.terminating,
        literalWorkers = candidate.literalWorkers)

private fun EffectProofs.conditionCount(): Int {
    var count = postconditions.size + literalWorkers.sumOf { it.conditionCount() }
    if (normalExits != null) count++
    if (termination != null) count++
    if (dataAccess != null) count++
    if (purity != null) count++
    if (publicObservation != null) count++
    return count
}

private class SourceModuleWork(private val module: String, private val trace: MutableList<DeclarationWork>?) {
    var elaborationAttempts: Int = 0
        private set
    var replayedProofGroups: Int = 0
        private set
    var generatedContractConditions: Int = 0
        private set

    fun attempt(name: LName?) {
        elaborationAttempts++
        trace?.add(DeclarationWork(module, name, replayed = false))
    }

    fun replay(name: LName) {
        replayedProofGroups++
        trace?.add(DeclarationWork(module, name, replayed = true))
    }

    fun recordConditions(step: ModuleReplayStep) {
        when (val item = step.candidate) {
            is DeclarationCandidate.Program -> if (item.certificate != null) generatedContractConditions++
            is DeclarationCandidate.EffectProgram -> generatedContractConditions += checkNotNull(step.effectProofs).conditionCount()
            is DeclarationCandidate.NominalClass -> {
                generatedContractConditions += step.memberProofs.sumOf(EffectProofs::conditionCount)
                generatedContractConditions += item.members.count { (it.program as? DeclarationCandidate.Program)?.certificate != null }
            }
            else -> Unit
        }
    }
}

private class ProofGroupWork(records: List<ProofGroupReplay>, private val sources: List<Map<Int, ArtifactIdentity>>) {
    val checked = mutableListOf<ProofGroupReplay>()
    private val bySource = records.associateBy(ProofGroupReplay::source)

    fun source(file: Int, declaration: Int): ArtifactIdentity? = sources[file][declaration]

    fun previous(source: ArtifactIdentity, file: Int, declaration: Int, symbol: LogicSymbol?): ProofGroupReplay? =
        bySource[source]?.takeIf {
            symbol != null && it.step.candidate.replayName == symbol.name &&
                it.step.candidate.exported == (symbol.visibility == Visibility.PUBLIC)
        }?.let {
            if (it.step.file == file && it.step.declaration == declaration) it
            else it.copy(step = it.step.copy(file = file, declaration = declaration))
        }

    fun changedRecords(): List<ProofGroupReplay>? = checked.takeUnless { records ->
        records.size == bySource.size && records.all { bySource[it.source] === it }
    }
}

private fun visibleExports(packages: Collection<LogicPackage>): Set<LName> = packages.asSequence()
    .flatMap { it.names.values.asSequence().flatten() }.mapTo(mutableSetOf()) { it.name }

private fun Program.recursiveEffectGroups(): Map<Int, Int> = buildMap {
    var index = 0
    while (index < declarations.size) {
        val group = (declarations[index] as? FunDecl)?.mutualGroup
        if (group == null) {
            index++
            continue
        }
        val start = index++
        while ((declarations.getOrNull(index) as? FunDecl)?.mutualGroup == group) index++
        if (declarations.subList(start, index).any { (it as FunDecl).usesEffectWorker }) put(start, index - start)
    }
}

private fun List<ModuleReplayStep>.sourceMismatch(
    files: List<ReplayFileScope>, recursiveGroups: List<Map<Int, Int>>? = null,
): String? {
    val expectedCount = files.sumOf { it.declarations.size }
    if (size != expectedCount) return "expected $expectedCount declarations, found $size"
    val seen = files.map { BooleanArray(it.declarations.size) }
    for ((index, step) in withIndex()) {
        val file = files.getOrNull(step.file) ?: return "step ${index + 1} references unknown file index ${step.file}"
        val slot = file.declarations.getOrNull(step.declaration)
            ?: return "step ${index + 1} references unknown declaration index ${step.declaration} in '${file.origin}'"
        val symbol = slot.firstOrNull()
            ?: return "step ${index + 1} references unknown declaration index ${step.declaration} in '${file.origin}'"
        if (recursiveGroups != null && step.recursiveMemberCount != (recursiveGroups[step.file][step.declaration] ?: 0)) {
            return "step ${index + 1} changes the recursive effect group of '${symbol.name}'"
        }
        if (seen[step.file][step.declaration]) return "step ${index + 1} repeats '${symbol.name}' in '${file.origin}'"
        seen[step.file][step.declaration] = true
        val candidate = step.candidate
        if (symbol.name != candidate.replayName) return "step ${index + 1} expected '${symbol.name}', found '${candidate.replayName}'"
        if (candidate.exported != (symbol.visibility == Visibility.PUBLIC)) return "step ${index + 1} changes the visibility of '${symbol.name}'"
        if (candidate is DeclarationCandidate.MutualInductives && mutualInductiveSlots(candidate, slot) == null) {
            return "step ${index + 1} changes the mutual inductive members of '${symbol.name}'"
        }
        if (!matchesNominalMembers(candidate, slot)) return "step ${index + 1} changes the nominal members of '${symbol.name}'"
    }
    return null
}

internal fun InstallationTransaction.replayRecursiveGroup(group: List<ModuleReplayStep>) {
    recursiveEffectPrograms(group.map {
        (it.candidate as DeclarationCandidate.EffectProgram).recursiveWorker(checkNotNull(it.effectProofs))
    })
}

private fun DeclarationCandidate.EffectProgram.recursiveWorker(proofs: EffectProofs? = null): RecursiveEffectWorker =
    RecursiveEffectWorker(sir, definition, exported, loopWorkers, noThrow = noThrow, supplied = proofs,
        access = access, postconditions = postconditions, terminating = terminating)

private class PendingSourceDecision(
    val symbol: LogicSymbol,
    private val proposition: LName,
    private val authorities: Set<LName>,
    private val elaborator: SourceElaborator,
    private val declaration: FunDecl,
) {
    fun mayMatch(
        proposition: LName, nominals: Map<Int, LName>, authorities: Set<LName>, visible: Set<LName>, isInductive: (LName) -> Boolean,
    ): Boolean {
        if (this.proposition != proposition || symbol.visibility != Visibility.PUBLIC && symbol.name !in visible ||
            this.authorities.none { it in authorities && it in visible }) return false
        return elaborator.decisionFixedNominals(declaration, proposition, isInductive).all { (position, type) ->
            nominals[position]?.let { it == type } ?: true
        }
    }
}

private fun FunDecl.effectPostSpan(index: Int): SourceSpan =
    contracts.filter { it is Ensures || it is ExceptionalEnsures }.getOrNull(index)?.span ?: span

private fun InstallationTransaction.checkRecursiveGroup(
    elab: SourceElaborator, declarations: List<FunDecl>, file: Int, index: Int,
    defaultDecisions: (LName, Map<Int, LName>, SourceSpan) -> List<DefaultDecisionCandidate>,
): List<ModuleReplayStep> {
    val members = elab.elaborateEffectGroup(declarations, queryKernel(), ::queryCallable, ::queryRecordBinding,
        ::queryGhostParameters, isNominalClass = { queryNominalClass(it) != null },
        nominalObservation = ::queryObservation, guardProjection = ::queryGuardProjection,
        nominalField = ::queryNominalField, nominalAllocation = ::queryNominalAllocation,
        nominalConstructorCall = ::queryEffectNominalConstructor,
        nominalArraySlot = ::queryNominalArraySlot, effectCall = ::queryEffectCall, exceptionClass = ::queryExceptionClass,
        runtimeFailure = ::queryRuntimeFailure, exceptionView = ::queryExceptionView,
        exceptionUpcast = ::queryExceptionUpcast,
        exceptionLineage = ::queryExceptionLineage,
        defaultDecisions = defaultDecisions, pureNominalMember = ::queryPureNominalMember,
        effectNominalMember = ::queryEffectNominalMember,
        virtualNominalMember = { owner, spelling -> queryVirtualNominalMember(owner, spelling) != null },
        virtualEffectCall = ::queryVirtualEffectCall,
        nominalStableField = ::queryStableField, nominalUpcast = ::queryNominalUpcast,
        referenceIdentity = ::queryReferenceIdentity, nominalLayoutEvidence = ::queryNominalLayoutEvidence,
        knowsNominalClass = ::knowsNominalClass, runtimeDecisionProjection = ::queryRuntimeDecisionProjection,
        indexedObject = ::queryIndexedObject)
    check(members.size == declarations.size) { "elaboration changed the recursive effect group size" }
    for ((offset, member) in members.withIndex()) {
        if (!member.supportsRecursiveEffectGroup()) {
            throw LogicDiagnostic(declarations[offset].span, "unsupported contract on a recursive effect group member")
        }
    }
    val proofs = try {
        recursiveEffectPrograms(members.map { it.recursiveWorker() })
    } catch (failure: EffectPostconditionException) {
        val function = declarations[members.indexOfFirst { it.sir.name == failure.owner }.coerceAtLeast(0)]
        throw LogicDiagnostic(function.effectPostSpan(failure.index), failure.message.orEmpty()).also { it.initCause(failure) }
    } catch (failure: CoreKernelException) {
        val diagnostic = LogicDiagnostic(declarations.first().span, failure.message ?: "kernel rejected recursive effect group")
        diagnostic.initCause(failure)
        throw diagnostic
    }
    check(proofs.size == members.size) { "installation changed the recursive effect group size" }
    return members.mapIndexed { offset, member ->
        ModuleReplayStep(file, index + offset, member, proofs[offset],
            recursiveMemberCount = if (offset == 0) members.size else 0)
    }
}

private fun InstallationTransaction.checkDeclaration(
    elab: SourceElaborator, decl: Decl, file: Int, index: Int, quotientDeclaredHere: Boolean,
    freshEffect: DeclarationCandidate.EffectProgram?, reads: DeclarationReads?,
    defaultDecisions: (LName, Map<Int, LName>, SourceSpan) -> List<DefaultDecisionCandidate>,
): ModuleReplayStep =
    try {
        val candidate = freshEffect ?: elaborateSource(elab, decl, defaultDecisions, reads = reads)
        if (decl is ClassDecl && candidate is DeclarationCandidate.NominalClass && decl.methods.isNotEmpty()) {
            val functions = decl.methods.associate {
                candidate.name.child(it.name) to (it.nominalKind() to elab.nominalMethod(decl, it, candidate.recipe.universeParameters))
            }
            val declarations = decl.methods.map {
                val (kind, function) = functions.getValue(candidate.name.child(it.name))
                NominalMemberDeclaration(it.name, function.visibility == Visibility.PUBLIC, kind)
            }
            val checked = nominalClassWithMembers(candidate.name, candidate.recipe, candidate.exported, declarations) { member ->
                val (kind, function) = functions.getValue(member.name)
                val item = elaborateSource(elab, function, defaultDecisions, member) as? DeclarationCandidate.MemberProgram
                    ?: throw LogicDiagnostic(function.span, "a nominal member needs a checked program body")
                val proofs = try {
                    member.installMember(item)
                } catch (failure: EffectPostconditionException) {
                    throw LogicDiagnostic(function.effectPostSpan(failure.index), failure.message.orEmpty()).also { it.initCause(failure) }
                } catch (failure: ProgramPostconditionException) {
                    throw LogicDiagnostic((item as DeclarationCandidate.Program).postconditionSpan, failure.message.orEmpty()).also { it.initCause(failure) }
                }
                NominalMemberCandidate(member.name, kind, item) to proofs
            }
            ModuleReplayStep(file, index,
                DeclarationCandidate.NominalClass(candidate.name, candidate.recipe, candidate.exported, checked.map { it.first }),
                memberProofs = checked.mapNotNull { it.second })
        } else {
            val proofs = if (candidate is DeclarationCandidate.EffectProgram) {
                effectProgram(candidate.sir, candidate.definition, candidate.exported,
                    noThrow = candidate.noThrow, access = candidate.access, postconditions = candidate.postconditions,
                    normalExitSearch = candidate.normalExitProofSearch(), loopWorkers = candidate.loopWorkers,
                    terminating = candidate.terminating, literalWorkers = candidate.literalWorkers)
            } else {
                installCandidate(candidate, quotientDeclaredHere)
                null
            }
            if (decl is FunDecl && decl.isInstance) {
                if (candidate !is DeclarationCandidate.Program) {
                    throw LogicDiagnostic(decl.span, "instance '${decl.name}' requires a total function")
                }
                val name = candidate.replayName
                val kernel = queryKernel()
                val checked = checkNotNull(kernel.environment.lookup(name))
                checkInstanceType(checked.type, queryCallable(name),
                    { (kernel.environment.lookupInductive(it) as? LRecordClass)?.parameterCount },
                    elab::dictionaryOutputs, elab.instanceAttachment(decl)) {
                    throw LogicDiagnostic(decl.span, "instance '${decl.name}' $it")
                }
            }
            ModuleReplayStep(file, index, candidate, proofs)
        }
    } catch (e: EffectPostconditionException) {
        val span = (decl as? FunDecl)?.effectPostSpan(e.index) ?: decl.span
        throw LogicDiagnostic(span, e.message ?: "kernel rejected effect program postcondition").also { it.initCause(e) }
    } catch (e: CoreKernelException) {
        throw LogicDiagnostic(decl.span, e.message ?: "kernel rejected declaration").also { it.initCause(e) }
    } catch (e: CorePositivityException) {
        throw LogicDiagnostic(decl.span, e.message ?: "strict positivity failed")
    }

private fun InstallationTransaction.elaborateSource(
    elab: SourceElaborator, decl: Decl,
    defaultDecisions: (LName, Map<Int, LName>, SourceSpan) -> List<DefaultDecisionCandidate>,
    member: NominalMemberScope? = null, reads: DeclarationReads? = null,
): DeclarationCandidate = elab.elaborate(decl, queryKernel(), ::queryCallable, ::queryRecordBinding, ::queryGhostParameters,
    isNominalClass = { queryNominalClass(it) != null },
    nominalObservation = member?.let { it::queryObservation } ?: ::queryObservation, guardProjection = ::queryGuardProjection,
    nominalField = member?.let { it::queryField } ?: ::queryNominalField,
    nominalAllocation = ::queryNominalAllocation, nominalParent = ::queryNominalParent,
    nominalConstructorCall = ::queryEffectNominalConstructor,
    nominalArraySlot = member?.let { it::queryArraySlot } ?: ::queryNominalArraySlot,
    indexedObject = ::queryIndexedObject,
    effectCall = ::queryEffectCall, exceptionClass = ::queryExceptionClass, defaultDecisions = defaultDecisions,
    runtimeFailure = ::queryRuntimeFailure, exceptionView = ::queryExceptionView,
    exceptionUpcast = ::queryExceptionUpcast,
    exceptionLineage = ::queryExceptionLineage,
    pureNominalMember = ::queryPureNominalMember,
    effectNominalMember = ::queryEffectNominalMember,
    virtualNominalMember = { owner, spelling -> queryVirtualNominalMember(owner, spelling) != null },
    virtualEffectCall = ::queryVirtualEffectCall,
    nominalWorker = member?.workerName,
    superMethod = member?.let { it::querySuperMethod },
    inheritedVirtualArguments = member?.inheritedVirtualArguments,
    checksInheritedVirtualEntry = member?.checksInheritedVirtualEntry == true,
    nominalStableField = member?.let { it::queryStableField } ?: ::queryStableField,
    nominalUpcast = ::queryNominalUpcast, knowsNominalClass = ::knowsNominalClass,
    referenceIdentity = ::queryReferenceIdentity, linkedEntry = ::queryLinkedEntry, nominalLayoutEvidence = ::queryNominalLayoutEvidence,
    runtimeDecisionProjection = ::queryRuntimeDecisionProjection, purePostcondition = ::queryPurePostcondition,
    tacticImplementation = ::queryTacticImplementation, ruleGroup = ::queryRuleGroup, canUseEliminator = ::canUseEliminator,
    reads = reads)

internal fun InstallationTransaction.replayMembers(
    candidate: DeclarationCandidate.NominalClass, proofs: List<EffectProofs>,
) {
    val declarations = candidate.members.map { member ->
        NominalMemberDeclaration(member.name.value.substringAfterLast('.'), member.program.exported, member.kind)
    }
    val programs = candidate.membersWithProofs(proofs).iterator()
    nominalClassWithMembers(candidate.name, candidate.recipe, candidate.exported, declarations) { member ->
        val (item, evidence) = programs.next()
        if (item.name != member.name) throw CoreKernelException("member '${member.name}' differs from its class declaration")
        member.installMember(item.program, evidence)
    }
}

private fun NominalMemberScope.installMember(item: DeclarationCandidate.MemberProgram, supplied: EffectProofs? = null): EffectProofs? =
    when (item) {
        is DeclarationCandidate.EffectProgram ->
            effectProgram(item.sir, item.definition, item.noThrow, item.access, item.postconditions, supplied,
                if (supplied == null) item.normalExitProofSearch() else null, loopWorkers = item.loopWorkers,
                terminating = item.terminating)
        is DeclarationCandidate.Program -> {
            if (item.intrinsic != null || item.decision != null) {
                throw CoreKernelException("member '$name' cannot register a native binding or default decision")
            }
            program(item.sir, item.definition, item.certificate, item.exportEquation)
            null
        }
    }

private fun DeclarationCandidate.EffectProgram.normalExitProofSearch() =
    if (noThrow) ScopedProofSearch(sourceNormalExitProofSearch()) else null

internal fun InstallationTransaction.installCandidate(item: DeclarationCandidate, quotientDeclaredHere: Boolean = false) {
    when (item) {
        is DeclarationCandidate.Definition -> define(item.declaration, item.exported, item.exportEquation, item.typeAlias, item.callSignature)
        is DeclarationCandidate.Theorem -> theorem(item.declaration, item.exported, item.callSignature)
        is DeclarationCandidate.RuleGroup -> ruleGroup(item.name, item.members, item.exported)
        is DeclarationCandidate.Quotient -> {
            if (!quotientDeclaredHere) {
                throw CoreKernelException("the quotient primitive must be declared in the Prelude's $quotientSource")
            }
            quotient(item.declaration, item.exported)
        }
        is DeclarationCandidate.Program -> {
            try {
                program(
                    item.sir, item.definition, item.certificate,
                    item.exported, item.exportEquation, item.intrinsic, item.decision?.proposition,
                )
            } catch (e: ProgramPostconditionException) {
                throw LogicDiagnostic(item.postconditionSpan, e.message ?: "kernel rejected program postcondition").also { it.initCause(e) }
            } catch (e: DecisionBindingException) {
                throw LogicDiagnostic(checkNotNull(item.decision).span, e.message.orEmpty())
            }
        }
        is DeclarationCandidate.Inductive -> inductive(item.inductive, item.exported, item.hiddenMembers, item.ghostParameters)
        is DeclarationCandidate.MutualInductives -> inductives(
            UncheckedInductiveBlock(item.families.map { it.inductive }),
            item.families.filter { it.exported }.mapTo(linkedSetOf()) { it.inductive.name },
            item.families.flatMapTo(linkedSetOf()) { it.hiddenMembers },
            item.families.flatMap { it.ghostParameters.entries }.associate { it.key to it.value },
        )
        is DeclarationCandidate.NominalClass -> {
            check(item.members.isEmpty()) { "nominal members require grouped installation or proof replay" }
            nominalClass(item.name, item.recipe, item.exported)
        }
        is DeclarationCandidate.EffectProgram -> error("effect programs require explicit source installation or proof replay")
    }
}

private class DeclarationJob(val names: List<LName>, val span: SourceSpan, val install: () -> Unit)

/** Wake the jobs waiting for a committed declaration. Generated names may appear only in the kernel. */
private fun installInDependencyOrder(
    jobs: List<DeclarationJob>, bundledDependencies: Set<LName>, installed: (LName) -> Boolean,
) {
    val ready = ArrayDeque(jobs)
    val runnable = jobs.toMutableSet()
    val owners = buildMap { for (job in jobs) for (name in job.names) put(name, job) }
    class Waiting(val diagnostic: LogicPendingDeclaration) {
        val jobs = mutableListOf<DeclarationJob>()
    }
    val waiting = linkedMapOf<LName, Waiting>()
    fun wake(dependency: Waiting) {
        for (job in dependency.jobs) {
            runnable.add(job)
            ready.addLast(job)
        }
    }
    while (ready.isNotEmpty()) {
        var advanced = false
        while (ready.isNotEmpty()) {
            val job = ready.removeFirst()
            if (!runnable.remove(job)) continue
            try {
                job.install()
            } catch (failure: RuntimeException) {
                // During Prelude bootstrap, generated certificates can refer to a later source declaration.
                val pending = failure as? LogicPendingDeclaration ?: run {
                    if (bundledDependencies.isEmpty()) throw failure
                    val missing = generateSequence<Throwable>(failure) { it.cause }
                        .mapNotNull { (it as? CoreKernelException)?.missingDeclaration }
                        .firstOrNull { it in bundledDependencies } ?: throw failure
                    LogicPendingDeclaration(missing, (failure as? LogicDiagnostic)?.span ?: job.span)
                }
                waiting.getOrPut(pending.dependency) { Waiting(pending) }.jobs.add(job)
                // Install a known prerequisite before more consumers discover that it is missing.
                owners[pending.dependency]?.takeIf(runnable::contains)?.let(ready::addFirst)
                continue
            }
            advanced = true
            for (name in job.names) waiting.remove(name)?.let(::wake)
        }
        if (waiting.isEmpty()) return
        if (advanced) {
            val blocked = waiting.iterator()
            for ((name, dependants) in blocked) {
                if (installed(name)) {
                    wake(dependants)
                    blocked.remove()
                }
            }
        }
        if (ready.isEmpty()) throw waiting.values.first().diagnostic
    }
}
