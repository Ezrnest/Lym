package lymc.toolchain

import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import lymc.artifact.ArtifactIdentity
import lymc.elab.LogicSymbol
import lymc.elab.parseLogic
import lymc.elab.usesEffectWorker
import lymc.frontend.Lexer
import lymc.frontend.Parser
import lymc.frontend.SourceFile
import lymc.frontend.SourceOperatorMetadata
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.ImportDecl
import lymc.frontend.ast.Program
import lymc.frontend.sourceTextDigest
import lymc.frontend.project.ProjectPlan
import lymc.frontend.project.loadProject

class LogicInputError(message: String) : RuntimeException(message)

internal data class LogicSourceRevision(val path: String, val digest: String)

internal data class ParsedLogicSource(
    val revision: LogicSourceRevision, val program: Program, val proofGroupSources: Map<Int, ArtifactIdentity>,
    val interfaceRevision: LogicSourceRevision, val opaqueEffectBodies: List<Int>,
    val localOperators: List<LogicSymbol>, val importedOperators: List<SourceOperatorMetadata>,
)

/** An explicit source grouping supplied to the toolchain. Package visibility still follows the source. */
class SourceModule(val name: String, packages: List<String>) {
    val packages: List<String> = java.util.List.copyOf(packages)

    init {
        require(validLibraryName(name)) { "invalid source module name '$name'" }
        require(packages.isNotEmpty() && packages.distinct().size == packages.size && packages.all(::validLibraryName)) {
            "module '$name' needs distinct named source packages"
        }
    }
}

internal enum class LogicSourceKind { WORKSPACE, PRELUDE, OPT_IN }

internal data class LogicSourceModule(
    val name: String, val packages: List<String>, val kind: LogicSourceKind = LogicSourceKind.WORKSPACE,
) {
    val isPrelude: Boolean get() = kind == LogicSourceKind.PRELUDE
    val isToolchainOwned: Boolean get() = isPrelude || kind == LogicSourceKind.OPT_IN
}

/** Source roots are consulted only for packages reached from the requested files. */
internal class ModuleSources(
    input: List<Path>,
    roots: List<Path>,
    private val previous: Map<String, ParsedLogicSource> = emptyMap(),
    private val checkpoint: () -> Unit = {},
    private val publishedPackages: Set<String> = emptySet(),
    modules: List<SourceModule> = emptyList(),
    requestedModule: String? = null,
    preludeRoot: Path? = null,
    private val project: ProjectPlan? = null,
    private val nativeProject: Boolean = false,
    val cacheProofGroups: Boolean = false,
    private val standardLibrary: StandardLibrarySources? = null,
) {
    private val roots = roots.map { it.toRealPath() }.distinct().also { all ->
        for (root in all) {
            if (!Files.isDirectory(root) || all.any { it != root && root.startsWith(it) }) {
                throw LogicInputError("invalid or overlapping source root: $root")
            }
        }
    }
    val workspacePrelude = preludeRoot?.let { supplied ->
        val root = try {
            supplied.toRealPath()
        } catch (failure: IOException) {
            throw LogicInputError("cannot open Prelude source root '$supplied': ${failure.message}")
        }
        if (!Files.isDirectory(root)) throw LogicInputError("Prelude source root '$supplied' is not a directory")
        root
    }
    private val files = mutableMapOf<String, ParsedLogicSource>()
    private val headers = mutableMapOf<String, SourceHeader>()
    private val byPackage = mutableMapOf<String, MutableList<SourceHeader>>()
    private val discovered = mutableMapOf<String, List<Path>>()
    private val reachableProjects = mutableMapOf<Path, Set<Path>>()
    // Manifest entries belong to this class loader. Source contents and provider
    // conflicts are checked against the inputs of each request.
    private companion object {
        val preludeManifest by lazy { resource("META-INF/lym-prelude-sources") }
        val preludePaths by lazy { sourcePaths(preludeManifest, "Prelude") }
        val prelude by lazy { preludePaths.groupBy(::packageOfPath) }
        val optIn by lazy { sourcePaths(resource("META-INF/lym-opt-in-sources"), "opt-in").groupBy(::packageOfPath) }

        private fun resource(path: String): String =
            ModuleSources::class.java.classLoader.getResourceAsStream(path)?.use { it.readAllBytes().decodeToString() }
                ?: throw LogicInputError("missing bootstrap resource '$path'")

        private fun sourcePaths(manifest: String, description: String): List<String> =
            manifest.lineSequence().filter(String::isNotBlank).toList().also { paths ->
                if (paths.isEmpty() || paths.toSet().size != paths.size || paths.any { path ->
                        !path.startsWith("lym/") || path.split('/').any { it.isBlank() || it == "." || it == ".." } ||
                            !validLibraryPackage(packageOfPath(path)) || !isSourceSpelling(path)
                    }) {
                    throw LogicInputError("invalid $description source manifest: expected unique listed package source files")
                }
            }

        private fun isSourceSpelling(name: String): Boolean = name.endsWith(".lym", true) || name.endsWith(".lymx", true)
    }

    init {
        optIn.keys.firstOrNull { it in prelude || it in publishedPackages }?.let { name ->
            throw LogicInputError("opt-in package '$name' has another installed or published provider")
        }
    }
    val preludeModule = LogicSourceModule("<prelude>", prelude.keys.toList(), LogicSourceKind.PRELUDE)
    val requested = input.map { read(it.toRealPath()).program }
    private val moduleNames = mutableSetOf<String>()
    private val sourceModules = buildMap {
        val groups = if (requestedModule == null) emptyList() else {
            val packages = requested.map { it.packageName.orEmpty() }.distinct()
            if (!validLibraryName(requestedModule)) throw LogicInputError("invalid source module name '$requestedModule'")
            if (packages.isEmpty() || packages.any { !isPublishablePackage(it) }) {
                throw LogicInputError("module '$requestedModule' needs named source packages")
            }
            listOf(LogicSourceModule(requestedModule, packages))
        }
        for (module in modules.map { LogicSourceModule(it.name, it.packages) } + groups) {
            if (!moduleNames.add(module.name)) throw LogicInputError("duplicate source module name '${module.name}'")
            for (name in module.packages) {
                if (put(name, module) != null) throw LogicInputError("source package '$name' belongs to more than one module")
                if (name in publishedPackages) throw LogicInputError("package '$name' has both a source module and a published provider")
            }
        }
    }

    fun snapshot(): Map<String, ParsedLogicSource> = files.toMap()

    /** A request may only publish work for the source inventory it actually checked. */
    fun requireCurrent() {
        if (project != null && loadProject(project.manifest) != project) changed(project.manifest.toString())
        for ((name, paths) in discovered) {
            if (findPackageFiles(name) != paths) changed("package '$name'")
        }
        for ((origin, parsed) in files) {
            val path = Path.of(origin)
            if (!path.isAbsolute) continue
            val digest = try {
                sourceTextDigest(Files.readString(path))
            } catch (_: IOException) {
                changed(origin)
            }
            if (digest != parsed.revision.digest) changed(origin)
        }
    }

    private fun changed(origin: String): Nothing = throw LogicInputError("source changed while checking: $origin; retry the request")

    fun preludeInventory(revisions: List<LogicSourceRevision>): PreludeSourceInventory =
        PreludeSourceInventory(preludePaths, ArtifactIdentity.content(preludeManifest.toByteArray()).hex, revisions)

    fun bundledRevisions(): List<LogicSourceRevision> = prelude.values.flatten().map { path ->
        checkpoint()
        LogicSourceRevision(path, sourceTextDigest(resource(path)))
    }

    private fun header(
        path: String, text: String, cacheGroups: Boolean = false, allowNativeBindings: Boolean = false, retain: Boolean = true,
    ): SourceHeader {
        val revision = LogicSourceRevision(path, sourceTextDigest(text))
        val cached = previous[path]?.takeIf { it.revision == revision && (allowNativeBindings || it.program.nativeBindings.isEmpty()) }
        val source = SourceFile(path, text)
        val tokens by lazy(LazyThreadSafetyMode.NONE) { Lexer(source).lex() }
        val program = cached?.program ?: Parser.header(tokens)
        val local = cached?.localOperators ?: operatorHeaders(program.packageName, tokens)
        return SourceHeader(program, local) { imported ->
            val parsed = if (cached != null && cached.importedOperators == imported) cached else {
                val tree = Parser(tokens, importedOperators = imported).parseLogic(source, allowNativeBindings)
                val groups = if (cacheGroups) tree.proofGroupSources(source, imported) else emptyMap()
                val opaqueBodies = if (cacheGroups) tree.declarations.indices.filter { index ->
                    (tree.declarations[index] as? FunDecl)?.hasOpaqueEffectBody() == true
                } else emptyList()
                val boundary = if (opaqueBodies.isEmpty()) revision else tree.effectInterfaceRevision(source, opaqueBodies)
                ParsedLogicSource(revision, tree, groups, boundary, opaqueBodies, local, imported)
            }
            if (retain) files[path] = parsed
            parsed
        }
    }

    private fun read(path: Path): SourceHeader = headers.getOrPut(path.toString()) {
        checkpoint()
        if (!isSource(path)) throw LogicInputError("expected .lym or .lymx source: $path")
        val file = header(path.toString(), Files.readString(path), cacheProofGroups, allowNativeBindings = nativeProject)
        val name = file.program.packageName.orEmpty()
        val extension = standardLibrary
        if (extension != null) {
            if (!isExtensionPackage(name) || path.parent != extension.root.resolve(name.replace('.', '/'))) {
                throw LogicInputError("standard library source '$path' must provide an unreserved lym.* package under '${extension.root}'")
            }
        } else if (reservedLibraryPackage(name)) {
            throw LogicInputError("reserved package '$name' in $path")
        }
        if (roots.isNotEmpty() && (name.isEmpty() || roots.none { it.resolve(name.replace('.', '/')) == path.parent })) {
            throw LogicInputError("package '$name' does not match a source root for $path")
        }
        byPackage.getOrPut(name) { mutableListOf() }.add(file)
        file
    }

    private fun isSource(path: Path): Boolean = isSourceSpelling(path.fileName.toString())


    private fun discover(name: String): List<Path> = discovered.getOrPut(name) { findPackageFiles(name) }

    private fun findPackageFiles(name: String): List<Path> =
        roots.flatMap { root ->
            val dir = root.resolve(name.replace('.', '/'))
            if (!Files.isDirectory(dir)) emptyList() else Files.list(dir).use { paths ->
                paths.filter { isSource(it) && Files.isRegularFile(it) }.sorted().toList()
            }
        }

    fun isToolchainPackage(name: String): Boolean = name in prelude || name in optIn

    private fun isExtensionPackage(name: String): Boolean =
        standardLibrary != null && name.startsWith("lym.") && validLibraryPackage(name) && !isToolchainPackage(name)

    fun isPublishablePackage(name: String): Boolean = validLibraryName(name) || isExtensionPackage(name)

    fun isResourcePrelude(module: LogicSourceModule): Boolean = module === preludeModule && workspacePrelude == null

    fun moduleFor(name: String): LogicSourceModule {
        if (name in prelude) return preludeModule
        if (name in optIn) return LogicSourceModule(name, listOf(name), LogicSourceKind.OPT_IN)
        sourceModules[name]?.let { return it }
        if (name in moduleNames) throw LogicInputError("source package '$name' conflicts with an explicit module name")
        return LogicSourceModule(name.ifEmpty { "<root>" }, listOf(name))
    }

    fun hasSource(name: String): Boolean = isToolchainPackage(name) || name in byPackage || discover(name).isNotEmpty()

    private fun preludeSource(path: String, name: String): SourceHeader {
        val listed = workspacePrelude?.resolve(path)
        val origin = listed?.toString() ?: path
        checkpoint()
        val text = if (listed == null) resource(path) else {
            try {
                val source = listed.toRealPath()
                if (!source.startsWith(checkNotNull(workspacePrelude))) {
                    throw LogicInputError("listed Prelude source '$listed' escapes Prelude source root '$workspacePrelude'")
                }
                if (!Files.isRegularFile(source)) throw LogicInputError("listed Prelude source '$listed' is not a regular file")
                Files.readString(source)
            } catch (failure: IOException) {
                throw LogicInputError("cannot read listed Prelude source '$listed': ${failure.message}")
            }
        }
        val file = header(origin, text, retain = listed != null)
        if (file.program.packageName != name) throw LogicInputError("Prelude source '$origin' must declare package '$name'")
        // The manifest lists each bundled file once. An installed module retains its revisions
        // and symbols, so there is no consumer for a second, session-long copy of its syntax.
        // Workspace files still need commit-time revalidation and per-file edit reuse.
        return file
    }

    private fun optInSource(path: String, name: String): SourceHeader = headers.getOrPut(path) {
        checkpoint()
        val file = header(path, resource(path))
        if (file.program.packageName != name || !file.program.isTrusted) {
            throw LogicInputError("opt-in source '$path' must declare trusted package '$name'")
        }
        file
    }

    fun packageSources(name: String): List<SourceHeader> {
        prelude[name]?.let { paths -> return paths.map { preludeSource(it, name) } }
        optIn[name]?.let { paths -> return paths.map { optInSource(it, name) } }
        for (path in discover(name)) {
            val real = path.toRealPath()
            if (real.parent != path.parent) throw LogicInputError("source escapes package directory: $path")
            read(real)
        }
        return byPackage[name].orEmpty().toList()
    }

    fun packageFor(file: Program, spec: ImportDecl): String {
        val target = spec.name.removeSuffix(".*")
        var name = target
        while (name.isNotEmpty()) {
            if (name in publishedPackages || hasSource(name)) {
                checkProjectImport(file.packageName.orEmpty(), name, spec)
                return name
            }
            if (spec.name.endsWith(".*")) break
            name = name.substringBeforeLast('.', "")
        }
        throw LogicInputError("${spec.span}: unresolved import '${spec.name}'")
    }

    private fun checkProjectImport(importer: String, provider: String, spec: ImportDecl) {
        val plan = project ?: return
        val owner = plan.packageOwners[importer] ?: return
        val dependency = plan.packageOwners[provider] ?: return
        val reachable = reachableProjects.getOrPut(owner) {
            buildSet {
                val pending = ArrayDeque(listOf(owner))
                while (pending.isNotEmpty()) {
                    val manifest = pending.removeFirst()
                    if (add(manifest)) pending.addAll(plan.projectDependencies.getValue(manifest))
                }
            }
        }
        if (dependency !in reachable) {
            projectError("project.import-owner", "package '$provider' is outside the dependencies of project '$owner'", spec.span)
        }
    }
}

/** Preserve every authored input except bodies of opaque, standalone, explicitly non-throwing effects. */
private fun FunDecl.hasOpaqueEffectBody(): Boolean = body != null && noThrow && !isPure && !transparent && usesEffectWorker &&
    mutualGroup == null && extensionMemberName == null && tacticAnnotation == null && intrinsic == null && decisionFor == null

private fun Program.effectInterfaceRevision(source: SourceFile, bodies: List<Int>): LogicSourceRevision {
    val digest = ArtifactIdentity.build("v0.43 opaque effect source boundary") {
        count(bodies.size)
        var start = 0
        for (index in bodies) {
            var body = checkNotNull((declarations[index] as FunDecl).body)
            // Synthetic lambdas start at the next parameter list, before the result type and contract.
            while (body is Expr.Lambda && body.isParameterGroup) body = body.body
            text(source.text.substring(start, body.span.start.offset))
            start = body.span.end.offset
        }
        text(source.text.substring(start))
    }
    return LogicSourceRevision(source.path, digest.hex)
}

internal fun packageOfPath(path: String): String = path.substringBeforeLast('/').replace('/', '.')
