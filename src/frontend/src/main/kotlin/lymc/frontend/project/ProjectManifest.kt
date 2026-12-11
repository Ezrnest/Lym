package lymc.frontend.project

import java.io.IOException
import java.nio.file.Files
import java.nio.file.InvalidPathException
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import lymc.frontend.Diagnostic
import lymc.frontend.Severity
import lymc.frontend.SourceLocation
import lymc.frontend.SourceSpan
import lymc.frontend.isLymSourcePath

internal const val PROJECT_MANIFEST = "lym.project"

data class ProjectTarget(
    val name: String,
    val entry: ProjectEntryRequest,
    val span: SourceSpan,
)

data class ProjectEntryRequest(val path: Path, val name: String)

data class ProjectExtension(val version: String, val span: SourceSpan)

data class ProjectPlan(
    val manifest: Path,
    val roots: List<Path>,
    val sources: List<Path>,
    val packages: Map<String, List<Path>>,
    val runTargets: Map<String, ProjectTarget>,
    val extension: ProjectExtension?,
    val nativeSelections: Map<String, List<ProjectNativeSelection>>,
    val packageOwners: Map<String, Path>,
    val projectDependencies: Map<Path, List<Path>>,
)

data class ProjectNativeSelection(val binding: String, val span: SourceSpan)

class ProjectConfigurationException(val diagnostic: Diagnostic) : IllegalArgumentException(diagnostic.message) {
    constructor(code: String, message: String, span: SourceSpan?) : this(Diagnostic(Severity.ERROR, message, span, code))
}

fun findProject(start: Path): Path? =
    generateSequence(start.toAbsolutePath().normalize()) { it.parent }
        .map { it.resolve(PROJECT_MANIFEST) }
        .firstOrNull { Files.exists(it, NOFOLLOW_LINKS) }

/** Load the nearest project manifest from a directory or one of its descendants. */
fun discoverProject(start: Path): ProjectPlan = loadProject(findProject(start)
    ?: projectError("project.not-found", "no lym.project found from '$start'", null))

fun loadProject(manifestPath: Path): ProjectPlan {
    val loaded = linkedMapOf<Path, Manifest>()
    val graph = linkedMapOf<Path, List<Path>>()
    val active = mutableListOf<Path>()
    var extension: ProjectExtension? = null
    fun visit(path: Path, dependencySpan: SourceSpan?): Manifest {
        val manifest = access(path, dependencySpan) { path.toRealPath() }
        if (manifest in active) {
            projectError("project.dependency-cycle",
                "cyclic project dependency: ${(active.dropWhile { it != manifest } + listOf(manifest)).joinToString(" -> ")}",
                dependencySpan)
        }
        loaded[manifest]?.let { return it }
        val parsed = readManifest(manifest)
        active.add(manifest)
        loaded[manifest] = parsed
        parsed.extension?.let { requested ->
            if (extension != null && extension?.version != requested.version) {
                projectError("project.dependency-version",
                    "conflicting LymStdlib versions '${extension?.version}' and '${requested.version}'", requested.span)
            }
            if (extension == null) extension = requested
        }
        graph[manifest] = parsed.dependencies.map { dependency ->
            visit(dependency.path.resolve(PROJECT_MANIFEST), dependency.span).path
        }.distinct()
        active.removeAt(active.lastIndex)
        return parsed
    }
    val project = visit(manifestPath, null)
    val roots = loaded.values.flatMap(Manifest::roots)
    val canonicalRoots = linkedMapOf<Path, Root>()
    for (root in roots) {
        val realPath = access(root.path, root.span) { root.path.toRealPath() }
        val overlap = canonicalRoots.entries.firstOrNull { realPath.startsWith(it.key) || it.key.startsWith(realPath) }
        if (overlap != null) {
            projectError("project.source-root-overlap", "source root '${root.path}' overlaps '${overlap.value.path}'", root.span)
        }
        canonicalRoots[realPath] = root
    }

    val owners = mutableMapOf<String, Root>()
    val packages = linkedMapOf<String, MutableList<Path>>()
    val sources = mutableListOf<Path>()
    for (root in roots) {
        val paths = access(root.path, root.span) {
            Files.walk(root.path).use { stream ->
                stream.filter { it.fileName.toString().isLymSourcePath() && Files.isRegularFile(it) }.sorted().toList()
            }
        }
        for (path in paths) {
            val packageName = root.path.relativize(path.parent).joinToString(".")
            val previous = owners.putIfAbsent(packageName, root)
            if (previous != null && previous.owner != root.owner) {
                projectError("project.package-owner",
                    "package '$packageName' is provided by both '${previous.owner}' and '${root.owner}'", root.span)
            }
            packages.getOrPut(packageName) { mutableListOf() }.add(path)
            if (root.owner == project.path && (project.checks.isEmpty() || project.checks.any(path::startsWith))) sources.add(path)
        }
    }
    val selected = sources.toSet()
    for (target in project.runTargets.values) {
        if (target.entry.path !in selected) {
            projectError("project.target-source", "target '${target.name}' is outside the project check scope: ${target.entry.path}", target.span)
        }
    }
    if (sources.isEmpty()) projectError("project.empty-scope", "project check scope contains no .lym or .lymx files", manifestSpan(project.path))
    for ((target, bindings) in project.nativeSelections) {
        if (target !in project.runTargets) {
            projectError("project.native-target", "unknown execution target '$target' for native binding", bindings.first().span)
        }
    }
    return ProjectPlan(project.path, roots.map { it.path }, sources.sorted(), packages, project.runTargets,
        extension, project.nativeSelections, owners.mapValues { it.value.owner }, graph)
}

private data class Root(val path: Path, val owner: Path, val span: SourceSpan)
private data class Dependency(val path: Path, val span: SourceSpan)
private data class Manifest(
    val path: Path,
    val roots: List<Root>,
    val checks: List<Path>,
    val runTargets: Map<String, ProjectTarget>,
    val dependencies: List<Dependency>,
    val extension: ProjectExtension?,
    val nativeSelections: Map<String, List<ProjectNativeSelection>>,
)

private val identifier = Regex("[\\p{L}_][\\p{L}\\p{N}_']*")
private val targetName = Regex("[A-Za-z0-9][A-Za-z0-9_-]*")
private val fixedRelease = Regex("[0-9]+\\.[0-9]+\\.[0-9]+(?:-[A-Za-z0-9]+(?:[.-][A-Za-z0-9]+)*)?")
private val token = Regex(""""(?:[^"\\]|\\["\\])*"|[^#"\s]+|#.*""")

private fun readManifest(path: Path): Manifest {
    val directory = path.parent
    val roots = mutableListOf<Root>()
    val checks = linkedMapOf<Path, SourceSpan>()
    val runTargets = linkedMapOf<String, ProjectTarget>()
    val dependencies = mutableListOf<Dependency>()
    val dependencyNames = mutableSetOf<String>()
    val nativeSelections = linkedMapOf<String, MutableList<ProjectNativeSelection>>()
    var extension: ProjectExtension? = null
    var offset = 0
    val contents = access(path, null) { Files.readString(path) }
    for ((index, line) in contents.split('\n').withIndex()) {
        val span = SourceSpan(
            SourceLocation(offset, index + 1, 1, path.toString()),
            SourceLocation(offset + line.length, index + 1, line.length + 1, path.toString()),
        )
        offset += line.length + 1
        val fields = manifestFields(line, span)
        val directive = fields.firstOrNull() ?: continue
        fun fail(message: String): Nothing = projectError("project.manifest", message, span)
        fun arity(count: Int) {
            if (fields.size != count) fail("'$directive' expects ${count - 1} fields")
        }
        fun resolve(value: String, local: Boolean): Path {
            val raw = try { Path.of(value) } catch (_: InvalidPathException) { fail("invalid path '$value'") }
            if (value.isEmpty() || raw.isAbsolute) fail("expected a relative path, found '$value'")
            val resolved = directory.resolve(raw).normalize()
            if (local && !resolved.startsWith(directory)) fail("path '$value' escapes the project")
            return resolved
        }
        when (directive) {
            "source", "check" -> {
                arity(2)
                val selected = resolve(fields[1], local = true)
                val real = access(selected, span) { selected.toRealPath() }
                if (real != selected || !Files.isDirectory(real)) {
                    fail("'${fields[1]}' must be a project directory without symbolic links")
                }
                when (directive) {
                    "source" -> roots += Root(selected, path, span)
                    else -> if (checks.put(selected, span) != null) fail("duplicate check directory '$selected'")
                }
            }
            "run" -> {
                arity(4)
                val name = fields[1]
                if (!targetName.matches(name)) fail("invalid target name '$name'")
                val source = resolve(fields[2], local = true)
                val function = fields[3]
                if (!source.fileName.toString().isLymSourcePath() || !identifier.matches(function)) {
                    fail("expected a .lym or .lymx file and a source function name")
                }
                val target = ProjectTarget(name, ProjectEntryRequest(source, function), span)
                if (runTargets.put(name, target) != null) fail("duplicate run target '$name'")
            }
            "dependency" -> {
                arity(4)
                if (!targetName.matches(fields[1])) fail("invalid dependency name '${fields[1]}'")
                if (!dependencyNames.add(fields[1])) fail("duplicate dependency '${fields[1]}'")
                when (fields[2]) {
                    "project" -> dependencies += Dependency(resolve(fields[3], local = false), span)
                    "LymStdlib" -> {
                        if (extension != null) fail("only one LymStdlib dependency may be declared")
                        if (!fixedRelease.matches(fields[3])) fail("LymStdlib requires one exact release version")
                        extension = ProjectExtension(fields[3], span)
                    }
                    else -> fail("unknown dependency kind '${fields[2]}'")
                }
            }
            "use-native" -> {
                arity(3)
                val name = fields[1]
                val binding = fields[2]
                if (!targetName.matches(name) || '.' !in binding || binding.split('.').any { !identifier.matches(it) }) {
                    fail("expected a target name and qualified native binding")
                }
                val selections = nativeSelections.getOrPut(name) { mutableListOf() }
                if (selections.any { it.binding == binding }) fail("duplicate native binding '$binding' for target '$name'")
                selections += ProjectNativeSelection(binding, span)
            }
            else -> fail("unknown project directive '$directive'")
        }
    }
    val rootPaths = roots.map { it.path }
    for ((check, span) in checks) {
        if (rootPaths.none(check::startsWith)) {
            projectError("project.check-scope", "check directory '$check' must be within a source root", span)
        }
    }
    return Manifest(path, roots, checks.keys.toList(), runTargets, dependencies, extension, nativeSelections)
}

private fun manifestFields(line: String, span: SourceSpan): List<String> = buildList {
    var end = 0
    for (match in token.findAll(line)) {
        val start = match.range.first
        if ((isNotEmpty() && start == end) || line.substring(end, start).any { !it.isWhitespace() }) {
            projectError("project.manifest", "expected whitespace-separated fields and valid quoted strings", span)
        }
        val value = match.value
        if (value.startsWith("#")) return@buildList
        add(if (value.startsWith('"')) value.substring(1, value.length - 1).replace(Regex("""\\(["\\])"""), "$1") else value)
        end = match.range.last + 1
    }
    if (line.substring(end).any { !it.isWhitespace() }) projectError("project.manifest", "unterminated quoted field", span)
}

private fun manifestSpan(path: Path): SourceSpan =
    SourceLocation(0, 1, 1, path.toString()).let { SourceSpan(it, it) }

private inline fun <T> access(path: Path, span: SourceSpan?, action: () -> T): T = try {
    action()
} catch (error: IOException) {
    projectError("project.source-access", "unable to access '$path': ${error.message}", span ?: manifestSpan(path))
} catch (error: java.io.UncheckedIOException) {
    projectError("project.source-access", "unable to access '$path': ${error.message}", span ?: manifestSpan(path))
} catch (error: SecurityException) {
    projectError("project.source-access", "unable to access '$path': ${error.message}", span ?: manifestSpan(path))
}

private fun projectError(code: String, message: String, span: SourceSpan?): Nothing =
    throw ProjectConfigurationException(code, message, span)
