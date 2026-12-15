package lymc.toolchain

import java.io.ByteArrayInputStream
import java.io.DataInputStream
import java.io.IOException
import java.nio.file.Files
import java.nio.file.NoSuchFileException
import java.nio.file.Path
import java.nio.file.StandardCopyOption.ATOMIC_MOVE
import java.nio.file.StandardCopyOption.REPLACE_EXISTING
import lymc.artifact.ArtifactIdentity
import lymc.artifact.format
import lymc.core.LName
import lymc.elab.LogicSymbol
import lymc.installation.PublishedModuleInterface

/** Select a source-free library by the SHA-256 printed at publication. */
data class LogicLibraryInput(val file: Path, val sha256: String, internal val localBuildSnapshot: Boolean = false) {
    companion object {
        /** Read local build state in compiler replay tests. Published library consumers use the public interface. */
        fun localSnapshot(file: Path, sha256: String) = LogicLibraryInput(file, sha256, localBuildSnapshot = true)
    }
}

internal data class ReplayFileScope(
    val origin: String,
    val declarations: List<List<LogicSymbol>>,
    val importedNames: Set<LName>,
    val explicitAxioms: Set<LName>,
)

internal data class LibraryAlias(val spelling: String, val name: LName, val owner: String)

internal data class PublishedLogicPackage(
    val name: String,
    val files: List<ReplayFileScope>,
    val aliases: List<LibraryAlias>,
)

internal data class PublishedLogicModule(
    val name: String,
    val imports: List<String>,
    val packages: Map<String, PublishedLogicPackage>,
    val steps: List<ModuleReplayStep>,
    val surface: PublishedModuleInterface? = null,
    val externalInterfaces: Map<String, ArtifactIdentity> = emptyMap(),
    val interfaceImports: Set<String> = emptySet(),
) {
    val files: List<ReplayFileScope> get() = packages.values.flatMap { it.files }
}

internal data class LogicLibraryContents(
    val bootstrap: Map<String, ArtifactIdentity>,
    val modules: Map<String, PublishedLogicModule>,
) {
    val packageModules: Map<String, PublishedLogicModule> = buildMap {
        for (module in modules.values) for (name in module.packages.keys) {
            check(put(name, module) == null) { "duplicate published package '$name'" }
        }
    }
}

internal class JvmExports(val module: String, val names: Map<String, Pair<String, String?>>)

/** A pinned container supplies candidates. Only the installer issues checked modules. */
internal class PublishedLogicLibrary private constructor(
    val origin: Path, val fileIdentity: ArtifactIdentity, val publication: ArtifactIdentity,
    val contents: LogicLibraryContents, private val jvmExports: JvmExports?,
) {
    fun jvmNames(moduleName: String): Map<String, Pair<String, String?>> =
        if (jvmExports?.module == moduleName) jvmExports.names else emptyMap()

    fun moduleIdentity(name: String): ArtifactIdentity = contents.modules.getValue(name).let { claim ->
        if (claim.surface != null) LogicLibraryCodec.interfaceIdentity(claim) else ArtifactIdentity.build("published logic library module") {
            hash(fileIdentity)
            text(name)
        }
    }

    fun reject(message: String): Nothing = throw LogicInputError("library '$origin': $message")

    companion object {
        fun read(input: LogicLibraryInput): PublishedLogicLibrary = read(input, standardLibrary = false)

        fun read(release: InstalledStandardLibrary): PublishedLogicLibrary = read(release.logical, standardLibrary = true)

        private fun read(input: LogicLibraryInput, standardLibrary: Boolean): PublishedLogicLibrary {
            val expected = try {
                ArtifactIdentity.parse(input.sha256)
            } catch (_: IllegalArgumentException) {
                throw LogicInputError("library '${input.file}': expected a SHA-256 in lowercase hexadecimal")
            }
            val path = input.file.toRealPath()
            if (!Files.isRegularFile(path)) throw LogicInputError("library '$path': expected a regular file")
            val bytes = Files.newInputStream(path).use { stream ->
                stream.readNBytes(LogicLibraryCodec.maxBytes + 1)
            }
            if (bytes.size > LogicLibraryCodec.maxBytes) {
                throw LogicInputError("library '$path': archive exceeds the byte limit")
            }
            if (ArtifactIdentity.content(bytes) != expected) {
                throw LogicInputError("library '$path': SHA-256 does not match the requested publication")
            }
            return decode(path, expected, bytes, standardLibrary, input.localBuildSnapshot)
        }

        /** Only the separately pinned proof record binds these logical bytes to the original archive. */
        fun forProofAudit(record: Path, publication: ArtifactIdentity, bytes: ByteArray): PublishedLogicLibrary {
            val library = decode(record, ArtifactIdentity.content(bytes), bytes, standardLibrary = false,
                localSnapshot = false, proofPublication = publication)
            if (library.contents.modules.values.any { it.surface?.tacticImplementations?.isEmpty() != true }) {
                library.reject("proof audit requires public interfaces without tactic implementations")
            }
            return library
        }

        private fun decode(
            path: Path, fileIdentity: ArtifactIdentity, bytes: ByteArray, standardLibrary: Boolean, localSnapshot: Boolean,
            proofPublication: ArtifactIdentity? = null,
        ): PublishedLogicLibrary {
            val contents: LogicLibraryContents
            val publication: ArtifactIdentity
            val jvmExports: JvmExports?
            try {
                val input = DataInputStream(ByteArrayInputStream(bytes))
                contents = LogicLibraryCodec.readContents(input, allowLocalSnapshot = localSnapshot)
                if (input.available() != 0 && proofPublication == null && !localSnapshot) {
                    val length = bytes.size - input.available()
                    jvmExports = LogicLibraryCodec.readJvmNames(input, contents)
                    publication = ArtifactIdentity.content(ByteArrayInputStream(bytes, 0, length))
                } else {
                    jvmExports = null
                    publication = proofPublication ?: fileIdentity
                }
                format(input.available() == 0, "trailing logic library data")
            } catch (failure: IOException) {
                throw LogicInputError("library '$path': invalid archive (${failure.message})")
            } catch (failure: IllegalArgumentException) {
                throw LogicInputError("library '$path': invalid archive (${failure.message})")
            }
            if (standardLibrary) {
                contents.packageModules.keys.firstOrNull { !it.startsWith("lym.") }?.let { name ->
                    throw LogicInputError("library '$path': standard library release cannot provide ordinary package '$name'")
                }
            } else {
                contents.packageModules.keys.firstOrNull(::reservedLibraryPackage)?.let { name ->
                    throw LogicInputError("library '$path': reserved package '$name' requires a selected standard library release")
                }
            }
            return PublishedLogicLibrary(path, fileIdentity, publication, contents, jvmExports)
        }
    }
}

internal enum class PublicationKind { ARCHIVE, INTERFACE, PROOF, WORKER }

internal class LogicLibraryCapture(
    private val inputs: List<Path>, private val kind: PublicationKind, val project: ProjectPublication? = null,
) {
    val publicOnly get() = kind != PublicationKind.ARCHIVE
    val collectWorkers get() = kind == PublicationKind.WORKER
    val checksEvidence get() = kind == PublicationKind.PROOF || collectWorkers
    val requiresSteps get() = !publicOnly || collectWorkers
    var verifiedPrelude: CheckedModuleSnapshot? = null
    val workers = mutableMapOf<String, List<ModuleReplayStep>>()

    // Only public interfaces use dependency sets. Preserve the order of local
    // snapshots and never reinterpret a dependency's already signed bytes.
    private val packageOrder = compareBy<String>({ it != "lym.core" }, { it })
    val bootstrap: MutableMap<String, ArtifactIdentity> = if (publicOnly) sortedMapOf(packageOrder) else linkedMapOf()
    private val modules = linkedMapOf<String, PublishedLogicModule>()
    private val dependencySources = linkedSetOf<Path>()
    private lateinit var commitOutput: (() -> Unit) -> Unit

    fun commitWith(commit: (() -> Unit) -> Unit) {
        commitOutput = commit
    }

    fun record(claim: PublishedLogicModule) {
        if (publicOnly && claim.surface == null) {
            throw LogicInputError("dependency '${claim.name}' must be republished as a public interface")
        }
        modules[claim.name] = claim
    }

    fun recordSource(claim: PublishedLogicModule, sources: List<Path> = claim.files.map { Path.of(it.origin) }) {
        record(if (publicOnly) claim.copy(imports = claim.imports.sortedWith(packageOrder)) else claim)
        dependencySources.addAll(sources)
    }

    fun interfaceIdentity(name: String): String = LogicLibraryCodec.interfaceIdentity(modules.getValue(name)).hex

    fun checkOutput(output: Path) {
        if (inputs.any { sameInputFile(output, it) }) {
            throw LogicInputError("library output would overwrite an input: $output")
        }
        if (dependencySources.any { sameInputFile(output, it) } ||
            modules.values.any { claim -> claim.files.any { it.origin == output.toString() } }) {
            throw LogicInputError("library output would overwrite a dependency source: $output")
        }
    }

    fun write(output: Path): String = writeBytes(output, LogicLibraryCodec.encode(contents()))

    fun contents(): LogicLibraryContents {
        if (modules.isEmpty()) throw LogicInputError("a library needs at least one named source package")
        return LogicLibraryContents(bootstrap, modules)
    }

    fun writeBytes(output: Path, bytes: ByteArray): String = writePrepared(output) { bytes to Unit }.first

    fun <T> writePrepared(output: Path, prepare: () -> Pair<ByteArray, T>): Pair<String, T> {
        checkOutput(output)
        val staging = Files.createTempFile(output.parent, "lym-library-", ".tmp")
        return try {
            val (bytes, prepared) = prepare()
            val digest = ArtifactIdentity.content(bytes).hex
            Files.write(staging, bytes)
            commitOutput { Files.move(staging, output, ATOMIC_MOVE, REPLACE_EXISTING) }
            digest to prepared
        } finally {
            Files.deleteIfExists(staging)
        }
    }
}

private fun sameInputFile(output: Path, input: Path): Boolean = output == input || try {
    Files.isSameFile(output, input)
} catch (_: NoSuchFileException) {
    false
}
