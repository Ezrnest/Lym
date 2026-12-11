package lymc.toolchain

import java.io.IOException
import java.nio.file.Files
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import java.nio.file.StandardCopyOption.ATOMIC_MOVE
import java.util.Properties
import lymc.artifact.ArtifactIdentity
import lymc.frontend.project.ProjectExtension

private const val libraryName = "LymStdlib"
private const val releaseDescriptor = "lym-stdlib-release.properties"
private val releaseVersion = Regex("[0-9]+\\.[0-9]+\\.[0-9]+(?:-[a-zA-Z0-9]+(?:[.-][a-zA-Z0-9]+)*)?")

private fun validArtifactName(name: String): Boolean =
    name.isNotBlank() && name != "." && name != ".." && name.none { it in "/\\:" || it.isISOControl() }

/** Source authority used only by an explicit standard library publication. */
class StandardLibrarySources private constructor(val root: Path, val version: String) {
    companion object {
        fun open(release: Path): StandardLibrarySources {
            val directory = release.toRealPath()
            val metadata = readProperties(directory.resolve("lym-stdlib.properties"))
            val version = metadata.getProperty("version").orEmpty()
            require(metadata.getProperty("name") == libraryName && releaseVersion.matches(version)) {
                "invalid $libraryName source release identity at $directory"
            }
            val root = directory.resolve("stdlib").toRealPath()
            require(root.startsWith(directory) && Files.isDirectory(root)) { "invalid $libraryName source root at $directory" }
            return StandardLibrarySources(root, version)
        }
    }

    /** Publish the release descriptor only after both checked artifacts have been written. */
    fun publish(
        interfaceFile: Path, jvmFile: Path, artifacts: () -> Pair<String, String>,
    ): Pair<String, String> {
        require(interfaceFile.parent == jvmFile.parent) { "$libraryName publication outputs must share a release directory" }
        require(interfaceFile != jvmFile) { "$libraryName publication needs separate interface and JVM files" }
        require(listOf(interfaceFile, jvmFile).all { validArtifactName(it.fileName.toString()) }) {
            "$libraryName publication requires valid artifact names"
        }
        val destination = interfaceFile.resolveSibling(releaseDescriptor)
        require(destination != interfaceFile && destination != jvmFile) { "$libraryName descriptor needs a separate file" }
        val publishing = Files.createFile(destination.resolveSibling(".$releaseDescriptor.lock"))
        try {
            for (file in listOf(interfaceFile, jvmFile, destination)) {
                require(!Files.exists(file, NOFOLLOW_LINKS)) { "standard library publication would replace '$file'" }
            }
            val digests = artifacts()
            try {
                writeRelease(destination, interfaceFile, digests.first, jvmFile, digests.second)
            } catch (failure: IOException) {
                Files.deleteIfExists(interfaceFile)
                Files.deleteIfExists(jvmFile)
                throw failure
            }
            return digests
        } finally {
            Files.deleteIfExists(publishing)
        }
    }

    private fun writeRelease(destination: Path, interfaceFile: Path, interfaceDigest: String, jvmFile: Path, jvmDigest: String) {
        val properties = Properties().apply {
            setProperty("name", libraryName)
            setProperty("version", version)
            setProperty("interface", interfaceFile.fileName.toString())
            setProperty("interface.sha256", interfaceDigest)
            setProperty("jvm", jvmFile.fileName.toString())
            setProperty("jvm.sha256", jvmDigest)
        }
        val temporary = Files.createTempFile(destination.parent, "$libraryName-", ".properties")
        try {
            Files.newOutputStream(temporary).use { properties.store(it, null) }
            Files.move(temporary, destination, ATOMIC_MOVE)
        } finally {
            Files.deleteIfExists(temporary)
        }
    }
}

/** Both artifacts belong to the same explicitly selected installed release. */
class InstalledStandardLibrary private constructor(
    internal val version: String, internal val logical: LogicLibraryInput, val jvmFile: Path, val jvmDigest: String,
) {
    val interfaceFile: Path get() = logical.file

    companion object {
        fun resolve(extension: ProjectExtension, home: Path = toolchainHome()): InstalledStandardLibrary {
            val version = extension.version
            fun reject(message: String): Nothing = projectError("project.extension", message, extension.span)
            if (!releaseVersion.matches(version)) reject("invalid $libraryName release version '$version'")
            val descriptor = home.resolve("extensions").resolve(libraryName).resolve(version).resolve(releaseDescriptor)
            if (!Files.isRegularFile(descriptor)) reject("$libraryName release '$version' has no published interface and JVM library at $descriptor")
            val properties = readProperties(descriptor)
            if (properties.getProperty("name") != libraryName || properties.getProperty("version") != version) {
                reject("$libraryName release identity does not match '$version' at $descriptor")
            }
            val directory = descriptor.parent.toRealPath()
            if (descriptor.toRealPath().parent != directory) reject("descriptor escapes $libraryName release '$version'")
            fun file(key: String): Path {
                val value = properties.getProperty(key).orEmpty()
                if (!validArtifactName(value)) {
                    reject("invalid $key file in $libraryName release '$version'")
                }
                val path = directory.resolve(value)
                if (!Files.isRegularFile(path)) reject("missing $key file in $libraryName release '$version': $path")
                val real = path.toRealPath()
                if (real.parent != directory) reject("$key file escapes $libraryName release '$version'")
                return real
            }
            fun digest(key: String): String = try {
                ArtifactIdentity.parse(properties.getProperty(key).orEmpty()).hex
            } catch (_: IllegalArgumentException) {
                reject("invalid $key in $libraryName release '$version'")
            }
            val logical = LogicLibraryInput(file("interface"), digest("interface.sha256"))
            val jvm = file("jvm")
            if (Files.isSameFile(logical.file, jvm)) reject("$libraryName release '$version' needs separate interface and JVM files")
            return InstalledStandardLibrary(version, logical, jvm, digest("jvm.sha256"))
        }

        private fun toolchainHome(): Path {
            System.getProperty("lymc.home")?.let { return Path.of(it).toAbsolutePath().normalize() }
            val source = InstalledStandardLibrary::class.java.protectionDomain.codeSource?.location
            if (source?.protocol == "file") {
                val file = Path.of(source.toURI())
                if (Files.isRegularFile(file) && file.parent?.fileName?.toString() == "lib") return file.parent.parent
            }
            return Path.of(".").toAbsolutePath().normalize()
        }
    }
}

private fun readProperties(path: Path): Properties = try {
    Properties().also { properties -> Files.newInputStream(path).use(properties::load) }
} catch (failure: IOException) {
    throw LogicInputError("cannot read standard library descriptor '$path': ${failure.message}")
} catch (failure: IllegalArgumentException) {
    throw LogicInputError("invalid standard library descriptor '$path': ${failure.message}")
}
