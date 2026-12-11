package lymc.artifact

import java.io.IOException
import java.nio.file.FileAlreadyExistsException
import java.nio.file.Files
import java.nio.file.InvalidPathException
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.NoSuchFileException
import java.nio.file.Path
import java.nio.file.StandardCopyOption.ATOMIC_MOVE
import java.nio.file.StandardCopyOption.REPLACE_EXISTING
import java.nio.file.attribute.BasicFileAttributes
import java.nio.file.attribute.PosixFileAttributes
import java.nio.file.attribute.PosixFilePermission
import java.nio.file.attribute.PosixFilePermissions
import java.nio.file.attribute.UserPrincipal
import java.security.SecureRandom
import java.util.HexFormat
import javax.crypto.SecretKey
import javax.crypto.spec.SecretKeySpec

class LocalArtifactCache private constructor(val modules: Path, val key: SecretKey) {
    companion object {
        fun forCurrentUser(): LocalArtifactCache? = cacheAccess {
            val home = System.getProperty("user.home")?.let(Path::of) ?: return@cacheAccess null
            open(home)
        }

        fun open(home: Path): LocalArtifactCache? = cacheAccess {
            if (!home.isAbsolute) return@cacheAccess null
            val cache = prepareArtifactCache(home) ?: return@cacheAccess null
            val key = loadOrCreateArtifactKey(cache.resolve("keys"), Files.getOwner(cache)) ?: return@cacheAccess null
            LocalArtifactCache(cache.resolve("modules"), key)
        }
    }
}

/** Each component under the user's home must be stable against another user's writes. */
fun prepareArtifactCache(home: Path): Path? = cacheAccess {
    val root = home.toRealPath()
    val attributes = Files.readAttributes(root, PosixFileAttributes::class.java, NOFOLLOW_LINKS)
    val owner = attributes.owner()
    if (!attributes.isDirectory || !attributes.noOutsideWrites()) return@cacheAccess null
    val cache = root.resolve(".cache")
    val lym = cache.resolve("lym")
    for (directory in listOf(cache, lym, lym.resolve("modules"))) {
        try {
            Files.createDirectory(directory, privateDirectory)
        } catch (_: FileAlreadyExistsException) {
            // Existing directories are checked before descending.
        }
        val current = Files.readAttributes(directory, PosixFileAttributes::class.java, NOFOLLOW_LINKS)
        if (!current.isDirectory || current.owner() != owner || !current.noOutsideWrites()) return@cacheAccess null
    }
    lym
}

/** The caller supplies a local state directory outside the project and its trusted owner. */
fun loadOrCreateArtifactKey(directory: Path, owner: UserPrincipal): SecretKey? = cacheAccess {
    Files.createDirectories(directory, privateDirectory)
    val location = Files.readAttributes(directory, PosixFileAttributes::class.java, NOFOLLOW_LINKS)
    if (!location.isDirectory || !location.isPrivateTo(owner)) return@cacheAccess null
    val path = directory.resolve("publication.key")
    val contents = try {
        readKey(path, owner)
    } catch (_: NoSuchFileException) {
        val staging = Files.createTempFile(directory, "key-", ".tmp", privateFile)
        try {
            val random = ByteArray(KEY_BYTES).apply { SecureRandom().nextBytes(this) }
            Files.write(staging, random)
            try {
                Files.createLink(path, staging)
            } catch (_: FileAlreadyExistsException) {
                // Another process published its complete key first.
            }
            readKey(path, owner)
        } finally {
            Files.deleteIfExists(staging)
        }
    }
    contents?.let { SecretKeySpec(it, "HmacSHA256") }
}

/** Bounded local reads and atomic publication shared by the module artifact formats. */
class LocalArtifactDirectory(private val directory: Path, private val maxRecordBytes: Int, private val suffix: String) {
    sealed interface Read {
        data class Bytes(val bytes: ByteArray) : Read
        enum class Failure : Read { MISSING, UNREADABLE, TOO_LARGE }
    }

    fun read(identity: ByteArray): Read = readPath(artifact(identity))
    fun readStaged(publication: StagedPublication): Read = readPath(publication.staging)

    private fun readPath(path: Path): Read = cacheAccess {
        try {
            val metadata = Files.readAttributes(path, BasicFileAttributes::class.java, NOFOLLOW_LINKS)
            if (!metadata.isRegularFile) return@cacheAccess Read.Failure.UNREADABLE
            if (metadata.size() > maxRecordBytes) return@cacheAccess Read.Failure.TOO_LARGE
            Files.newInputStream(path, NOFOLLOW_LINKS).use { input ->
                val bytes = input.readNBytes(maxRecordBytes)
                if (input.read() == -1) Read.Bytes(bytes) else Read.Failure.TOO_LARGE
            }
        } catch (_: NoSuchFileException) {
            Read.Failure.MISSING
        }
    } ?: Read.Failure.UNREADABLE

    fun stage(identity: ByteArray, bytes: ByteArray): StagedPublication? = cacheAccess {
        require(bytes.size <= maxRecordBytes)
        val target = artifact(identity)
        Files.createDirectories(directory)
        val staging = Files.createTempFile(directory, "module-", ".tmp", privateFile)
        var completed = false
        try {
            Files.write(staging, bytes)
            StagedPublication(staging, target).also { completed = true }
        } finally {
            if (!completed) Files.deleteIfExists(staging)
        }
    }

    class StagedPublication internal constructor(internal val staging: Path, private val target: Path) : AutoCloseable {
        fun commit(): Boolean = cacheAccess {
            Files.move(staging, target, ATOMIC_MOVE, REPLACE_EXISTING)
            true
        } ?: false

        override fun close() {
            cacheAccess { Files.deleteIfExists(staging) }
        }
    }

    private fun artifact(identity: ByteArray): Path {
        require(identity.size == KEY_BYTES)
        return directory.resolve(HexFormat.of().formatHex(identity) + suffix)
    }
}

private const val KEY_BYTES = 32
private val privateDirectory = PosixFilePermissions.asFileAttribute(PosixFilePermissions.fromString("rwx------"))
private val privateFile = PosixFilePermissions.asFileAttribute(PosixFilePermissions.fromString("rw-------"))
private val exposedPermissions = PosixFilePermission.entries.filter { !it.name.startsWith("OWNER_") }.toSet()

private fun PosixFileAttributes.isPrivateTo(principal: UserPrincipal): Boolean =
    owner() == principal && permissions().none(exposedPermissions::contains)

private fun PosixFileAttributes.noOutsideWrites(): Boolean =
    PosixFilePermission.GROUP_WRITE !in permissions() && PosixFilePermission.OTHERS_WRITE !in permissions()

private fun readKey(path: Path, owner: UserPrincipal): ByteArray? {
    val attributes = Files.readAttributes(path, PosixFileAttributes::class.java, NOFOLLOW_LINKS)
    if (!attributes.isRegularFile || !attributes.isPrivateTo(owner) || attributes.size() != KEY_BYTES.toLong()) return null
    return Files.newInputStream(path, NOFOLLOW_LINKS).use { it.readNBytes(KEY_BYTES + 1) }.takeIf { it.size == KEY_BYTES }
}

private inline fun <T> cacheAccess(action: () -> T?): T? =
    try {
        action()
    } catch (_: IOException) {
        null
    } catch (_: SecurityException) {
        null
    } catch (_: UnsupportedOperationException) {
        null
    } catch (_: InvalidPathException) {
        null
    }
