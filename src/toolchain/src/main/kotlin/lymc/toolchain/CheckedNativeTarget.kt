package lymc.toolchain

import java.io.IOException
import java.lang.classfile.ClassFile
import java.lang.reflect.AccessFlag
import java.nio.file.Files
import java.nio.file.InvalidPathException
import java.nio.file.Path
import java.util.zip.ZipInputStream
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.frontend.SourceSpan
import lymc.frontend.ast.NativeBindingDecl
import lymc.installation.PureRuntimeFunction

/** An execution target's selected host assumptions. These are separate from logical axioms. */
class CheckedNativeTarget internal constructor(
    val name: String, val identity: String, bindings: List<CheckedNativeBinding>, sourceAxioms: Set<LName>,
) {
    val bindings: List<CheckedNativeBinding> = java.util.List.copyOf(bindings)
    val sourceAxioms: Set<LName> = java.util.Set.copyOf(sourceAxioms)
}

/** A checked reference and the candidate descriptors in its exact host archive. JVM linking selects the matching ABI. */
class CheckedNativeBinding internal constructor(
    val name: String, val assumption: LName, val reference: PureRuntimeFunction,
    val owner: String, val method: String, descriptors: List<String>, val span: SourceSpan,
    private val archive: PinnedNativeArchive.Image,
) {
    val descriptors: List<String> = java.util.List.copyOf(descriptors)
    val artifact: Path get() = archive.path
    val sha256: String get() = archive.identity.hex

    fun archiveBytes(): ByteArray = archive.copyBytes()
}

private const val nativeArchiveLimit = 32 * 1024 * 1024
private val jvmEntry = Regex("[A-Za-z_\\$][A-Za-z0-9_\\$]*(?:\\.[A-Za-z_\\$][A-Za-z0-9_\\$]*)*#[A-Za-z_\\$][A-Za-z0-9_\\$]*")
private val digest = Regex("[0-9a-f]{64}")

/** Shared only while selecting targets. Checked bindings retain the authenticated image, not its expanded classes. */
internal class PinnedNativeArchive private constructor(
    val image: Image, private val classes: Map<String, ByteArray>,
) {
    class Image(val path: Path, expected: String, reject: (String) -> Nothing) {
        private val bytes: ByteArray
        val identity: ArtifactIdentity

        init {
            if (!Files.isRegularFile(path)) reject("expected a regular native JAR at '$path'")
            bytes = try {
                Files.newInputStream(path).use { it.readNBytes(nativeArchiveLimit + 1) }
            } catch (failure: IOException) {
                reject("cannot read native JAR '$path': ${failure.message}")
            }
            if (bytes.size > nativeArchiveLimit) reject("native JAR exceeds $nativeArchiveLimit bytes")
            identity = ArtifactIdentity.content(bytes)
            if (identity.hex != expected) reject("native JAR SHA-256 mismatch for '$path': expected $expected, got ${identity.hex}")
        }

        fun copyBytes(): ByteArray = bytes.copyOf()
        fun open(): ZipInputStream = ZipInputStream(bytes.inputStream())
    }

    private val methods = mutableMapOf<String, Map<String, List<String>>>()

    fun descriptorsOf(owner: String, name: String, reject: (String) -> Nothing): List<String> {
        val members = methods.getOrPut(owner) { publicMethods(owner, reject) }
        val descriptors = members[name]?.sorted() ?: reject("native entry '$owner#$name' has no public static method")
        if (descriptors.distinct().size != descriptors.size) reject("native entry '$owner#$name' has duplicate JVM descriptors")
        return descriptors
    }

    private fun publicMethods(owner: String, reject: (String) -> Nothing): Map<String, List<String>> {
        val internalName = owner.replace('.', '/')
        val contents = classes["$internalName.class"] ?: reject("native JAR '${image.path}' has no class '$owner'")
        return try {
            val declaration = ClassFile.of().parse(contents)
            if (declaration.thisClass().asInternalName() != internalName || !declaration.flags().has(AccessFlag.PUBLIC)) null
            else declaration.methods().filter { method ->
                method.flags().has(AccessFlag.PUBLIC) && method.flags().has(AccessFlag.STATIC)
            }.groupBy({ it.methodName().stringValue() }, { it.methodType().stringValue() })
        } catch (failure: IllegalArgumentException) {
            reject("invalid native class '$owner': ${failure.message}")
        } ?: reject("native entry class must be public and defined by the pinned JAR")
    }

    companion object {
        fun read(path: Path, expected: String, reject: (String) -> Nothing): PinnedNativeArchive {
            val image = Image(path, expected, reject)
            val classes = mutableMapOf<String, ByteArray>()
            try {
                var remaining = nativeArchiveLimit
                image.open().use { zip ->
                    while (true) {
                        val entry = zip.nextEntry ?: break
                        val contents = zip.readNBytes(remaining + 1)
                        if (contents.size > remaining) reject("native JAR expands beyond $nativeArchiveLimit bytes")
                        remaining -= contents.size
                        val name = entry.name
                        // The isolated launcher loads only base classes, including non-entry dependencies.
                        if (!entry.isDirectory && name.endsWith(".class") && !name.startsWith("META-INF/") && name != "module-info.class") {
                            if (classes.putIfAbsent(name, contents) != null) reject("duplicate native class '$name'")
                        }
                    }
                }
            } catch (failure: IOException) {
                reject("cannot read native JAR '$path': ${failure.message}")
            }
            return PinnedNativeArchive(image, classes)
        }
    }
}

internal fun checkNativeBinding(
    source: NativeBindingDecl, packageName: String, reference: PureRuntimeFunction,
    archives: MutableMap<Pair<Path, String>, PinnedNativeArchive>, reject: (String) -> Nothing,
): CheckedNativeBinding {
    if (!digest.matches(source.sha256)) reject("native binding requires a lowercase SHA-256 digest")
    if (!jvmEntry.matches(source.entry)) reject("native JVM entry must be 'qualified.Class#method'")
    val path = try {
        val relative = Path.of(source.artifact)
        if (relative.isAbsolute || !source.artifact.endsWith(".jar")) reject("native binding requires a relative JAR path")
        Path.of(checkNotNull(source.span.sourcePath)).parent.resolve(relative).normalize()
    } catch (failure: InvalidPathException) {
        reject("invalid native JAR path '${source.artifact}'")
    }
    val owner = source.entry.substringBefore('#')
    val method = source.entry.substringAfter('#')
    val archive = archives.getOrPut(path to source.sha256) { PinnedNativeArchive.read(path, source.sha256, reject) }
    val descriptors = archive.descriptorsOf(owner, method, reject)
    return CheckedNativeBinding("$packageName.${source.name}", LName("$packageName.${source.axiom}"), reference, owner, method,
        descriptors, source.span, archive.image)
}
