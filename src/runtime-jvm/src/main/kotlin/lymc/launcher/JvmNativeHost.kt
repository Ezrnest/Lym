package lymc.launcher

import java.io.IOException
import java.lang.invoke.MethodType
import java.lang.reflect.InvocationTargetException
import java.lang.reflect.Method
import java.lang.reflect.Modifier
import java.math.BigInteger
import java.util.concurrent.ConcurrentHashMap
import java.util.zip.ZipInputStream
import lymc.runtime.LymExecutionError

private const val nativeDirectory = "META-INF/lym/native-libraries/"
private const val nativeArchiveLimit = 32 * 1024 * 1024
private val sha256 = Regex("[0-9a-f]{64}")

fun isPinnedNativeJvmResource(name: String): Boolean = name.startsWith(nativeDirectory)

private fun nativeArchiveResource(digest: String): String {
    if (!sha256.matches(digest)) throw JvmArtifactException("invalid pinned native JAR digest '$digest'")
    return "$nativeDirectory$digest.jar"
}

/** Embed the exact checked host bytes without installing their classes on the application classpath. */
fun pinnedNativeJvmResources(archives: Map<String, ByteArray>): Map<String, ByteArray> = buildMap {
    for ((digest, archive) in archives.toSortedMap()) {
        val name = nativeArchiveResource(digest)
        val bytes = archive.copyOf()
        checkPinnedArchive(bytes, digest, name)
        put(name, bytes)
    }
}

private fun checkPinnedArchive(bytes: ByteArray, expected: String, name: String) {
    if (bytes.size > nativeArchiveLimit) throw JvmArtifactException("native JAR '$name' exceeds $nativeArchiveLimit bytes")
    if (jvmArchiveDigest(bytes) != expected) throw JvmArtifactException("native JAR SHA-256 mismatch for '$name'")
}

/** Calls from checked generated bridges. A host failure is outside the language's exception carrier. */
object JvmNativeHost {
    private val archives = object : ClassValue<ConcurrentHashMap<String, NativeArchive>>() {
        override fun computeValue(type: Class<*>): ConcurrentHashMap<String, NativeArchive> = ConcurrentHashMap()
    }

    fun nat(caller: Class<*>, sha256: String, owner: String, method: String, descriptor: String, args: Array<out Any?>): BigInteger {
        val value = integer(caller, sha256, owner, method, descriptor, args)
        if (value.signum() < 0) throw LymExecutionError("native method '$owner#$method' returned a negative Nat")
        return value
    }

    fun integer(caller: Class<*>, sha256: String, owner: String, method: String, descriptor: String, args: Array<out Any?>): BigInteger =
        invoke(caller, sha256, NativeMethod(owner, method, descriptor), args) as? BigInteger
            ?: throw LymExecutionError("native method '$owner#$method' did not return a BigInteger")

    fun text(caller: Class<*>, sha256: String, owner: String, method: String, descriptor: String, args: Array<out Any?>): String =
        invoke(caller, sha256, NativeMethod(owner, method, descriptor), args) as? String
            ?: throw LymExecutionError("native method '$owner#$method' did not return a String")

    fun bool(caller: Class<*>, sha256: String, owner: String, method: String, descriptor: String, args: Array<out Any?>): Boolean =
        invoke(caller, sha256, NativeMethod(owner, method, descriptor), args) as? Boolean
            ?: throw LymExecutionError("native method '$owner#$method' did not return a boolean")

    private fun invoke(caller: Class<*>, digest: String, target: NativeMethod, args: Array<out Any?>): Any? {
        val archive = archives.get(caller).computeIfAbsent(digest) {
            val name = nativeArchiveResource(it)
            val bytes = nativeJvmResource(caller, name, nativeArchiveLimit)
            checkPinnedArchive(bytes, it, name)
            NativeArchive(bytes)
        }
        val method = archive.bind(target)
        return try {
            method.invoke(null, *args)
        } catch (failure: InvocationTargetException) {
            val cause = failure.targetException
            if (cause is VirtualMachineError) throw cause
            throw LymExecutionError("native method '$target' failed: ${cause.message ?: cause.javaClass.name}", cause)
        } catch (failure: ReflectiveOperationException) {
            throw JvmArtifactException("could not invoke native method '$target': ${failure.message}", failure)
        } catch (failure: IllegalArgumentException) {
            throw JvmArtifactException("native method '$target' received arguments outside its checked descriptor", failure)
        } catch (failure: LinkageError) {
            throw JvmArtifactException("could not link native method '$target': ${failure.message}", failure)
        }
    }
}

private data class NativeMethod(val owner: String, val name: String, val descriptor: String) {
    override fun toString(): String = "$owner#$name$descriptor"
}

private class NativeArchive(bytes: ByteArray) {
    private val loader = object : ClassLoader(getPlatformClassLoader()) {
        private val classes = nativeClasses(bytes)

        override fun findClass(name: String): Class<*> {
            val bytes = classes[classFile(name)] ?: throw ClassNotFoundException(name)
            return defineClass(name, bytes, 0, bytes.size)
        }
    }
    private val methods = ConcurrentHashMap<NativeMethod, Method>()

    fun bind(target: NativeMethod): Method = methods.computeIfAbsent(target) {
        val method = try {
            val owner = Class.forName(target.owner, false, loader)
            if (owner.classLoader !== loader || !Modifier.isPublic(owner.modifiers)) {
                throw JvmArtifactException("native entry class must be public and defined by the pinned JAR")
            }
            owner.declaredMethods.singleOrNull { candidate ->
                candidate.name == target.name && Modifier.isPublic(candidate.modifiers) && Modifier.isStatic(candidate.modifiers) &&
                    MethodType.methodType(candidate.returnType, candidate.parameterTypes).toMethodDescriptorString() == target.descriptor
            }
        } catch (failure: ClassNotFoundException) {
            throw JvmArtifactException("missing native entry class '${target.owner}' in pinned JAR", failure)
        } catch (failure: LinkageError) {
            throw JvmArtifactException("could not link native method '$target': ${failure.message}", failure)
        }
        method ?: throw JvmArtifactException("pinned native JAR has no public static method '$target'")
    }
}

private fun nativeClasses(bytes: ByteArray): Map<String, ByteArray> = buildMap {
    try {
        var remaining = nativeArchiveLimit
        ZipInputStream(bytes.inputStream()).use { zip ->
            while (true) {
                val entry = zip.nextEntry ?: break
                val contents = zip.readNBytes(remaining + 1)
                if (contents.size > remaining) throw JvmArtifactException("native JAR expands beyond $nativeArchiveLimit bytes")
                remaining -= contents.size
                val name = entry.name
                // Only base classes take part in binding and loading, regardless of the archive manifest.
                if (!entry.isDirectory && name.endsWith(".class") && !name.startsWith("META-INF/") && name != "module-info.class") {
                    if (put(name, contents) != null) throw JvmArtifactException("duplicate native class '$name'")
                }
            }
        }
    } catch (failure: IOException) {
        throw JvmArtifactException("could not read pinned native JAR: ${failure.message}", failure)
    }
}
