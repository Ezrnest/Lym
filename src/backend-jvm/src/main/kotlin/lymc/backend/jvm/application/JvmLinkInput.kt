package lymc.backend.jvm.application

import java.io.ByteArrayOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import java.security.DigestInputStream
import java.security.MessageDigest
import java.util.HexFormat
import java.util.jar.JarFile
import lymc.artifact.ArtifactIdentity
import lymc.compiler.backend.KOTLIN_EXECUTABLE_MANIFEST
import lymc.compiler.backend.KotlinBackendException
import lymc.compiler.backend.jvmManifest
import lymc.compiler.backend.stageOutput
import lymc.compiler.backend.writeJvmArchive
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_LINK_PLAN
import lymc.launcher.JVM_METADATA_FILE
import lymc.launcher.isJvmLinkedResource

/** Compiled client classes and the checked requirements from which a deployment can be linked. */
class JvmLinkInput internal constructor(
    private val files: Map<String, ByteArray>,
    private val plan: CheckedJvmLinkPlan,
) {
    init {
        require(entryClass in files) { "JVM link input is missing its compiled entry class" }
        require(files.keys.all(::clientResource)) { "JVM link input contains a deployment resource or an implementation class" }
    }

    fun write(output: Path): String = stageOutput(output) { temporary, destination ->
        // The reader counts every entry, but charges only client resources to the expanded byte budget.
        require(files.values.sumOf { it.size.toLong() } <= maxClientBytes) { "expanded JVM client exceeds the byte limit" }
        val entries = mapOf(KOTLIN_EXECUTABLE_MANIFEST to jvmManifest(commandLine = false)) + files + linkPlanResource(plan)
        require(entries.size <= maxArchiveEntries) { "JVM link input '$output' has too many archive entries" }
        writeJvmArchive(temporary, entries)
        val digest = ArtifactIdentity.file(temporary).hex
        Files.move(temporary, destination)
        digest
    }

    fun link(libraries: List<JvmLibraryInput>): CompiledJvmApplication {
        val linked = plan.link(libraries)
        linked.classesWith(files)
        return CompiledJvmApplication(files, linked)
    }

    companion object {
        /** Authenticate the exact bytes that are inspected, including when a path is replaced during linkage. */
        fun read(file: Path, sha256: String): JvmLinkInput {
            val expected = ArtifactIdentity.parse(sha256)
            require(Files.isRegularFile(file)) { "expected a regular JVM link input: '$file'" }
            val snapshot = Files.createTempFile("lym-jvm-link-input-", ".jar")
            try {
                val digest = MessageDigest.getInstance("SHA-256")
                DigestInputStream(Files.newInputStream(file), digest).use { input ->
                    Files.newOutputStream(snapshot).use(input::transferTo)
                }
                require(HexFormat.of().formatHex(digest.digest()) == expected.hex) { "JVM link input '$file' SHA-256 does not match" }
                return JarFile(snapshot.toFile(), false).use { archive -> readArchive(file, archive) }
            } catch (failure: IOException) {
                throw KotlinBackendException("could not read JVM link input '$file': ${failure.message}", failure)
            } finally {
                Files.deleteIfExists(snapshot)
            }
        }

        private fun readArchive(file: Path, archive: JarFile): JvmLinkInput {
            require(archive.size() <= maxArchiveEntries) { "JVM link input '$file' has too many archive entries" }
            val index = archive.getJarEntry(JVM_LINK_PLAN)
                ?: throw KotlinBackendException("JVM artifact '$file' has no checked link plan; recompile with this toolchain")
            val planBytes = archive.getInputStream(index).use { it.readNBytes(maxPlanBytes + 1) }
            require(planBytes.size <= maxPlanBytes) { "JVM link plan exceeds the byte limit" }
            val plan = DataInputStream(planBytes.inputStream()).use(::readLinkPlan)
            var remaining = maxClientBytes
            val seen = hashSetOf<String>()
            val files = buildMap {
                for (entry in archive.entries()) {
                    val name = entry.name
                    require(seen.add(name)) { "duplicate JVM link input entry '$name'" }
                    if (entry.isDirectory || name == JVM_LINK_PLAN || name == KOTLIN_EXECUTABLE_MANIFEST ||
                        name == JVM_METADATA_FILE || isJvmLinkedResource(name)) continue
                    require(clientResource(name)) { "invalid JVM link input entry '$name'" }
                    val bytes = archive.getInputStream(entry).use { it.readNBytes(remaining + 1) }
                    require(bytes.size <= remaining) { "expanded JVM client exceeds the byte limit" }
                    put(name, bytes)
                    remaining -= bytes.size
                }
            }
            return JvmLinkInput(files, plan)
        }
    }
}

internal fun linkPlanResource(plan: CheckedJvmLinkPlan): Pair<String, ByteArray> {
    require(plan.requirements.size <= maxPlanSymbols && plan.logicOrigins.size <= maxPlanSymbols) {
        "JVM link plan has too many symbols"
    }
    val bytes = ByteArrayOutputStream()
    DataOutputStream(bytes).use { out ->
        out.writeInt(commandLineLinkPlanVersion)
        out.writeInt(plan.requirements.size)
        for ((symbol, requirement) in plan.requirements.toSortedMap()) {
            out.writeUTF(symbol)
            out.writeUTF(requirement.interfaceIdentity)
            out.writeUTF(requirement.abi)
        }
        out.writeInt(plan.logicOrigins.size)
        for ((symbol, origin) in plan.logicOrigins.toSortedMap()) {
            out.writeUTF(symbol)
            out.writeUTF(origin)
        }
    }
    require(bytes.size() <= maxPlanBytes) { "JVM link plan exceeds the byte limit" }
    return JVM_LINK_PLAN to bytes.toByteArray()
}

private fun readLinkPlan(input: DataInputStream): CheckedJvmLinkPlan {
    require(input.readInt() == commandLineLinkPlanVersion) {
        "unsupported JVM link plan; recompile with this toolchain"
    }
    val requirements = input.readSymbolMap { LibraryRequirement(readDigest(), readDigest()) }
    val logicOrigins = input.readSymbolMap { readDigest() }
    require(input.read() == -1) { "trailing data in JVM link plan" }
    return CheckedJvmLinkPlan(requirements, logicOrigins)
}

private fun <T> DataInputStream.readSymbolMap(readValue: DataInputStream.() -> T): Map<String, T> {
    val count = readInt()
    require(count in 0..maxPlanSymbols) { "JVM link plan has an invalid symbol count" }
    return buildMap {
        repeat(count) {
            val symbol = readUTF()
            require(symbol.isNotBlank() && symbol !in this) { "invalid or duplicate symbol in JVM link plan" }
            put(symbol, readValue())
        }
    }
}

private fun DataInputStream.readDigest(): String = ArtifactIdentity.parse(readUTF()).hex

private fun clientResource(name: String): Boolean =
    name != JVM_LINK_PLAN && name != JVM_METADATA_FILE && name != KOTLIN_EXECUTABLE_MANIFEST &&
        !isJvmLinkedResource(name) && !name.substringAfterLast('/').let { it == "\$Fns.class" || it.startsWith("\$Fns\$") } &&
        '\\' !in name && name.split('/').none { it.isEmpty() || it == "." || it == ".." }

private val entryClass = JVM_ENTRY_CLASS.replace('.', '/') + ".class"
private const val commandLineLinkPlanVersion = 0x4C594D05
private const val maxArchiveEntries = 65_536
private const val maxPlanSymbols = 65_536
private const val maxPlanBytes = 8 * 1024 * 1024
private const val maxClientBytes = 64 * 1024 * 1024
