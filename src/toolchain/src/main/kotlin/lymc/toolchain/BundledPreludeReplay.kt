package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.artifact.ArtifactIdentity

/** The defining checker archive pins the publication. Its digest binds inputs and evidence together. */
internal object BundledPreludeReplay {
    private const val resource = "META-INF/lym-prelude.replay"

    private fun identity(revisions: List<LogicSourceRevision>, payload: ByteArray) = ArtifactIdentity.build("published Prelude") {
        hash(ArtifactIdentity.content(payload))
        count(ModuleReplayCodec.formatVersion)
        count(revisions.size)
        for (revision in revisions) {
            text(revision.path)
            hash(ArtifactIdentity.parse(revision.digest))
        }
    }

    fun load(revisions: List<LogicSourceRevision>): List<ModuleReplayStep>? {
        val location = javaClass.protectionDomain.codeSource?.location ?: return null
        if (location.protocol != "file") return null
        val path = Path.of(location.toURI())
        if (!Files.isRegularFile(path)) return null
        // Only the archive that defined the installed checker can supply its bootstrap recipe.
        return try {
            JarFile(path.toFile()).use { jar ->
                val entry = jar.getJarEntry(resource) ?: return null
                val digestSize = 32
                if (entry.size !in (digestSize + 1L)..(ModuleReplayCodec.maxBytes + digestSize.toLong())) {
                    throw LogicInputError("invalid size for installed Prelude replay")
                }
                jar.getInputStream(entry).use { stream ->
                    val input = DataInputStream(stream)
                    val digest = input.readNBytes(digestSize)
                    val payload = ByteArray(entry.size.toInt() - digestSize)
                    input.readFully(payload)
                    if (input.read() != -1) throw IOException("invalid payload length")
                    if (!digest.contentEquals(identity(revisions, payload).bytes())) {
                        throw LogicInputError("installed Prelude publication does not match its sources or payload")
                    }
                    ModuleReplayCodec.decode(DataInputStream(payload.inputStream()))
                }
            }
        } catch (failure: IOException) {
            throw LogicInputError("cannot read installed Prelude replay: ${failure.message}")
        }
    }

    @JvmStatic fun main(args: Array<String>) {
        val destination = Path.of(args.single())
        val sources = ModuleSources(emptyList(), emptyList())
        val checker = ModuleChecker(sources, capturePrelude = { revisions, steps ->
            val payload = ModuleReplayCodec.encodeBundled(steps)
            Files.createDirectories(destination.parent)
            DataOutputStream(Files.newOutputStream(destination).buffered()).use { output ->
                output.write(identity(revisions, payload).bytes())
                output.write(payload)
            }
        })
        checker.checkRequested(sources.preludeModule.packages)
    }
}
