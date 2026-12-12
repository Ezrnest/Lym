package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.artifact.ArtifactIdentity

/** Distribution-owned installation inputs. The checker still installs every declaration and proof. */
internal object BundledPreludeReplay {
    private const val resource = "META-INF/lym-prelude.replay"

    private fun identity(revisions: List<LogicSourceRevision>) = ArtifactIdentity.build("bundled Prelude replay") {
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
                val expected = identity(revisions).bytes()
                if (entry.size !in (expected.size + 1L)..(ModuleReplayCodec.maxBytes + expected.size.toLong())) {
                    throw LogicInputError("invalid size for installed Prelude replay")
                }
                jar.getInputStream(entry).use { stream ->
                    val input = DataInputStream(stream)
                    if (!input.readNBytes(expected.size).contentEquals(expected)) {
                        throw LogicInputError("installed Prelude replay does not match the installed sources")
                    }
                    val payload = ByteArray(entry.size.toInt() - expected.size)
                    input.readFully(payload)
                    if (input.read() != -1) throw IOException("invalid payload length")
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
                output.write(identity(revisions).bytes())
                output.write(payload)
            }
        })
        checker.checkRequested(sources.preludeModule.packages)
    }
}
