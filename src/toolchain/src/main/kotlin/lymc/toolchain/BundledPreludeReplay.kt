package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import lymc.artifact.ArtifactIdentity
import lymc.artifact.BoundedBytes
import lymc.artifact.format
import lymc.artifact.readRequiredString
import lymc.artifact.writeString
import lymc.elab.LogicDiagnostic
import lymc.installation.PreludeOrigin

/** The defining checker archive pins the publication. Its digest binds inputs and evidence together. */
internal class BundledPreludeReplay(
    val revisions: List<LogicSourceRevision>,
    val module: PublishedLogicModule,
    val kernelRules: List<String>,
) {
    fun write(output: DataOutputStream) {
        val bytes = BoundedBytes(ModuleReplayCodec.maxBytes)
        val writer = ReplayWriter(bytes)
        writer.values(kernelRules, writer::writeString)
        // File scopes often import the same hundreds of names. Store each identity once.
        val imports = module.files.flatMapTo(linkedSetOf()) { it.importedNames }
        writer.values(imports, writer::name)
        LogicLibraryCodec.writePackages(writer, module.packages.values, imports.withIndex().associate { it.value to it.index })
        writer.write(ModuleReplayCodec.encodeBundled(module.steps))
        val payload = bytes.toByteArray()
        output.write(identity(revisions, payload).bytes())
        output.write(payload)
    }

    companion object {
        private const val resource = "META-INF/lym-prelude.replay"
        private const val digestSize = 32

        private fun identity(revisions: List<LogicSourceRevision>, payload: ByteArray) =
            ArtifactIdentity.build("published Prelude with separate theorem evidence v3") {
                count(ModuleReplayCodec.formatVersion)
                count(revisions.size)
                for (revision in revisions) {
                    text(revision.path)
                    hash(ArtifactIdentity.parse(revision.digest))
                }
                hash(ArtifactIdentity.content(payload))
            }

        fun load(sources: ModuleSources, origin: PreludeOrigin): BundledPreludeReplay? {
            val location = BundledPreludeReplay::class.java.protectionDomain.codeSource?.location ?: return null
            if (location.protocol != "file") return null
            val path = Path.of(location.toURI())
            if (!Files.isRegularFile(path)) return null
            return try {
                JarFile(path.toFile()).use { jar ->
                    val entry = jar.getJarEntry(resource) ?: return null
                    jar.getInputStream(entry).use { stream ->
                        read(DataInputStream(stream), entry.size, sources.bundledRevisions(), origin)
                    }
                }
            } catch (failure: IOException) {
                throw LogicInputError("cannot read installed Prelude: ${failure.message}")
            } catch (failure: IllegalArgumentException) {
                throw LogicInputError("invalid installed Prelude: ${failure.message}")
            }
        }

        fun read(
            input: DataInputStream, size: Long, revisions: List<LogicSourceRevision>, origin: PreludeOrigin,
        ): BundledPreludeReplay {
            format(size in (digestSize + 1L)..(ModuleReplayCodec.maxBytes + digestSize.toLong()),
                "invalid size for installed Prelude")
            val digest = input.readNBytes(digestSize)
            val payload = ByteArray(size.toInt() - digestSize)
            input.readFully(payload)
            format(input.read() == -1 && digest.contentEquals(identity(revisions, payload).bytes()),
                "installed Prelude publication does not match its sources or payload")
            val reader = ReplayReader(DataInputStream(payload.inputStream()), emptyList())
            val rules = reader.values(reader::readRequiredString)
            val imports = reader.values(reader::name)
            format(imports.toSet().size == imports.size, "duplicate installed Prelude import")
            val packages = LogicLibraryCodec.readPackages(reader, imports)
            val paths = packages.values.flatMap { pkg ->
                format(pkg.files.isNotEmpty(), "empty installed Prelude package '${pkg.name}'")
                pkg.files.map { file ->
                    format(packageOfPath(file.origin) == pkg.name && file.explicitAxioms.isEmpty(),
                        "invalid installed Prelude file '${file.origin}'")
                    file.origin
                }
            }
            format(paths == revisions.map { it.path }, "installed Prelude file order differs from its manifest")
            val steps = ModuleReplayCodec.decodeBundled(reader, payload, origin)
            val module = PublishedLogicModule("<prelude>", emptyList(), packages, steps)
            return BundledPreludeReplay(revisions, module, rules)
        }

        @JvmStatic fun main(args: Array<String>) {
            val destination = Path.of(args.single())
            val sources = ModuleSources(emptyList(), emptyList())
            val checker = ModuleChecker(sources, capturePrelude = { publication ->
                Files.createDirectories(destination.parent)
                DataOutputStream(Files.newOutputStream(destination).buffered()).use(publication::write)
            })
            try {
                checker.checkRequested(sources.preludeModule.packages)
            } catch (failure: LogicDiagnostic) {
                throw IllegalStateException("${failure.span}: ${failure.message}", failure)
            }
        }
    }
}
