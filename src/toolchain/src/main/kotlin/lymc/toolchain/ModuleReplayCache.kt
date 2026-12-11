package lymc.toolchain

import java.io.File
import java.io.IOException
import java.net.URISyntaxException
import java.nio.channels.FileChannel
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import java.nio.file.StandardOpenOption.CREATE
import java.nio.file.StandardOpenOption.WRITE
import lymc.artifact.ArtifactIdentity
import lymc.artifact.ArtifactIdentityFields
import lymc.artifact.LocalArtifactCache
import lymc.artifact.LocalArtifactDirectory
import lymc.artifact.LocalArtifactEnvelope
import lymc.artifact.installedClasspathJars
import lymc.artifact.jvmRuntime
import lymc.core.LymKernel
import lymc.elab.SourceElaborator
import lymc.frontend.TacticLimits
import lymc.installation.CheckedModule

enum class ArtifactRestoreFailure { UNREADABLE, SIZE_LIMIT, AUTHENTICATION, FORMAT, DECLARATION_ORDER, INSTALLATION, ENCODING, PUBLICATION }

internal data class ArtifactRestoreRejection(val reason: ArtifactRestoreFailure, val detail: String?)

/** Local, source-backed records for the exact compiler, ordered sources and ordered providers. */
internal class ModuleReplayCache(cache: LocalArtifactCache, private val toolchain: ArtifactIdentity) {
    private val envelope = LocalArtifactEnvelope(cache.key, ModuleReplayCodec.maxBytes)
    private val files = LocalArtifactDirectory(cache.modules, envelope.maxRecordBytes, ".replay")
    private val groupFiles = LocalArtifactDirectory(cache.modules, envelope.maxRecordBytes, ".proof-groups")
    private val publicationLockPath = cache.modules.resolveSibling("publication.lock")

    inner class Request : AutoCloseable {
        private val staged = linkedMapOf<String, LocalArtifactDirectory.StagedPublication>()
        private val stagedGroups = linkedMapOf<String, LocalArtifactDirectory.StagedPublication>()
        private val rejected = linkedMapOf<String, ArtifactRestoreRejection>()

        fun failures(): Map<String, ArtifactRestoreRejection> = rejected.toMap()

        fun identity(
            name: String, bundled: Boolean, sources: List<LogicSourceRevision>, imports: List<ArtifactIdentity>,
            tacticLimits: TacticLimits,
        ): ArtifactIdentity = ArtifactIdentity.build("v0.43 checked source module replay") {
            hash(toolchain)
            tacticPolicy(tacticLimits)
            text(name)
            flag(bundled)
            count(sources.size)
            for (source in sources) {
                text(source.path)
                hash(ArtifactIdentity.parse(source.digest))
            }
            count(imports.size)
            imports.forEach(::hash)
        }

        fun proofGroupIdentity(
            name: String, sourceDirectories: List<Path>, providers: List<String>, prelude: ArtifactIdentity,
            tacticLimits: TacticLimits,
        ): ArtifactIdentity = ArtifactIdentity.build("v0.43 theorem replay candidates") {
            hash(toolchain)
            tacticPolicy(tacticLimits)
            hash(prelude)
            text(name)
            count(sourceDirectories.size)
            sourceDirectories.forEach(::path)
            count(providers.size)
            providers.forEach(::text)
        }

        fun loadProofGroups(identity: ArtifactIdentity): List<ProofGroupReplay> {
            val key = identity.bytes()
            val record = groupFiles.read(key) as? LocalArtifactDirectory.Read.Bytes ?: return emptyList()
            val payload = envelope.verify(key, record.bytes) ?: return emptyList()
            return try {
                payload.input().use(ProofGroupReplayCodec::decode)
            } catch (_: IOException) {
                emptyList()
            } catch (_: IllegalArgumentException) {
                emptyList()
            }
        }

        fun load(name: String, identity: ArtifactIdentity): List<ModuleReplayStep>? {
            val key = identity.bytes()
            val record = when (val input = files.read(key)) {
                is LocalArtifactDirectory.Read.Bytes -> input.bytes
                LocalArtifactDirectory.Read.Failure.MISSING -> return null
                LocalArtifactDirectory.Read.Failure.UNREADABLE -> return reject(name, ArtifactRestoreFailure.UNREADABLE)
                LocalArtifactDirectory.Read.Failure.TOO_LARGE -> return reject(name, ArtifactRestoreFailure.SIZE_LIMIT)
            }
            val payload = envelope.verify(key, record) ?: return reject(name, ArtifactRestoreFailure.AUTHENTICATION)
            return try {
                payload.input().use { ModuleReplayCodec.decode(it) }
            } catch (failure: IOException) {
                reject(name, ArtifactRestoreFailure.FORMAT, failure.message)
            } catch (failure: IllegalArgumentException) {
                reject(name, ArtifactRestoreFailure.FORMAT, failure.message)
            }
        }

        fun reject(name: String, reason: ArtifactRestoreFailure, detail: String? = null): Nothing? {
            val message = detail?.trim()?.takeIf(String::isNotEmpty)
            rejected.putIfAbsent(name, ArtifactRestoreRejection(reason, message))
            return null
        }

        fun stage(name: String, identity: ArtifactIdentity, steps: List<ModuleReplayStep>) {
            val payload = try {
                ModuleReplayCodec.encodeLocal(steps)
            } catch (failure: IOException) {
                reject(name, ArtifactRestoreFailure.ENCODING, failure.message)
                return
            }
            val key = identity.bytes()
            val record = envelope.seal(key, payload)
            val publication = files.stage(key, record)
            if (publication == null) reject(name, ArtifactRestoreFailure.PUBLICATION, "cannot stage module replay")
            else staged.put(name, publication)?.close()
        }

        fun stageProofGroups(name: String, identity: ArtifactIdentity, groups: List<ProofGroupReplay>) {
            if (groups.isEmpty()) return
            val payload = try {
                ProofGroupReplayCodec.encode(groups)
            } catch (failure: IOException) {
                reject(name, ArtifactRestoreFailure.ENCODING, failure.message)
                return
            }
            val key = identity.bytes()
            val record = envelope.seal(key, payload)
            val publication = groupFiles.stage(key, record)
            if (publication == null) reject(name, ArtifactRestoreFailure.PUBLICATION, "cannot stage declaration groups")
            else stagedGroups.put(name, publication)?.close()
        }

        /** Validate and commit visible output before publishing any cache records. */
        fun publish(requireCurrent: () -> Unit, commitOutput: () -> Unit = {}): List<String> {
            fun publishOutput() {
                requireCurrent()
                commitOutput()
            }
            if (staged.isEmpty() && stagedGroups.isEmpty()) {
                publishOutput()
                return emptyList()
            }
            val published = synchronized(publicationLock) {
                withPublicationLock {
                    publishOutput()
                    commit()
                }
            }
            if (published != null) return published
            publishOutput()
            for (name in staged.keys + stagedGroups.keys) {
                reject(name, ArtifactRestoreFailure.PUBLICATION, "cannot acquire the cache publication lock")
            }
            return emptyList()
        }

        private fun commit(): List<String> {
            val published = staged.mapNotNull { (name, publication) ->
                if (publication.commit()) name else reject(name, ArtifactRestoreFailure.PUBLICATION, "cannot publish module replay")
            }
            for ((name, group) in stagedGroups) {
                if (!group.commit()) reject(name, ArtifactRestoreFailure.PUBLICATION, "cannot publish declaration groups")
            }
            return published
        }

        override fun close() {
            staged.values.forEach(LocalArtifactDirectory.StagedPublication::close)
            staged.clear()
            stagedGroups.values.forEach(LocalArtifactDirectory.StagedPublication::close)
            stagedGroups.clear()
        }
    }

    private fun <T> withPublicationLock(action: () -> T): T? {
        val channel = try {
            FileChannel.open(publicationLockPath, CREATE, WRITE, NOFOLLOW_LINKS)
        } catch (_: IOException) {
            return null
        }
        try {
            try {
                channel.lock()
            } catch (_: IOException) {
                return null
            }
            return action()
        } finally {
            try {
                channel.close() // Closing the channel also releases its lock.
            } catch (_: IOException) {
                // Cache lock cleanup cannot roll back an already visible publication.
            }
        }
    }

    companion object {
        private val publicationLock = Any()

        fun forInstallation(): ModuleReplayCache? {
            val installation = installedLogicIdentity() ?: return null
            val cache = LocalArtifactCache.forCurrentUser() ?: return null
            return ModuleReplayCache(cache, installation)
        }
    }
}

private fun ArtifactIdentityFields.tacticPolicy(limits: TacticLimits) {
    count(limits.generation)
    count(limits.output)
    count(limits.execution)
}

private fun installedLogicIdentity(): ArtifactIdentity? {
    return try {
        val own = jarOf(CompilationSession::class.java) ?: return null
        val library = own.parent
        if (library.fileName.toString() != "lib") return null
        val classpath = System.getProperty("java.class.path") ?: return null
        val jars = installedClasspathJars(own, library, classpath.split(File.pathSeparator).map(Path::of)) ?: return null
        val checkingClasses = listOf(LymKernel::class.java, CheckedModule::class.java, SourceElaborator::class.java)
        if (checkingClasses.any { jarOf(it) !in jars }) return null
        ArtifactIdentity.build("installed v0.43 logic checking toolchain") {
            path(library)
            jvmRuntime()
            count(jars.size)
            for (jar in jars) {
                text(jar.fileName.toString())
                hash(ArtifactIdentity.file(jar))
            }
        }
    } catch (_: IOException) {
        null
    } catch (_: URISyntaxException) {
        null
    } catch (_: SecurityException) {
        null
    } catch (_: IllegalArgumentException) {
        null
    }
}

private fun jarOf(type: Class<*>): Path? {
    if (type.classLoader !== ClassLoader.getSystemClassLoader()) return null
    val url = type.protectionDomain.codeSource?.location ?: return null
    return if (url.protocol == "file") Path.of(url.toURI()).toRealPath() else null
}
