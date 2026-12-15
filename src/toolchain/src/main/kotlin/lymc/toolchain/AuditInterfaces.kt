package lymc.toolchain

import lymc.artifact.ArtifactIdentity
import lymc.installation.PublishedCoreUsage

/**
 * Select complete modules from the original publication graph. An import names
 * a package, but selecting that package always selects its whole owning module,
 * including dependencies that need not be visible to a client of the interface.
 */
internal class AuditInterfaces(private val archives: Map<ArtifactIdentity, LogicLibraryContents>) {
    fun select(
        publication: ArtifactIdentity, module: String, pinned: Map<ArtifactIdentity, ByteArray> = emptyMap(),
    ): Map<ArtifactIdentity, ByteArray> {
        val selected = linkedMapOf<ArtifactIdentity, MutableSet<String>>()
        val bootstrap = mutableMapOf<ArtifactIdentity, MutableSet<String>>()
        val pending = ArrayDeque<Pair<ArtifactIdentity, String>>()
        fun include(identity: ArtifactIdentity, name: String) {
            if (selected.getOrPut(identity, ::linkedSetOf).add(name)) pending.addLast(identity to name)
        }
        include(publication, module)
        while (pending.isNotEmpty()) {
            val (identity, name) = pending.removeFirst()
            val source = archives[identity] ?: throw LogicInputError("missing publication ${identity.hex} for '$name'")
            val claim = source.modules[name] ?: throw LogicInputError("missing module '$name' in publication ${identity.hex}")
            for (pkg in claim.imports) {
                if (pkg in source.bootstrap) {
                    bootstrap.getOrPut(identity, ::linkedSetOf).add(pkg)
                    continue
                }
                val dependency = claim.externalInterfaces[pkg] ?: identity
                val imported = archives[dependency]?.packageModules?.get(pkg)
                    ?: throw LogicInputError("missing package '$pkg' from publication ${dependency.hex} required by '$name'")
                include(dependency, imported.name)
            }
        }
        return selected.mapValues { (identity, names) ->
            val archive = archives.getValue(identity)
            val required = bootstrap[identity].orEmpty()
            val entire = names.size == archive.modules.size && required.size == archive.bootstrap.size
            if (entire && identity in pinned) pinned.getValue(identity) else {
                // Preserve original order so the receiver can reconstruct a smaller
                // provider projection from the already pinned customer projection.
                val contents = if (entire) archive else LogicLibraryContents(
                    archive.bootstrap.filterKeys { it in required }, archive.modules.filterKeys { it in names },
                )
                LogicLibraryCodec.encode(contents, includeTactics = false)
            }
        }
    }
}

/** The full release identity is independent of which module supplied the evidence. */
internal class AuditPublication(
    val contents: LogicLibraryContents, imports: List<PublishedLogicLibrary>, module: String,
) {
    val publication: ArtifactIdentity
    val interfaces: Map<ArtifactIdentity, ByteArray>

    init {
        val archive = LogicLibraryCodec.encode(contents)
        publication = ArtifactIdentity.content(archive)
        val available = imports.associate { it.publication to it.contents } + (publication to contents)
        val hasTactics = contents.modules.values.any { it.surface?.tacticImplementations?.isNotEmpty() == true }
        val original = if (hasTactics) emptyMap() else mapOf(publication to archive)
        interfaces = AuditInterfaces(available).select(publication, module, original)
    }
}

internal data class ProofMaterial(
    val publication: String, val sha256: String, val bytes: Int, val modules: List<String>, val packages: List<String>,
)

internal data class ProofDeclarations(val publication: String, val module: String, val usage: PublishedCoreUsage)
