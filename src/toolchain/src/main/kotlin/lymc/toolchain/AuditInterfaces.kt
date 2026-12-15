package lymc.toolchain

import lymc.artifact.ArtifactIdentity
import lymc.installation.ProofInterface
import lymc.installation.PublishedCoreUsage

/** Preserve the original order, visibility, declaration groups and packages. */
private fun PublishedLogicModule.forProof(selection: ProofInterface): PublishedLogicModule =
    copy(surface = selection.surface, packages = packages.mapValues { (_, pkg) ->
        val files = pkg.files.map { file ->
            file.copy(declarations = file.declarations.mapNotNull { slot ->
                slot.filter { it.name in selection.names }.takeIf { it.isNotEmpty() }
            })
        }
        pkg.copy(files = files, aliases = pkg.aliases.filter { it.owner !in packages || it.name in selection.names })
    })

/**
 * Select the defining module and its complete imports from the original graph.
 * Only the defining module can use the declaration selection for this proof.
 */
internal class AuditInterfaces(private val archives: Map<ArtifactIdentity, LogicLibraryContents>) {
    fun select(
        publication: ArtifactIdentity, module: String, pinned: Map<ArtifactIdentity, ByteArray> = emptyMap(),
        proof: ProofInterface? = null,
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
            val selection = proof?.takeIf { identity == publication }
            if (entire && selection == null && identity in pinned) pinned.getValue(identity) else {
                // Preserve original order so the receiver can reconstruct a smaller
                // provider projection from the already pinned customer projection.
                val modules = archive.modules.filterKeys { it in names }
                val projected = if (selection == null) modules else modules.mapValues { (name, claim) ->
                    if (name == module) claim.forProof(selection) else claim
                }
                val contents = LogicLibraryContents(archive.bootstrap.filterKeys { it in required }, projected)
                LogicLibraryCodec.encode(contents, includeTactics = false)
            }
        }
    }
}

/** The full release identity is independent of which module supplied the evidence. */
internal class AuditPublication(
    val contents: LogicLibraryContents, imports: List<PublishedLogicLibrary>, private val module: String,
) {
    val publication: ArtifactIdentity
    private val interfaces: AuditInterfaces
    private val original: Map<ArtifactIdentity, ByteArray>

    init {
        val archive = LogicLibraryCodec.encode(contents)
        publication = ArtifactIdentity.content(archive)
        interfaces = AuditInterfaces(imports.associate { it.publication to it.contents } + (publication to contents))
        val hasTactics = contents.modules.values.any { it.surface?.tacticImplementations?.isNotEmpty() == true }
        original = if (hasTactics) emptyMap() else mapOf(publication to archive)
    }

    fun select(proof: ProofInterface? = null) = interfaces.select(publication, module, original, proof)
}

internal data class ProofMaterial(
    val publication: String, val sha256: String, val bytes: Int, val modules: List<String>, val packages: List<String>,
)

internal data class ProofDeclarations(val publication: String, val module: String, val usage: PublishedCoreUsage)
