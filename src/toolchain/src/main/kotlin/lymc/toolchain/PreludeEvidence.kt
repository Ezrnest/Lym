package lymc.toolchain

import java.nio.file.Path
import lymc.core.LName
import lymc.installation.CheckedDeclarationEvidence

internal data class PreludeSourceInventory(val paths: List<String>, val manifestSha256: String, val checked: List<LogicSourceRevision>)

/** Evidence for the requested selection from the installed Prelude manifest. */
class PreludeEvidenceReport internal constructor(
    val sourceRoot: Path?,
    val manifestSourceCount: Int,
    val manifestSha256: String,
    files: List<PreludeEvidenceFile>,
    kernelRules: List<String>,
    trustedAxioms: Set<LName>,
) {
    val files: List<PreludeEvidenceFile> = java.util.List.copyOf(files)
    val kernelRules: List<String> = java.util.List.copyOf(kernelRules)
    val trustedAxioms: Set<LName> = java.util.Set.copyOf(trustedAxioms)
    val declarationCount = files.sumOf { it.declarations.size }
    val coreEvidenceCount = files.sumOf { file -> file.declarations.count { it.evidence != null } }
}

class PreludeEvidenceFile internal constructor(
    val source: String,
    val origin: String,
    val packageName: String,
    /** SHA-256 of the UTF-16BE source text accepted by this module. */
    val sourceTextSha256: String,
    declarations: List<PreludeEvidenceDeclaration>,
) {
    val declarations: List<PreludeEvidenceDeclaration> = java.util.List.copyOf(declarations)
}

/** The source index and, where available, its corresponding installed declaration. */
class PreludeEvidenceDeclaration internal constructor(
    val name: LName,
    val spelling: String,
    val exported: Boolean,
    val evidence: CheckedDeclarationEvidence?,
)

internal fun CheckedCompilation.preludeEvidence(packageName: String?, source: String?): PreludeEvidenceReport {
    val sourceRoot = preludeSourceRoot
    val inventory = checkNotNull(preludeSourceInventory)
    fun sourcePath(origin: String): String =
        if (sourceRoot == null) origin else sourceRoot.relativize(Path.of(origin)).joinToString("/")

    val revisions = inventory.checked.associateBy { sourcePath(it.path) }
    check(revisions.size == inventory.checked.size && revisions.keys == inventory.paths.toSet()) {
        "checked Prelude sources differ from the installed manifest"
    }
    val checkedSources = packages.flatMap { it.symbolsByFile.keys }.map(::sourcePath)
    check(checkedSources.size == inventory.paths.size && checkedSources.toSet() == revisions.keys) {
        "Prelude evidence source coverage differs from the accepted module"
    }
    val selectedSource = source?.let { spelling ->
        val path = Path.of(spelling).normalize()
        val relative = if (sourceRoot != null && path.startsWith(sourceRoot)) sourceRoot.relativize(path) else path
        relative.joinToString("/")
    }
    val files = buildList {
        for (pkg in packages) {
            if (packageName != null && pkg.name != packageName) continue
            for ((origin, symbols) in pkg.symbolsByFile) {
                val path = sourcePath(origin)
                if (selectedSource != null && path != selectedSource) continue
                val declarations = symbols.distinctBy { it.name }.sortedBy { it.name }.map { symbol ->
                    PreludeEvidenceDeclaration(symbol.name, symbol.sourceSpelling, symbol.name in pkg.module.exports,
                        pkg.module.localDeclarationEvidence(symbol.name))
                }
                add(PreludeEvidenceFile(path, origin, pkg.name, revisions.getValue(path).digest, declarations))
            }
        }
    }
    if (files.isEmpty()) {
        if (source != null) throw LogicInputError("Prelude source '$source' is not in the installed manifest")
        if (packageName != null) throw LogicInputError("Prelude package '$packageName' is not in the installed manifest")
    }
    val modules = packages.map(LogicPackage::module).distinct()
    val rules = modules.flatMap { it.kernelRules }.distinct().sorted()
    val axioms = modules.flatMapTo(mutableSetOf()) { it.trustedAxioms }
    return PreludeEvidenceReport(sourceRoot, inventory.paths.size, inventory.manifestSha256, files.sortedBy { it.source }, rules, axioms)
}
