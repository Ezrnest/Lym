package lymc.toolchain

import lymc.core.LName
import lymc.frontend.project.ProjectPlan
import lymc.installation.CheckedModule

/** Source dependencies remain usable during checking and keep their separate publication boundaries. */
internal class ProjectPublication(plan: ProjectPlan, publishedPackages: Set<String>) {
    private val selectedFiles = plan.sources.toHashSet()
    val packages: List<String> = plan.packages.filter { (name, files) ->
        plan.packageOwners[name] == plan.manifest && files.any(selectedFiles::contains)
    }.keys.sorted()
    private val sourceDependencies = plan.packageOwners.keys - packages.toSet() - publishedPackages

    fun usesSourcePackage(name: String): Boolean = name in sourceDependencies

    fun requirePublishedDependencies(symbols: Sequence<LName>, owners: Map<String, CheckedModule>, boundary: String) {
        if (owners.isEmpty()) return
        for (symbol in symbols) {
            val owner = owners.entries.firstOrNull { it.value.ownsDeclaration(symbol) }?.key ?: continue
            throw LogicInputError("$boundary references '$symbol' from source project package '$owner'; select its published interface")
        }
    }
}
