package lymc.elab

import lymc.frontend.ast.ImportDecl

data class ImportBinding<out T>(val spelling: String, val qualified: String, val export: T)

/** Select source spellings from a package's exports while retaining their actual declaration owners. */
fun <T> resolveImport(
    spec: ImportDecl,
    provider: String,
    exports: Map<String, List<T>>,
    explicitOnly: (T) -> Boolean,
    includeDescendant: (T) -> Boolean,
    requireMember: Boolean = true,
): List<ImportBinding<T>> {
    val all = spec.name == provider || spec.name == "$provider.*"
    val member = if (all) "" else spec.name.removePrefix("$provider.")
    if (requireMember && !all && member !in exports) throw LogicDiagnostic(spec.span, "'$member' is not exported by '$provider'")
    return buildList {
        for ((key, bindings) in exports) {
            if (!all && key != member && !key.startsWith("$member.")) continue
            val spelling = if (all) listOfNotNull(spec.alias, key).joinToString(".")
                else (spec.alias ?: member.substringAfterLast('.')) + key.removePrefix(member)
            val qualified = if (all) "$provider.$key"
                else spec.name + spelling.removePrefix(spec.alias ?: spec.name.substringAfterLast('.'))
            for (binding in bindings) {
                val visible = when {
                    all -> !explicitOnly(binding)
                    key == member -> true
                    else -> includeDescendant(binding)
                }
                if (visible) add(ImportBinding(spelling, qualified, binding))
            }
        }
    }
}

fun reexportRequiresExplicitImport(spelling: String, declaration: String, owner: String): Boolean =
    !spelling.contains('.') && declaration.removePrefix("$owner.").contains('.')
