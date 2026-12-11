package lymc.core

import java.util.IdentityHashMap

/** A table of candidate Core terms built from backward references, with a dependency index for complete root coverage. */
class IndexedCoreTerms private constructor(
    val roots: List<LymTerm>, val size: Int, private val dependencies: List<LymTerm>?,
) {
    fun dependenciesFor(actualRoots: Sequence<LymTerm>): List<LymTerm>? {
        val required = dependencies ?: return null
        val covered = IdentityHashMap<LymTerm, Boolean>(roots.size)
        for (root in roots) covered[root] = false
        for (root in actualRoots) if (covered.put(root, true) == null) return null
        if (covered.containsValue(false)) return null
        return required
    }

    class Builder(capacity: Int, indexDependencies: Boolean) {
        private val nodes = ArrayList<LymTerm>(capacity)
        private val used = if (indexDependencies) BooleanArray(capacity) else null
        private val dependencies = if (indexDependencies) mutableListOf<LymTerm>() else null
        private val roots = mutableListOf<LymTerm>()
        val size get() = nodes.size

        private fun reference(index: Int): LymTerm {
            used?.set(index, true)
            return nodes[index]
        }

        fun variable(index: Int, hint: String?) { nodes.add(LymTerm.BVar(index, hint)) }
        fun sort(level: CoreLevel) { nodes.add(LymTerm.Sort(level)) }
        fun constant(name: LName, levels: List<CoreLevel>) = dependency(LymTerm.Const(name, levels))
        fun application(function: Int, argument: Int) { nodes.add(LymTerm.App(reference(function), reference(argument))) }
        fun pi(hint: String?, domain: Int, body: Int) { nodes.add(LymTerm.Pi(hint, reference(domain), reference(body))) }
        fun lambda(hint: String?, domain: Int, body: Int) { nodes.add(LymTerm.Lam(hint, reference(domain), reference(body))) }
        fun let(hint: String?, type: Int, value: Int, body: Int, origin: CoreBindingOrigin? = null) {
            nodes.add(LymTerm.Let(hint, reference(type), reference(value), reference(body), origin))
        }
        fun literal(value: CoreLiteral) = dependency(LymTerm.Literal(value))
        fun projection(structure: LName, field: String, target: Int) = dependency(LymTerm.Proj(structure, field, reference(target)))

        private fun dependency(term: LymTerm) {
            nodes.add(term)
            dependencies?.add(term)
        }

        fun root(index: Int) { roots.add(reference(index)) }

        fun finish(): IndexedCoreTerms {
            // Every non-root must be referenced by a later node. Backward edges then imply reachability.
            val covered = if (used != null && used.size == size && used.all { it }) dependencies?.let { java.util.List.copyOf(it) } else null
            return IndexedCoreTerms(java.util.List.copyOf(roots), size, covered)
        }
    }
}
