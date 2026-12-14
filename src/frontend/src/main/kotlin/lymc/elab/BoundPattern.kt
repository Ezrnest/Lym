package lymc.elab

import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.outerBinders
import lymc.core.withoutInnerBinders

/** Bindings from the target of an occurrence match. They are never themselves rule slots. */
internal class BoundPatternScope(private val charge: () -> Unit) {
    private val domains = ArrayList<LymTerm?>()

    fun under(binder: LymTerm, match: () -> Boolean): Boolean {
        domains.add(when (binder) {
            is LymTerm.Pi -> binder.domain
            is LymTerm.Lam -> binder.domain
            else -> null // A let binding is not a fresh parameter.
        })
        return try {
            match()
        } finally {
            domains.removeLast()
        }
    }

    fun candidate(depth: Int, inputs: List<LymTerm>, body: LymTerm): LymTerm? =
        if (depth == domains.size) abstractBoundPattern(domains, inputs, body, charge) else null
}

/**
 * Solve F(x1, ..., xn) = body for distinct variables introduced under the pattern.
 * Only the target supplies syntax. No unsolved rule slot can occur in the result.
 * The caller still checks the candidate against the instantiated type of F.
 */
internal fun abstractBoundPattern(
    domains: List<LymTerm?>, inputs: List<LymTerm>, body: LymTerm, charge: () -> Unit,
): LymTerm? {
    if (inputs.isEmpty() || inputs.size > domains.size) return null
    val slots = IntArray(inputs.size)
    val positions = IntArray(domains.size) { -1 }
    for ((i, input) in inputs.withIndex()) {
        charge()
        val variable = input as? LymTerm.BVar ?: return null
        val slot = domains.lastIndex - variable.index
        if (slot < 0 || domains[slot] == null || positions[slot] >= 0) return null
        slots[i] = slot
        positions[slot] = i
    }

    // Prefer the existing head when the target already applies it to these variables.
    var prefix = body
    for (i in inputs.indices.reversed()) {
        if (prefix !is LymTerm.App || prefix.argument != inputs[i]) break
        prefix = prefix.function
        if (i == 0) prefix.withoutInnerBinders(domains.size)?.let { return it }
    }

    // The domain of each variable must also close over the selected prefix. In
    // particular, exchanging two dependent arguments cannot capture a later binder.
    fun restrict(term: LymTerm, before: Int, size: Int): LymTerm? {
        if (term.maxLooseBVarIndex < 0) return term
        if (before == size && (0 until size).all { slots[it] == it }) return term
        val reads = term.outerBinders()
        val arguments = List(before) { old ->
            charge()
            val position = positions[old]
            if (position in 0 until size) bound(size - 1 - position)
            else {
                if (before - 1 - old in reads) return null
                bound(0) // Never used. Only referenced slots may enter the result.
            }
        }
        return term.instantiateArguments(arguments, addedBinders = size)
    }

    var result = restrict(body, domains.size, slots.size) ?: return null
    for (i in slots.indices.reversed()) {
        val slot = slots[i]
        val domain = restrict(checkNotNull(domains[slot]), slot, i) ?: return null
        result = LymTerm.Lam(domain, result)
    }
    return result
}
