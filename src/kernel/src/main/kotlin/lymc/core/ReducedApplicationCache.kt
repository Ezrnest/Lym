package lymc.core

/**
 * Completed head reductions in one conversion scope. The same open
 * expression can occur under additional local binders. Weakening commutes
 * with the reduction, so reuse requires the complete input, including
 * every level and operand, to agree up to that one uniform shift.
 */
internal class ReducedApplicationCache {
    private companion object {
        const val BUCKETS = 64
        const val WIDTH = 4
    }

    private class Entry(val source: LymTerm.App, val result: LymTerm)
    private var entries: Array<Entry?>? = null

    fun clear() {
        entries?.fill(null)
    }

    // Only an index. A collision never establishes equality.
    private fun bucket(term: LymTerm.App): Int {
        var head: LymTerm = term
        var arity = 0
        while (head is LymTerm.App) {
            head = head.function
            arity++
        }
        if (head !is LymTerm.Const) return -1
        return ((head.name.hashCode() * 31 + arity) and (BUCKETS - 1)) * WIDTH
    }

    fun lookup(term: LymTerm.App): LymTerm? {
        val known = entries ?: return null
        val start = bucket(term)
        if (start < 0) return null
        for (i in start until start + WIDTH) {
            val entry = known[i] ?: break
            val source = entry.source
            if ((term.maxLooseBVarIndex < 0) != (source.maxLooseBVarIndex < 0)) continue
            val distance = term.maxLooseBVarIndex - source.maxLooseBVarIndex
            if (distance >= 0) {
                if (source.sameStructureAfterWeakening(term, distance)) return entry.result.weaken(distance)
            } else if (entry.result.maxLooseBVarIndex < 0 && term.sameStructureAfterWeakening(source, -distance)) {
                // In the opposite direction only a closed answer needs no strengthening.
                return entry.result
            }
        }
        return null
    }

    fun store(term: LymTerm.App, result: LymTerm) {
        // Keep only flat heads. Never retain a reducible sibling or a
        // locally bound continuation in the result of a shared query.
        var cursor = result
        while (cursor is LymTerm.App) {
            if (cursor.argument !is LymTerm.BVar && cursor.argument !is LymTerm.Const) return
            cursor = cursor.function
        }
        if (cursor !is LymTerm.Const) return
        val start = bucket(term)
        if (start < 0) return
        val known = entries ?: arrayOfNulls<Entry>(BUCKETS * WIDTH).also { entries = it }
        for (i in start + WIDTH - 1 downTo start + 1) known[i] = known[i - 1]
        known[start] = Entry(term, result)
    }
}
