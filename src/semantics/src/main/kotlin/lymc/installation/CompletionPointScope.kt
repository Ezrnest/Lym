package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.outerBinders

internal data class ClosedCompletionPoint(
    val proposition: LymTerm,
    val proof: LymTerm,
    val arguments: List<LymTerm>,
)

/** Close the point over its actual used bindings and the dependencies of their types. */
internal fun closeCompletionPoint(
    context: CoreContext, proposition: LymTerm, proof: LymTerm,
): ClosedCompletionPoint {
    val captured = BooleanArray(context.size)
    fun collect(term: LymTerm, depth: Int) {
        for (slot in term.outerBinders()) {
            if (slot >= depth) throw CoreKernelException("completion point uses a value outside its checked context")
            captured[depth - 1 - slot] = true
        }
    }
    fun binding(position: Int) = checkNotNull(context.lookup(context.size - 1 - position))

    collect(proposition, context.size)
    collect(proof, context.size)
    // A type can only refer to older bindings.
    for (position in captured.indices.reversed()) {
        if (captured[position]) collect(binding(position).type, position)
    }
    val selected = captured.indices.filter { captured[it] }
    val positions = IntArray(context.size) { -1 }
    for ((slot, position) in selected.withIndex()) positions[position] = slot

    fun compact(term: LymTerm, originalSize: Int, retainedSize: Int): LymTerm {
        if (originalSize == retainedSize) return term
        val arguments = List(originalSize) { position ->
            val slot = positions[position]
            // Unused entries stay out of scope if a caller ever violates the dependency scan.
            if (slot < 0) bound(retainedSize) else bound(retainedSize - 1 - slot)
        }
        return term.instantiateArguments(arguments)
    }

    var type = compact(proposition, context.size, selected.size)
    var evidence = compact(proof, context.size, selected.size)
    for (slot in selected.indices.reversed()) {
        val position = selected[slot]
        val entry = binding(position)
        val domain = compact(entry.type, position, slot)
        type = LymTerm.Pi(entry.nameHint, domain, type)
        evidence = LymTerm.Lam(entry.nameHint, domain, evidence)
    }
    val actual = selected.map { bound(context.size - 1 - it) }
    return ClosedCompletionPoint(type, evidence, actual)
}
