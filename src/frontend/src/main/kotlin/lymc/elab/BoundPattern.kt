package lymc.elab

import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.outerBinders
import lymc.core.weaken
import lymc.core.withoutInnerBinders

/** Bindings from the target of an occurrence match. They are never themselves rule slots. */
internal class BoundPatternScope private constructor(
    private val fixed: Map<Int, LymTerm>, private val charge: () -> Unit,
) {
    constructor(charge: () -> Unit) : this(emptyMap(), charge)

    private val domains = ArrayList<LymTerm?>()
    private var observations: MutableMap<Int, Occurrences>? = null
    private var tentativeHeads = 0

    private class Constraint(val value: LymTerm, val heads: Int)
    private class Occurrences {
        var direct: Constraint? = null
        var abstracted: Constraint? = null
        var needsInput = false

        fun retryWith(): Constraint? {
            val whole = direct
            val applied = abstracted
            if (!needsInput && (whole == null || applied == null)) return null
            // Among equally exposed constraints the whole function fixes its
            // actual syntax, even if a named head would fit its applications.
            return if (whole == null || applied != null && applied.heads < whole.heads) applied else whole
        }
    }

    private fun occurrences(slot: Int): Occurrences {
        val seen = observations ?: mutableMapOf<Int, Occurrences>().also { observations = it }
        return seen.getOrPut(slot, ::Occurrences)
    }

    fun direct(slot: Int, value: LymTerm) {
        if (slot in fixed || value !is LymTerm.Lam && value !is LymTerm.App) return
        val seen = occurrences(slot)
        if (tentativeHeads <= (seen.direct?.heads ?: Int.MAX_VALUE)) seen.direct = Constraint(value, tentativeHeads)
    }

    fun application(slot: Int, candidate: LymTerm?) {
        if (slot in fixed) return
        val seen = occurrences(slot)
        if (candidate == null) seen.needsInput = true
        else if (tentativeHeads < (seen.abstracted?.heads ?: Int.MAX_VALUE)) {
            seen.abstracted = Constraint(candidate, tentativeHeads)
        }
    }

    // Arguments aligned under a guessed head may be different after that
    // function is learned. Do not commit these guesses alongside the head.
    fun underTentativeHead(match: () -> Boolean): Boolean {
        tentativeHeads++
        return try {
            match()
        } finally {
            tentativeHeads--
        }
    }

    /** Fix the most exposed repeated functions together. Reconsider their
     * arguments on a fresh pass, with no ordinary or universe assignments. */
    fun retry(): BoundPatternScope? {
        val seen = observations ?: return null
        val depth = seen.values.minOfOrNull { it.retryWith()?.heads ?: Int.MAX_VALUE } ?: return null
        if (depth == Int.MAX_VALUE) return null
        val solutions = fixed.toMutableMap()
        for ((slot, use) in seen) {
            val next = use.retryWith() ?: continue
            if (next.heads == depth) solutions[slot] = next.value
        }
        return BoundPatternScope(solutions, charge)
    }

    fun solution(slot: Int): LymTerm? = fixed[slot]

    /** Open the learned function in its own telescope. Its ambient levels
     * and locals belong to the target, never to the rule being inferred.
     * Only the arguments actually read by the body can be recovered. */
    fun inputs(function: LymTerm, count: Int, depth: Int, actual: LymTerm): Array<LymTerm?>? {
        check(depth == domains.size)
        var body = function
        var opened = 0
        while (body is LymTerm.Lam && opened < count) {
            charge()
            body = body.body
            opened++
        }
        var pattern = body.weaken(depth, under = opened).weaken(count - opened)
        for (index in opened until count) {
            charge()
            pattern = LymTerm.App(pattern, bound(count - 1 - index))
        }
        val arguments = TelescopeInference(count, emptyList(), charge)
        if (!arguments.match(pattern, actual, count)) return null
        return arguments.arguments
    }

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
