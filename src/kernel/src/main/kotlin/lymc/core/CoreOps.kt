package lymc.core

internal class CoreTransformBudget(
    limit: Int, private val parent: CoreTransformBudget? = null, private val owner: CoreTransformBudget? = null,
) {
    var remaining = limit
        private set
    var exhausted = false
        private set

    fun visit() = charge(1)

    fun charge(visits: Int) {
        requireAvailable(visits)
        spend(visits)
    }

    fun requireAvailable(visits: Int) {
        parent?.requireAvailable(visits)
        if (visits > remaining) {
            remaining = 0
            exhausted = true
            owner?.exhausted = true
            throw CoreTransformBudgetExceeded()
        }
    }

    fun spend(visits: Int) {
        parent?.spend(visits)
        remaining -= visits
    }
}

internal class CoreTransformBudgetExceeded : RuntimeException(null, null, false, false)

internal fun LymTerm.shift(amount: Int, cutoff: Int = 0, budget: CoreTransformBudget? = null): LymTerm {
    if (amount == 0 || maxLooseBVarIndex < cutoff) return this
    return transformScoped(cutoff, budget) { term, depth ->
        when {
            term.maxLooseBVarIndex < depth -> term
            term is LymTerm.BVar -> {
                val shifted = term.index + amount
                if (shifted < 0) throw CoreKernelException("negative de Bruijn index after shift")
                LymTerm.BVar(shifted, term.nameHint)
            }
            term.childCount == 0 -> term
            else -> null
        }
    }
}

/** Rebase a term under new innermost context binders. */
fun LymTerm.weaken(count: Int): LymTerm {
    require(count >= 0)
    return shift(count)
}

/** Extend the ambient scope of a term beneath a telescope of local binders. */
fun LymTerm.weaken(count: Int, under: Int): LymTerm {
    require(count >= 0 && under >= 0)
    return shift(count, under)
}

internal fun LymTerm.substitute(index: Int, replacement: LymTerm, depth: Int = 0): LymTerm {
    if (maxLooseBVarIndex < index + depth) return this
    return transformScoped(depth) { term, currentDepth ->
        when {
            term.maxLooseBVarIndex < index + currentDepth -> term
            term is LymTerm.BVar -> if (term.index == index + currentDepth) replacement.shift(currentDepth) else term
            term.childCount == 0 -> term
            else -> null
        }
    }
}

/** Strengthen a term to the enclosing scope if it does not depend on any removed binder. */
fun LymTerm.withoutInnerBinders(count: Int): LymTerm? = withoutBinders(count, under = 0)

/** Undo weakening beneath retained binders, only if no removed variable occurs. */
fun LymTerm.withoutBinders(count: Int, under: Int): LymTerm? {
    require(count >= 0 && under >= 0 && count <= Int.MAX_VALUE - under)
    if (count == 0 || maxLooseBVarIndex < under) return this
    val end = under + count
    if ((under..minOf(end - 1, maxLooseBVarIndex)).any { usesOuterBinder(it) }) return null
    return shift(-count, end)
}

/** Drop unused let binders while keeping shared subterms and original nodes wherever possible. */
fun LymTerm.withoutUnusedLets(): LymTerm {
    if (childCount == 0) return this
    val reduced = java.util.IdentityHashMap<LymTerm, LymTerm>()
    val pending = ArrayDeque<LymTerm>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        val term = pending.last()
        if (term is LymTerm.Let) {
            val body = reduced[term.body]
            if (body == null) {
                pending.addLast(term.body)
                continue
            }
            val strengthened = body.withoutInnerBinders(1)
            if (strengthened != null) {
                reduced[term] = strengthened
                pending.removeLast()
                continue
            }
        }
        var changed = false
        var missing: LymTerm? = null
        for (index in 0 until term.childCount) {
            val child = checkNotNull(term.childAt(index))
            val result = reduced[child]
            if (result == null) {
                missing = child
                break
            }
            if (result !== child) changed = true
        }
        if (missing != null) pending.addLast(missing) else {
            reduced[term] = if (changed) term.mapChildren(reduced::getValue) else term
            pending.removeLast()
        }
    }
    return reduced.getValue(this)
}

/** Whether the term refers to the given de Bruijn index in its outer context. */
fun LymTerm.usesOuterBinder(index: Int): Boolean {
    var found = false
    transformScoped(0) { term, depth ->
        val target = index + depth
        if (term is LymTerm.BVar && term.index == target) found = true
        if (found || term.maxLooseBVarIndex < target || term.childCount == 0) term else null
    }
    return found
}

/** Collect the referenced de Bruijn slots of the enclosing context. */
fun LymTerm.outerBinders(): Set<Int> = buildSet {
    transformScoped(0) { term, depth ->
        when {
            term.maxLooseBVarIndex < depth -> term
            term is LymTerm.BVar -> {
                add(term.index - depth)
                term
            }
            else -> null
        }
    }
}

/** Rewrite selected subterms with access to the number of enclosing binders. */
internal fun LymTerm.rewriteScoped(replace: (LymTerm, Int) -> LymTerm?): LymTerm =
    transformScoped(0) { term, depth -> replace(term, depth) ?: term.takeIf { it.childCount == 0 } }

/** Simultaneously replace outermost occurrences from the source scope in an extended
 * target scope. A replacement is never itself traversed. First match wins on ties. */
class CoreOccurrenceSpecialization(
    occurrences: List<Pair<LymTerm, LymTerm>>, private val addedBinders: Int,
) : (LymTerm) -> LymTerm {
    init { require(addedBinders >= 0) }

    constructor(occurrence: LymTerm, replacement: LymTerm, addedBinders: Int) :
        this(listOf(occurrence to replacement), addedBinders)

    private val patterns = occurrences.toTypedArray()
    private val openOnly = patterns.all { it.first.maxLooseBVarIndex >= 0 }
    private val replacements = TelescopeArgumentShifts()

    override fun invoke(term: LymTerm): LymTerm = applyTo(term) {}

    internal fun applyTo(term: LymTerm, onMatch: () -> Unit): LymTerm = term.transformScoped(0) { part, depth ->
        if (openOnly && part.maxLooseBVarIndex < depth) return@transformScoped part
        for ((occurrence, replacement) in patterns) {
            val highest = occurrence.maxLooseBVarIndex
            if (part.javaClass == occurrence.javaClass &&
                part.maxLooseBVarIndex == (if (highest < 0) -1 else highest + depth) &&
                occurrence.sameStructureAfterWeakening(part, depth)) {
                onMatch()
                return@transformScoped replacements.shift(replacement, depth) { replacement.weaken(depth) }
            }
        }
        when {
            part is LymTerm.BVar && part.index >= depth && addedBinders != 0 -> LymTerm.BVar(part.index + addedBinders, part.nameHint)
            part.childCount == 0 -> part
            else -> null
        }
    }
}

/** Abstract all structural occurrences over a new innermost binder in the outer context. */
fun LymTerm.abstractOccurrences(occurrence: LymTerm): LymTerm? {
    var found = false
    val body = CoreOccurrenceSpecialization(occurrence, bound(0), 1).applyTo(this) { found = true }
    return body.takeIf { found }
}

/** Instantiate a declaration's numbered universe parameters in an untrusted candidate term. */
fun LymTerm.instantiateLevels(levels: Map<Int, CoreLevel>): LymTerm = substituteLevelParams(levels)

/** Simultaneous syntactic substitution on a candidate. Instantiate each closed
 * body at the occurrence's own universe arguments. No equation is registered. */
fun LymTerm.substituteConstants(replacements: Map<LName, DeclarationShape>): LymTerm {
    if (replacements.isEmpty()) return this
    val instances = hashMapOf<LymTerm.Const, LymTerm>()
    return transformScoped(0) { part, _ ->
        if (part !is LymTerm.Const) return@transformScoped if (part.childCount == 0) part else null
        val declaration = replacements[part.name] ?: return@transformScoped part
        instances.getOrPut(part) {
            val parameters = declaration.universeParameters
            val body = declaration.value
            require(part.name == declaration.name && part.levels.size == parameters.size) {
                "mismatched constant substitution for '${part.name}'"
            }
            require(body != null && body.maxLooseBVarIndex < 0) { "expected a closed body for '${part.name}'" }
            body.substituteLevelParams(parameters, part.levels)
        }
    }
}

internal fun LymTerm.substituteLevelParams(replacements: Map<Int, CoreLevel>): LymTerm {
    if (replacements.isEmpty() || maxUniverseParameterId < 0) return this
    return transformScoped(0) { term, _ ->
        when {
            term.maxUniverseParameterId < 0 -> term
            term is LymTerm.Sort -> {
                val level = term.level.substituteParams(replacements)
                if (level == term.level) term else term.copy(level = level)
            }
            term is LymTerm.Const -> {
                val levels = term.levels.map { it.substituteParams(replacements) }
                if (levels == term.levels) term else term.copy(levels = levels)
            }
            term.childCount == 0 -> term
            else -> null
        }
    }
}

internal fun LymTerm.substituteLevelParams(parameters: List<Int>, arguments: List<CoreLevel>): LymTerm {
    if (parameters.isEmpty() || maxUniverseParameterId < 0) return this
    val replacements = HashMap<Int, CoreLevel>(parameters.size)
    for (index in parameters.indices) replacements[parameters[index]] = arguments[index]
    return substituteLevelParams(replacements)
}

internal fun instantiate(body: LymTerm, argument: LymTerm, budget: CoreTransformBudget? = null): LymTerm =
    body.substituteArguments(1, budget) { argument }

/** Substitute a telescope's arguments, in binder order, into its open result. */
fun LymTerm.instantiateArguments(arguments: List<LymTerm>): LymTerm = substituteTelescope(arguments)

/** Substitute a telescope while retaining the innermost binders in both source and target. */
fun LymTerm.instantiateArgumentsUnder(arguments: List<LymTerm>, under: Int): LymTerm {
    require(under >= 0)
    return substituteArguments(arguments.size, null, under = under) { arguments[arguments.lastIndex - it] }
}

/** Open a telescope in an extended target scope. Its actuals already live under the added binders. */
fun LymTerm.instantiateArguments(arguments: List<LymTerm>, addedBinders: Int): LymTerm {
    require(addedBinders >= 0)
    if (addedBinders == 0) return instantiateArguments(arguments)
    if (arguments.isEmpty()) return weaken(addedBinders)
    return substituteArguments(arguments.size, null, outerLift = addedBinders) { arguments[arguments.lastIndex - it] }
}

internal fun LymTerm.substituteTelescope(arguments: List<LymTerm>): LymTerm =
    substituteTelescope(arguments, 0, arguments.size)

internal fun LymTerm.substituteTelescope(arguments: List<LymTerm>, start: Int, endExclusive: Int,
    budget: CoreTransformBudget? = null): LymTerm =
    substituteArguments(endExclusive - start, budget) { arguments[endExclusive - 1 - it] }

/** Share the demanded lifts of actual arguments across the domains of one application. */
internal class CoreTelescopeSubstitution(private val arguments: List<LymTerm>) {
    private var shifts: TelescopeArgumentShifts? = null
    private var meteredShifts: ScopedTermResults? = null

    fun apply(part: LymTerm, start: Int, endExclusive: Int, budget: CoreTransformBudget?): LymTerm {
        if (budget != null) {
            // The local memo charges a lift only when the original traversal would have computed it.
            return part.substituteArguments(endExclusive - start, budget, shiftArgument = { argument, depth ->
                shiftAndCharge(argument, depth, budget)
            }) { arguments[endExclusive - 1 - it] }
        }
        return part.substituteOuterBinders(endExclusive - start, null, { arguments[endExclusive - 1 - it] }) { argument, depth ->
            val known = shifts ?: TelescopeArgumentShifts().also { shifts = it }
            known.shift(argument, depth) { argument.shift(depth) }
        }
    }

    private fun shiftAndCharge(argument: LymTerm, depth: Int, budget: CoreTransformBudget): LymTerm {
        val memo = meteredShifts ?: ScopedTermResults(bounded = true, trackVisits = true).also { meteredShifts = it }
        memo.get(argument, depth, budget)?.let { return it }
        val before = budget.remaining
        val shifted = argument.shift(depth, budget = budget)
        memo.put(argument, depth, shifted, before - budget.remaining)
        return shifted
    }
}

private class TelescopeArgumentShifts {
    private var lastArgument: LymTerm? = null
    private var lastDepth = 0
    private var lastShifted: LymTerm? = null
    private var recent: ScopedTermResults? = null

    inline fun shift(argument: LymTerm, depth: Int, lift: () -> LymTerm): LymTerm {
        val previous = lastArgument
        if (previous === argument && lastDepth == depth) return checkNotNull(lastShifted)
        val memo = recent ?: previous?.let {
            ScopedTermResults(bounded = true).also { results ->
                results.put(it, lastDepth, checkNotNull(lastShifted))
                recent = results
            }
        }
        val shifted = memo?.get(argument, depth) ?: lift().also {
            memo?.put(argument, depth, it)
        }
        lastArgument = argument
        lastDepth = depth
        lastShifted = shifted
        return shifted
    }
}

private inline fun LymTerm.substituteArguments(
    argumentCount: Int,
    budget: CoreTransformBudget?,
    outerLift: Int = 0,
    under: Int = 0,
    crossinline shiftArgument: (LymTerm, Int) -> LymTerm = { argument, depth -> argument.shift(depth, budget = budget) },
    crossinline argumentAt: (Int) -> LymTerm,
): LymTerm {
    var shifts: TelescopeArgumentShifts? = null
    return substituteOuterBinders(argumentCount, budget, argumentAt, outerLift, under) { argument, depth ->
        val known = shifts ?: TelescopeArgumentShifts().also { shifts = it }
        known.shift(argument, depth) { shiftArgument(argument, depth) }
    }
}

private inline fun LymTerm.substituteOuterBinders(
    argumentCount: Int,
    budget: CoreTransformBudget?,
    crossinline argumentAt: (Int) -> LymTerm,
    outerLift: Int = 0,
    under: Int = 0,
    crossinline shiftArgument: (LymTerm, Int) -> LymTerm,
): LymTerm {
    if (argumentCount == 0 || maxLooseBVarIndex < under) return this
    return transformScoped(under, budget) { term, depth ->
        when {
            term.maxLooseBVarIndex < depth -> term
            term is LymTerm.BVar -> {
                val relativeIndex = term.index - depth
                when {
                    relativeIndex < argumentCount -> {
                        val argument = argumentAt(relativeIndex)
                        if (depth == 0 || argument.maxLooseBVarIndex < 0) argument
                        else shiftArgument(argument, depth)
                    }
                    outerLift == argumentCount -> term
                    else -> LymTerm.BVar(term.index - argumentCount + outerLift, term.nameHint)
                }
            }
            term.childCount == 0 -> term
            else -> null
        }
    }
}

/** A sparse identity table keyed by both the term and its ambient binder depth. */
private class ScopedTermResults(private val bounded: Boolean = false, trackVisits: Boolean = false) {
    private var terms = arrayOfNulls<LymTerm>(16)
    private var depths = IntArray(16)
    private var values = arrayOfNulls<LymTerm>(16)
    private var visits = if (trackVisits) IntArray(16) else null
    private var occupied = if (bounded) null else IntArray(8)
    private var size = 0

    val capacity: Int get() = terms.size

    fun get(term: LymTerm, depth: Int, budget: CoreTransformBudget? = null): LymTerm? {
        val index = find(term, depth)
        if (terms[index] !== term || depths[index] != depth) return null
        if (budget != null) budget.charge(checkNotNull(visits)[index])
        return values[index]
    }

    fun put(term: LymTerm, depth: Int, result: LymTerm, chargedVisits: Int = 0) {
        var index = find(term, depth)
        if (!evictsOnCollision() && terms[index] == null) {
            if (size == terms.size / 2) {
                grow()
                index = find(term, depth)
            }
            occupied?.set(size, index)
            size++
        }
        store(index, term, depth, result, chargedVisits)
    }

    private fun home(term: LymTerm, depth: Int): Int {
        val hash = System.identityHashCode(term) xor (depth * -1640531527)
        return (hash xor (hash ushr 16)) and (terms.size - 1)
    }

    private fun find(term: LymTerm, depth: Int): Int {
        var index = home(term, depth)
        if (evictsOnCollision()) return index
        while (true) {
            val key = terms[index]
            if (key == null || key === term && depths[index] == depth) return index
            index = (index + 1) and (terms.size - 1)
        }
    }

    private fun evictsOnCollision(): Boolean = bounded && terms.size == 64

    private fun store(index: Int, term: LymTerm, depth: Int, result: LymTerm, chargedVisits: Int) {
        terms[index] = term
        depths[index] = depth
        values[index] = result
        visits?.set(index, chargedVisits)
    }

    private fun grow() {
        val oldTerms = terms
        val oldDepths = depths
        val oldValues = values
        val oldVisits = visits
        val oldOccupied = occupied
        val capacity = oldTerms.size * 2
        terms = arrayOfNulls(capacity)
        depths = IntArray(capacity)
        values = arrayOfNulls(capacity)
        visits = oldVisits?.let { IntArray(capacity) }
        occupied = if (oldOccupied != null && capacity <= MAX_RETAINED_MEMO_CAPACITY) IntArray(capacity / 2) else null
        val entries = if (oldOccupied == null) oldTerms.size else size
        for (entry in 0 until entries) {
            val index = oldOccupied?.get(entry) ?: entry
            val term = oldTerms[index] ?: continue
            val depth = oldDepths[index]
            val next = find(term, depth)
            store(next, term, depth, checkNotNull(oldValues[index]), oldVisits?.get(index) ?: 0)
            occupied?.set(entry, next)
        }
    }

    fun clearForReuse(): Boolean {
        val used = occupied ?: return false
        for (entry in 0 until size) {
            val index = used[entry]
            terms[index] = null
            values[index] = null
        }
        size = 0
        return true
    }
}

private const val MAX_RETAINED_MEMO_CAPACITY = 32768

private class ScopedTransformStack {
    private var terms = arrayOfNulls<LymTerm>(16)
    private var depths = IntArray(16)
    private var rebuilds = BooleanArray(16)
    private var size = 0
    val values = ArrayDeque<LymTerm>()
    var memo: ScopedTermResults? = null

    fun isNotEmpty(): Boolean = size != 0

    fun push(term: LymTerm, depth: Int, rebuild: Boolean = false) {
        if (size == terms.size) {
            val capacity = size * 2
            terms = terms.copyOf(capacity)
            depths = depths.copyOf(capacity)
            rebuilds = rebuilds.copyOf(capacity)
        }
        terms[size] = term
        depths[size] = depth
        rebuilds[size] = rebuild
        size++
    }

    fun peekDepth(): Int = depths[size - 1]

    fun peekRebuild(): Boolean = rebuilds[size - 1]

    fun popTerm(): LymTerm {
        val index = --size
        val term = terms[index]!!
        terms[index] = null
        return term
    }

    fun clearForReuse(): Boolean {
        if (terms.size > 128) return false
        if (size != 0) {
            terms.fill(null, 0, size)
            size = 0
        }
        if (values.isNotEmpty()) values.clear()
        return true
    }
}

private class ScopedTransformScratch {
    var spare: ScopedTransformStack? = null
    private var spareMemo: ScopedTermResults? = null

    // A nested lift must never see the results of its caller's substitution.
    fun borrowMemo(): ScopedTermResults = (spareMemo ?: ScopedTermResults()).also { spareMemo = null }

    fun releaseMemo(memo: ScopedTermResults) {
        val retained = spareMemo
        if ((retained == null || memo.capacity >= retained.capacity) && memo.clearForReuse()) spareMemo = memo
    }
}

private val scopedTransformScratch = ThreadLocal.withInitial(::ScopedTransformScratch)

// Keep the binder depth unboxed and share the iterative walk across substitution rules.
private fun interface ScopedTransform {
    fun finish(term: LymTerm, depth: Int): LymTerm?
}

/** Large traversals share rebuilt nodes at the same binder depth. */
private fun LymTerm.transformScoped(
    initialDepth: Int,
    budget: CoreTransformBudget? = null,
    transform: ScopedTransform,
): LymTerm {
    transform.finish(this, initialDepth)?.let { return it }
    val scratch = scopedTransformScratch.get()
    val pending = scratch.spare ?: ScopedTransformStack()
    // Shifting an inserted argument can recursively start another transform.
    scratch.spare = null
    try {
        return transformPending(pending, scratch, initialDepth, budget, transform)
    } finally {
        pending.memo?.let { scratch.releaseMemo(it) }
        pending.memo = null
        if (pending.clearForReuse()) scratch.spare = pending
    }
}

private fun LymTerm.transformPending(
    pending: ScopedTransformStack,
    scratch: ScopedTransformScratch,
    initialDepth: Int,
    budget: CoreTransformBudget?,
    transform: ScopedTransform,
): LymTerm {
    val values = pending.values
    var remainingBeforeMemo = 128
    var memo: ScopedTermResults? = null
    pending.push(this, initialDepth)
    while (pending.isNotEmpty()) {
        budget?.visit()
        val depth = pending.peekDepth()
        val rebuild = pending.peekRebuild()
        val term = pending.popTerm()
        if (rebuild) {
            val result = term.rebuildTransformed(values)
            memo?.put(term, depth, result)
            values.addLast(result)
            continue
        }
        val result = if (term === this) null else transform.finish(term, depth)
        if (result != null) {
            values.addLast(result)
            continue
        }
        if (memo == null && --remainingBeforeMemo == 0) {
            memo = scratch.borrowMemo().also { pending.memo = it }
        }
        val reused = memo?.get(term, depth)
        if (reused != null) {
            values.addLast(reused)
            continue
        }
        pending.push(term, depth, rebuild = true)
        for (index in term.childCount - 1 downTo 0) {
            val childDepth = depth + term.bindersBeforeChild(index)
            pending.push(term.childAt(index)!!, childDepth)
        }
    }
    check(values.size == 1)
    return values.removeLast()
}

private fun LymTerm.rebuildTransformed(values: ArrayDeque<LymTerm>): LymTerm = when (this) {
    is LymTerm.App -> {
        val argument = values.removeLast()
        val function = values.removeLast()
        if (function === this.function && argument === this.argument) this else copy(function = function, argument = argument)
    }
    is LymTerm.Pi -> {
        val codomain = values.removeLast()
        val domain = values.removeLast()
        if (domain === this.domain && codomain === this.codomain) this else LymTerm.Pi(nameHint, domain, codomain)
    }
    is LymTerm.Lam -> {
        val body = values.removeLast()
        val domain = values.removeLast()
        if (domain === this.domain && body === this.body) this else LymTerm.Lam(nameHint, domain, body)
    }
    is LymTerm.Let -> {
        val body = values.removeLast()
        val value = values.removeLast()
        val type = values.removeLast()
        if (type === this.type && value === this.value && body === this.body) this else LymTerm.Let(nameHint, type, value, body, bindingOrigin)
    }
    is LymTerm.Proj -> {
        val target = values.removeLast()
        if (target === this.target) this else copy(target = target)
    }
    else -> this
}
