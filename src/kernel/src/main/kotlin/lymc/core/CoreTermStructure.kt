package lymc.core

import java.util.IdentityHashMap

data class LymTermTelescope(
    val parameters: List<CoreBinding>,
    val result: LymTerm,
)

internal fun List<CoreBinding>.foldPi(result: LymTerm): LymTerm =
    foldRight(result) { binding, body ->
        LymTerm.Pi(binding.nameHint, binding.type, body)
    }

/** Enter the term's own telescope. An arbitrary function uses its new bound
 * variable, while a lambda already contains the body in exactly that scope. */
internal fun LymTerm.underOwnBinders(count: Int): LymTerm {
    var open = this
    repeat(count) { open = (open as? LymTerm.Lam)?.body ?: open.shift(1).app(LymTerm.BVar(0)) }
    return open
}

/** Bind a checked evidence candidate at the shared telescope, before entering
 * any of its consumer's local continuations. */
internal fun List<CoreBinding>.bindEvidence(consumer: LymTerm, evidence: LymTerm): LymTerm {
    val use = consumer.underOwnBinders(size) as LymTerm.Lam
    return foldLam(LymTerm.Let(use.nameHint, use.domain, evidence.underOwnBinders(size), use.body))
}

internal fun List<CoreBinding>.foldLam(body: LymTerm): LymTerm =
    foldRight(body) { binding, result ->
        LymTerm.Lam(binding.nameHint, binding.type, result)
    }

internal fun LymTerm.telescopeBinderCount(): Int {
    var current = this
    var count = 0
    while (current is LymTerm.Pi) {
        count += 1
        current = current.codomain
    }
    return count
}

internal fun LymTerm.telescope(): LymTermTelescope {
    val parameters = mutableListOf<CoreBinding>()
    var current = this
    while (current is LymTerm.Pi) {
        parameters += CoreBinding(current.nameHint, current.domain)
        current = current.codomain
    }
    return LymTermTelescope(java.util.List.copyOf(parameters), current)
}

internal class LymTermSpine private constructor(
    val head: LymTerm,
    private val operands: Array<LymTerm>?,
    private var argumentList: List<LymTerm>?,
) {
    constructor(head: LymTerm, arguments: List<LymTerm>) : this(head, null, arguments)
    constructor(head: LymTerm, operands: Array<LymTerm>) : this(head, operands, null)

    val arguments: List<LymTerm>
        get() = argumentList ?: checkNotNull(operands).asList().also { argumentList = it }

    val arity: Int
        get() = operands?.size ?: checkNotNull(argumentList).size

    operator fun get(index: Int): LymTerm = operands?.get(index) ?: checkNotNull(argumentList)[index]

    operator fun component1(): LymTerm = head
    operator fun component2(): List<LymTerm> = arguments

    fun copy(head: LymTerm = this.head, arguments: List<LymTerm> = this.arguments): LymTermSpine =
        LymTermSpine(head, arguments)

    override fun equals(other: Any?): Boolean =
        this === other || other is LymTermSpine && head == other.head && arguments == other.arguments

    override fun hashCode(): Int = 31 * head.hashCode() + arguments.hashCode()

    override fun toString(): String = "LymTermSpine(head=$head, arguments=$arguments)"
}

internal fun LymTerm.app(argument: LymTerm): LymTerm =
    LymTerm.App(this, argument)

internal fun LymTerm.apps(arguments: Iterable<LymTerm>): LymTerm =
    arguments.fold(this) { function, argument -> function.app(argument) }

internal fun LymTermSpine.rebuild(): LymTerm =
    head.apps(arguments)

internal fun LymTerm.applicationSpine(): LymTermSpine {
    if (this !is LymTerm.App) return LymTermSpine(this, emptyList())
    val inner = function as? LymTerm.App ?: return LymTermSpine(function, listOf(argument))
    if (inner.function !is LymTerm.App) {
        return LymTermSpine(inner.function, java.util.List.of(inner.argument, argument))
    }

    var head = inner.function
    var arity = 2
    while (head is LymTerm.App) {
        arity++
        head = head.function
    }
    return applicationSpine(head, arity)
}

/** Reify a spine whose actual head and arity have already been found by a caller. */
internal fun LymTerm.applicationSpine(head: LymTerm, arity: Int): LymTermSpine {
    if (arity == 0) {
        check(this === head)
        return LymTermSpine(head, emptyList())
    }
    if (arity == 1) {
        val application = this as LymTerm.App
        check(application.function === head)
        return LymTermSpine(head, listOf(application.argument))
    }
    if (arity == 2) {
        val application = this as LymTerm.App
        val inner = application.function as LymTerm.App
        check(inner.function === head)
        return LymTermSpine(head, java.util.List.of(inner.argument, application.argument))
    }
    val arguments = arrayOfNulls<LymTerm>(arity)
    var current: LymTerm = this
    for (index in arguments.indices.reversed()) {
        val application = current as LymTerm.App
        arguments[index] = application.argument
        current = application.function
    }
    check(current === head)
    // The walk fills every operand slot.
    @Suppress("UNCHECKED_CAST")
    return LymTermSpine(head, arguments as Array<LymTerm>)
}

internal fun LymTerm.children(): List<LymTerm> =
    buildList {
        forEachChild { child -> add(child) }
    }

internal fun <R> LymTerm.foldPostOrder(initial: R, combine: (R, LymTerm) -> R): R {
    var result = initial
    forEachChild { child ->
        result = child.foldPostOrder(result, combine)
    }
    return combine(result, this)
}

internal fun LymTerm.treeTo(
    builder: Appendable,
    indent: String = "",
    childIndent: String = "  ",
): Appendable {
    builder.append(indent).append(debugLabel()).append('\n')
    forEachChildIndexed { _, role, child ->
        builder.append(indent).append(childIndent).append(role).append(":\n")
        child.treeTo(builder, indent + childIndent + childIndent, childIndent)
    }
    return builder
}

internal fun LymTerm.treeString(): String =
    treeTo(StringBuilder()).toString()

internal fun LymTerm.mapChildren(transform: (LymTerm) -> LymTerm): LymTerm = when (this) {
    is LymTerm.BVar -> this
    is LymTerm.Sort -> this
    is LymTerm.Const -> this
    is LymTerm.App -> LymTerm.App(transform(function), transform(argument))
    is LymTerm.Pi -> LymTerm.Pi(nameHint, transform(domain), transform(codomain))
    is LymTerm.Lam -> LymTerm.Lam(nameHint, transform(domain), transform(body))
    is LymTerm.Let -> LymTerm.Let(nameHint, transform(type), transform(value), transform(body), bindingOrigin)
    is LymTerm.Literal -> this
    is LymTerm.Proj -> LymTerm.Proj(structureName, fieldName, transform(target))
}

internal fun LymTerm.shareSubterms(): LymTerm = shareSubterms(listOf(this)).single()

/** Share identical syntax within and across roots before checking or serializing their DAG.
 * Binder hints and source origins remain part of the key for diagnostics and replay. */
fun shareSubterms(terms: List<LymTerm>): List<LymTerm> {
    data class Node(val id: Int, val term: LymTerm)
    data class Key(val kind: Class<out LymTerm>, val label: Any?, val name: String?,
        val first: Int, val second: Int, val third: Int)
    val visited = IdentityHashMap<LymTerm, Node>()
    val nodes = HashMap<Key, Node>()
    val pending = ArrayDeque(terms.asReversed())
    while (pending.isNotEmpty()) {
        val term = pending.last()
        if (visited.containsKey(term)) {
            pending.removeLast()
            continue
        }
        val unresolved = (0 until term.childCount).firstOrNull { !visited.containsKey(term.childAt(it)) }
        if (unresolved != null) {
            pending.addLast(term.childAt(unresolved)!!)
            continue
        }
        pending.removeLast()
        val label = when (term) {
            is LymTerm.Let -> term.bindingOrigin
            is LymTerm.Proj -> term.structureName
            else -> if (term.childCount == 0) term else null
        }
        val name = when (term) {
            is LymTerm.BVar -> term.nameHint
            is LymTerm.Lam -> term.nameHint
            is LymTerm.Pi -> term.nameHint
            is LymTerm.Let -> term.nameHint
            is LymTerm.Proj -> term.fieldName
            else -> null
        }
        fun child(i: Int) = term.childAt(i)?.let { visited.getValue(it).id } ?: -1
        val key = Key(term.javaClass, label, name, child(0), child(1), child(2))
        visited[term] = nodes.getOrPut(key) {
            val changed = (0 until term.childCount).any { i ->
                val original = term.childAt(i)!!
                original !== visited.getValue(original).term
            }
            val shared = if (changed) term.mapChildren { visited.getValue(it).term } else term
            Node(nodes.size, shared)
        }
    }
    return terms.map { visited.getValue(it).term }
}

/** Search in preorder. Shared subterms have the same contents at every occurrence. */
internal fun LymTerm.anySubterm(predicate: (LymTerm) -> Boolean): Boolean {
    val pending = ArrayDeque<LymTerm>()
    val seen = IdentityHashMap<LymTerm, Boolean>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        val term = pending.removeLast()
        if (seen.put(term, true) != null) continue
        if (predicate(term)) return true
        for (index in term.childCount - 1 downTo 0) pending.addLast(term.childAt(index)!!)
    }
    return false
}

internal fun LymTerm.containsConst(name: LName): Boolean =
    anySubterm { it is LymTerm.Const && it.name == name }

internal fun LymTerm.containsAnyConst(names: Set<LName>): Boolean =
    firstConstIn(names) != null

internal fun LymTerm.firstConstIn(names: Set<LName>): LName? {
    if (names.isEmpty()) return null
    var found: LName? = null
    anySubterm { term ->
        if (term is LymTerm.Const && term.name in names) {
            found = term.name
            true
        } else {
            false
        }
    }
    return found
}

private inline fun LymTerm.forEachUniverseLevel(visit: (CoreLevel) -> Unit) {
    if (maxUniverseParameterId < 0) return
    val seen = IdentityHashMap<LymTerm, Boolean>()
    val pending = ArrayDeque<LymTerm>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        val term = pending.removeLast()
        if (term.maxUniverseParameterId < 0 || seen.put(term, true) != null) continue
        when (term) {
            is LymTerm.Sort -> visit(term.level)
            is LymTerm.Const -> for (level in term.levels) visit(level)
            else -> for (i in term.childCount - 1 downTo 0) pending.addLast(term.childAt(i)!!)
        }
    }
}

internal fun LymTerm.universeParameterIds(): Set<Int> =
    if (maxUniverseParameterId < 0) emptySet()
    else buildSet { forEachUniverseLevel { it.collectParameterIdsTo(this) } }

/** Identify a universe variable outside the declaration's numbered parameters. */
fun LymTerm.firstUniverseParameterOutside(declaredParameters: List<Int>): Int? {
    // A dense prefix covers every possible id up to the cached maximum. Sparse
    // and reordered declarations still use the term's traversal order for diagnostics.
    val maximum = maxUniverseParameterId
    if (maximum < 0 || maximum < declaredParameters.size && (0..maximum).all { declaredParameters[it] == it }) return null
    forEachUniverseLevel { level -> level.firstParameterOutside(declaredParameters)?.let { return it } }
    return null
}

internal fun LymTerm.applicationHead(): LymTerm {
    var current = this
    while (current is LymTerm.App) {
        current = current.function
    }
    return current
}

internal fun LymTerm.headConst(): LName? = (applicationHead() as? LymTerm.Const)?.name

private fun LymTerm.debugLabel(): String = when (this) {
    is LymTerm.BVar -> nameHint?.let { "BVar $it#$index" } ?: "BVar #$index"
    is LymTerm.Sort -> "Sort ${level.render()}"
    is LymTerm.Const -> if (levels.isEmpty()) {
        "Const $name"
    } else {
        "Const $name.{${levels.joinToString(",") { it.render() }}}"
    }
    is LymTerm.App -> "App"
    is LymTerm.Pi -> nameHint?.let { "Pi $it" } ?: "Pi"
    is LymTerm.Lam -> nameHint?.let { "Lam $it" } ?: "Lam"
    is LymTerm.Let -> nameHint?.let { "Let $it" } ?: "Let"
    is LymTerm.Literal -> "Literal ${value.renderDebug()}"
    is LymTerm.Proj -> "Proj $structureName.$fieldName"
}

private fun CoreLiteral.renderDebug(): String = when (this) {
    is CoreLiteral.ScalarValue -> renderScalar()
    is CoreLiteral.TextValue -> renderSource()
    is CoreLiteral.NatValue -> "Nat($value)"
    is CoreLiteral.IntValue -> value.toString()
}

internal enum class LymDefEqState {
    VISITING,
    EQUAL,
    NOT_EQUAL,
}

internal data class LymConstructorParameter(
    val name: String?,
    val type: LymTerm,
)

internal data class LymConstructorTelescope(
    val parameters: List<LymConstructorParameter>,
    val result: LymTerm,
)

internal fun constructorTelescope(type: LymTerm): LymConstructorTelescope {
    val parameters = mutableListOf<LymConstructorParameter>()
    var current = type
    while (current is LymTerm.Pi) {
        parameters += LymConstructorParameter(current.nameHint, current.domain)
        current = current.codomain
    }
    return LymConstructorTelescope(parameters, current)
}

internal fun isDirectRecursiveArgument(inductiveName: LName, type: LymTerm): Boolean {
    return type.headConst() == inductiveName
}

internal fun isInductiveReturn(inductiveName: LName, type: LymTerm): Boolean {
    return type.headConst() == inductiveName
}

internal fun CoreBinding.safeName(fallback: String): String =
    nameHint?.takeIf { it.isNotBlank() } ?: fallback

/** Structural equality ignores debug hints, as the term data classes do. */
fun LymTerm.sameStructure(other: LymTerm): Boolean = sameExposedStructure(this, other, null) { it }

/** Compare in a scope with [added] more innermost binders, leaving both terms intact. */
internal fun LymTerm.sameStructureAfterWeakening(other: LymTerm, added: Int): Boolean {
    require(added >= 0)
    if (added == 0 || maxLooseBVarIndex < 0) return sameStructure(other)
    return sameExposedStructure(this, other, null, added) { it }
}

internal fun LymTerm.sameStructure(other: LymTerm, reduceLets: Boolean): Boolean {
    if (!reduceLets) return sameStructure(other)

    val workspace = borrowStructureWorkspace()
    try {
        var remaining = 512
        fun expose(term: LymTerm): LymTerm {
            var current = term
            while (current is LymTerm.Let && remaining > 0) {
                val binding = current
                current = workspace.reduced[binding] ?: run {
                    remaining--
                    instantiate(binding.body, binding.value).also { workspace.reduced.remember(binding, it) }
                }
            }
            return current
        }

        // A revisited pair must not consume a different amount of the let budget.
        return sameExposedStructure(expose(this), expose(other), workspace) { expose(it) }
    } finally {
        releaseStructureWorkspace(workspace)
    }
}

private inline fun sameExposedStructure(
    leftRoot: LymTerm,
    rightRoot: LymTerm,
    initialWorkspace: StructureWorkspace?,
    weakening: Int = 0,
    expose: (LymTerm) -> LymTerm,
): Boolean {
    if (weakening == 0 && leftRoot === rightRoot) return true
    if (initialWorkspace == null && !leftRoot.sameOpenBounds(rightRoot, 0, weakening)) return false
    if (!leftRoot.sameNode(rightRoot, 0, weakening)) return false
    if (leftRoot.childCount == 0) return true

    var workspace = initialWorkspace
    var left = leftRoot
    var right = rightRoot
    var depth = 0
    try {
        while (true) {
            val visit = workspace?.visit(left, right, depth) ?: true
            var nextLeft: LymTerm? = null
            var nextRight: LymTerm? = null
            var nextDepth = 0
            if (visit) {
                for (index in left.childCount - 1 downTo 0) {
                    val leftChild = expose(left.childAt(index)!!)
                    val rightChild = expose(right.childAt(index)!!)
                    val childDepth = if (weakening == 0) 0 else depth + left.bindersBeforeChild(index)
                    if (leftChild === rightChild && (weakening == 0 || leftChild.maxLooseBVarIndex < childDepth)) continue
                    if (weakening != 0 && !leftChild.sameOpenBounds(rightChild, childDepth, weakening)) return false
                    if (!leftChild.sameNode(rightChild, childDepth, weakening)) return false
                    if (leftChild.childCount == 0) continue
                    if (nextLeft != null) {
                        // A single unresolved path needs neither a stack nor DAG tracking.
                        val work = workspace ?: borrowStructureWorkspace().also {
                            workspace = it
                            it.visit(left, right, depth)
                        }
                        if (weakening == 0) work.defer(nextLeft, checkNotNull(nextRight))
                        else work.deferWithDepth(nextLeft, checkNotNull(nextRight), nextDepth)
                    }
                    nextLeft = leftChild
                    nextRight = rightChild
                    nextDepth = childDepth
                }
            }
            if (nextLeft != null) {
                left = nextLeft
                right = checkNotNull(nextRight)
                depth = nextDepth
            } else {
                val stack = workspace?.pending ?: return true
                if (stack.isEmpty()) return true
                right = stack.removeLast()
                left = stack.removeLast()
                if (weakening != 0) depth = checkNotNull(workspace).resumeDepth()
            }
        }
    } finally {
        if (initialWorkspace == null) workspace?.let(::releaseStructureWorkspace)
    }
}

private fun LymTerm.sameOpenBounds(other: LymTerm, depth: Int, weakening: Int): Boolean {
    val loose = maxLooseBVarIndex
    val adjusted = if (loose < depth) loose else loose + weakening
    return adjusted == other.maxLooseBVarIndex && maxUniverseParameterId == other.maxUniverseParameterId
}

internal fun LymTerm.bindersBeforeChild(index: Int): Int = when (this) {
    is LymTerm.Pi, is LymTerm.Lam -> if (index == 1) 1 else 0
    is LymTerm.Let -> if (index == 2) 1 else 0
    else -> 0
}

private class StructureWorkspace {
    val pending = ArrayDeque<LymTerm>(8)
    val reduced = SparseTermMap()
    private val firstPartners = SparseTermMap()
    private val otherPairs = HashSet<TermIdentityPair>()
    private var pendingDepths: ArrayDeque<Int>? = null
    private var largestStack = 0

    fun visit(left: LymTerm, right: LymTerm, depth: Int): Boolean {
        // A shared syntax pair can occur at two different weakening cutoffs.
        if (depth != 0) return otherPairs.add(TermIdentityPair(left, right, depth))
        val first = firstPartners.remember(left, right) ?: return true
        // One DAG may share a node where the other has several copies.
        return first !== right && otherPairs.add(TermIdentityPair(left, right))
    }

    fun defer(left: LymTerm, right: LymTerm) {
        pending.addLast(left)
        pending.addLast(right)
        largestStack = maxOf(largestStack, pending.size)
    }

    fun deferWithDepth(left: LymTerm, right: LymTerm, depth: Int) {
        defer(left, right)
        val depths = pendingDepths ?: ArrayDeque<Int>(4).also { pendingDepths = it }
        depths.addLast(depth)
    }

    fun resumeDepth(): Int = checkNotNull(pendingDepths).removeLast()

    fun clearForReuse(): Boolean {
        // Limit retained capacity as well as clearing references to the compared terms.
        if (maxOf(firstPartners.size, otherPairs.size, largestStack) > 1024) return false
        pending.clear()
        pendingDepths?.clear()
        reduced.clear()
        firstPartners.clear()
        if (otherPairs.isNotEmpty()) otherPairs.clear()
        largestStack = 0
        return true
    }
}

/** An identity map with no deletions within one comparison and a sparse reset between comparisons. */
private class SparseTermMap {
    private var entries = arrayOfNulls<LymTerm>(32)
    private var occupied = IntArray(8)
    var size: Int = 0
        private set

    operator fun get(key: LymTerm): LymTerm? = entries[find(key) + 1]

    /** Keep the original value and return it, or record the first value. */
    fun remember(key: LymTerm, value: LymTerm): LymTerm? {
        var index = find(key)
        val existing = entries[index + 1]
        if (existing != null) return existing
        if (size == occupied.size) {
            grow()
            index = find(key)
        }
        entries[index] = key
        entries[index + 1] = value
        occupied[size++] = index
        return null
    }

    private fun find(key: LymTerm): Int {
        val mask = entries.size - 2
        var index = (System.identityHashCode(key) shl 1) and mask
        while (true) {
            val stored = entries[index]
            if (stored == null || stored === key) return index
            index = (index + 2) and mask
        }
    }

    private fun grow() {
        val oldEntries = entries
        val oldSlots = occupied
        entries = arrayOfNulls(oldEntries.size * 2)
        occupied = IntArray(oldSlots.size * 2)
        for (i in 0 until size) {
            val oldIndex = oldSlots[i]
            val key = checkNotNull(oldEntries[oldIndex])
            val index = find(key)
            entries[index] = key
            entries[index + 1] = oldEntries[oldIndex + 1]
            occupied[i] = index
        }
    }

    fun clear() {
        while (size > 0) {
            val index = occupied[--size]
            entries[index] = null
            entries[index + 1] = null
        }
    }
}

private class WorkspaceSlot(var available: StructureWorkspace? = null)

private val structureWorkspace = ThreadLocal.withInitial { WorkspaceSlot() }

private fun borrowStructureWorkspace(): StructureWorkspace {
    val slot = structureWorkspace.get()
    val workspace = slot.available ?: return StructureWorkspace()
    slot.available = null
    return workspace
}

private fun releaseStructureWorkspace(workspace: StructureWorkspace) {
    if (workspace.clearForReuse()) structureWorkspace.get().available = workspace
}

private fun LymTerm.sameNode(other: LymTerm, depth: Int, weakening: Int): Boolean = when (this) {
    is LymTerm.BVar -> other is LymTerm.BVar && other.index == (if (index < depth) index else index + weakening)
    is LymTerm.Sort -> other is LymTerm.Sort && level == other.level
    is LymTerm.Const -> other is LymTerm.Const && name == other.name && levels == other.levels
    is LymTerm.App -> other is LymTerm.App
    is LymTerm.Pi -> other is LymTerm.Pi
    is LymTerm.Lam -> other is LymTerm.Lam
    is LymTerm.Let -> other is LymTerm.Let
    is LymTerm.Literal -> other is LymTerm.Literal && value == other.value
    is LymTerm.Proj -> other is LymTerm.Proj && structureName == other.structureName && fieldName == other.fieldName
}

private class TermIdentityPair(val left: LymTerm, val right: LymTerm, val depth: Int = 0) {
    override fun hashCode(): Int = 31 * System.identityHashCode(left) + System.identityHashCode(right) + 37 * depth

    override fun equals(other: Any?): Boolean = other is TermIdentityPair &&
        left === other.left && right === other.right && depth == other.depth
}
