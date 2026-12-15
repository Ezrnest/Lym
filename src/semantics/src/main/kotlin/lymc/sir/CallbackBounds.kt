package lymc.sir

import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.weaken
import lymc.signature.NominalFieldName

/** A public upper bound is interpreted over the invocation operands, including
 * references from the surrounding telescope. Capture conversion substitutes
 * these operands just like the other dependent parts of the signature. */
class CallbackBounds private constructor(
    private val reads: List<Location>?, private val writes: List<Location>?,
    val terminating: Boolean, private val arguments: Int, protected: List<LymTerm>,
) {
    private data class Location(
        val receiver: LymTerm, val projections: List<LName>, val fields: List<NominalFieldName>,
        val selected: List<LName>?, val selection: Selection?,
    )

    private sealed interface Selection {
        data class Index(val value: LymTerm) : Selection
        data class Range(val lower: Limit, val upper: Limit) : Selection
    }

    private sealed interface Limit {
        data class Argument(val value: LymTerm) : Limit
        data class Literal(val bound: SirAccessBound.Constant) : Limit
    }

    /** Terms in the full parameter telescope, before any application. */
    internal val protectedReceivers: List<LymTerm> = java.util.List.copyOf(protected)

    internal fun protectedAt(values: List<LymTerm>): List<LymTerm> {
        require(values.size == arguments)
        return protectedReceivers.map { it.instantiateArguments(values) }
    }

    /** Use the invocation operands, including any receiver supplied at this call. */
    internal fun writeRootsAt(values: List<LymTerm>): List<LymTerm>? {
        require(values.size == arguments)
        return writes?.map { it.receiver.instantiateArguments(values) }?.distinct()
    }

    fun access(prefix: List<LymTerm>): SirDeclaredAccess? {
        if (reads == null && writes == null && protectedReceivers.isEmpty()) return null
        val operands = prefix.map { it.weaken(arguments) } + (arguments - 1 downTo 0).map(::bound)
        fun position(term: LymTerm): Int = operands.indexOf(term).takeIf { it >= 0 }
            ?: throw CoreKernelException("callback access needs an actual captured or supplied receiver or index")
        fun limit(bound: Limit): SirAccessBound = when (bound) {
            is Limit.Argument -> SirAccessBound.Parameter(position(bound.value))
            is Limit.Literal -> bound.bound
        }
        fun paths(locations: List<Location>?) = locations?.map { location ->
            val selector = when (val item = location.selection) {
                is Selection.Index -> SirAccessSelector.Index(position(item.value))
                is Selection.Range -> SirAccessSelector.Range(limit(item.lower), limit(item.upper))
                null -> null
            }
            SirAccessPath(position(location.receiver), location.fields, selector, location.projections, location.selected)
        }
        return SirDeclaredAccess(paths(reads), paths(writes), protectedReceivers.map(::position).distinct().sorted())
    }

    /** A view can weaken either guarantee independently, never strengthen it. */
    internal fun admits(source: CallbackBounds?): Boolean {
        fun covers(target: List<Location>?, actual: List<Location>?) =
            target == null || actual != null && target.containsAll(actual)
        if (!source?.protectedReceivers.orEmpty().containsAll(protectedReceivers)) return false
        return (!terminating || source?.terminating == true) && covers(reads, source?.reads) && covers(writes, source?.writes)
    }

    companion object {
        val family = LName("lym.program.computation.CallbackBounds")
        val scope = LName("lym.program.computation.CallbackScope")
        val location = LName("lym.program.computation.CallbackLocation")
        val protection = LName("lym.program.computation.CallbackProtected")
        val projection = LName("lym.program.computation.CallbackProjection")
        val dereference = LName("lym.program.computation.CallbackDereference")
        val member = LName("lym.program.computation.CallbackMember")
        val offset = LName("lym.program.computation.CallbackOffset")
        val literal = LName("lym.program.computation.CallbackLiteral")
        val range = LName("lym.program.computation.CallbackRange")
        val end = LymTerm.Const(LName("lym.core.True"))
        private fun flag(value: Boolean) = LymTerm.Const(CorePrelude.BOOL.child(value.toString()))

        fun protect(universe: CoreLevel, domain: LymTerm, receiver: LymTerm, tail: LymTerm): LymTerm =
            listOf(domain, receiver, tail).fold(LymTerm.Const(protection, listOf(universe)) as LymTerm, LymTerm::App)

        fun place(
            universe: CoreLevel, domain: LymTerm, receiver: LymTerm, write: Boolean,
            access: SirAccessPath, tail: LymTerm, argument: (Int) -> Pair<LymTerm, LymTerm>,
        ): LymTerm {
            fun index(position: Int): LymTerm {
                val (type, value) = argument(position)
                return LymTerm.App(LymTerm.App(LymTerm.Const(offset), type), value)
            }
            fun limit(bound: SirAccessBound): LymTerm = when (bound) {
                is SirAccessBound.Parameter -> index(bound.position)
                is SirAccessBound.Constant -> LymTerm.App(LymTerm.Const(literal), CorePrelude.natLiteral(bound.value))
            }
            val selection = when (val selector = access.selector) {
                is SirAccessSelector.Index -> index(selector.parameter)
                is SirAccessSelector.Range -> LymTerm.App(LymTerm.App(LymTerm.Const(range), limit(selector.lower)), limit(selector.upper))
                null -> end
            }
            fun project(names: List<LName>, body: LymTerm) = names.foldRight(body) { field, rest ->
                LymTerm.App(LymTerm.App(LymTerm.Const(projection), CorePrelude.textLiteral(field.value)), rest)
            }
            val target = access.selection?.let { LymTerm.App(LymTerm.Const(dereference), project(it, selection)) } ?: selection
            val fields = access.fields.foldRight(target) { field, rest ->
                listOf(CorePrelude.textLiteral(field.owner.value), CorePrelude.textLiteral(field.spelling), rest)
                    .fold(LymTerm.Const(member) as LymTerm, LymTerm::App)
            }
            val path = project(access.root.projections, fields)
            return listOf(domain, receiver, flag(write), path, tail)
                .fold(LymTerm.Const(location, listOf(universe)) as LymTerm, LymTerm::App)
        }

        fun encode(reads: Boolean, writes: Boolean, terminating: Boolean, locations: LymTerm): LymTerm =
            listOf(flag(reads), flag(writes), flag(terminating), locations).fold(LymTerm.Const(scope) as LymTerm, LymTerm::App)

        fun withBounds(contract: LymTerm, clause: LymTerm): LymTerm =
            LymTerm.App(LymTerm.App(LymTerm.Const(family), contract), clause)

        internal fun decode(clause: LymTerm, domains: List<LymTerm>): CallbackBounds {
            fun reject(): Nothing = throw CoreKernelException("invalid callback access or termination bound")
            fun value(term: LymTerm): Boolean = when (term) {
                flag(true) -> true
                flag(false) -> false
                else -> reject()
            }
            fun text(term: LymTerm) = ((term as? LymTerm.Literal)?.value as? CoreLiteral.TextValue)?.value ?: reject()
            fun unpack(term: LymTerm, constructor: LName, size: Int): List<LymTerm> {
                val fields = ArrayDeque<LymTerm>()
                var head = term
                repeat(size) {
                    val cell = head as? LymTerm.App ?: reject()
                    fields.addFirst(cell.argument)
                    head = cell.function
                }
                if ((head as? LymTerm.Const)?.name != constructor) reject()
                return fields
            }
            fun head(term: LymTerm): LName? {
                var operator = term
                while (operator is LymTerm.App) operator = operator.function
                return (operator as? LymTerm.Const)?.name
            }
            fun limit(term: LymTerm): Limit = when (head(term)) {
                offset -> Limit.Argument(unpack(term, offset, 2).last())
                literal -> {
                    val raw = unpack(term, literal, 1).single() as? LymTerm.Literal ?: reject()
                    val number = (raw.value as? CoreLiteral.NatValue)?.value ?: reject()
                    Limit.Literal(SirAccessBound.Constant(number))
                }
                else -> reject()
            }
            var body = clause
            for (domain in domains) {
                val pi = body as? LymTerm.Pi ?: reject()
                if (pi.domain != domain) reject()
                body = pi.codomain
            }
            val (hasReads, hasWrites, completion, places) = unpack(body, scope, 4)
            val reads = if (value(hasReads)) mutableListOf<Location>() else null
            val writes = if (value(hasWrites)) mutableListOf<Location>() else null
            val terminating = value(completion)
            val protected = mutableListOf<LymTerm>()
            var rest = places
            while (head(rest) == protection) {
                val (_, receiver, next) = unpack(rest, protection, 3)
                protected.add(receiver)
                rest = next
            }
            if (reads == null && writes == null && !terminating && protected.isEmpty()) reject()
            while (rest != end) {
                val (_, receiver, write, path, tail) = unpack(rest, location, 5)
                val target = (if (value(write)) writes else reads) ?: reject()
                val keys = mutableListOf<NominalFieldName>()
                var cursor = path
                fun projections() = buildList {
                    while (head(cursor) == projection) {
                        val (name, next) = unpack(cursor, projection, 2)
                        add(LName(text(name)))
                        cursor = next
                    }
                }
                val root = projections()
                while (head(cursor) == member) {
                    val (owner, key, next) = unpack(cursor, member, 3)
                    keys.add(NominalFieldName(LName(text(owner)), text(key)))
                    cursor = next
                }
                val selected = if (head(cursor) == dereference) {
                    if (keys.isEmpty()) reject()
                    cursor = unpack(cursor, dereference, 1).single()
                    projections()
                } else null
                val selection = when (head(cursor)) {
                    offset -> Selection.Index(unpack(cursor, offset, 2).last())
                    range -> {
                        val (lower, upper) = unpack(cursor, range, 2)
                        Selection.Range(limit(lower), limit(upper))
                    }
                    else -> if (cursor == end) null else reject()
                }
                target.add(Location(receiver, root, keys, selected, selection))
                rest = tail
            }
            return CallbackBounds(reads, writes, terminating, domains.size, protected)
        }
    }
}
