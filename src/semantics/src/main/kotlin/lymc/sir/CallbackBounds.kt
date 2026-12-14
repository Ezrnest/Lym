package lymc.sir

import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.signature.NominalFieldName

/** A public upper bound is interpreted over the invocation operands, including
 * references from the surrounding telescope. Capture conversion substitutes
 * these operands just like the other dependent parts of the signature. */
class CallbackBounds private constructor(
    private val reads: List<Location>?, private val writes: List<Location>?,
    val terminating: Boolean, private val arguments: Int,
) {
    private data class Location(val receiver: LymTerm, val fields: List<NominalFieldName>)

    fun access(prefix: List<LymTerm>): SirDeclaredAccess? {
        if (reads == null && writes == null) return null
        val operands = prefix.map { it.weaken(arguments) } + (arguments - 1 downTo 0).map(::bound)
        fun paths(locations: List<Location>?) = locations?.map { location ->
            val receiver = operands.indexOf(location.receiver)
            if (receiver < 0) throw CoreKernelException("callback access needs an actual captured or supplied receiver")
            SirAccessPath(receiver, location.fields)
        }
        return SirDeclaredAccess(paths(reads), paths(writes))
    }

    /** A view can weaken either guarantee independently, never strengthen it. */
    internal fun admits(source: CallbackBounds?): Boolean {
        fun covers(target: List<Location>?, actual: List<Location>?) =
            target == null || actual != null && target.containsAll(actual)
        return (!terminating || source?.terminating == true) && covers(reads, source?.reads) && covers(writes, source?.writes)
    }

    companion object {
        val family = LName("lym.program.computation.CallbackBounds")
        val scope = LName("lym.program.computation.CallbackScope")
        val location = LName("lym.program.computation.CallbackLocation")
        val member = LName("lym.program.computation.CallbackMember")
        val end = LymTerm.Const(LName("lym.core.True"))
        private fun flag(value: Boolean) = LymTerm.Const(CorePrelude.BOOL.child(value.toString()))

        fun place(
            universe: CoreLevel, domain: LymTerm, receiver: LymTerm, write: Boolean,
            fields: List<NominalFieldName>, tail: LymTerm,
        ): LymTerm {
            val path = fields.foldRight(end as LymTerm) { field, rest ->
                listOf(CorePrelude.textLiteral(field.owner.value), CorePrelude.textLiteral(field.spelling), rest)
                    .fold(LymTerm.Const(member) as LymTerm, LymTerm::App)
            }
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
            if (reads == null && writes == null && !terminating) reject()
            var rest = places
            while (rest != end) {
                val (_, receiver, write, path, tail) = unpack(rest, location, 5)
                val target = (if (value(write)) writes else reads) ?: reject()
                val keys = mutableListOf<NominalFieldName>()
                var cursor = path
                while (cursor != end) {
                    val (owner, key, next) = unpack(cursor, member, 3)
                    keys.add(NominalFieldName(LName(text(owner)), text(key)))
                    cursor = next
                }
                target.add(Location(receiver, keys))
                rest = tail
            }
            return CallbackBounds(reads, writes, terminating, domains.size)
        }
    }
}
