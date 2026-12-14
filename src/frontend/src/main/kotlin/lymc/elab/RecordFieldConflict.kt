package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreTypeQueries
import lymc.core.LDeclaration
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymTerm
import lymc.sir.RecordFieldBinding

/** Explain an already rejected constructor argument using the original dependent field
 * telescope. A failed explanation never changes which applications are accepted. */
internal class RecordFieldConflict(
    private val queries: CoreTypeQueries, private val visible: LexicalVisibility,
    private val binding: (LName) -> RecordFieldBinding?,
) {
    fun describe(
        context: CoreContext, callee: LDeclaration, position: Int, expected: LymTerm, actual: LymTerm,
    ): String? {
        var result = callee.type
        var domain: LymTerm? = null
        var index = 0
        while (result is LymTerm.Pi) {
            if (index++ == position) domain = result.domain
            result = result.codomain
        }
        val name = familyApplication(result).first?.name ?: return null
        val owner = queries.environment.lookupInductive(name) as? LRecordClass ?: return null
        val field = position - owner.parameterCount
        if (callee.name != owner.constructorName || owner.projectionNames.getOrNull(field) !in visible) return null
        val (family, formal) = familyApplication(domain ?: return null)
        val indexed = family?.let { queries.environment.lookupInductive(it.name) as? LRecordClass } ?: return null
        val (required, left) = familyApplication(expected)
        val (supplied, right) = familyApplication(actual)
        if (required?.name != indexed.name || supplied != required || left.size != formal.size || right.size != left.size) return null
        val budget = queries.normalizationBudget(65_536, 262_144)
        return try {
            budget.run {
                for (i in formal.indices) {
                    val path = rolePath(owner, field, formal[i]) ?: continue
                    val type = queries.whnf(context, queries.infer(context, left[i]))
                    if (!queries.isTypeDefEq(context, type, queries.infer(context, right[i]))) return@run null
                    val (head, arguments) = familyApplication(type)
                    val shared = head?.let { queries.environment.lookupInductive(it.name) as? LRecordClass } ?: continue
                    if (queries.isDefEq(context, type, left[i], right[i])) continue
                    val parameter = indexed.parameterBinders[i].nameHint ?: "parameter ${i + 1}"
                    val other = "${owner.name}.${owner.fieldNames[field]}.$parameter"
                    for ((slot, projection) in shared.projectionNames.withIndex()) {
                        if (projection !in visible) break
                        val accessor = binding(projection) ?: break
                        val read = ResolvedProjection(accessor, head.levels, arguments)
                        val a = read.apply(left[i])
                        val b = read.apply(right[i])
                        val fieldType = queries.infer(context, a)
                        if (!queries.isTypeDefEq(context, fieldType, queries.infer(context, b)) ||
                            !queries.isDefEq(context, fieldType, a, b)) {
                            val member = shared.fieldNames[slot]
                            return@run "type mismatch: shared record conflict between $path.$member and $other.$member in ${indexed.name}"
                        }
                    }
                    return@run "type mismatch: $path and $other must be definitionally equal in ${indexed.name}"
                }
                null
            }
        } catch (error: CoreKernelException) {
            if (!budget.exhausted) throw error
            null
        }
    }

    private fun rolePath(owner: LRecordClass, field: Int, formal: LymTerm): String? {
        var receiver = formal
        val suffix = ArrayDeque<String>()
        while (receiver is LymTerm.App) {
            val (head, args) = familyApplication(receiver)
            val read = head?.let { binding(it.name) } ?: return null
            val record = queries.environment.lookupInductive(read.family) as? LRecordClass ?: return null
            if (read.projection !in visible || read.accessor != head.name || args.size != record.parameterCount + 1) return null
            val slot = record.projectionNames.indexOf(read.projection)
            suffix.addFirst(record.fieldNames.getOrNull(slot) ?: return null)
            receiver = args.last()
        }
        val position = field - 1 - ((receiver as? LymTerm.BVar)?.index ?: return null)
        if (owner.projectionNames.getOrNull(position) !in visible) return null
        suffix.addFirst(owner.fieldNames[position])
        return "${owner.name}." + suffix.joinToString(".")
    }
}
