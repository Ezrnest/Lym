package lymc.elab.proof

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.prop
import lymc.core.weaken

/** Derive False by transporting evidence between distinct constructor cases of a predicate. */
internal fun proveConstructorDisjointness(
    queries: CoreTypeQueries,
    context: CoreContext,
    equality: Equality,
    evidence: LymTerm,
    family: LInductiveClass,
    familyLevels: List<CoreLevel>,
    familyArguments: List<LymTerm>,
    visible: (LName) -> Boolean,
): LymTerm? {
    val falseType = CorePrelude.falseType()
    // Use a reflexive proposition whose witness is available in the core Prelude.
    val unit = CorePrelude.unitType()
    val unitValue = LymTerm.Const(CorePrelude.UNIT.child("unit"))
    val inhabited = CorePrelude.eqType(unit, unitValue, unitValue)
    val predicate = ConstructorDiscriminator(queries, context, inhabited, visible)
        .predicate(equality.carrier, equality.left, equality.right, family, familyLevels, familyArguments) ?: return null
    val proof = LymTerm.App(equality.transport(evidence, predicate), CorePrelude.eqRefl(unit, unitValue))
    queries.checkTerm(context, proof, falseType)
    return proof
}

private class ConstructorDiscriminator(
    private val queries: CoreTypeQueries,
    private val context: CoreContext,
    private val inhabited: LymTerm,
    private val visible: (LName) -> Boolean,
) {
    private val empty = CorePrelude.falseType()

    fun predicate(
        carrier: LymTerm, left: LymTerm, right: LymTerm, family: LInductiveClass,
        familyLevels: List<CoreLevel>, familyArguments: List<LymTerm>,
    ): LymTerm? {
        if (left == right) return null
        val recursor = family.recursor
        val motiveLevel = recursor.motiveLevelParameter ?: return null
        if (recursor.blockInductiveNames.size != 1 || !visible(recursor.recursorName)) return null
        val first = queries.constructorView(context, recursor, left) ?: return null
        val second = queries.constructorView(context, recursor, right) ?: return null
        val levels = family.universeParameters.zip(familyLevels).toMap()
        val recursorLevels = recursor.universeParameters.map { if (it == motiveLevel) level(1) else levels.getValue(it) }
        val candidates = if (first.name != second.name) sequenceOf(null) else differingFields(first.fields, second.fields)
        for (field in candidates) {
            var term: LymTerm = LymTerm.Const(recursor.recursorName, recursorLevels)
            var type = queries.infer(context, term)
            fun apply(argument: LymTerm) {
                type = recursorBinder(queries, context, type).codomain.instantiateArguments(listOf(argument))
                term = LymTerm.App(term, argument)
            }
            for (argument in familyArguments.take(recursor.parameterCount)) apply(argument)
            val motive = argument(type, recursor.indexCount + 1) { _, _ -> prop() }
            apply(checkNotNull(motive))
            var usable = true
            for (case in recursor.constructorCases) {
                val count = case.fieldCount + case.recursiveFields.size
                val branch = argument(type, count) { local, depth ->
                    when {
                        case.constructorName != first.name -> empty
                        field == null -> inhabited
                        else -> {
                            val slot = field.offset + case.recursiveFields.count { it.fieldOffset < field.offset }
                            val value = bound(depth - 1 - slot)
                            if (queries.isTypeDefEq(local, queries.infer(local, value), field.type.weaken(depth))) {
                                LymTerm.App(field.predicate.weaken(depth), value)
                            } else null
                        }
                    }
                }
                if (branch == null) {
                    usable = false
                    break
                }
                apply(branch)
            }
            if (!usable) continue
            for (index in familyArguments.drop(recursor.parameterCount)) apply(index)
            return LymTerm.Lam("at", carrier, LymTerm.App(term.weaken(1), bound(0)))
        }
        return null
    }

    private data class FieldPredicate(val offset: Int, val type: LymTerm, val predicate: LymTerm)

    private fun differingFields(first: List<LymTerm>, second: List<LymTerm>): Sequence<FieldPredicate> = sequence {
        for ((offset, pair) in first.zip(second).withIndex()) {
            val (a, b) = pair
            if (a == b) continue
            val carrier = queries.whnf(context, queries.infer(context, a))
            val (head, arguments) = application(carrier)
            val family = head?.let { queries.environment.lookupInductive(it.name) } ?: continue
            if (arguments.size != family.familyArity || !queries.isTypeDefEq(context, carrier, queries.infer(context, b))) continue
            val test = predicate(carrier, a, b, family, head.levels, arguments) ?: continue
            yield(FieldPredicate(offset, carrier, test))
        }
    }

    private fun argument(type: LymTerm, binderCount: Int, result: (CoreContext, Int) -> LymTerm?): LymTerm? {
        val binders = ArrayList<CoreBinding>(binderCount)
        var local = context
        var signature = recursorBinder(queries, context, type).domain
        repeat(binderCount) {
            val binder = recursorBinder(queries, local, signature)
            binders += CoreBinding(binder.nameHint, binder.domain)
            local = local.extend(binder.nameHint, binder.domain)
            signature = binder.codomain
        }
        return binders.foldRight(result(local, binderCount) ?: return null) { binder, body ->
            LymTerm.Lam(binder.nameHint, binder.type, body)
        }
    }

    private fun application(term: LymTerm): Pair<LymTerm.Const?, List<LymTerm>> {
        val arguments = ArrayList<LymTerm>()
        var head = term
        while (head is LymTerm.App) {
            arguments.add(head.argument)
            head = head.function
        }
        return (head as? LymTerm.Const) to arguments.asReversed()
    }
}

private fun recursorBinder(queries: CoreTypeQueries, context: CoreContext, type: LymTerm): LymTerm.Pi =
    checkNotNull(queries.whnf(context, type) as? LymTerm.Pi) { "checked recursor is missing a binder" }
