package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreRecursor
import lymc.core.CoreRecursorCase
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.sir.IndexedFieldCase

/** Recover the extra premises of the selected motive from the checked application.
 * Their actual proofs are the trailing arguments following the subject. */
internal fun CoreRecursor.indexConditions(arguments: List<LymTerm>): List<LymTerm>? {
    if (arguments.size <= fixedArgumentCount || indexCount == 0) return null
    var body = arguments[motiveArgumentOffset + blockInductiveNames.indexOf(inductiveName)]
    repeat(indexCount + 1) { body = (body as? LymTerm.Lam)?.body ?: return null }
    return List(arguments.size - fixedArgumentCount) {
        val binder = body as? LymTerm.Pi ?: return null
        body = binder.codomain
        binder.domain
    }
}

internal fun CoreRecursor.checkedIndexMotive(
    kernel: LymKernel, scope: CoreContext, arguments: List<LymTerm>, output: LymTerm,
    conditions: List<LymTerm>, reject: (String) -> Nothing,
): LymTerm {
    var motive = arguments[motiveArgumentOffset + blockInductiveNames.indexOf(inductiveName)]
    var inner = scope
    repeat(indexCount + 1) {
        val binder = motive as? LymTerm.Lam ?: reject("missing indexed match binder")
        inner = inner.extend(binder.nameHint, binder.domain)
        motive = binder.body
    }
    for (condition in conditions) {
        if (!kernel.isProposition(inner, condition)) reject("index coverage must use proof premises")
        inner = inner.extend(null, condition)
    }
    return conditions.foldRight(output.weaken(conditions.size)) { condition, body -> LymTerm.Pi(condition, body) }
}

/** With the actual field and premise types, check False again without the recursor's IHs.
 * An excluded arm cannot depend on the result of a recursive call or any live code. */
internal fun CoreRecursor.excludedFieldCase(
    kernel: LymKernel, scope: CoreContext, case: CoreRecursorCase, branch: LymTerm, familyLevels: List<CoreLevel>,
    parameters: List<LymTerm>, conditions: List<LymTerm>, result: LymTerm, resultLevel: CoreLevel, reject: (String) -> Nothing,
): LymTerm {
    val fields = IndexedFieldCase(kernel.typeQueries(), scope, case, familyLevels, parameters, indexCount, conditions)
    var body = branch
    val slots = mutableListOf<LymTerm>()
    val recursive = case.recursiveFields.mapTo(hashSetOf()) { it.fieldOffset }
    for (position in fields.binders.indices) {
        val binder = body as? LymTerm.Lam ?: reject("missing binder in excluded case")
        slots += bound(fields.binders.lastIndex - position)
        body = binder.body
        if (position in recursive) {
            val hidden = body as? LymTerm.Lam ?: reject("missing recursive binder in excluded case")
            if (hidden.body.usesOuterBinder(0)) reject("excluded case uses an implicit recursive result")
            slots += CorePrelude.falseType() // unused slot
            body = hidden.body
        }
    }
    val rebased = body.instantiateArguments(slots, addedBinders = fields.binders.size)
    val (head, arguments) = rebased.constantApplication() ?: reject("excluded case must eliminate False")
    val expected = LymTerm.Lam(CorePrelude.falseType(), result.weaken(fields.binders.size + 1))
    if (head != LymTerm.Const(CorePrelude.FALSE_PROP.child("rec"), listOf(resultLevel)) ||
        arguments.size != 2 || arguments.first() != expected) reject("excluded case must eliminate False at the match result")
    val inner = fields.binders.fold(scope) { current, field -> current.extend(field.nameHint, field.type) }
    val proof = arguments.last()
    kernel.checkTerm(inner, proof, CorePrelude.falseType())
    return fields.close(proof)
}
