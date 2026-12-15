package lymc.sir

import lymc.core.CoreBinding
import lymc.core.CoreLevel
import lymc.core.CoreRecursor
import lymc.core.CoreRecursorCase
import lymc.core.LInductiveClass
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.weaken

/** The selected motive binds the entire index telescope, then its inhabitant. */
class FieldMatchTelescope(family: LInductiveClass, head: LymTerm.Const, parameters: List<LymTerm>) {
    init {
        require(family.name == head.name && family.universeParameters.size == head.levels.size)
        require(family.parameterCount == parameters.size)
    }

    val indexCount = family.indexCount
    private val indices = if (indexCount == 0) emptyList() else {
        val levels = family.universeParameters.zip(head.levels).toMap()
        family.familyTelescope.parameters.drop(parameters.size).mapIndexed { offset, binder ->
            CoreBinding(binder.nameHint, binder.type.instantiateLevels(levels).instantiateArgumentsUnder(parameters, offset))
        }
    }
    val domain = (indexCount - 1 downTo 0).fold(parameters.fold(head as LymTerm, LymTerm::App).weaken(indexCount)) {
        value, index -> LymTerm.App(value, bound(index))
    }

    fun motive(body: LymTerm): LymTerm = indices.foldRight(LymTerm.Lam(domain, body) as LymTerm) { index, term ->
        LymTerm.Lam(index.nameHint, index.type, term)
    }
}

/**
 * Apply an ordinary match whose arms bind exactly the constructor
 * fields. A computation and the proof about it can each use a different motive.
 * In both cases the implicit recursive results exist only in the Core encoding.
 */
fun CoreRecursor.applyFieldMatch(
    levels: List<CoreLevel>, parameters: List<LymTerm>, motive: LymTerm, arms: List<LymTerm>,
    indices: List<LymTerm>, subject: LymTerm,
): LymTerm {
    require(indices.size == indexCount && caseArgumentOffset == parameterCount + blockInductiveNames.size)
    require(parameters.size == parameterCount && levels.size == universeParameters.size)
    val head: LymTerm = LymTerm.Const(recursorName, levels)
    if (blockInductiveNames.size == 1 && constructorCases.none { it.recursiveFields.isNotEmpty() }) {
        require(arms.size == constructorCases.size)
        return (parameters + motive + arms + indices + subject).fold(head, LymTerm::App)
    }
    // Read each domain from the generated signature at the actual parameters
    // and motives. In particular a peer's recursive binder need not have the
    // selected motive, and a later field can depend on an earlier one.
    val actuals = ArrayList<LymTerm>(fixedArgumentCount)
    actuals.addAll(parameters)
    var signature = declaration.type.instantiateLevels(universeParameters.zip(levels).toMap())
    repeat(parameterCount) { signature = (signature as LymTerm.Pi).codomain }
    fun next(): LymTerm {
        val binder = signature as LymTerm.Pi
        signature = binder.codomain
        return binder.domain.instantiateArguments(actuals)
    }
    for (name in blockInductiveNames) {
        val domain = next()
        actuals += if (name == inductiveName) motive else MatchCompanion.motive(domain)
    }
    val selected = arms.iterator()
    for (case in constructorCases) {
        val domain = next()
        actuals += if (case.inductiveName == inductiveName) case.bindFields(domain, selected.next())
            else MatchCompanion.branch(domain)
    }
    require(!selected.hasNext())
    actuals.addAll(indices)
    actuals += subject
    return actuals.fold(head, LymTerm::App)
}

private fun CoreRecursorCase.bindFields(domain: LymTerm, arm: LymTerm): LymTerm {
    if (recursiveFields.isEmpty()) return arm
    val recursive = recursiveFields.mapTo(hashSetOf()) { it.fieldOffset }
    val binders = ArrayList<LymTerm.Pi>(fieldCount + recursive.size)
    val arguments = ArrayList<LymTerm>(fieldCount)
    var body = arm
    var telescope = domain
    fun bind() {
        val binder = telescope as LymTerm.Pi
        binders += binder
        telescope = binder.codomain
    }
    repeat(fieldCount) { offset ->
        arguments += bound(fieldCount + recursive.size - 1 - binders.size)
        body = (body as LymTerm.Lam).body
        bind()
        if (offset in recursive) bind()
    }
    val result = body.instantiateArguments(arguments, addedBinders = binders.size)
    return binders.foldRight(result) { binder, inner -> LymTerm.Lam(binder.nameHint, binder.domain, inner) }
}
