package lymc.elab

import lymc.core.CorePrelude
import lymc.core.CoreTypeQueries
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.signature.RuntimeRequirement
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.CallbackGuards
import lymc.sir.effectPayloadUniverse

/** Close the selected decision and its exact failure over the entry prefix.
 * The packet carries the proof only. All checks happen before the call. */
internal fun callbackGuard(
    kernel: CoreTypeQueries, start: Int, prefix: LogicScope, premise: LymTerm,
    applied: LymTerm, runtime: RuntimeRequirement,
): LymTerm {
    val args = runtime.failure.arguments.foldRight(CallbackGuards.end as LymTerm) { argument, rest ->
        if (argument is RuntimeRequirementArgument.SourceText) {
            LymTerm.App(LymTerm.App(LymTerm.Const(CallbackGuards.text), CorePrelude.textLiteral(argument.value)), rest)
        } else {
            val value = when (argument) {
                is RuntimeRequirementArgument.Parameter -> bound(prefix.bindings.lastIndex - argument.position)
                is RuntimeRequirementArgument.Literal -> argument.term
                else -> error("text payload handled above")
            }
            val type = kernel.infer(prefix.context, value)
            val sort = kernel.whnf(prefix.context, kernel.infer(prefix.context, type)) as LymTerm.Sort
            val constructor = LymTerm.Const(CallbackGuards.argument, listOf(effectPayloadUniverse(sort.level)))
            listOf(type, value, rest).fold(constructor as LymTerm, LymTerm::App)
        }
    }
    val owner = LymTerm.Const(LName(runtime.failure.owner))
    val failure = LymTerm.App(LymTerm.App(LymTerm.Const(CallbackGuards.failure), owner), args)
    val count = CorePrelude.natLiteral(runtime.decisionStaticArguments.size.toBigInteger())
    val check = listOf(premise, applied, count, failure).fold(LymTerm.Const(CallbackGuards.decision) as LymTerm, LymTerm::App)
    return prefix.pi(check, start)
}
