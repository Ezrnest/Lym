package lymc.installation

import java.util.IdentityHashMap
import lymc.core.LName
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.nominalTypeHead

internal data class CheckedExceptionBinder(val slot: Int, val type: LName)

/** Payload types and source-visible exception binders established by SIR/Core correspondence. */
internal class CheckedExceptionSites(
    raises: Map<SirEffectTerminator.Raise, Set<LName>>,
    binders: Map<SirEffectTerminator, Set<CheckedExceptionBinder>>,
    aliases: Map<SirEffectTerminator.Evaluate, Set<Int>>,
) {
    private val raises = IdentityHashMap<SirEffectTerminator.Raise, Set<LName>>().apply {
        raises.forEach { (site, types) -> put(site, types.toSet()) }
    }
    private val binders = IdentityHashMap<SirEffectTerminator, Set<CheckedExceptionBinder>>().apply {
        binders.forEach { (site, entries) -> put(site, entries.toSet()) }
    }
    private val aliases = IdentityHashMap<SirEffectTerminator.Evaluate, Int>().apply {
        aliases.forEach { (site, slots) -> slots.singleOrNull()?.let { put(site, it) } }
    }

    fun typesAt(site: SirEffectTerminator.Raise): Set<LName> = raises.getValue(site)
    fun binderAt(site: SirEffectTerminator): CheckedExceptionBinder? = binders[site]?.singleOrNull()
    fun aliasAt(site: SirEffectTerminator.Evaluate): Int? = aliases[site]
}

private data class ExceptionAlternative(val upper: LName, val excluded: Set<LName> = emptySet())

private typealias ExceptionLocals = Map<Int, Set<ExceptionAlternative>>

private data class CheckedRegionExits(
    val normal: Boolean = false,
    val returns: Boolean = false,
    val breaks: Boolean = false,
    val continues: Boolean = false,
    val raised: Set<ExceptionAlternative> = emptySet(),
) {
    val reachesExit: Boolean get() = normal || returns || breaks || continues || raised.isNotEmpty()

    fun merge(other: CheckedRegionExits) = CheckedRegionExits(normal || other.normal, returns || other.returns,
        breaks || other.breaks, continues || other.continues, raised + other.raised)
}

/** Summarize actual exception exits, using only signed bounds at calls admitted by correspondence. */
internal fun checkedExceptionExits(
    blocks: List<SirEffectBlock>, body: CheckedEffectBody,
    declaredCallErrors: (SirEffectTerminator.Invocation) -> List<LName>, lineage: (LName) -> List<LName>,
): Set<LName> = ExceptionExits(body, declaredCallErrors, lineage).region(blocks, emptyMap()).raised.mapTo(linkedSetOf()) { it.upper }

private class ExceptionExits(
    private val body: CheckedEffectBody,
    private val declaredCallErrors: (SirEffectTerminator.Invocation) -> List<LName>,
    private val lineage: (LName) -> List<LName>,
) {
    private val ancestors = mutableMapOf<LName, Set<LName>>()

    private fun subtype(type: LName, bound: LName): Boolean =
        type == bound || bound in ancestors.getOrPut(type) { lineage(type).toSet() }

    private fun alternatives(types: Iterable<LName>): Set<ExceptionAlternative> = types.mapTo(linkedSetOf()) { ExceptionAlternative(it) }

    private fun splitting(incoming: Set<ExceptionAlternative>, caught: LName): Pair<Set<ExceptionAlternative>, Set<ExceptionAlternative>> {
        val matched = linkedSetOf<ExceptionAlternative>()
        val missed = linkedSetOf<ExceptionAlternative>()
        for (error in incoming) {
            when {
                subtype(error.upper, caught) -> matched.add(error)
                !subtype(caught, error.upper) || error.excluded.any { subtype(caught, it) } -> missed.add(error)
                else -> {
                    // The declared upper bound can contain both this child and other live subclasses.
                    matched.add(error.copy(upper = caught))
                    missed.add(error.copy(excluded = error.excluded + caught))
                }
            }
        }
        return matched to missed
    }

    private fun bind(locals: ExceptionLocals, site: SirEffectTerminator, errors: Set<ExceptionAlternative>): ExceptionLocals =
        body.exceptionSites.binderAt(site)?.let { locals + (it.slot to errors) } ?: locals

    private fun alias(locals: ExceptionLocals, end: SirEffectTerminator): ExceptionLocals {
        val evaluation = end as? SirEffectTerminator.Evaluate ?: return locals
        val slot = body.exceptionSites.aliasAt(evaluation) ?: return locals
        val value = (evaluation.value as? SirValue.NominalUpcast)?.receiver ?: evaluation.value
        val errors = (value as? SirValue.Local)?.let { locals[it.index] } ?: return locals
        return locals + (slot to errors)
    }

    fun region(blocks: List<SirEffectBlock>, locals: ExceptionLocals): CheckedRegionExits {
        var exits = CheckedRegionExits(normal = true)
        var known = locals
        for (block in blocks) {
            if (!exits.normal) break
            exits = exits.copy(normal = false).merge(at(block.end, known))
            if (known.isNotEmpty()) known = alias(known, block.end)
        }
        return exits
    }

    private fun at(end: SirEffectTerminator, locals: ExceptionLocals): CheckedRegionExits = when (end) {
        is SirEffectTerminator.Raise -> CheckedRegionExits(raised = locals[end.value.index]
            ?: alternatives(body.exceptionSites.typesAt(end)))
        is SirEffectTerminator.Invocation -> {
            val errors = body.calls.direct(end)?.escapingType?.let { declaredCallErrors(end) }.orEmpty()
            CheckedRegionExits(normal = true, raised = alternatives(errors))
        }
        is SirEffectTerminator.FunctionReturn -> CheckedRegionExits(returns = true)
        is SirEffectTerminator.LoopExit -> CheckedRegionExits(breaks = true)
        is SirEffectTerminator.LoopBack, is SirEffectTerminator.PendingLoopBack -> CheckedRegionExits(continues = true)
        is SirEffectTerminator.Selection -> region(end.whenTrue.blocks, locals).merge(region(end.whenFalse.blocks, locals))
        is SirEffectTerminator.Match -> end.cases.fold(CheckedRegionExits()) { exits, case ->
            exits.merge(region(case.region.blocks, locals))
        }
        is SirEffectTerminator.Loop -> {
            val iteration = region(end.iteration.blocks, locals)
            iteration.copy(normal = iteration.breaks, breaks = false, continues = false)
        }
        is SirEffectTerminator.Handling -> {
            val protected = region(end.protected.blocks, locals)
            val handlerType = body.exceptionSites.binderAt(end)?.type
            val (caught, uncaught) = handlerType?.let { splitting(protected.raised, it) }
                ?: (protected.raised to protected.raised)
            val forwarded = protected.copy(raised = uncaught)
            if (caught.isEmpty()) forwarded else forwarded.merge(region(end.handler.blocks, bind(locals, end, caught)))
        }
        is SirEffectTerminator.MatchException -> {
            val incoming = locals[end.subject.index] ?: alternatives(listOf(checkNotNull(nominalTypeHead(end.sourceType)).name))
            val (matched, missed) = splitting(incoming, checkNotNull(nominalTypeHead(end.targetType)).name)
            val success = if (matched.isEmpty()) CheckedRegionExits() else {
                region(end.matched.blocks, bind(locals + (end.subject.index to matched), end, matched))
            }
            if (missed.isEmpty()) success else success.merge(region(end.unmatched.blocks, locals + (end.subject.index to missed)))
        }
        is SirEffectTerminator.UpcastException -> {
            val incoming = locals[end.subject.index] ?: alternatives(listOf(checkNotNull(nominalTypeHead(end.sourceType)).name))
            region(end.body.blocks, bind(locals, end, incoming))
        }
        is SirEffectTerminator.Cleanup -> {
            val protected = region(end.protected.blocks, locals)
            if (!protected.reachesExit) protected else {
                val cleanup = region(end.cleanup.blocks, locals)
                val replaced = cleanup.copy(normal = false)
                if (cleanup.normal) replaced.merge(protected) else replaced
            }
        }
        else -> CheckedRegionExits(normal = true)
    }
}
