package lymc.installation

import java.util.concurrent.ConcurrentHashMap
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.normalize
import lymc.core.substituteParams
import lymc.core.withoutInnerBinders
import lymc.sir.SirValue

private sealed interface IndexSource {
    data class Closed(val term: LymTerm, val canReuseValue: Boolean = false) : IndexSource
    data object Reused : IndexSource
    data object Missing : IndexSource
}

internal data class ArrayLengthSource(val receiverIndex: Int, val family: LName, val stableSlot: Int? = null)

/** Source eligibility uses checked data shapes independently of target layouts. */
internal class IndexValueSources(
    private val snapshot: LymKernel,
    private val runtimeTypes: RuntimeTypeBindings,
) {
    private data class Application(
        val implementation: ProgramBinding,
        val levels: List<CoreLevel>,
        val values: List<IndexSource>,
    )

    private data class Requirements(val captures: Set<Int>, val arrayLengths: Map<Int, ArrayLengthSource>)

    private val normalized = ConcurrentHashMap<LymTerm, IndexSource>()
    private val checkedRequirements = ConcurrentHashMap<ProgramBinding, Requirements>()

    fun capturedIndices(binding: ProgramBinding): Set<Int> = requirements(binding).captures

    fun arrayLength(binding: ProgramBinding, index: Int): ArrayLengthSource? =
        requirements(binding).arrayLengths[index]

    private fun requirements(binding: ProgramBinding): Requirements {
        checkedRequirements[binding]?.let { return it }
        val pending = ArrayDeque(listOf(binding to false))
        while (pending.isNotEmpty()) {
            val (program, dependenciesReady) = pending.removeLast()
            if (checkedRequirements.containsKey(program)) continue
            if (!dependenciesReady) {
                pending.addLast(program to true)
                for (site in program.body.calls) {
                    val target = site.target as? ProgramBinding ?: continue
                    if (target.hasIndexUses) pending.addLast(target to false)
                }
                continue
            }
            val arrayLengths = arrayLengths(program)
            val captures = buildSet {
                program.body.indexUses.mapTo(this) { it.index }
                for (site in program.body.calls) {
                    val target = site.target as? ProgramBinding ?: continue
                    if (!target.hasIndexUses) continue
                    for (calleeIndex in checkedRequirements.getValue(target).captures) {
                        if (calleeIndex in site.ordinaryAliases) continue
                        val callerIndex = site.reusable[calleeIndex]?.rootBinder ?: continue
                        if (callerIndex < program.sir.genericParameterCount) add(callerIndex)
                    }
                }
                removeAll(arrayLengths.keys)
            }
            checkedRequirements.putIfAbsent(program, Requirements(captures, arrayLengths))
        }
        return checkedRequirements.getValue(binding)
    }

    /** A declared array value or public stable array projection can provide its checked length index. */
    private fun arrayLengths(binding: ProgramBinding): Map<Int, ArrayLengthSource> {
        if (binding.referencedIndexBinders.isEmpty() || (runtimeTypes.arrays.isEmpty() && runtimeTypes.indexedArray == null)) return emptyMap()
        val checker = snapshot.copy()
        var context = CoreContext.empty
        val genericCount = binding.sir.genericParameterCount
        return buildMap {
            fun record(normalizedType: LymTerm, position: Int, stableSlot: Int? = null) {
                val (family, arguments) = normalizedType.constantApplication() ?: return
                val isArray = family.name in runtimeTypes.arrays || family.name == runtimeTypes.indexedArray
                if (!isArray || arguments.size != 2) return
                val length = checker.whnf(context, arguments[1]) as? LymTerm.BVar ?: return
                val index = position - 1 - length.index
                if (index in binding.referencedIndexBinders) {
                    putIfAbsent(index, ArrayLengthSource(position, family.name, stableSlot))
                }
            }
            for ((position, parameter) in binding.sir.parameterTypes.withIndex()) {
                if (position >= genericCount && position !in binding.sir.ghostParameters) {
                    val receiver = checker.whnf(context, parameter)
                    record(receiver, position)
                    for ((slot, field) in runtimeTypes.nominalLayouts.publicStableFieldsOf(checker, context, receiver)) {
                        record(checker.whnf(context, field), position, slot)
                    }
                }
                context = context.extend(null, parameter)
            }
        }
    }

    fun check(binding: ProgramBinding, levels: List<CoreLevel>, supplied: List<LymTerm?>, ordinaryAliases: Set<Int> = emptySet()) {
        if (!binding.hasIndexUses) return
        val sources = List(binding.sir.genericParameterCount) { index ->
            val reused = index in ordinaryAliases
            supplied.getOrNull(index)?.let { IndexSource.Closed(it, reused) }
                ?: if (reused) IndexSource.Reused else IndexSource.Missing
        }
        val pending = ArrayDeque(listOf(Application(binding, levels, sources)))
        val visited = hashSetOf<Application>()
        while (pending.isNotEmpty()) {
            val current = pending.removeFirst()
            if (!visited.add(current)) continue
            val implementation = current.implementation
            val arrayLengths = requirements(implementation).arrayLengths
            for (use in implementation.body.indexUses) {
                if (use.index !in arrayLengths && !current.values[use.index].suppliesData()) {
                    missingIndexValue(implementation.sir.name, use)
                }
            }
            val levelMap = implementation.sir.universeParameters.zip(current.levels).toMap()
            val staticArguments = current.values.map { (it as? IndexSource.Closed)?.term }
            for (site in implementation.body.calls) {
                val target = site.target as? ProgramBinding ?: continue
                if (!target.hasIndexUses) continue
                val call = site.call
                val captures = requirements(target).captures
                val arguments = call.genericArguments.mapIndexed { index, term ->
                    val static = term.closedIndexArgument(site.depth, levelMap, staticArguments)
                    val local = site.reusable[index]?.rootBinder
                    val reused = index in captures && (index in site.ordinaryAliases || local != null &&
                        (local >= current.values.size || local in arrayLengths || current.values[local].suppliesData()))
                    when {
                        static != null -> IndexSource.Closed(static, reused)
                        reused -> IndexSource.Reused
                        else -> IndexSource.Missing
                    }
                }
                val universes = call.universes.map { it.substituteParams(levelMap).normalize() }
                pending.addLast(Application(target, universes, arguments))
            }
        }
    }

    fun constant(term: LymTerm): LymTerm? = (normalized.computeIfAbsent(term) {
        val checker = snapshot.copy()
        val context = CoreContext.empty
        val type = checker.infer(context, it)
        if (checker.isProposition(context, type) || checker.whnf(context, type) is LymTerm.Sort) {
            IndexSource.Missing
        } else {
            val value = checker.normalize(context, type, it)
            if (checker.dataValueProblem(value, type, runtimeTypes) == null) IndexSource.Closed(value) else IndexSource.Missing
        }
    } as? IndexSource.Closed)?.term

    private fun IndexSource.suppliesData(): Boolean = when (this) {
        is IndexSource.Closed -> canReuseValue || constant(term) != null
        IndexSource.Reused -> true
        IndexSource.Missing -> false
    }
}

internal fun LymTerm.closedIndexArgument(
    depth: Int,
    levels: Map<Int, CoreLevel>,
    generics: List<LymTerm?>,
): LymTerm? {
    val static = withoutInnerBinders(depth - generics.size)?.instantiateLevels(levels) ?: return null
    if (static.maxUniverseParameterId >= 0) return null
    if (static.maxLooseBVarIndex < 0) return static
    val arguments = generics.mapIndexed { index, value -> value ?: bound(generics.lastIndex - index) }
    return static.instantiateArguments(arguments).takeIf { it.maxLooseBVarIndex < 0 }
}

internal fun missingIndexValue(name: LName, use: SirValue.IndexUse): Nothing {
    val location = use.point?.let { "$it: " }.orEmpty()
    throw CoreKernelException("${location}execution entry '$name': type index '${use.spelling}' has no runtime value source. Pass it as ordinary data.")
}
