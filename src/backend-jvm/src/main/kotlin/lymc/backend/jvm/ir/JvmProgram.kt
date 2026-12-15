package lymc.backend.jvm.ir

import lymc.mir.MirProgram
import lymc.mir.directCalleesOf

internal sealed interface JvmFunctionSlot {
    data class Local(val body: JvmFunction) : JvmFunctionSlot
    data class PureImport(val signature: JvmPhysicalMethodSignature) : JvmFunctionSlot {
        constructor(signature: JvmMethodSignature) : this(signature.physicalSignature())
    }
    data class EffectImport(val symbol: String, val signature: JvmPhysicalMethodSignature) : JvmFunctionSlot
}

/** Local bodies and imported methods share the checked MIR indices, including gaps after a link cut. */
class JvmProgram internal constructor(
    roots: List<Int>, slots: Map<Int, JvmFunctionSlot>, layouts: List<JvmNominalLayout> = emptyList(),
    nominalTemplates: List<JvmNominalClassTemplate> = emptyList(),
    superExports: Set<Int> = emptySet(),
) {
    val roots: List<Int> = java.util.List.copyOf(roots)
    internal val superExports: Set<Int> = java.util.Set.copyOf(superExports)
    internal val slots: Map<Int, JvmFunctionSlot> = java.util.Collections.unmodifiableMap(slots.toSortedMap().mapValues { (_, value) ->
        when (val slot: JvmFunctionSlot = value) {
            is JvmFunctionSlot.PureImport ->
                slot.copy(signature = slot.signature.copy(parameters = java.util.List.copyOf(slot.signature.parameters)))
            is JvmFunctionSlot.EffectImport ->
                slot.copy(signature = slot.signature.copy(parameters = java.util.List.copyOf(slot.signature.parameters)))
            is JvmFunctionSlot.Local -> slot
        }
    })
    internal val layouts: List<JvmNominalLayout> = java.util.List.copyOf(layouts)
    internal val nominalTemplates: List<JvmNominalClassTemplate> = java.util.List.copyOf(nominalTemplates)
    internal val virtualWorkers: Set<Int> = java.util.Set.copyOf(this.layouts.flatMap { layout ->
        layout.virtualSlots.mapNotNull { it.worker }
    })

    /** A super call and the ordinary virtual entry share one implementation. Only a directly called
     * virtual body needs its own static method; the instance method then forwards the same receiver. */
    internal val directVirtualWorkers: Set<Int> = if (virtualWorkers.isEmpty()) emptySet() else {
        val virtualByMethod = virtualWorkers.associateBy { localAt(it).method }
        buildSet {
            addAll(this@JvmProgram.superExports)
            for (slot in this@JvmProgram.slots.values) {
                val function = (slot as? JvmFunctionSlot.Local)?.body ?: continue
                for (block in function.blocks) for (instruction in block.instructions) {
                    if (instruction is JvmEffectInstruction.Call) virtualByMethod[instruction.method]?.let(::add)
                }
            }
        }
    }

    internal fun staticWorkers(): Sequence<Pair<Int, JvmFunction>> = slots.asSequence().mapNotNull { (index, slot) ->
        if (index in virtualWorkers && index !in directVirtualWorkers) null
        else (slot as? JvmFunctionSlot.Local)?.body?.let { index to it }
    }

    internal fun staticCalleesOf(mir: MirProgram, workers: List<Int>): List<JvmPhysicalMethodSignature> =
        (mir.directCalleesOf(workers) + workers.filter { it in directVirtualWorkers }).mapNotNull { index ->
            (slots[index] as? JvmFunctionSlot.Local)?.body?.physicalSignature()
        }

    constructor(functions: List<JvmFunction>, externals: List<JvmMethodSignature> = emptyList()) : this(
        listOf(0), buildMap {
            functions.forEachIndexed { index, function -> put(index, JvmFunctionSlot.Local(function)) }
            externals.forEachIndexed { index, signature -> put(functions.size + index, JvmFunctionSlot.PureImport(signature)) }
        },
    )

    val functions: List<JvmFunction> = java.util.List.copyOf(this.slots.values.mapNotNull { slot ->
        when (slot) {
            is JvmFunctionSlot.Local -> slot.body
            else -> null
        }
    })
    internal val ordinaryExternals: List<JvmPhysicalMethodSignature> = java.util.List.copyOf(this.slots.values
        .mapNotNull { (it as? JvmFunctionSlot.PureImport)?.signature }.distinct())
    val externals: List<JvmMethodSignature> = java.util.List.copyOf(ordinaryExternals.mapNotNull { it.valueSignature() })
    internal val effectExternals: Map<String, JvmPhysicalMethodSignature> = java.util.Map.copyOf(this.slots.values
        .filterIsInstance<JvmFunctionSlot.EffectImport>().associate { it.symbol to it.signature })
    internal val externalSignatures: List<JvmPhysicalMethodSignature> =
        if (effectExternals.isEmpty()) ordinaryExternals else buildList {
            addAll(ordinaryExternals)
            addAll(effectExternals.values)
        }

    val entry: JvmFunction get() = localAt(checkNotNull(roots.firstOrNull()) { "JVM program has no callable entry" })

    internal fun localAt(index: Int): JvmFunction = when (val slot = slots[index]) {
        is JvmFunctionSlot.Local -> slot.body
        else -> error("JVM function slot $index has no local body")
    }

    init {
        val classesOnly = this.roots.isEmpty() && this.slots.isEmpty() &&
            (this.layouts.isNotEmpty() || this.nominalTemplates.isNotEmpty())
        val localRoots = this.roots + virtualWorkers
        require(classesOnly || (localRoots.isNotEmpty() && localRoots.distinct().size == localRoots.size &&
            localRoots.all { slots[it] is JvmFunctionSlot.Local } && slots.keys.all { it >= 0 })) {
            "JVM program needs distinct local roots and nonnegative function slots"
        }
        JvmReturnExpressionTypes(functions, ordinaryExternals, this.layouts)
    }
}
