package lymc.backend.jvm.ir

import lymc.mir.MirCallConvention
import lymc.mir.MirProgram
import lymc.mir.reachableFrom

/** The target method naming and link cut derived from the verified MIR graph and approved imports. */
internal class JvmLinkage(
    val roots: List<Int>, val reachable: List<Int>, val imports: Map<Int, JvmFunctionSlot>,
    private val methods: List<JvmStaticMethod>, val superExports: Set<Int>,
) {
    val locals: List<Int> = reachable.filterNot(imports::containsKey)
    val pureImports: List<Int> = imports.keys.filter { imports[it] is JvmFunctionSlot.PureImport }

    fun method(index: Int): JvmStaticMethod = methods[index]

    fun program(
        layouts: List<JvmNominalLayout>, nominalTemplates: List<JvmNominalClassTemplate>, body: (Int) -> JvmFunction,
    ): JvmProgram = JvmProgram(roots, reachable.associateWith { index ->
        imports[index] ?: JvmFunctionSlot.Local(body(index))
    }, layouts, nominalTemplates, superExports)
}

internal fun JvmTargetConfig.linkage(
    program: MirProgram, roots: List<Int>, effects: Map<String, JvmPhysicalMethodSignature> = emptyMap(),
): JvmLinkage {
    val functions = program.functions
    val instanceWorkers = program.virtualWorkers
    val localRoots = roots + instanceWorkers
    require((localRoots.isNotEmpty() || functions.isEmpty()) && localRoots.all { it in functions.indices }) {
        "JVM linkage needs verified function roots"
    }
    val superExports = exportMethods.keys - roots.toSet()
    require(instanceWorkers.containsAll(superExports)) { "JVM exports must name checked roots or virtual implementations" }
    require(ordinaryImports.keys.all { functions.getOrNull(it)?.convention == MirCallConvention.ORDINARY }) {
        "external pure JVM methods must target checked pure workers"
    }
    require(nativeBridges.keys.all { index ->
        functions.getOrNull(index)?.let { it.convention == MirCallConvention.ORDINARY && !it.importedInterface } == true
    }) { "native JVM bridges must target checked ordinary bodies" }
    val effectIndices = functions.withIndex().mapNotNull { (index, function) ->
        function.name.takeIf { function.convention == MirCallConvention.EFFECTFUL }?.let { it to index }
    }.toMap()
    require(effects.keys.all { it in effectIndices }) { "JVM effect bindings must target checked workers" }
    val bindings = buildMap<Int, JvmFunctionSlot> {
        for ((index, signature) in ordinaryImports) put(index, JvmFunctionSlot.PureImport(signature))
        for ((symbol, signature) in effects) put(effectIndices.getValue(symbol), JvmFunctionSlot.EffectImport(symbol, signature))
    }
    require(localRoots.none(bindings::containsKey)) { "JVM entries and instance workers need local implementations" }
    val reachable = program.reachableFrom(roots, bindings.keys + nativeBridges.keys).sorted()
    for (index in reachable) {
        if (functions[index].importedInterface) require(index in bindings) {
            "no selected JVM implementation for '${functions[index].name}'"
        }
    }
    val imports = reachable.mapNotNull { index -> bindings[index]?.let { index to it } }.toMap()
    val mixed = effectIndices.isNotEmpty()
    // These are unique Kotlin references, independent of the final JVM overload names.
    val reserved = exportMethods.values.flatMapTo(mutableSetOf()) { listOf(it, it.groupedMethod()) }
    var worker = 0
    fun libraryWorker(): JvmStaticMethod {
        var candidate: JvmStaticMethod
        do {
            candidate = JvmStaticMethod(method.className, "w${worker++}")
        } while (candidate in reserved)
        return candidate
    }
    var effectsSeen = 0
    var pureSeen = 0
    val methods = functions.mapIndexed { index, function ->
        if (exportMethods.isNotEmpty() || roots.isEmpty()) {
            val imported = when (function.convention) {
                MirCallConvention.EFFECTFUL -> effects[function.name]
                MirCallConvention.ORDINARY -> ordinaryImports[index]
            }
            return@mapIndexed exportMethods[index] ?: imported?.method ?: libraryWorker()
        }
        when (function.convention) {
            MirCallConvention.EFFECTFUL -> {
                val local = localMethodFor(effectsSeen++)
                effects[function.name]?.method ?: local
            }
            MirCallConvention.ORDINARY -> if (mixed) {
                val ordinal = pureSeen++
                val prefix = "${method.methodName}_lym_pure"
                val name = if (ordinal == 0) prefix else "${prefix}_lym_$ordinal"
                ordinaryImports[index]?.method ?: JvmStaticMethod(method.className, name)
            } else methodFor(index)
        }
    }
    return JvmLinkage(roots, reachable, imports, methods, superExports)
}
