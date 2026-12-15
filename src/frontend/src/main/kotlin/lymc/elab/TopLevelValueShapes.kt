package lymc.elab

import lymc.core.LName
import lymc.frontend.SourceShape
import lymc.frontend.ast.Program
import lymc.frontend.ast.TopValDecl
import lymc.frontend.ast.Visibility
import lymc.frontend.substitute

internal fun lexicalBindings(
    program: Program, symbols: List<LogicSymbol>, importedNames: Map<String, List<LogicNameBinding>>,
    packageNames: Map<String, List<LogicNameBinding>>,
): Map<String, List<List<LogicNameBinding>>> = buildMap {
    val layers = listOf(importedNames,
        bindLogicNames(program.packageName, symbols.filter { it.visibility != Visibility.PRIVATE }), packageNames,
        bindLogicNames(program.packageName, symbols.filter { it.visibility == Visibility.PRIVATE }))
    for (layer in layers) for ((spelling, candidates) in layer) {
        // An entire bucket of provisional members can disappear when its families are checked.
        val shadowed = if (candidates.isNotEmpty() && candidates.all { it.checkedFamilyMemberOf != null }) get(spelling).orEmpty()
        else emptyList()
        put(spelling, if (shadowed.isEmpty()) listOf(candidates) else listOf(candidates) + shadowed)
    }
}

internal fun standaloneSymbols(
    program: Program, imported: Map<String, List<LogicNameBinding>>, shared: Map<String, List<LogicNameBinding>>,
): List<List<LogicSymbol>> {
    val declared = logicSymbolsByDeclaration(listOf(program))
    val values = inferValueShapes(declared, mapOf(program to imported), shared)
    return declared.getValue(program).withValueShapes(values)
}

fun List<List<LogicSymbol>>.withValueShapes(values: Map<LName, DeclarationShape.Value>): List<List<LogicSymbol>> =
    if (values.isEmpty()) this else map { slot ->
        val symbol = slot.singleOrNull()
        val shape = symbol?.let { values[it.name] }
        if (shape == null) slot else listOf(symbol.copy(sourceShape = shape))
    }

private class PendingValue(val name: LName) : RuntimeException(null, null, false, false)

/** Resolve grouping after imports and before replay, in the defining file's scope.
 * The kernel type cannot distinguish a pair of curried arguments from one binary group. */
fun inferValueShapes(
    declarations: Map<Program, List<List<LogicSymbol>>>, imports: Map<Program, Map<String, List<LogicNameBinding>>>,
    shared: Map<String, List<LogicNameBinding>>? = null,
): Map<LName, DeclarationShape.Value> {
    val pending = mutableMapOf<LName, Pair<Program, TopValDecl>>()
    for ((file, slots) in declarations) for ((index, declaration) in file.declarations.withIndex()) {
        if (declaration is TopValDecl && declaration.type == null) {
            pending[slots[index].single().name] = file to declaration
        }
    }
    if (pending.isEmpty()) return emptyMap()
    val packages = declarations.keys.groupBy { it.packageName }
    val packageBindings = mutableMapOf<String?, Map<String, List<LogicNameBinding>>>()
    val groupings = mutableMapOf<Program, FunctionGrouping>()
    val resolved = mutableMapOf<LName, DeclarationShape.Value>()
    val active = mutableSetOf<LName>()
    fun grouping(file: Program) = groupings.getOrPut(file) {
        val names = shared ?: packageBindings.getOrPut(file.packageName) {
            bindLogicNames(file.packageName, packages.getValue(file.packageName).flatMap {
                declarations.getValue(it).flatten().filter { symbol -> symbol.visibility != Visibility.PRIVATE }
            })
        }
        FunctionGrouping(lexicalBindings(file, declarations.getValue(file).flatten(), imports.getValue(file), names)) { name ->
            // Leave recursive names to the ordinary cyclic declaration diagnostic.
            if (name in pending && name !in active) throw PendingValue(name)
            resolved[name]?.type
        }
    }
    // A chain of forward references should not consume the host call stack.
    val work = ArrayDeque<LName>()
    val root = LogicScope()
    for (first in pending.keys.toList()) {
        if (first !in pending) continue
        work.addLast(first)
        while (work.isNotEmpty()) {
            val name = work.last()
            active.add(name)
            val (file, value) = pending.getValue(name)
            try {
                val shape = grouping(file).shape(value.value, root).substitute(emptyList())
                if (shape != null) resolved[name] = DeclarationShape.Value(shape)
                active.remove(name)
                pending.remove(name)
                work.removeLast()
            } catch (dependency: PendingValue) {
                work.addLast(dependency.name)
            }
        }
    }
    return resolved
}
