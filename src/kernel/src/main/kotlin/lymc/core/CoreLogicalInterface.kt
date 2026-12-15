package lymc.core

import java.util.PriorityQueue

/** Core declarations carried by an interface whose publication the consumer has chosen to trust. */
sealed interface CoreInterfaceEntry {
    data class Signature(
        val name: LName,
        val type: LymTerm,
        val universes: List<Int>,
        val theorem: Boolean,
        val axioms: Set<LName>,
    ) : CoreInterfaceEntry

    data class Definition(val declaration: UncheckedDeclaration) : CoreInterfaceEntry
    data class Inductives(val block: UncheckedInductiveBlock) : CoreInterfaceEntry
    data class Regenerate(val name: LName) : CoreInterfaceEntry
}

/** A checked declaration bundle rebuilt by its owning subsystem from a public specification. */
data class CoreInterfaceRegeneration(val name: LName, val provides: Set<LName>, val references: Set<LName>)

class CoreInterfaceProjection internal constructor(val entries: List<CoreInterfaceEntry>, val externalReferences: Set<LName>)

/** Direct requirements of a published entry, without inspecting any unpublished body. */
fun LymEnvironment.interfaceReferences(entry: CoreInterfaceEntry): Set<LName> = when (entry) {
    is CoreInterfaceEntry.Signature -> termDependencies(entry.type, null) + entry.axioms
    is CoreInterfaceEntry.Definition -> termDependencies(entry.declaration.type, entry.declaration.value)
    is CoreInterfaceEntry.Inductives -> buildSet {
        for (member in entry.block.inductives) {
            addAll(termDependencies(member.type, null))
            for (constructor in member.constructors) addAll(termDependencies(constructor.type, null))
            val family = checkNotNull(lookupInductive(member.name))
            family.nestedRecursor?.let { addAll(it.traversalRecursors) }
        }
    }
    is CoreInterfaceEntry.Regenerate -> error("regenerated declarations require their layout dependencies")
}

/** Checked executable equations bound to the opaque declarations they implement. */
sealed class CheckedCoreImplementation {
    internal abstract val declarations: Map<LName, LDeclaration>
    abstract val externalReferences: Set<LName>
    fun implements(name: LName): Boolean = declarations[name]?.kind == LDeclarationKind.CHECKED_DEFINITION

    internal class Published(
        val delta: CheckedEnvironmentDelta, val signatures: Map<LName, LDeclaration>,
    ) : CheckedCoreImplementation() {
        override val declarations get() = delta.declarations
        override val externalReferences get() = delta.referencedNames.toSet()
    }

    internal class Source(
        override val declarations: Map<LName, LDeclaration>, override val externalReferences: Set<LName>,
    ) : CheckedCoreImplementation()
}

/** Source dependencies already inhabit the installation. Keep their exact checked
 * declarations, without exporting more equations or reopening any imported body. */
fun LymKernel.sourceCoreImplementation(root: LName, owns: (LName) -> Boolean): CheckedCoreImplementation {
    val definitions = linkedMapOf<LName, LDeclaration>()
    val external = linkedSetOf<LName>()
    val pending = ArrayDeque(listOf(root))
    val seen = hashSetOf<LName>()
    while (pending.isNotEmpty()) {
        val name = pending.removeLast()
        if (!seen.add(name)) continue
        if (!owns(name)) {
            external.add(name)
            continue
        }
        val declaration = environment.lookup(name) ?: throw CoreKernelException("unknown implementation member '$name'")
        if (declaration.kind != LDeclarationKind.CHECKED_DEFINITION ||
            declaration.transparency != CoreTransparency.TRANSPARENT) continue
        definitions[name] = declaration
        pending.addAll(termDependencies(declaration.type, declaration.value))
    }
    if (root !in definitions) throw CoreKernelException("'$root' has no checked source implementation")
    return CheckedCoreImplementation.Source(java.util.Map.copyOf(definitions), java.util.Set.copyOf(external))
}

/** Project only the typed support needed by the requested declarations and approved equations. */
fun LymKernel.projectCoreInterface(
    ownedNames: Set<LName>, roots: Set<LName>, equations: Set<LName>,
    regenerations: List<CoreInterfaceRegeneration> = emptyList(),
): CoreInterfaceProjection {
    if (!ownedNames.containsAll(roots) || ownedNames.any { environment.lookup(it) == null } ||
        !selectedInterfaceEquations(ownedNames).containsAll(equations)) {
        throw CoreKernelException("Core interface roots and equations must belong to the checked publication")
    }
    return projectCore(ownedNames, roots, equations, regenerations)
}

/** Retain checked computations and inductive blocks for a separate execution
 * scope. This projection does not add equations to the logical publication. */
fun LymKernel.projectCoreImplementation(
    ownedNames: Set<LName>, roots: Set<LName>, regenerations: List<CoreInterfaceRegeneration> = emptyList(),
): CoreInterfaceProjection {
    if (roots.isEmpty() || !ownedNames.containsAll(roots) || ownedNames.any { environment.lookup(it) == null }) {
        throw CoreKernelException("Core implementation roots must belong to the checked implementation")
    }
    val equations = ownedNames.filterTo(linkedSetOf()) { name ->
        environment.lookup(name)?.let {
            it.kind == LDeclarationKind.CHECKED_DEFINITION && it.transparency == CoreTransparency.TRANSPARENT
        } == true
    }
    for (root in roots) if (root !in equations && environment.lookup(root)?.origin != LDeclarationOrigin.KERNEL_GENERATED) {
        throw CoreKernelException("'$root' has no checked executable equation or inductive declaration")
    }
    return projectCore(ownedNames, roots, equations, regenerations)
}

private fun LymKernel.projectCore(
    ownedNames: Set<LName>, roots: Set<LName>, equations: Set<LName>, regenerations: List<CoreInterfaceRegeneration>,
): CoreInterfaceProjection {
    val owner = mutableMapOf<LName, LName>()
    for (regeneration in regenerations) {
        if (regeneration.name !in regeneration.provides || regeneration.provides.any { it !in ownedNames || it in owner }) {
            throw CoreKernelException("invalid regenerated Core interface bundle '${regeneration.name}'")
        }
        regeneration.provides.forEach { owner[it] = regeneration.name }
    }
    val serialized = ownedNames - owner.keys
    val support = regenerations.flatMapTo(mutableSetOf()) { it.references }.intersect(serialized)
    val delta = CheckedEnvironmentDelta.capture(environment, serialized)
    val projected = delta?.interfaceProjector(environment)?.project((roots - owner.keys) + support, equations - owner.keys)
        ?: throw CoreKernelException("cannot project this checked Core interface")

    data class Item(val entry: CoreInterfaceEntry, val references: Set<LName>)
    val items = mutableMapOf<LName, Item>()
    for (regeneration in regenerations) items[regeneration.name] = Item(CoreInterfaceEntry.Regenerate(regeneration.name), regeneration.references)
    for (family in projected.inductives.values) {
        val group = family.recursor.blockInductiveNames
        val first = group.first()
        family.generatedMembers().forEach { owner[it] = first }
        if (family.name == first) {
            val block = UncheckedInductiveBlock(group.map { member -> projected.inductives.getValue(member).interfaceRecipe() })
            val entry = CoreInterfaceEntry.Inductives(block)
            items[first] = Item(entry, environment.interfaceReferences(entry))
        }
    }
    for ((name, declaration) in projected.declarations) {
        if (name in owner) continue
        val entry = when (declaration.kind) {
            LDeclarationKind.IMPORTED_DEFINITION, LDeclarationKind.IMPORTED_THEOREM ->
                CoreInterfaceEntry.Signature(name, declaration.type, declaration.universeParameters,
                    declaration.kind.theorem, declaration.proofDependencies)
            LDeclarationKind.CHECKED_DEFINITION, LDeclarationKind.TRUSTED_AXIOM ->
                CoreInterfaceEntry.Definition(UncheckedDeclaration(name, declaration.type, declaration.value,
                    declaration.transparency, declaration.trusted, declaration.universeParameters))
            else -> throw CoreKernelException("unsupported Core interface declaration '$name'")
        }
        owner[name] = name
        items[name] = Item(entry, environment.interfaceReferences(entry))
    }

    val incoming = mutableMapOf<LName, Int>()
    val dependents = mutableMapOf<LName, MutableList<LName>>()
    val ready = PriorityQueue<LName>()
    val external = linkedSetOf<LName>()
    for ((name, item) in items) {
        val dependencies = linkedSetOf<LName>()
        for (reference in item.references) {
            val provider = owner[reference]
            if (provider == null) external.add(reference)
            else if (provider != name) dependencies.add(provider)
        }
        incoming[name] = dependencies.size
        if (dependencies.isEmpty()) ready.add(name)
        for (dependency in dependencies) dependents.getOrPut(dependency, ::mutableListOf).add(name)
    }
    val entries = buildList {
        while (ready.isNotEmpty()) {
            val name = ready.remove()
            add(items.getValue(name).entry)
            for (dependent in dependents[name].orEmpty()) {
                val count = incoming.getValue(dependent) - 1
                incoming[dependent] = count
                if (count == 0) ready.add(dependent)
            }
        }
        if (size != items.size) throw CoreKernelException("cyclic Core interface dependencies")
    }
    return CoreInterfaceProjection(entries, java.util.Set.copyOf(external))
}

/** Source types only. Rechecking this input regenerates all elimination and projection rules. */
fun LInductiveClass.interfaceRecipe(): UncheckedInductive {
    val members = constructors.map { UncheckedConstructor(it.name, it.type) }
    return if (this is LRecordClass) UncheckedRecordClass(name, type, members, fieldNames, universeParameters, parameterCount)
    else UncheckedInductive(name, type, members, universeParameters, parameterCount)
}
