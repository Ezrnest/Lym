package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.CoreTransparency
import lymc.core.DeclarationShape
import lymc.core.LDeclarationKind
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymEnvironment
import lymc.core.LymTerm
import lymc.core.sameStructure
import lymc.core.termDependencies
import lymc.sir.NominalClassRecipe

internal fun linkedEntryOwner(symbol: LName): LName? =
    if (symbol.value.endsWith(".\$linkedEntry")) LName(symbol.value.substringBeforeLast('.')) else null

/** Evidence for the actual program referenced by a theorem. Never add the replayed worker to the client scope. */
class VerifiedWorkerEvidence internal constructor(
    val signature: PublishedEffectSignature,
    val declaredLayouts: List<PublishedNominalClass>,
    val dependencies: VerifiedTheoremEvidence,
    val implementation: List<WorkerDeclaration>,
)

class WorkerMember internal constructor(val owner: LName, val exported: Boolean)

/** Constructor order, visibility and erasure are observable even when the worker only
 * builds one case. Obtain the telescope from the checked family, never from a match site. */
class WorkerFamily internal constructor(
    val family: LInductiveClass, exports: Set<LName>, ghosts: Map<LName, Set<Int>>, parameters: Map<LName, Int>,
) {
    val members = buildList {
        add(family.name)
        family.constructors.mapTo(this) { it.name }
        if (family is LRecordClass) addAll(family.projectionNames)
        add(family.recursor.recursorName)
        family.nestedRecursor?.let { add(it.recursorName) }
    }
    val publicNames = members.filterTo(hashSetOf()) { it in exports }
    val ghostParameters = family.constructors.mapNotNull { case -> ghosts[case.name]?.let { case.name to it } }.toMap()
    val constructorParameters = family.constructors.mapNotNull { case -> parameters[case.name]?.let { case.name to it } }.toMap()

    fun matchesPublication(pinned: WorkerFamily?): Boolean {
        if (pinned == null) return publicNames.isEmpty()
        val original = pinned.family
        return publicNames == pinned.publicNames && members == pinned.members &&
            family.recursor.blockInductiveNames == original.recursor.blockInductiveNames &&
            family.parameterCount == original.parameterCount && family.universeParameters == original.universeParameters &&
            family.type.sameStructure(original.type) && family.constructors.size == original.constructors.size &&
            family.constructors.indices.all { i -> family.constructors[i].type.sameStructure(original.constructors[i].type) } &&
            ghostParameters.filterKeys { it in publicNames } == pinned.ghostParameters &&
            constructorParameters.filterKeys { it in publicNames } == pinned.constructorParameters
    }
}

class WorkerDeclaration internal constructor(
    val name: LName, val universes: List<Int>, val type: LymTerm, val value: LymTerm?, val transparency: CoreTransparency,
    val sourceLayout: NominalClassRecipe?, val member: WorkerMember?, val family: WorkerFamily?,
    /** Ordered registration, recorded once on the first member of each checked group. */
    val recursiveGroup: List<LName>?,
)

/** A generated descriptor or getter can be used without naming the class. Follow the
 * same layout edges for selection and for the dependency paths reported after replay. */
internal class WorkerTypes(
    private val environment: LymEnvironment, classes: Collection<CheckedNominalClass>, private val exports: Set<LName>,
    private val ghosts: Map<LName, Set<Int>>, private val parameters: Map<LName, Int>,
    private val owns: (LName) -> Boolean,
) {
    private val owners = buildMap {
        for (layout in classes) for (symbol in layout.generatedNames) put(symbol, layout)
    }

    fun sourceRecipe(name: LName, memberOwners: Set<LName>): NominalClassRecipe? =
        owners[name]?.takeIf { it.name == name && (name !in exports || name in memberOwners) }?.sourceRecipe

    fun family(name: LName): WorkerFamily? = if (name in owners) null else
        environment.lookupInductive(name)?.let { WorkerFamily(it, exports, ghosts, parameters) }

    fun references(symbol: LName): Set<LName> {
        val layout = owners[symbol]
        if (layout == null) {
            val family = environment.lookupInductive(symbol) ?: return emptySet()
            if (!owns(symbol)) return emptySet()
            return buildSet {
                val block = family.recursor.blockInductiveNames
                if (symbol == block.first()) addAll(block) else add(block.first())
                family.constructors.mapTo(this) { it.name }
            }
        }
        if (symbol != layout.name) return setOf(layout.name)
        // Even unused fields must be well typed when the layout is regenerated.
        return buildSet {
            fun requireTerm(term: LymTerm) { addAll(termDependencies(term, null)) }
            if (symbol in exports) layout.publicLayout().declaredTypes.forEach(::requireTerm)
            else {
                val recipe = checkNotNull(layout.sourceRecipe)
                recipe.typeParameters.forEach { requireTerm(it.type) }
                recipe.parameters.forEach { requireTerm(it.type) }
                recipe.referenceProtocol?.members?.forEach { requireTerm(it.type) }
                recipe.parent?.let {
                    requireTerm(it.type)
                    it.arguments.forEach(::requireTerm)
                }
            }
        }
    }
}

/** Commit to the installed computation and its local implementation closure, not to the result type
 * or to a source file. The signed interface separately pins all external providers and the public layout. */
internal fun LymEnvironment.workerDeclarations(
    entry: DeclarationShape, workers: Set<LName>, certificates: Map<LName, LymTerm>,
    types: WorkerTypes, programs: Map<LName, ProgramBinding>, effects: Map<LName, EffectCallBinding>,
    exports: Set<LName>, imported: (LName) -> Boolean,
): List<WorkerDeclaration> {
    val pending = ArrayDeque(workers.sorted())
    val local = sortedMapOf<LName, DeclarationShape>()
    val members = mutableMapOf<LName, WorkerMember>()
    local[entry.name] = entry
    pending.addAll(termDependencies(entry.type, entry.value))
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        if (name in local || imported(name)) continue
        val declaration = lookup(name) ?: throw CoreKernelException("missing worker dependency '$name'")
        local[name] = declaration
        val program = programs[name]
        (program?.nominalOwner ?: effects[name]?.nominalOwner)?.let { owner ->
            members[name] = WorkerMember(owner, name in exports)
            pending.add(owner)
        }
        pending.addAll(types.references(name))
        program?.postcondition?.let(pending::add)
        if (declaration.kind == LDeclarationKind.CHECKED_THEOREM) pending.addAll(declaration.proofDependencies)
        else pending.addAll(termDependencies(declaration.type, declaration.value))
    }
    val memberOwners = members.values.mapTo(hashSetOf()) { it.owner }
    return local.map { (name, declaration) ->
        val group = (effects[name] as? CheckedEffectProgram)?.recursiveGroup?.members
        WorkerDeclaration(name, declaration.universeParameters, declaration.type, declaration.value ?: certificates[name],
            declaration.transparency, types.sourceRecipe(name, memberOwners), members[name], types.family(name),
            group?.takeIf { it.first() == name })
    }
}
