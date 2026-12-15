package lymc.installation

import lymc.core.CoreKernelException
import lymc.core.CoreTransparency
import lymc.core.DeclarationShape
import lymc.core.LDeclaration
import lymc.core.LDeclarationKind
import lymc.core.LInductiveClass
import lymc.core.LName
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
    internal val publisher: CheckedModule,
    internal val deployment: Set<CheckedModule>,
)

/** A registered group includes all its peers. An imported call is a boundary: its
 * own (separately verified) implementation supplies the rest of that deployment. */
internal fun deploymentClosure(
    entry: EffectCallBinding, find: (LName) -> EffectCallBinding?,
): Set<EffectCallBinding> = buildSet {
    val pending = ArrayDeque(listOf(entry))
    val groups = hashSetOf<CheckedEffectGroup>()
    while (pending.isNotEmpty()) {
        val program = pending.removeFirst()
        if (!add(program) || program !is CheckedEffectProgram) continue
        val batch = program.recursiveGroup?.takeIf(groups::add)?.members.orEmpty()
        for (target in program.executionTargets + batch + program.virtualNormalTargets) {
            find(target)?.let(pending::addLast)
        }
    }
}

/** Recovered only from the rechecked execution graph. In particular a code reference
 * in a static proof is a logical dependency, not an instruction to install a code row. */
internal class WorkerLinks(
    programs: Map<LName, EffectCallBinding>, closure: Set<LName>, imports: List<CheckedModule>,
    resolve: (LName) -> VerifiedWorkerEvidence,
) {
    val modules = linkedSetOf<CheckedModule>()
    val entries = linkedMapOf<LName, Set<LName>>()

    init {
        for (caller in closure) {
            val program = programs.getValue(caller) as CheckedEffectProgram
            val edges = (program.executionTargets + program.virtualNormalTargets).filterNot(closure::contains)
            if (edges.isEmpty()) continue
            entries[caller] = edges.mapTo(linkedSetOf()) { target ->
                val owner = imports.singleOrNull { target in it.exports && it.effectInterfaceOf(target) != null }
                    ?: throw CoreKernelException("no unique provider of '$target' called by '$caller'")
                val supplied = resolve(target)
                if (supplied.signature.name != target || supplied.publisher !== owner) {
                    throw CoreKernelException("wrong deployment for '$target' called by '$caller'")
                }
                modules.addAll(supplied.deployment)
                target.child("\$linkedEntry")
            }
        }
    }
}

/** Classified at the boundary of the untrusted submission. The installed declaration
 * kind and the actual reachable set are checked separately before any proof counts. */
class WorkerSelection(
    val regenerate: Set<LName>, val declaredLayouts: Set<LName>, val families: Set<LName>,
    val staticParameters: Map<LName, Int>, val definitions: Set<LName>, val theorems: Set<LName>,
    /** Obtained from the publication, never from a submitted worker. */
    val publishedTogether: Set<String>,
)

/** Constructor order, visibility and erasure are observable even when the worker only
 * builds one case. Obtain the telescope from the checked family, never from a match site. */
class WorkerFamily internal constructor(
    val family: LInductiveClass, exports: Set<LName>, ghosts: Map<LName, Set<Int>>, parameters: Map<LName, Int>,
) {
    val members = family.generatedMembers()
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
    val role: Role, val exported: Boolean, val sourceLayout: NominalClassRecipe?, val memberOwner: LName?, val family: WorkerFamily?,
    /** Ordered registration, recorded once on the first member of each checked group. */
    val recursiveGroup: List<LName>?,
) {
    enum class Role { ENTRY, PROGRAM, EFFECT, THEOREM, DEFINITION, AXIOM, GENERATED }
}

/** A generated descriptor or getter can be used without naming the class. Follow the
 * same layout edges for selection and for the dependency paths reported after replay. */
internal class WorkerTypes(
    private val environment: LymEnvironment, classes: Collection<CheckedNominalClass>, private val exports: Set<LName>,
    private val ghosts: Map<LName, Set<Int>>, private val parameters: Map<LName, Int>,
    private val owns: (LName) -> Boolean, private val selector: (LName) -> LName,
) {
    private val owners = buildMap {
        for (layout in classes) for (symbol in layout.generatedNames) put(symbol, layout)
    }

    // Publishing a subclass seals the equations that initialize its parent.
    // A worker must reproduce those equations from the original arguments.
    private fun CheckedNominalClass.needsRecipe() = name !in exports || parentInitializers.isNotEmpty()

    fun sourceRecipe(name: LName, memberOwners: Set<LName>): NominalClassRecipe? =
        owners[name]?.takeIf { it.name == name && (it.needsRecipe() || name in memberOwners) }?.sourceRecipe

    fun family(name: LName): WorkerFamily? = if (name in owners) null else
        environment.lookupInductive(name)?.let { WorkerFamily(it, exports, ghosts, parameters) }

    /** A constructor telescope can use local aliases and computations, which
     * in turn may require other inductive families. Exclude nominal layouts. */
    fun implementationNames(): Set<LName> = buildSet {
        for (inductive in environment.allInductives()) {
            if (owns(inductive.name)) family(inductive.name)?.let { addAll(it.members) }
        }
        for (declaration in environment.allDeclarations()) {
            if (declaration.kind == LDeclarationKind.CHECKED_DEFINITION && declaration.name !in owners &&
                owns(declaration.name)) add(declaration.name)
        }
    }

    fun references(symbol: LName, declaredLayout: Boolean): Set<LName> {
        val layout = owners[symbol]
        if (layout == null) return environment.inductiveEvidenceReferences(symbol)
        if (symbol != layout.name) return setOf(layout.name)
        // Even unused fields must be well typed when the layout is regenerated.
        return buildSet {
            fun requireTerm(term: LymTerm) { addAll(termDependencies(term, null)) }
            val observations = if (!layout.needsRecipe() && !declaredLayout) {
                val published = layout.publicLayout()
                published.declaredTypes.forEach(::requireTerm)
                published.observations
            } else {
                val recipe = layout.sourceRecipe
                    ?: throw CoreKernelException("worker layout '$symbol' needs its parent initializer")
                recipe.typeParameters.forEach { requireTerm(it.type) }
                recipe.parameters.forEach { requireTerm(it.type) }
                recipe.referenceProtocol?.members?.forEach { requireTerm(it.type) }
                recipe.parent?.let {
                    requireTerm(it.type)
                    it.arguments.forEach(::requireTerm)
                }
                for (property in recipe.observations) {
                    requireTerm(property.type)
                    requireTerm(property.body)
                }
                recipe.observations
            }
            for (property in observations) for (snapshot in property.snapshots) {
                snapshot.projections.mapTo(this, selector)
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
    val members = mutableMapOf<LName, LName>()
    val memberOwners = hashSetOf<LName>()
    local[entry.name] = entry
    pending.addAll(termDependencies(entry.type, entry.value))
    while (pending.isNotEmpty()) {
        val name = pending.removeFirst()
        if (name in local || imported(name)) continue
        val declaration = lookup(name) ?: throw CoreKernelException("missing worker dependency '$name'")
        local[name] = declaration
        val program = programs[name]
        (program?.nominalOwner ?: effects[name]?.nominalOwner)?.let { owner ->
            members[name] = owner
            // A method can be reached after the public layout. Its recipe also
            // checks private logical properties, even if the body never reads them.
            if (memberOwners.add(owner)) {
                if (owner in local) pending.addAll(types.references(owner, declaredLayout = true))
                else pending.add(owner)
            }
        }
        pending.addAll(types.references(name, name in memberOwners))
        program?.postcondition?.let(pending::add)
        if (declaration.kind == LDeclarationKind.CHECKED_THEOREM) pending.addAll(declaration.proofDependencies)
        else pending.addAll(termDependencies(declaration.type, declaration.value))
    }
    return local.map { (name, declaration) ->
        val group = (effects[name] as? CheckedEffectProgram)?.recursiveGroup?.members
        val role = when {
            name == entry.name -> WorkerDeclaration.Role.ENTRY
            name in programs -> WorkerDeclaration.Role.PROGRAM
            name in effects -> WorkerDeclaration.Role.EFFECT
            else -> when ((declaration as LDeclaration).kind) {
                LDeclarationKind.CHECKED_THEOREM -> WorkerDeclaration.Role.THEOREM
                LDeclarationKind.CHECKED_DEFINITION -> WorkerDeclaration.Role.DEFINITION
                LDeclarationKind.KERNEL_DECLARATION -> WorkerDeclaration.Role.GENERATED
                LDeclarationKind.TRUSTED_AXIOM -> WorkerDeclaration.Role.AXIOM
                else -> throw CoreKernelException("unchecked local worker declaration '$name'")
            }
        }
        WorkerDeclaration(name, declaration.universeParameters, declaration.type, declaration.value ?: certificates[name],
            declaration.transparency, role, name in exports, types.sourceRecipe(name, memberOwners), members[name], types.family(name),
            group?.takeIf { it.first() == name })
    }
}

/** Match the local theorem or equation to its actual publication. A hidden implementation
 * may be new to the verifier, but it may not override a published signature or equation. */
internal fun LymEnvironment.checkWorkerLogic(selection: WorkerSelection, implementation: List<WorkerDeclaration>) {
    if (selection.theorems.isEmpty() && selection.definitions.isEmpty()) return
    val byName = implementation.associateBy { it.name }
    for (name in selection.theorems + selection.definitions) {
        val checked = byName[name] ?: throw CoreKernelException("unrelated worker logic '$name'")
        val theorem = name in selection.theorems
        val expected = if (theorem) WorkerDeclaration.Role.THEOREM else WorkerDeclaration.Role.DEFINITION
        if (checked.role != expected || checked.value == null) throw CoreKernelException("invalid worker logic '$name'")
        val signature = lookup(name)
        if (signature == null && !checked.exported) continue
        val roleMatches = if (theorem) signature?.kind == LDeclarationKind.IMPORTED_THEOREM
            else signature?.kind == LDeclarationKind.IMPORTED_DEFINITION || signature?.kind == LDeclarationKind.CHECKED_DEFINITION
        if (signature == null || !roleMatches || checked.universes != signature.universeParameters ||
            !checked.type.sameStructure(signature.type) || signature.value?.sameStructure(checked.value) == false) {
            throw CoreKernelException("worker logic '$name' differs from the publication")
        }
    }
}
