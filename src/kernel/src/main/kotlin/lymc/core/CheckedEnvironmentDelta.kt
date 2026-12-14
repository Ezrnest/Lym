package lymc.core

import java.util.IdentityHashMap
import kotlinx.collections.immutable.toPersistentMap

/** A checked module's additions and the external declarations its core terms require. */
internal class CheckedEnvironmentDelta private constructor(
    private val additions: LymEnvironment,
    private val requirements: Map<LName, LDeclaration>,
    private val layoutSupport: Map<LName, LDeclaration>,
    val termNodes: Long,
    private val requiredQuotient: CoreQuotientPrimitives?,
    private val naturalNumbers: CoreNatPrimitives?,
    private val integers: CoreIntPrimitives?,
    private val needsText: Boolean,
    private val neededScalars: Map<CoreScalarType, CoreScalarPrimitives>,
    private val introducedScalars: Map<CoreScalarType, CoreScalarPrimitives>,
    private val introducedTextLayout: CoreTextPrimitives?,
    val nativeOperations: Map<LName, CoreNativeRule>,
) {
    /** Lexical checks apply to names actually referenced by terms, proofs and elimination metadata.
     * Literal layouts additionally pin implementation details which were not named by the author. */
    internal val referencedNames: Set<LName> get() = requirements.keys
    val declarations: Map<LName, LDeclaration> get() = additions.declarationsByName
    val inductives: Map<LName, LInductiveClass> get() = additions.inductivesByName
    val quotientPrimitives: CoreQuotientPrimitives? get() = additions.quotientPrimitives
    val quotientFamily: LName? get() = quotientPrimitives?.type?.name
    val textRoles: CoreTextLayoutRoles? get() = introducedTextLayout?.roles
    val scalarTypes: Set<CoreScalarType> get() = introducedScalars.keys

    fun installIn(target: LymEnvironment, prefix: Set<LName>? = null): LymEnvironment? {
        if (requirements.any { (name, declaration) -> target.lookup(name) !== declaration }) return null
        if (layoutSupport.any { (name, declaration) -> target.lookup(name) !== declaration }) return null
        if (requiredQuotient != null && target.quotientPrimitives?.sameRegistration(requiredQuotient) != true) return null
        if (quotientFamily != null && target.quotientPrimitives != null) return null
        if (naturalNumbers != null && target.natPrimitives?.sameRegistration(naturalNumbers) != true) return null
        if (integers != null && target.intPrimitives?.sameRegistration(integers) != true) return null
        var requiresTextLayout = needsText
        if (neededScalars.any { (kind, layout) -> target.scalars.byType[kind]?.sameRegistration(layout) != true }) return null
        val layouts = introducedScalars.values.filter { prefix == null || it.type.name in prefix }
        val installed = if (prefix == null) additions else {
            val declarations = prefix.associateWith { additions.lookup(it) ?: return null }
            if (declarations.values.any { declaration ->
                    declaration.proofDependencies.any { it in additions.declarationsByName && it !in prefix }
                }) return null
            val families = prefix.mapNotNull { name -> additions.lookupInductive(name)?.let { name to it } }.toMap()
            val quotient = additions.quotientPrimitives?.takeIf { bundle -> bundle.declarations.any { it.name in prefix } }
            if (quotient != null && quotient.declarations.any { it.name !in prefix }) return null
            requiresTextLayout = false
            if (visitConstants(declarationRoots(declarations.values), acceptLiteral = {
                    if (it is CoreLiteral.TextValue) requiresTextLayout = true
                    it !is CoreLiteral.ScalarValue || it.scalarType in neededScalars || layouts.any { layout -> layout.kind == it.scalarType }
                }) { it !in additions.declarationsByName || it in prefix } == null) return null
            LymEnvironment(declarations.toPersistentMap(), families.toPersistentMap(), quotient)
        }
        if (installed.declarationsByName.keys.any { target.lookup(it) != null }) return null
        val withScalars = target.importFrom(installed).installScalarPrimitives(layouts) ?: return null
        val environment = withScalars.let { next ->
            val introduced = introducedTextLayout
            if (introduced == null || (prefix != null && introduced.type.name !in prefix)) next
            else next.installTextPrimitives(introduced) ?: return null
        }
        if (requiresTextLayout && environment.textPrimitives == null) return null
        val selected = if (prefix == null) nativeOperations else nativeOperations.filterValues { it.installedIn(environment.declarationsByName) }
        return environment.installNativeOperations(selected)
    }

    /** Share immutable dependency summaries across the projections of one checked producer. */
    fun interfaceProjector(environment: LymEnvironment): InterfaceProjector = InterfaceProjector(environment)

    internal inner class InterfaceProjector(private val environment: LymEnvironment) {
        private val available by lazy(LazyThreadSafetyMode.NONE) {
            declarations.all { (name, declaration) -> environment.lookup(name) === declaration } &&
                quotientFamily == null && textRoles == null && scalarTypes.isEmpty() && nativeOperations.isEmpty()
        }
        private val familyMembers by lazy(LazyThreadSafetyMode.NONE) {
            buildMap {
                for (family in inductives.values) {
                    put(family.name, family)
                    family.recursors.forEach { put(it.recursorName, family) }
                    for (constructor in family.constructors) put(constructor.name, family)
                    if (family is LRecordClass) for (projection in family.projectionNames) put(projection, family)
                }
            }
        }
        private val hasAxioms by lazy(LazyThreadSafetyMode.NONE) { environment.allDeclarations().any { it.trusted } }
        private val typeReferences = IdentityHashMap<LymTerm, Set<LName>>()
        private val bodyReferences = IdentityHashMap<LDeclaration, Set<LName>>()
        private val axiomReferences = IdentityHashMap<LDeclaration, Set<LName>>()

        private fun referenceNames(term: LymTerm): Set<LName> =
            typeReferences.getOrPut(term) { termDependencies(term, null) }

        fun typeReferenceNames(declaration: LDeclaration): Set<LName> = referenceNames(declaration.type)

        fun referenceNames(declaration: LDeclaration): Set<LName> =
            if (declaration.value == null) referenceNames(declaration.type)
            else bodyReferences.getOrPut(declaration) { termDependencies(declaration.type, declaration.value) }

        private fun axioms(declaration: LDeclaration): Set<LName> {
            if (!hasAxioms) return emptySet()
            return axiomReferences.getOrPut(declaration) {
                environment.trustedAxiomsOf(listOf(declaration.name), ::referenceNames)
            }
        }

        fun project(exports: Set<LName>, transparent: Set<LName>): CheckedEnvironmentDelta? {
            // Primitive registrations belong exclusively to the compiler's checked boot library.
            if (!available || !declarations.keys.containsAll(exports) || transparent.any { declarations[it]?.value == null }) return null
            val visible = mutableMapOf<LName, LDeclaration>()
            val families = mutableMapOf<LName, LInductiveClass>()
            val metadata = mutableListOf<LymTerm>()
            val pending = ArrayDeque(exports)
            while (pending.isNotEmpty()) {
                val name = pending.removeLast()
                if (name in visible) continue
                val original = declarations[name] ?: continue // An external requirement of this module.
                val declaration = when {
                    original.kind.theorem || original.kind == LDeclarationKind.CHECKED_DEFINITION && name !in transparent -> {
                        val kind = if (original.kind.theorem) LDeclarationKind.IMPORTED_THEOREM else LDeclarationKind.IMPORTED_DEFINITION
                        original.copy(value = null, transparency = CoreTransparency.OPAQUE, kind = kind,
                            proofDependencies = java.util.Set.copyOf(axioms(original)))
                    }
                    else -> original
                }
                visible[name] = declaration
                pending.addAll(referenceNames(declaration))
                pending.addAll(declaration.proofDependencies)
                val family = familyMembers[name] ?: continue
                if (families.putIfAbsent(family.name, family) != null) continue
                pending.addAll(family.recursor.blockInductiveNames)
                pending.addAll(family.recursors.map { it.recursorName })
                family.constructors.forEach { pending.add(it.name) }
                if (family is LRecordClass) pending.addAll(family.projectionNames)
                for (recursor in family.recursors) for (case in recursor.constructorCases) for (field in case.recursiveFields) {
                    for (term in field.higherOrderBinders.map { it.type } + field.indexTerms) {
                        metadata.add(term)
                        pending.addAll(referenceNames(term))
                    }
                }
            }
            val selected = LymEnvironment(visible.toPersistentMap(), families.toPersistentMap())
            return bind(selected, environment, declarationRoots(visible.values) + metadata.asSequence(), Long.MAX_VALUE,
                null, emptyMap(), emptyMap())
        }
    }

    companion object {
        fun capture(environment: LymEnvironment, introducedNames: Set<LName>, termNodeLimit: Long = Long.MAX_VALUE): CheckedEnvironmentDelta? {
            val declarations = introducedNames.associateWith { checkNotNull(environment.lookup(it)) }
            val inductives = introducedNames.mapNotNull { name -> environment.lookupInductive(name)?.let { name to it } }.toMap()
            val quotient = environment.quotientPrimitives?.takeIf { bundle -> bundle.declarations.any { it.name in introducedNames } }
            if (quotient != null && !quotient.installedIn(declarations)) return null
            val additions = LymEnvironment(declarations.toPersistentMap(), inductives.toPersistentMap(), quotient)
            val introducedText = environment.textPrimitives?.takeIf { it.type.name in inductives }
            val nativeOperations = environment.nativeOperations.filterKeys { it in introducedNames }
            val introducedScalars = environment.scalars.byType.filterValues { it.type.name in inductives }
            return bind(additions, environment, declarationRoots(declarations.values), termNodeLimit,
                introducedText, introducedScalars, nativeOperations)
        }

        private fun bind(
            additions: LymEnvironment, dependencies: LymEnvironment, roots: Sequence<LymTerm>, termNodeLimit: Long,
            introducedText: CoreTextPrimitives?, introducedScalars: Map<CoreScalarType, CoreScalarPrimitives>,
            nativeOperations: Map<LName, CoreNativeRule>,
        ): CheckedEnvironmentDelta? {
            val requirements = linkedMapOf<LName, LDeclaration>()
            var naturalNumbers: CoreNatPrimitives? = null
            var integers: CoreIntPrimitives? = null
            var needsText = false
            val neededScalars = mutableMapOf<CoreScalarType, CoreScalarPrimitives>()
            fun requireDeclaration(name: LName): Boolean {
                if (additions.lookup(name) == null) {
                    val needed = dependencies.lookup(name) ?: return false
                    requirements.putIfAbsent(name, needed)
                }
                return true
            }
            if (additions.allDeclarations().any { declaration ->
                    declaration.proofDependencies.any { !requireDeclaration(it) }
                }) return null
            for (family in additions.allInductives()) {
                val nested = family.nestedRecursor ?: continue
                if (nested.nestedSpines.any { !requireDeclaration(it.head.name.child("rec")) }) return null
            }
            fun acceptLiteral(literal: CoreLiteral): Boolean =
                when (literal) {
                    is CoreLiteral.NatValue -> {
                        naturalNumbers = dependencies.natPrimitives
                        naturalNumbers != null
                    }
                    is CoreLiteral.TextValue -> {
                        needsText = true
                        true
                    }
                    is CoreLiteral.IntValue -> {
                        integers = dependencies.intPrimitives
                        integers != null
                    }
                    is CoreLiteral.ScalarValue -> {
                        val kind = literal.scalarType
                        if (kind in introducedScalars) true else {
                            val layout = dependencies.scalars.byType[kind]
                            layout != null && neededScalars.let { it[kind] = layout; true }
                        }
                    }
                }
            val termNodes = visitConstants(roots, termNodeLimit, ::acceptLiteral, ::requireDeclaration) ?: return null
            if (nativeOperations.values.any { !it.dependencies.keys.all(::requireDeclaration) }) return null
            val layoutSupport = buildMap {
                fun requireLayout(name: LName): Boolean {
                    if (name !in requirements && additions.lookup(name) == null) {
                        put(name, dependencies.lookup(name) ?: return false)
                    }
                    return true
                }
                val activeText = introducedText ?: dependencies.textPrimitives
                if ((needsText || introducedText != null) && activeText?.requiredNames?.all(::requireLayout) != true) {
                    return null
                }
                for (layout in neededScalars.values + introducedScalars.values) {
                    if (!layout.requiredNames.all(::requireLayout)) return null
                }
            }
            val quotient = dependencies.quotientPrimitives?.takeIf { bundle ->
                bundle.declarations.any { it.name in requirements || it.name in layoutSupport }
            }
            return CheckedEnvironmentDelta(additions, requirements, layoutSupport, termNodes, quotient, naturalNumbers, integers, needsText,
                neededScalars, introducedScalars, introducedText, nativeOperations)
        }
    }
}

/** Trust dependencies of a checked declaration, including erased proofs and opaque implementations. */
fun LymEnvironment.trustedAxiomsOf(name: LName): Set<LName> =
    trustedAxiomsOf(listOf(name))

/** Follow shared transitive dependencies once for all roots in this environment. */
fun LymEnvironment.trustedAxiomsOf(names: Collection<LName>): Set<LName> =
    trustedAxiomsOf(names) { termDependencies(it.type, it.value) }

private fun LymEnvironment.trustedAxiomsOf(names: Collection<LName>, references: (LDeclaration) -> Set<LName>): Set<LName> {
    val found = mutableSetOf<LName>()
    val visited = mutableSetOf<LName>()
    val pending = ArrayDeque(names)
    while (pending.isNotEmpty()) {
        val next = pending.removeLast()
        if (!visited.add(next)) continue
        val declaration = checkNotNull(lookup(next))
        if (declaration.trusted) found.add(next)
        pending.addAll(references(declaration))
        pending.addAll(declaration.proofDependencies)
    }
    return java.util.Set.copyOf(found)
}

private fun declarationRoots(declarations: Collection<LDeclaration>): Sequence<LymTerm> = sequence {
    for (declaration in declarations) {
        yield(declaration.type)
        declaration.value?.let { yield(it) }
    }
}

fun termDependencies(type: LymTerm, value: LymTerm?): Set<LName> =
    buildSet {
        val roots = if (value == null) sequenceOf(type) else sequenceOf(type, value)
        visitConstants(roots, acceptLiteral = { true }) {
            add(it)
            true
        }
    }

// Only delta capture counts distinct nodes. Dependency checks can revisit leaves without expanding subtrees.
private fun visitConstants(
    roots: Sequence<LymTerm>, termNodeLimit: Long? = null,
    acceptLiteral: (CoreLiteral) -> Boolean, accept: (LName) -> Boolean,
): Long? {
    val terms = IdentityHashMap<LymTerm, Unit>()
    val pending = ArrayDeque<LymTerm>()
    roots.forEach(pending::addLast)
    while (pending.isNotEmpty()) {
        val term = pending.removeLast()
        val children = term.childCount
        if (termNodeLimit != null || children != 0) {
            if (terms.put(term, Unit) != null) continue
            if (termNodeLimit != null && terms.size.toLong() > termNodeLimit) return null
        }
        if (!term.visitDependency(acceptLiteral, accept)) return null
        for (index in 0 until children) pending.addLast(term.childAt(index)!!)
    }
    return terms.size.toLong()
}

private inline fun LymTerm.visitDependency(acceptLiteral: (CoreLiteral) -> Boolean, accept: (LName) -> Boolean): Boolean =
    when (this) {
        is LymTerm.Const -> accept(name)
        is LymTerm.Proj -> accept(structureName) && accept(structureName.child(fieldName))
        is LymTerm.Literal -> acceptLiteral(value)
        else -> true
    }
