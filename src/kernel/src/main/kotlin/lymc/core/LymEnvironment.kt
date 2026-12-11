package lymc.core

import kotlinx.collections.immutable.PersistentMap
import kotlinx.collections.immutable.mutate
import kotlinx.collections.immutable.persistentHashMapOf
import lymc.intrinsic.FixedWidthInteger
import lymc.intrinsic.IntrinsicOperation

/**
 * A read-only snapshot of core declarations and inductive metadata.
 *
 * Ordinary callers can inspect this environment and pass it to later kernel
 * sessions, but they cannot mutate it. The trusted boundary is the `LymKernel`
 * instance that owns and updates an environment after successful checks.
 */
class LymEnvironment private constructor(
    val declarationsByName: PersistentMap<LName, LDeclaration>,
    val inductivesByName: PersistentMap<LName, LInductiveClass>,
    priorRecursors: PersistentMap<String, CoreRecursor>,
    inductivesToValidate: Collection<LName>,
    internal val natPrimitives: CoreNatPrimitives? = null,
    internal val intPrimitives: CoreIntPrimitives? = null,
    internal val textPrimitives: CoreTextPrimitives? = null,
    internal val nativeOperations: Map<LName, CoreNativeRule> = emptyMap(),
    internal val scalars: CoreScalarRegistry = CoreScalarRegistry.EMPTY,
    internal val quotientPrimitives: CoreQuotientPrimitives? = null,
) {
    private val recursorsByName: PersistentMap<String, CoreRecursor>

    init {
        validateInductiveClosure(inductivesToValidate)
        // Closure checks establish the canonical name and owner of every new recursor.
        recursorsByName = if (inductivesToValidate.isEmpty()) priorRecursors else priorRecursors.mutate { next ->
            for (name in inductivesToValidate) {
                val recursor = inductivesByName.getValue(name).recursor
                next[recursor.recursorName.value] = recursor
            }
        }
    }

    internal constructor(
        declarationsByName: PersistentMap<LName, LDeclaration>,
        inductivesByName: PersistentMap<LName, LInductiveClass>,
        quotientPrimitives: CoreQuotientPrimitives? = null,
    ) : this(declarationsByName, inductivesByName, persistentHashMapOf(), inductivesByName.keys,
        quotientPrimitives = quotientPrimitives)

    fun lookup(name: LName): LDeclaration? = declarationsByName[name]

    fun intrinsicOf(declaration: LDeclaration): IntrinsicOperation? =
        nativeOperations[declaration.name]?.takeIf { it.declaration === declaration }?.operation?.intrinsic

    fun isRegisteredInteger(inductive: LInductiveClass): Boolean = intPrimitives?.owns(inductive.recursor) == true

    fun integerConstructorForm(literal: CoreLiteral.IntValue): LymTerm? = intPrimitives?.constructorView(literal)?.rebuild()

    fun registeredTextType(): LymTerm.Const? = textPrimitives?.type

    fun isRegisteredText(inductive: LInductiveClass): Boolean = textPrimitives?.owns(inductive.recursor) == true

    fun isRegisteredFixedWidth(kind: FixedWidthInteger, inductive: LInductiveClass): Boolean =
        scalars.byType[CoreScalarType.forFixedWidth(kind)]?.owns(inductive.recursor) == true

    fun fixedWidthConstructorForm(literal: CoreLiteral.ScalarValue): LymTerm? {
        val kind = literal.scalarType
        if (kind.fixedWidth == null) return null
        return scalars.byType[kind]?.constructorView(literal)?.rebuild()
    }

    fun registeredFloat64Type(): LymTerm.Const? = scalars.byType[CoreScalarType.FLOAT64]?.type

    fun isRegisteredFloat64(inductive: LInductiveClass): Boolean =
        scalars.byType[CoreScalarType.FLOAT64]?.owns(inductive.recursor) == true

    fun float64ConstructorForm(literal: CoreLiteral.Float64Value): LymTerm? =
        scalars.byType[CoreScalarType.FLOAT64]?.constructorView(literal)?.rebuild()

    fun lookupInductive(name: LName): LInductiveClass? = inductivesByName[name]

    fun lookupRecursorByName(recursorName: LName): CoreRecursor? =
        if (LymInductionRecursion.isRecursorCandidate(recursorName.value)) recursorsByName[recursorName.value] else null

    fun lookupRecursorForInductive(inductiveName: LName): CoreRecursor? =
        inductivesByName[inductiveName]?.recursor

    fun allDeclarations(): Collection<LDeclaration> = declarationsByName.values

    fun allInductives(): Collection<LInductiveClass> = inductivesByName.values

    /** The exact checked representative operations admitted in a total body. */
    fun quotientProgramOperation(name: LName): LDeclaration? {
        val quotient = quotientPrimitives ?: return null
        return lookup(name)?.takeIf { it === quotient.make || it === quotient.lift }
    }

    /** The checked representative constructor of the selected quotient family. */
    fun quotientConstructorOf(family: LName): LDeclaration? {
        val quotient = quotientPrimitives ?: return null
        if (lookup(family) !== quotient.type) return null
        return lookup(quotient.make.name)?.takeIf { it === quotient.make }
    }

    fun isQuotientConstructor(declaration: LDeclaration): Boolean = declaration === quotientPrimitives?.make

    /** Computation rules bound to the checked declarations in this environment. */
    val primitiveRuleIds: List<String> get() = buildList {
        if (quotientPrimitives != null) add(CoreQuotientPrimitives.ruleId)
        if (natPrimitives != null) add(CoreNatPrimitives.RULE_ID)
        if (intPrimitives != null) add(CoreIntPrimitives.RULE_ID)
        if (textPrimitives != null) add(CoreTextPrimitives.RULE_ID)
        addAll(scalars.byType.keys.map { it.ruleId }.sorted())
        addAll(nativeOperations.values.asSequence().map { it.operation }.filter { it.reducesInKernel }.map { it.ruleId }.sorted().toList())
    }

    internal fun registerNatPrimitives(family: LInductiveClass, zero: LConstructor, successor: LConstructor): LymEnvironment {
        val registered = CoreNatPrimitives.register(this, family, zero, successor)
        if (natPrimitives != null) {
            if (natPrimitives.sameRegistration(registered)) return this
            throw CoreKernelException("the natural-number bundle is already registered")
        }
        return LymEnvironment(declarationsByName, inductivesByName, recursorsByName, emptyList(), registered, intPrimitives,
            textPrimitives, nativeOperations, scalars, quotientPrimitives)
    }

    internal fun installScalarPrimitives(layouts: Collection<CoreScalarPrimitives>): LymEnvironment? {
        if (layouts.isEmpty()) return this
        if (layouts.any { layout ->
                !layout.installedIn(declarationsByName, inductivesByName) || scalars.byType[layout.kind]?.sameRegistration(layout) == false
            }) return null
        val registry = CoreScalarRegistry(scalars.byType + layouts.associateBy { it.kind })
        return LymEnvironment(declarationsByName, inductivesByName, recursorsByName, emptyList(), natPrimitives, intPrimitives,
            textPrimitives, nativeOperations, registry, quotientPrimitives)
    }

    internal fun registerTextPrimitives(roles: CoreTextLayoutRoles): LymEnvironment? {
        if (textPrimitives != null) return takeIf { textPrimitives.roles == roles }
        val registered = CoreTextPrimitives.checkedLayout(this, roles) ?: return null
        return installTextPrimitives(registered)
    }

    internal fun installTextPrimitives(registered: CoreTextPrimitives): LymEnvironment? {
        if (textPrimitives != null) return takeIf { textPrimitives.sameRegistration(registered) }
        if (!registered.belongsTo(declarationsByName, inductivesByName)) return null
        return LymEnvironment(declarationsByName, inductivesByName, recursorsByName, emptyList(), natPrimitives, intPrimitives,
            registered, nativeOperations, scalars, quotientPrimitives)
    }

    internal fun installNativeOperations(rules: Map<LName, CoreNativeRule>): LymEnvironment? {
        if (rules.isEmpty()) return this
        if (rules.values.any { !it.availableIn(this) }) return null
        if (rules.any { (name, rule) ->
                val installed = nativeOperations[name]
                installed != null && (installed.declaration !== rule.declaration || installed.operation != rule.operation)
            }) return null
        return LymEnvironment(declarationsByName, inductivesByName, recursorsByName, emptyList(), natPrimitives, intPrimitives,
            textPrimitives, java.util.Map.copyOf(nativeOperations + rules), scalars, quotientPrimitives)
    }

    internal fun withIntPrimitives(primitives: CoreIntPrimitives): LymEnvironment {
        if (intPrimitives != null || !primitives.installedIn(declarationsByName, inductivesByName)) {
            throw CoreKernelException("invalid checked integer registration")
        }
        return LymEnvironment(declarationsByName, inductivesByName, recursorsByName, emptyList(), natPrimitives, primitives,
            textPrimitives, nativeOperations, scalars, quotientPrimitives)
    }

    internal fun naturalOperandRule(name: LName): CoreNativeRule? =
        nativeOperations[name]?.takeIf { it.fastNaturalBinary }

    internal fun appendDeclaration(
        declaration: LDeclaration,
    ): LymEnvironment {
        val declarations = declarationsByName
        val inductives = inductivesByName
        if (declaration.name in declarations) {
            throw CoreKernelException("duplicate core declaration ${declaration.name}")
        }
        if (declaration.name in inductives) {
            throw CoreKernelException("declaration '${declaration.name}' conflicts with an inductive")
        }
        // Adding a fresh declaration preserves the closure of every existing bundle.
        return LymEnvironment(declarations.put(declaration.name, declaration), inductives, recursorsByName, emptyList(), natPrimitives,
            intPrimitives, textPrimitives, nativeOperations, scalars, quotientPrimitives)
    }

    /** A private execution fork can replace only the exact opaque signatures it was checked against. */
    internal fun withoutOpaqueDefinitions(signatures: Map<LName, LDeclaration>): LymEnvironment? {
        if (signatures.isEmpty()) return this
        if (signatures.any { (name, signature) ->
                lookup(name) !== signature || signature.kind != LDeclarationKind.IMPORTED_DEFINITION
            }) return null
        val remaining = declarationsByName.mutate { names -> signatures.keys.forEach(names::remove) }
        return LymEnvironment(remaining, inductivesByName, recursorsByName, emptyList(), natPrimitives,
            intPrimitives, textPrimitives, nativeOperations, scalars, quotientPrimitives)
    }

    internal fun appendQuotient(quotient: CoreQuotientPrimitives): LymEnvironment {
        if (quotientPrimitives != null) throw CoreKernelException("a quotient is already registered")
        val next = declarationsByName.mutate { names ->
            for (declaration in quotient.declarations) {
                if (names.putIfAbsent(declaration.name, declaration) != null) {
                    throw CoreKernelException("quotient declaration '${declaration.name}' conflicts with an existing declaration")
                }
            }
        }
        return LymEnvironment(next, inductivesByName, recursorsByName, emptyList(), natPrimitives, intPrimitives,
            textPrimitives, nativeOperations, scalars, quotient)
    }

    internal fun appendInductives(
        checkedInductives: List<LInductiveClass>,
        constructorDeclarations: Map<LName, LDeclaration>,
        projectionDeclarations: Map<LName, LDeclaration> = emptyMap(),
    ): LymEnvironment {
        val inductives = inductivesByName
        val nextDeclarations = declarationsByName.mutate { next ->
            fun append(declaration: LDeclaration, artifact: String) {
                val name = declaration.name
                if (name in next || name in inductives) {
                    throw CoreKernelException("$artifact '$name' conflicts with an existing declaration")
                }
                next[name] = declaration
            }

            for (inductive in checkedInductives) {
                if (inductive.name in next || inductive.name in inductives) {
                    throw CoreKernelException("duplicate inductive declaration ${inductive.name}")
                }
                append(inductive.declaration, "inductive")
                append(inductive.recursor.declaration, "recursor")
            }
            for ((name, declaration) in constructorDeclarations) {
                if (declaration.name != name) {
                    throw CoreKernelException("invalid checked constructor name '$name'")
                }
                append(declaration, "constructor")
            }
            for ((name, declaration) in projectionDeclarations) {
                if (declaration.name != name) {
                    throw CoreKernelException("invalid checked record projection name '$name'")
                }
                append(declaration, "record projection")
            }
        }
        val nextInductives = inductives.mutate { nextInductives ->
            for (inductive in checkedInductives) {
                nextInductives[inductive.name] = inductive
            }
        }
        return LymEnvironment(nextDeclarations, nextInductives, recursorsByName, checkedInductives.map { it.name }, natPrimitives,
            intPrimitives, textPrimitives, nativeOperations, scalars, quotientPrimitives)
    }

    internal fun importFrom(source: LymEnvironment): LymEnvironment = mergeImport(source).environment

    internal class Import(val environment: LymEnvironment, val onlyAddsCheckedTheorems: Boolean)

    internal fun mergeImport(source: LymEnvironment): Import {
        if (this === source) return Import(this, onlyAddsCheckedTheorems = true)
        val targetDeclarations = declarationsByName
        val targetInductives = inductivesByName
        var onlyAddsCheckedTheorems = true

        val nextDeclarations = targetDeclarations.mutate { nextDeclarations ->
            for ((name, declaration) in source.declarationsByName) {
                val existing = targetDeclarations[name]
                if (existing != null) {
                    if (existing != declaration) {
                        throw CoreKernelException("checked declaration '$name' conflicts with imported declaration")
                    }
                    continue
                }
                if (name in targetInductives) {
                    throw CoreKernelException("checked declaration '$name' conflicts with existing metadata")
                }
                nextDeclarations[name] = declaration
                if (!declaration.isOpaqueCheckedTheorem) onlyAddsCheckedTheorems = false
            }
        }

        val importedInductives = mutableListOf<LName>()
        val nextInductives = targetInductives.mutate { nextInductives ->
            for ((name, inductive) in source.inductivesByName) {
                val existing = targetInductives[name]
                if (existing != null) {
                    if (!existing.sameMetadataAs(inductive)) {
                        throw CoreKernelException("checked inductive '$name' conflicts with imported inductive")
                    }
                    continue
                }
                if (name in targetDeclarations) {
                    throw CoreKernelException("checked inductive '$name' conflicts with an existing declaration")
                }
                for (bundleName in inductiveBundleNames(inductive)) {
                    if (bundleName in targetDeclarations) {
                        throw CoreKernelException(
                            "checked inductive '$name' bundle member '$bundleName' conflicts with an existing declaration",
                        )
                    }
                }
                nextInductives[name] = inductive
                importedInductives += name
            }
        }

        val importedPrimitives = source.natPrimitives
        val nextPrimitives = when {
            importedPrimitives == null -> natPrimitives
            natPrimitives != null -> {
                if (!natPrimitives.sameRegistration(importedPrimitives)) throw CoreKernelException("conflicting natural-number registrations")
                natPrimitives
            }
            importedPrimitives.installedIn(nextDeclarations, nextInductives) -> importedPrimitives
            else -> throw CoreKernelException("imported natural-number registration refers to different checked declarations")
        }
        val importedIntegers = source.intPrimitives
        val nextIntegers = when {
            importedIntegers == null -> intPrimitives
            intPrimitives != null -> {
                if (!intPrimitives.sameRegistration(importedIntegers)) throw CoreKernelException("conflicting integer registrations")
                intPrimitives
            }
            importedIntegers.installedIn(nextDeclarations, nextInductives) -> importedIntegers
            else -> throw CoreKernelException("checked integer declarations do not match their registration")
        }
        val importedText = source.textPrimitives
        val nextText = when {
            importedText == null -> textPrimitives
            textPrimitives != null && textPrimitives.sameRegistration(importedText) -> textPrimitives
            textPrimitives != null -> throw CoreKernelException("conflicting UTF-16 layout registrations")
            importedText.belongsTo(nextDeclarations, nextInductives) -> importedText
            else -> throw CoreKernelException("imported UTF-16 layout refers to different checked declarations")
        }
        val importedQuotient = source.quotientPrimitives
        val nextQuotient = when {
            importedQuotient == null -> quotientPrimitives
            quotientPrimitives?.sameRegistration(importedQuotient) == true -> quotientPrimitives
            quotientPrimitives != null -> throw CoreKernelException("conflicting quotient registrations")
            importedQuotient.installedIn(nextDeclarations) -> importedQuotient
            else -> throw CoreKernelException("imported quotient refers to different checked declarations")
        }
        // A shared registration still refers to the same checked declarations and inductives.
        // The merge above only adds entries, so only new registrations need to be installed.
        val scalarChanges = source.scalars.byType.filter { (kind, layout) -> scalars.byType[kind] !== layout }
        val nativeChanges = source.nativeOperations.filter { (name, rule) -> nativeOperations[name] !== rule }
        val sameRules = nextInductives === targetInductives && nextPrimitives === natPrimitives &&
            nextIntegers === intPrimitives && nextText === textPrimitives && nextQuotient === quotientPrimitives &&
            scalarChanges.isEmpty() && nativeChanges.isEmpty()
        if (nextDeclarations === targetDeclarations && sameRules) return Import(this, onlyAddsCheckedTheorems = true)
        val imported = LymEnvironment(nextDeclarations, nextInductives, recursorsByName, importedInductives, nextPrimitives,
            nextIntegers, nextText, nativeOperations, scalars, nextQuotient)
        val installed = imported.installScalarPrimitives(scalarChanges.values)?.installNativeOperations(nativeChanges)
            ?: throw CoreKernelException("imported native rules refer to different checked declarations")
        return Import(installed, onlyAddsCheckedTheorems && sameRules)
    }

    private fun inductiveBundleNames(inductive: LInductiveClass): Set<LName> =
        buildSet {
            add(inductive.name)
            inductive.constructors.forEach { add(it.name) }
            add(inductive.recursor.recursorName)
            if (inductive is LRecordClass) {
                addAll(inductive.projectionNames)
            }
        }

    private fun validateInductiveClosure(names: Iterable<LName>) {
        for (name in names) {
            val inductive = inductivesByName.getValue(name)
            val familyDeclaration = declarationsByName[name]
                ?: throw CoreKernelException("checked inductive '$name' is missing its family declaration")
            if (familyDeclaration != inductive.declaration) {
                throw CoreKernelException("checked inductive '$name' family declaration does not match metadata")
            }
            for (constructor in inductive.constructors) {
                val constructorDeclaration = declarationsByName[constructor.name]
                    ?: throw CoreKernelException("checked inductive '$name' is missing constructor '${constructor.name}'")
                if (constructorDeclaration != constructor.declaration ||
                    constructor.ownerInductiveName != name ||
                    constructorDeclaration.origin != inductive.origin ||
                    constructorDeclaration.kind != LDeclarationKind.KERNEL_DECLARATION
                ) {
                    throw CoreKernelException(
                        "checked inductive '$name' constructor '${constructor.name}' declaration does not match metadata",
                    )
                }
            }
            val recursorOwner = LymInductionRecursion
                .inductiveNameForRecursorCandidate(inductive.recursor.recursorName)
            if (recursorOwner != name) {
                throw CoreKernelException(
                    "checked inductive '$name' recursor name '${inductive.recursor.recursorName}' " +
                        "does not match required '${name.child("rec")}'",
                )
            }
            if (inductive.recursor.inductiveName != name) {
                throw CoreKernelException("checked inductive '$name' recursor metadata does not match owner")
            }
            val recursorDeclaration = declarationsByName[inductive.recursor.declaration.name]
                ?: throw CoreKernelException("checked inductive '$name' is missing recursor declaration")
            if (recursorDeclaration != inductive.recursor.declaration) {
                throw CoreKernelException("checked inductive '$name' recursor declaration does not match metadata")
            }
            for (blockName in inductive.recursor.blockInductiveNames) {
                if (blockName !in inductivesByName) {
                    throw CoreKernelException(
                        "checked recursor '${inductive.recursor.recursorName}' refers to missing block inductive '$blockName'",
                    )
                }
            }
            if (inductive is LRecordClass) {
                for (projectionName in inductive.projectionNames) {
                    val projectionDeclaration = declarationsByName[projectionName]
                        ?: throw CoreKernelException("checked record '$name' is missing projection '$projectionName'")
                    if (projectionDeclaration.origin != inductive.origin ||
                        projectionDeclaration.kind != LDeclarationKind.KERNEL_DECLARATION
                    ) {
                        throw CoreKernelException(
                            "checked record '$name' projection '$projectionName' declaration does not match metadata",
                        )
                    }
                }
            }
        }
    }

    override fun equals(other: Any?): Boolean =
        other is LymEnvironment &&
            declarationsByName == other.declarationsByName &&
            quotientPrimitives?.type?.name == other.quotientPrimitives?.type?.name &&
            textPrimitives?.roles == other.textPrimitives?.roles &&
            scalars.byType.keys == other.scalars.byType.keys &&
            nativeOperations.size == other.nativeOperations.size &&
            nativeOperations.all { (name, rule) -> other.nativeOperations[name]?.operation == rule.operation } &&
            (natPrimitives?.let { primitives -> other.natPrimitives?.let(primitives::sameRules) == true } ?: (other.natPrimitives == null)) &&
            (intPrimitives?.let { primitives -> other.intPrimitives?.let(primitives::sameRules) == true } ?: (other.intPrimitives == null)) &&
            inductivesByName.keys == other.inductivesByName.keys &&
            inductivesByName.all { (name, inductive) ->
                other.inductivesByName[name]?.let { inductive.sameMetadataAs(it) } == true
            }

    override fun hashCode(): Int {
        var result = declarationsByName.hashCode()
        result = 31 * result + inductivesByName.keys.hashCode()
        result = 31 * result + (natPrimitives?.rulesHashCode() ?: 0)
        result = 31 * result + (intPrimitives?.rulesHashCode() ?: 0)
        result = 31 * result + (textPrimitives?.roles?.hashCode() ?: 0)
        result = 31 * result + (quotientPrimitives?.type?.name?.hashCode() ?: 0)
        result = 31 * result + nativeOperations.entries.sumOf { (name, rule) -> name.hashCode() xor rule.operation.hashCode() }
        result = 31 * result + scalars.byType.keys.hashCode()
        return result
    }

    override fun toString(): String =
        "LymEnvironment(declarations=${declarationsByName.size}, " +
            "inductives=${inductivesByName.size}, recursors=${inductivesByName.size})"

    companion object {
        internal val empty = LymEnvironment(persistentHashMapOf(), persistentHashMapOf())
    }
}
