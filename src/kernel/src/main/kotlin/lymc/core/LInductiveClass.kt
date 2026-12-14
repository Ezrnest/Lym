package lymc.core

interface CoreConstructorShape {
    val name: LName
    val type: LymTerm
}

internal val CoreConstructorShape.telescope: LymTermTelescope
    get() = when (this) {
        is UncheckedConstructor -> telescope
        is LConstructor -> telescope
        else -> type.telescope()
    }

internal val CoreConstructorShape.returnSpine: LymTermSpine
    get() = when (this) {
        is UncheckedConstructor -> returnSpine
        is LConstructor -> returnSpine
        else -> telescope.result.applicationSpine()
    }

internal fun CoreConstructorShape.fieldCount(parameterCount: Int): Int =
    telescope.parameters.size - parameterCount

data class UncheckedConstructor(
    override val name: LName,
    override val type: LymTerm,
) : CoreConstructorShape {
    internal val telescope: LymTermTelescope by lazy(LazyThreadSafetyMode.NONE) {
        type.telescope()
    }

    internal val returnSpine: LymTermSpine by lazy(LazyThreadSafetyMode.NONE) {
        telescope.result.applicationSpine()
    }
}

@ConsistentCopyVisibility
data class LConstructor internal constructor(
    val declaration: LDeclaration,
    val ownerInductiveName: LName,
) : CoreConstructorShape {
    override val name: LName
        get() = declaration.name

    override val type: LymTerm
        get() = declaration.type

    val origin: LDeclarationOrigin
        get() = declaration.origin

    internal val telescope: LymTermTelescope by lazy(LazyThreadSafetyMode.NONE) {
        type.telescope()
    }

    internal val returnSpine: LymTermSpine by lazy(LazyThreadSafetyMode.NONE) {
        telescope.result.applicationSpine()
    }
}

interface CoreInductiveFamilyShape {
    val name: LName
    val type: LymTerm
    val constructors: List<CoreConstructorShape>
    val universeParameters: List<Int>
    val parameterCount: Int

    val familyTelescope: LymTermTelescope
        get() = type.telescope()

    val familyArity: Int
        get() = familyTelescope.parameters.size

    val parameterBinders: List<CoreBinding>
        get() = familyTelescope.parameters.take(parameterCount)

    val indexCount: Int
        get() = familyTelescope.parameters.size - parameterCount

    val levelArguments: List<CoreLevel>
        get() = universeLevelArguments(universeParameters)

    fun info(): CoreInductiveInfo {
        val telescope = familyTelescope
        val familySort = telescope.result as? LymTerm.Sort
            ?: throw CoreKernelException("inductive '$name' must end in a sort")
        return CoreInductiveInfo(
            inductive = this,
            familyBinders = telescope.parameters,
            parameterCount = parameterCount,
            indexCount = telescope.parameters.size - parameterCount,
            familySort = familySort,
            levelArgs = levelArguments,
        )
    }
}

interface UncheckedInductiveShape : CoreInductiveFamilyShape {
    override val constructors: List<UncheckedConstructor>
}

interface LInductiveShape : CoreInductiveFamilyShape {
    override val constructors: List<LConstructor>
}

sealed class UncheckedInductive(
    override val name: LName,
    override val type: LymTerm,
    constructors: List<UncheckedConstructor>,
    universeParameters: List<Int>,
    override val parameterCount: Int = 0,
) : UncheckedInductiveShape {
    final override val constructors: List<UncheckedConstructor> = java.util.List.copyOf(constructors)
    final override val universeParameters: List<Int> = java.util.List.copyOf(universeParameters)

    private class Ordinary(
        name: LName,
        type: LymTerm,
        constructors: List<UncheckedConstructor>,
        universeParameters: List<Int>,
        parameterCount: Int,
    ) : UncheckedInductive(name, type, constructors, universeParameters, parameterCount)

    companion object {
        operator fun invoke(
            name: LName,
            type: LymTerm,
            constructors: List<UncheckedConstructor>,
            universeParameters: List<Int> = emptyList(),
            parameterCount: Int = 0,
        ): UncheckedInductive = Ordinary(name, type, constructors, universeParameters, parameterCount)
    }
}

class UncheckedRecordClass(
    name: LName,
    type: LymTerm,
    constructors: List<UncheckedConstructor>,
    fieldNames: List<String>,
    universeParameters: List<Int> = emptyList(),
    parameterCount: Int = 0,
) : UncheckedInductive(
    name = name,
    type = type,
    constructors = constructors,
    universeParameters = universeParameters,
    parameterCount = parameterCount,
) {
    val fieldNames: List<String> = java.util.List.copyOf(fieldNames)
}

class UncheckedInductiveBlock(inductives: List<UncheckedInductive>) {
    val inductives: List<UncheckedInductive> = java.util.List.copyOf(inductives)
}

data class CoreInductiveInfo(
    val inductive: CoreInductiveFamilyShape,
    val familyBinders: List<CoreBinding>,
    val parameterCount: Int,
    val indexCount: Int,
    val familySort: LymTerm.Sort,
    val levelArgs: List<CoreLevel>,
)

open class LInductiveClass internal constructor(
    val declaration: LDeclaration,
    constructors: List<LConstructor>,
    final override val parameterCount: Int = 0,
    val recursor: CoreRecursor,
    val nestedRecursor: CoreRecursor? = null,
) : LInductiveShape {
    final override val constructors: List<LConstructor> = java.util.List.copyOf(constructors)
    internal val recursors: List<CoreRecursor> get() = listOfNotNull(recursor, nestedRecursor)

    /** Stable order for the complete set of declarations regenerated from this family. */
    fun generatedMembers(): List<LName> = buildList {
        add(name)
        constructors.mapTo(this) { it.name }
        if (this@LInductiveClass is LRecordClass) addAll(projectionNames)
        recursors.mapTo(this) { it.recursorName }
    }

    final override val name: LName
        get() = declaration.name

    final override val type: LymTerm
        get() = declaration.type

    final override val universeParameters: List<Int>
        get() = declaration.universeParameters

    val origin: LDeclarationOrigin
        get() = declaration.origin

    final override val familyTelescope: LymTermTelescope by lazy(LazyThreadSafetyMode.NONE) {
        type.telescope()
    }

    final override val familyArity: Int by lazy(LazyThreadSafetyMode.NONE) {
        familyTelescope.parameters.size
    }

    final override val parameterBinders: List<CoreBinding> by lazy(LazyThreadSafetyMode.NONE) {
        java.util.List.copyOf(familyTelescope.parameters.take(parameterCount))
    }

    final override val indexCount: Int by lazy(LazyThreadSafetyMode.NONE) {
        familyTelescope.parameters.size - parameterCount
    }

    final override val levelArguments: List<CoreLevel> by lazy(LazyThreadSafetyMode.NONE) {
        universeLevelArguments(universeParameters)
    }
}

private fun universeLevelArguments(parameters: List<Int>): List<CoreLevel> {
    if (parameters.isEmpty()) return emptyList()
    val arguments = ArrayList<CoreLevel>(parameters.size)
    for (parameter in parameters) {
        arguments += CoreLevel.Param(parameter)
    }
    return java.util.List.copyOf(arguments)
}

class LRecordClass internal constructor(
    declaration: LDeclaration,
    constructors: List<LConstructor>,
    parameterCount: Int = 0,
    recursor: CoreRecursor,
    val constructorName: LName,
    fieldNames: List<String>,
    projectionNames: List<LName>,
    nestedRecursor: CoreRecursor? = null,
) : LInductiveClass(
    declaration = declaration,
    constructors = constructors,
    parameterCount = parameterCount,
    recursor = recursor,
    nestedRecursor = nestedRecursor,
) {
    init {
        if (recursor.motivePolicy != CoreRecursorMotivePolicy.LARGE) {
            throw CoreKernelException("record-like '$name' requires a recursor that allows large elimination")
        }
    }

    val fieldNames: List<String> = java.util.List.copyOf(fieldNames)
    val projectionNames: List<LName> = java.util.List.copyOf(projectionNames)

    val fieldCount: Int
        get() = fieldNames.size
}

internal fun UncheckedInductive.familyDeclaration(origin: LDeclarationOrigin): LDeclaration =
    checkedDeclaration(
        name = name,
        type = type,
        value = null,
        transparency = CoreTransparency.OPAQUE,
        universeParameters = universeParameters,
        origin = origin,
        kind = LDeclarationKind.KERNEL_DECLARATION,
    )

internal fun UncheckedInductive.constructorDeclarations(origin: LDeclarationOrigin): Map<LName, LDeclaration> =
    LinkedHashMap<LName, LDeclaration>(constructors.size).also { declarations ->
        for (constructor in constructors) {
            declarations[constructor.name] = checkedDeclaration(
                name = constructor.name,
                type = constructor.type,
                value = null,
                transparency = CoreTransparency.OPAQUE,
                universeParameters = universeParameters,
                origin = origin,
                kind = LDeclarationKind.KERNEL_DECLARATION,
            )
        }
    }

internal fun UncheckedInductiveBlock.familyDeclarations(origin: LDeclarationOrigin): Map<LName, LDeclaration> =
    LinkedHashMap<LName, LDeclaration>(inductives.size).also { declarations ->
        for (inductive in inductives) {
            declarations[inductive.name] = inductive.familyDeclaration(origin)
        }
    }

internal fun UncheckedInductiveBlock.constructorDeclarations(origin: LDeclarationOrigin): Map<LName, LDeclaration> {
    var constructorCount = 0
    for (inductive in inductives) {
        constructorCount += inductive.constructors.size
    }
    return LinkedHashMap<LName, LDeclaration>(constructorCount).also { declarations ->
        for (inductive in inductives) {
            for (constructor in inductive.constructors) {
                declarations[constructor.name] = checkedDeclaration(
                    name = constructor.name,
                    type = constructor.type,
                    value = null,
                    transparency = CoreTransparency.OPAQUE,
                    universeParameters = inductive.universeParameters,
                    origin = origin,
                    kind = LDeclarationKind.KERNEL_DECLARATION,
                )
            }
        }
    }
}

internal fun UncheckedInductiveBlock.validatePureShape() {
    if (inductives.isEmpty()) {
        throw CoreKernelException("inductive block must contain at least one inductive")
    }

    val inductiveNames = HashSet<LName>(inductives.size * 2)
    val constructorNames = HashSet<LName>()
    val recursorNames = HashSet<LName>(inductives.size * 2)
    val projectionNames = HashSet<LName>()

    for (inductive in inductives) {
        if (!inductiveNames.add(inductive.name)) {
            throw CoreKernelException("duplicate inductive declaration ${inductive.name}")
        }
    }
    for (inductive in inductives) {
        for (constructor in inductive.constructors) {
            if (!constructorNames.add(constructor.name)) {
                throw CoreKernelException("duplicate constructor declaration ${constructor.name}")
            }
            if (constructor.name in inductiveNames) {
                throw CoreKernelException("constructor '${constructor.name}' conflicts with an inductive")
            }
        }
    }
    for (inductive in inductives) {
        val recursorName = inductive.name.child("rec")
        if (!recursorNames.add(recursorName)) {
            throw CoreKernelException("duplicate generated recursor declaration $recursorName")
        }
        if (recursorName in inductiveNames) {
            throw CoreKernelException("recursor '$recursorName' conflicts with an inductive")
        }
        if (recursorName in constructorNames) {
            throw CoreKernelException("constructor '$recursorName' conflicts with generated recursor")
        }
    }
    for (inductive in inductives) {
        if (inductive !is UncheckedRecordClass) continue
        for (projectionName in inductive.projectionNames()) {
            if (!projectionNames.add(projectionName)) {
                throw CoreKernelException("duplicate generated record projection $projectionName")
            }
            if (projectionName in inductiveNames || projectionName in constructorNames || projectionName in recursorNames) {
                throw CoreKernelException("record projection '$projectionName' conflicts with generated declarations")
            }
        }
    }

    inductives.forEach { it.validatePureShape() }
    if (inductives.size == 1) return

    val first = inductives.first()
    val sharedParameterCount = first.parameterCount
    val sharedUniverseParameters = first.universeParameters
    val sharedFamilyBinders = first.familyTelescope.parameters
    for (inductive in inductives) {
        if (inductive.parameterCount != sharedParameterCount) {
            throw CoreKernelException("mutual inductive block requires a shared parameter count")
        }
        if (inductive.universeParameters != sharedUniverseParameters) {
            throw CoreKernelException("mutual inductive block requires shared universe parameters")
        }
        val familyBinders = inductive.familyTelescope.parameters
        for (parameterIndex in 0 until sharedParameterCount) {
            if (familyBinders[parameterIndex].type != sharedFamilyBinders[parameterIndex].type) {
                throw CoreKernelException("mutual inductive block requires shared parameter telescope")
            }
        }
    }
}

internal fun UncheckedInductive.validatePureShape() {
    requireDistinctUniverseParameters(universeParameters, "inductive '$name'")
    validateUniverseParameterScope(type, universeParameters, "inductive '$name' type")
    for (constructor in constructors) {
        validateUniverseParameterScope(
            constructor.type,
            universeParameters,
            "constructor '${constructor.name}' type",
        )
    }
    if (parameterCount < 0) {
        throw CoreKernelException("inductive '$name' has negative parameter count")
    }
    val binderCount = familyArity
    if (parameterCount > binderCount) {
        throw CoreKernelException(
            "inductive '$name' parameter count $parameterCount exceeds telescope size $binderCount",
        )
    }
    validateConstructorParameterConsistency()
}

private fun UncheckedInductive.validateConstructorParameterConsistency() {
    val familyArity = familyArity
    for (constructor in constructors) {
        val telescope = constructor.telescope
        if (telescope.parameters.size < parameterCount) {
            throw CoreKernelException(
                "constructor '${constructor.name}' does not bind $parameterCount inductive parameter(s)",
            )
        }
        val returnSpine = telescope.result.applicationSpine()
        if (returnSpine.head.headConst() != name) {
            throw CoreKernelException("constructor '${constructor.name}' must return inductive type $name")
        }
        if (returnSpine.arguments.size != familyArity) {
            throw CoreKernelException(
                "constructor '${constructor.name}' return type must apply $name to $familyArity argument(s)",
            )
        }
        val binderCount = telescope.parameters.size
        for (parameterIndex in 0 until parameterCount) {
            val argument = returnSpine.arguments[parameterIndex] as? LymTerm.BVar
            val expectedIndex = binderCount - 1 - parameterIndex
            if (argument?.index != expectedIndex) {
                throw CoreKernelException(
                    "constructor '${constructor.name}' return parameter ${parameterIndex + 1} " +
                        "must be the matching inductive parameter",
                )
            }
        }
    }
}

private fun UncheckedRecordClass.validateRecordShape(
    recursor: CoreRecursor,
): UncheckedConstructor {
    if (recursor.blockInductiveNames.size != 1) {
        throw CoreKernelException("record-like '$name' must not be mutual")
    }
    if (recursor.indexCount != 0) {
        throw CoreKernelException("record-like '$name' must not be indexed")
    }
    if (constructors.size != 1) {
        throw CoreKernelException("record-like '$name' must have exactly one constructor")
    }
    val constructor = constructors.single()
    val constructorCase = recursor.constructorCases.singleOrNull()
        ?: throw CoreKernelException("record-like '$name' missing recursor case metadata")
    if (constructorCase.recursiveFields.isNotEmpty()) {
        throw CoreKernelException("record-like '$name' must not have recursive fields")
    }
    val fieldCount = constructor.fieldCount(parameterCount)
    if (fieldCount < 0) {
        throw CoreKernelException("record-like '$name' constructor has fewer binders than parameters")
    }
    if (fieldNames.size != fieldCount) {
        throw CoreKernelException(
            "record-like '$name' expects $fieldCount field name(s), found ${fieldNames.size}",
        )
    }
    validateFieldNames()
    return constructor
}

private fun UncheckedRecordClass.validateRecordProjectionNames(
    projectionNames: List<LName>,
    constructor: UncheckedConstructor,
    recursor: CoreRecursor,
) {
    for (projectionName in projectionNames) {
        if (projectionName == name || projectionName == constructor.name || projectionName == recursor.recursorName) {
            throw CoreKernelException("record projection '$projectionName' conflicts with record generated declarations")
        }
    }
}

private fun UncheckedRecordClass.projectionDeclarations(
    origin: LDeclarationOrigin,
    projectionNames: List<LName>,
    constructor: UncheckedConstructor,
): Map<LName, LDeclaration> {
    val constructorTelescope = constructor.telescope
    return LinkedHashMap<LName, LDeclaration>(projectionNames.size).also { declarations ->
        for (fieldIndex in projectionNames.indices) {
            val projectionName = projectionNames[fieldIndex]
            val projectionType = projectionType(
                projectionNames = projectionNames,
                constructorTelescope = constructorTelescope,
                fieldIndex = fieldIndex,
            )
            declarations[projectionName] = checkedDeclaration(
                name = projectionName,
                type = projectionType,
                value = null,
                transparency = CoreTransparency.OPAQUE,
                universeParameters = universeParameters,
                origin = origin,
                kind = LDeclarationKind.KERNEL_DECLARATION,
            )
        }
    }
}

internal fun UncheckedRecordClass.projectionNames(): List<LName> {
    val projectionNames = ArrayList<LName>(fieldNames.size)
    val seen = HashSet<LName>(fieldNames.size * 2)
    for (fieldName in fieldNames) {
        val projectionName = name.child(fieldName)
        if (!seen.add(projectionName)) {
            throw CoreKernelException("record-like '$name' has duplicate projection $projectionName")
        }
        projectionNames += projectionName
    }
    return projectionNames
}

private fun UncheckedRecordClass.validateFieldNames() {
    val seen = HashSet<String>(fieldNames.size * 2)
    for ((index, fieldName) in fieldNames.withIndex()) {
        if (fieldName.isBlank()) {
            throw CoreKernelException("record-like '$name' field ${index + 1} has blank name")
        }
        if (!seen.add(fieldName)) {
            throw CoreKernelException("record-like '$name' has duplicate field name '$fieldName'")
        }
    }
}

internal fun UncheckedRecordClass.projectionType(
    projectionNames: List<LName>,
    constructorTelescope: LymTermTelescope,
    fieldIndex: Int,
): LymTerm {
    val parameterBinders = parameterBinders
    val ownerLevels = levelArguments
    val ownerArguments = ArrayList<LymTerm>(parameterCount)
    for (index in parameterCount - 1 downTo 0) {
        ownerArguments += LymTerm.BVar(index)
    }
    val selfType = LymTerm.Const(name, ownerLevels).apps(ownerArguments)
    val selfBinder = CoreBinding("self", selfType)
    val fieldType = expectedProjectionFieldType(
        projectionNames = projectionNames,
        constructorTelescope = constructorTelescope,
        fieldIndex = fieldIndex,
        ownerLevels = ownerLevels,
    )
    val binders = ArrayList<CoreBinding>(parameterBinders.size + 1)
    binders += parameterBinders
    binders += selfBinder
    return binders.foldPi(fieldType)
}

private fun UncheckedRecordClass.expectedProjectionFieldType(
    projectionNames: List<LName>,
    constructorTelescope: LymTermTelescope,
    fieldIndex: Int,
    ownerLevels: List<CoreLevel>,
): LymTerm {
    val parameterRefs = ArrayList<LymTerm>(parameterCount)
    for (parameterOffset in parameterCount downTo 1) {
        parameterRefs += LymTerm.BVar(parameterOffset, "p${parameterCount - parameterOffset}")
    }
    val self = LymTerm.BVar(0, "self")
    val projectionArguments = ArrayList<LymTerm>(parameterRefs.size + 1)
    projectionArguments += parameterRefs
    projectionArguments += self
    val previousFieldRefs = ArrayList<LymTerm>(fieldIndex)
    for (previousIndex in 0 until fieldIndex) {
        previousFieldRefs += LymTerm.Const(projectionNames[previousIndex], ownerLevels).apps(projectionArguments)
    }
    val constructorFieldIndex = parameterCount + fieldIndex
    val constructorField = constructorTelescope.parameters.getOrNull(constructorFieldIndex)
        ?: throw CoreKernelException("record-like '$name' missing constructor field ${fieldIndex + 1}")
    val substitutions = ArrayList<LymTerm>(parameterRefs.size + previousFieldRefs.size)
    substitutions += parameterRefs
    substitutions += previousFieldRefs
    return constructorField.type
        .substituteLevelParams(universeParameters, ownerLevels)
        .substituteTelescope(substitutions)
}

internal fun UncheckedInductiveBlock.toCheckedInductives(
    origin: LDeclarationOrigin,
    constructorDeclarations: Map<LName, LDeclaration>,
    recursors: List<CoreRecursor>,
    projectionDeclarations: MutableMap<LName, LDeclaration>,
    nestedRecursor: CoreRecursor? = null,
): List<LInductiveClass> {
    val recursorsByInductive = LinkedHashMap<LName, CoreRecursor>(recursors.size)
    for (recursor in recursors) {
        recursorsByInductive[recursor.inductiveName] = recursor
    }
    return ArrayList<LInductiveClass>(inductives.size).also { checkedInductives ->
        for (inductive in inductives) {
            val checkedConstructors = ArrayList<LConstructor>(inductive.constructors.size)
            for (constructor in inductive.constructors) {
                val constructorDeclaration = constructorDeclarations[constructor.name]
                if (constructorDeclaration == null) {
                    throw CoreKernelInternalException(
                        "internal kernel error: missing checked constructor declaration ${constructor.name}",
                    )
                }
                if (constructorDeclaration.type != constructor.type) {
                    throw CoreKernelInternalException(
                        "internal kernel error: checked constructor declaration ${constructor.name} has mismatched type",
                    )
                }
                checkedConstructors += LConstructor(
                    declaration = constructorDeclaration,
                    ownerInductiveName = inductive.name,
                )
            }
            val recursor = recursorsByInductive[inductive.name]
                ?: throw CoreKernelInternalException("internal kernel error: missing checked recursor for ${inductive.name}")
            val familyDeclaration = inductive.familyDeclaration(origin)
            val nested = nestedRecursor?.takeIf { it.inductiveName == inductive.name }
            if (inductive is UncheckedRecordClass) {
                val constructor = inductive.validateRecordShape(recursor)
                val projectionNames = inductive.projectionNames()
                inductive.validateRecordProjectionNames(projectionNames, constructor, recursor)
                // A primitive projection would bypass the recursor's restriction to Prop.
                if (recursor.motivePolicy == CoreRecursorMotivePolicy.LARGE) {
                    val generatedProjections = inductive.projectionDeclarations(origin, projectionNames, constructor)
                    for ((projectionName, declaration) in generatedProjections) {
                        if (projectionName in projectionDeclarations) {
                            throw CoreKernelInternalException(
                                "internal kernel error: duplicate generated record projection $projectionName",
                            )
                        }
                        projectionDeclarations[projectionName] = declaration
                    }
                    checkedInductives += LRecordClass(
                        declaration = familyDeclaration,
                        constructors = checkedConstructors,
                        parameterCount = inductive.parameterCount,
                        recursor = recursor,
                        constructorName = constructor.name,
                        fieldNames = inductive.fieldNames,
                        projectionNames = projectionNames,
                        nestedRecursor = nested,
                    )
                    continue
                }
            }
            checkedInductives += LInductiveClass(
                declaration = familyDeclaration,
                constructors = checkedConstructors,
                parameterCount = inductive.parameterCount,
                recursor = recursor,
                nestedRecursor = nested,
            )
        }
    }
}

internal fun requireDistinctUniverseParameters(parameters: List<Int>, subject: String) {
    if (parameters.size < 2) return
    val seen = HashSet<Int>(parameters.size * 2)
    for (parameter in parameters) {
        if (!seen.add(parameter)) {
            throw CoreKernelException(
                "$subject has duplicate universe parameter ?u$parameter; " +
                    "declared universe parameters ${parameters.renderUniverseParameterList()}",
            )
        }
    }
}

internal fun validateUniverseParameterScope(term: LymTerm, declaredParameters: List<Int>, subject: String) {
    val escaped = term.firstUniverseParameterOutside(declaredParameters) ?: return
    throw CoreKernelException(
        "$subject references undeclared universe parameter ?u$escaped; " +
            "declared universe parameters ${declaredParameters.renderUniverseParameterList()}",
    )
}
