package lymc.installation

import java.util.Optional
import java.util.concurrent.ConcurrentHashMap
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.normalize
import lymc.core.substituteParams
import lymc.core.termDependencies
import lymc.core.trustedAxiomsOf
import lymc.core.universeParam
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.intrinsic.IntrinsicOperation
import lymc.sir.SirCase
import lymc.sir.SirFunction
import lymc.sir.SirScope
import lymc.sir.SirValue

/** A checked program and the exact installed snapshot that supplies its definition. */
class CheckedProgram private constructor(
    private val binding: ProgramBinding,
    private val publication: LymKernel,
    private val implementation: LymKernel,
    private val visibleNames: Set<LName>,
    private val runtimeTypes: RuntimeTypeBindings,
) {
    val sir: SirFunction get() = binding.sir

    /** Prepare a standalone entry without assuming the caller supplies erased indices. */
    fun prepare(): PureExecutionEntry {
        if (sir.genericParameterCount != 0 && binding.hasIndexUses) {
            IndexValueSources(implementation, runtimeTypes).check(binding, sir.universeParameters.map(::universeParam), emptyList())
        }
        return specialize(emptyList(), emptyList())
    }

    fun specialize(universeArguments: List<CoreLevel>, genericArguments: List<LymTerm>): PureExecutionEntry {
        val generics = java.util.List.copyOf(genericArguments)
        for (argument in generics) checkInput(sir.name, argument, visibleNames)
        val program = PureSpecialization.create(binding, publication, universeArguments, generics)
        val sources = IndexValueSources(implementation, runtimeTypes)
        sources.check(binding, program.universeArguments, program.genericArguments)
        return PureExecutionEntry.create(program, implementation, visibleNames, runtimeTypes, sources)
    }

    internal fun prepareLibraryFunction(): PureRuntimeFunction {
        val levels = sir.universeParameters.map(::universeParam)
        val sources = IndexValueSources(implementation, runtimeTypes)
        sources.check(binding, levels, emptyList())
        val generics = List<LymTerm?>(sir.genericParameterCount) { null }
        return PureRuntimeFunction.create(RuntimeInstantiation(binding, levels, generics, openTypes = generics.indices.toSet()),
            implementation, runtimeTypes, sources)
    }

    internal companion object {
        @JvmSynthetic
        fun fromInstalled(
            binding: ProgramBinding,
            publication: LymKernel,
            implementation: LymKernel,
            visibleNames: Set<LName>,
            runtimeTypes: RuntimeTypeBindings,
        ): CheckedProgram = CheckedProgram(binding, publication, implementation, visibleNames, runtimeTypes)
    }
}

data class RuntimeParameter(val sourceIndex: Int, val type: RuntimeValueType)

internal data class RuntimeLocalSlot(val index: Int, val type: RuntimeValueType)

/** Lexical value slots available to erasure at a point in the checked body. */
class RuntimeValueScope internal constructor(
    internal val context: CoreContext,
    internal val bindings: List<SirScope> = emptyList(),
    private val retained: Map<Int, RuntimeLocalSlot> = emptyMap(),
    private val subjects: List<RuntimeLocalSlot> = emptyList(),
    private val forwarded: Map<Int, Int> = emptyMap(),
    private val ambientDepth: Int = 0,
) {
    private val nextSlot: Int get() = retained.size + subjects.size
    private val sourceDepth: Int get() = context.size - ambientDepth

    fun localSlot(sourceIndex: Int): Int? = retained[sourceIndex]?.index
    fun matchedSlot(match: Int): Int? = subjects.getOrNull(match)?.index
    val runtimeLocals: List<RuntimeValueType>
        get() = (retained.values + subjects).sortedBy(RuntimeLocalSlot::index).map(RuntimeLocalSlot::type)

    internal fun localType(sourceIndex: Int): RuntimeValueType? = retained[sourceIndex]?.type
    internal fun matchedType(match: Int): RuntimeValueType? = subjects.getOrNull(match)?.type
    internal fun parameterSource(sourceIndex: Int): Int = forwarded[sourceIndex] ?: sourceIndex

    internal fun inside(binding: SirScope): RuntimeValueScope =
        RuntimeValueScope(context, bindings + binding, retained, subjects, forwarded, ambientDepth)

    internal fun inside(case: SirCase, subject: RuntimeDataType): RuntimeValueScope =
        RuntimeValueScope(context, bindings + case, retained, subjects + RuntimeLocalSlot(nextSlot, subject), forwarded, ambientDepth)

    internal fun extend(type: LymTerm, runtimeType: RuntimeValueType?): RuntimeValueScope =
        RuntimeValueScope(context.extend(null, type), bindings,
            if (runtimeType == null) retained else retained + (sourceDepth to RuntimeLocalSlot(nextSlot, runtimeType)),
            subjects, forwarded, ambientDepth)

    internal fun forward(type: LymTerm, parameter: Int): RuntimeValueScope =
        RuntimeValueScope(context.extend(null, type), bindings, retained, subjects, forwarded + (sourceDepth to parameter), ambientDepth)
}

open class RuntimeControlMatch internal constructor(
    val subject: SirValue,
    val subjectType: RuntimeDataType,
    cases: List<RuntimeMatchCase>,
) {
    val cases: List<RuntimeMatchCase> = java.util.List.copyOf(cases)
}

class RuntimeMatch internal constructor(
    subject: SirValue, subjectType: RuntimeDataType, val result: RuntimeValueType, cases: List<RuntimeMatchCase>,
) : RuntimeControlMatch(subject, subjectType, cases)

data class RuntimeMatchArgument(val type: RuntimeValueType, val operand: SirValue)

class RuntimeMatchCase internal constructor(
    val constructor: RuntimeConstructorShape,
    val body: SirValue,
    val scope: RuntimeValueScope,
    val forwarded: List<RuntimeMatchArgument> = emptyList(),
)

/** Only the data and control transfers of a checked pure loop cross into erasure. */
class RuntimePureLoop internal constructor(
    val initial: List<SirValue>,
    val carried: List<RuntimeValueType>,
    val header: RuntimeValueScope,
    val step: SirValue,
    val guard: SirValue,
    internal val guardMatch: SirValue.Match,
    internal val guardArguments: List<SirValue>,
    val next: SirValue,
    val exit: SirValue,
    val nextValues: List<SirValue>,
    val continuation: SirValue,
    val after: RuntimeValueScope,
)

data class RuntimeProjection(val receiverType: RuntimeDataType, val slot: Int)

class RuntimeArrayRead internal constructor(val receiverType: RuntimeDataType, val receiver: SirValue, val index: SirValue) {
    val indexType get() = RuntimeDataType(CorePrelude.NAT)
}

class RuntimeArrayUpdate internal constructor(
    val type: RuntimeDataType,
    val receiver: SirValue,
    val index: SirValue,
    val replacement: SirValue,
) {
    val indexType get() = RuntimeDataType(CorePrelude.NAT)
}

sealed interface RuntimeIndex {
    val type: RuntimeValueType

    data class Parameter(val slot: Int, override val type: RuntimeValueType) : RuntimeIndex
    data class Constant(val value: RuntimeConstant) : RuntimeIndex {
        override val type get() = value.type
    }
}

class RuntimeArrayLength internal constructor(
    val receiverType: RuntimeDataType,
    val receiver: SirValue,
    override val type: RuntimeDataType,
    val projection: CheckedNominalStableField? = null,
) : RuntimeIndex

class RuntimeArrayTabulation internal constructor(
    val type: RuntimeDataType,
    val lengthType: RuntimeDataType,
    val length: SirValue,
    val callable: RuntimeCallable,
    val callback: SirValue,
)

sealed interface RuntimeCallTarget {
    val name: LName
    val runtimeParameters: List<RuntimeParameter>
    val resultType: RuntimeValueType
    val typeBinders: Set<Int>
    val intrinsic: IntrinsicOperation? get() = null
}

/** The imported declaration's runtime signature, independent of the call site's type arguments. */
@ConsistentCopyVisibility
data class ImportedPureRuntimeFunction internal constructor(
    override val name: LName,
    override val runtimeParameters: List<RuntimeParameter>,
    override val resultType: RuntimeValueType,
    override val typeBinders: Set<Int>,
) : RuntimeCallTarget

class RuntimeCall internal constructor(
    val target: RuntimeCallTarget, arguments: List<SirValue>, typeArguments: Map<Int, RuntimeValueType> = emptyMap(),
    nominalInstantiations: Map<RuntimeNominalType, RuntimeNominalType> = emptyMap(),
) {
    val arguments: List<SirValue> = java.util.List.copyOf(arguments)
    val typeArguments: Map<Int, RuntimeValueType> = java.util.Map.copyOf(typeArguments)
    val nominalInstantiations: Map<RuntimeNominalType, RuntimeNominalType> = java.util.Map.copyOf(nominalInstantiations)
    val parameterTypes: List<RuntimeValueType> = java.util.List.copyOf(target.runtimeParameters.map {
        it.type.instantiateRuntimeTypeParameters(this.typeArguments, this.nominalInstantiations)
    })
    val resultType: RuntimeValueType = target.resultType.instantiateRuntimeTypeParameters(this.typeArguments, this.nominalInstantiations)

    init {
        check(this.arguments.size == parameterTypes.size) { "runtime call to '${target.name}' changes the checked operand count" }
    }
}

internal fun RuntimeCallTarget.openTypeSlots(): Set<Int> =
    runtimeTypeParametersOf(runtimeParameters.map(RuntimeParameter::type) + resultType)

internal fun resolveRuntimeCall(
    site: CheckedCallSite,
    levels: List<CoreLevel>,
    generics: List<LymTerm?>,
    implementation: LymKernel,
    runtimeTypes: RuntimeTypeBindings,
    indexSources: IndexValueSources,
    scopedArguments: ScopedRuntimeArguments? = null,
    forwardTypeArguments: Boolean = scopedArguments?.typeParameters?.isNotEmpty() == true,
    typeOfInstantiated: ((LymTerm) -> RuntimeValueType?)? = null,
    typeOfArgument: ((Int) -> RuntimeValueType?)? = null,
): RuntimeCall {
    val target = site.target
    val checker by lazy(LazyThreadSafetyMode.NONE, implementation::copy)
    val layoutOf = typeOfArgument ?: { index: Int ->
        val term = scopedArguments?.arguments?.get(index) ?: generics[index]
        term?.let {
            checker.runtimeTypeArgument(scopedArguments?.context ?: CoreContext.empty, it, runtimeTypes,
                scopedArguments?.typeParameters.orEmpty())
        }
    }
    val checkedArguments = mutableMapOf<Int, RuntimeValueType?>()
    fun argumentType(index: Int): RuntimeValueType? {
        if (index in checkedArguments) return checkedArguments[index]
        return layoutOf(index).also { checkedArguments[index] = it }
    }
    fun invoke(
        entry: RuntimeCallTarget, arguments: List<SirValue>, ambientTypes: Map<Int, RuntimeTypeParameter>? = null,
        nominalInstantiations: Map<RuntimeNominalType, RuntimeNominalType> = emptyMap(),
    ): RuntimeCall {
        val required = entry.openTypeSlots()
        val types = required.associateWith { index ->
            val type = if (ambientTypes == null) argumentType(index) else ambientTypes[index]
            type ?: reject(entry.name, "type argument ${index + 1} has no supported runtime data type")
        }
        return RuntimeCall(entry, arguments, types, nominalInstantiations)
    }
    if (target is ImportedPureCall) {
        var context = CoreContext.empty
        val typeParameters = linkedMapOf<Int, Int>()
        val nominalSlots = (0 until target.signature.genericParameterCount).associateWith { it }
        val parameters = buildList {
            for ((index, domain) in target.parameterTypes.withIndex()) {
                if (index < target.signature.genericParameterCount) {
                    if (checker.isGenericRuntimeTypeBinder(context, domain)) typeParameters[context.size] = index
                } else if (index !in target.signature.ghostParameters && !checker.isErasedRuntimeBinding(context, domain)) {
                    add(RuntimeParameter(index, runtimeParameterType(checker, context, domain, runtimeTypes, target.name, index,
                        typeParameters, nominalSlots)))
                }
                context = context.extend(null, domain)
            }
        }
        val result = checker.runtimeType(context, target.returnType, runtimeTypes, typeParameters, nominalSlots)
            ?: reject(target.name, "result has no supported runtime data type")
        val imported = ImportedPureRuntimeFunction(target.name, java.util.List.copyOf(parameters), result,
            java.util.Set.copyOf(typeParameters.values))
        val nominalInstantiations = buildMap {
            val application by lazy { checkNotNull(site.importedApplication) }
            val checkedTypes by lazy { application.resolvedTypes(levels) }
            fun record(authored: RuntimeValueType, term: () -> LymTerm) {
                if (authored.nominalReferences().none { it.hasOpenArguments }) return
                val type = term()
                val actual = if (typeOfInstantiated != null) typeOfInstantiated(type) else
                    checker.runtimeTypeArgument(application.context, type, runtimeTypes, scopedArguments?.typeParameters.orEmpty(),
                        scopedArguments?.nominalSlots.orEmpty())
                if (actual == null) reject(target.name, "call has no supported runtime layout for an instantiated nominal type")
                val typeArguments = runtimeTypeParametersOf(listOf(authored)).associateWith { index ->
                    argumentType(index) ?: reject(target.name, "type argument ${index + 1} has no supported runtime data type")
                }
                authored.visitNominalInstantiations(actual, typeArguments) { template, instantiated ->
                    val previous = putIfAbsent(template, instantiated)
                    check(previous == null || previous == instantiated) { "one nominal type has multiple checked call instantiations" }
                }
            }
            for ((sourceIndex, type) in parameters) record(type) { checkedTypes.parameterType(sourceIndex) }
            record(result) { checkedTypes.returnType }
        }
        val operands = parameters.map { site.call.arguments[it.sourceIndex - target.signature.genericParameterCount] }
        return invoke(imported, operands, nominalInstantiations = nominalInstantiations)
    }
    check(target is ProgramBinding)
    val captures = indexSources.capturedIndices(target)
    val aliases = site.ordinaryAliases.filterKeys { index ->
        index in captures && generics[index]?.let(indexSources::constant) == null
    }
    val forwardedTypes = if (!forwardTypeArguments) emptySet() else generics.indices.filterTo(linkedSetOf()) { index ->
        generics[index] == null && argumentType(index) is RuntimeTypeParameter
    }
    val calleeScope = scopedArguments?.forCallee(forwardedTypes)
    val authoredTypes = if (calleeScope == null) forwardedTypes else emptySet()
    val callee = PureRuntimeFunction.create(
        RuntimeInstantiation(target, levels, generics, aliases, authoredTypes, calleeScope),
        implementation, runtimeTypes, indexSources)
    val operands = callee.runtimeParameters.map { parameter ->
        val index = parameter.sourceIndex
        if (index >= target.sir.genericParameterCount) {
            site.call.arguments[index - target.sir.genericParameterCount]
        } else {
            checkNotNull(site.reusable[index]) { "runtime index has no checked call operand" }.value
        }
    }
    return invoke(callee, operands, calleeScope?.typeParameters?.values?.associateWith(::RuntimeTypeParameter))
}

class RuntimeApplication internal constructor(
    val callable: RuntimeCallable,
    val result: RuntimeValueType,
    val steps: Int,
    arguments: List<SirValue>,
) {
    val arguments: List<SirValue> = java.util.List.copyOf(arguments)
}

internal fun runtimeApplication(callable: RuntimeCallable, operands: List<SirValue>): RuntimeApplication? {
    var type: RuntimeValueType = callable
    val arguments = buildList {
        for (operand in operands) {
            val step = type as? RuntimeCallable ?: return null
            if (step.parameter != null) add(operand)
            type = step.result
        }
    }
    return RuntimeApplication(callable, type, operands.size, arguments)
}

/** A public execution entry checks host-supplied values against its import scope. */
class PureExecutionEntry private constructor(
    private val program: PureSpecialization,
    private val implementation: LymKernel,
    private val visibleNames: Set<LName>,
    private val runtimeTypes: RuntimeTypeBindings,
    private val indexSources: IndexValueSources,
) {
    /** The specialization annotated with the layouts available to erasure. */
    val function: PureRuntimeFunction by lazy {
        val instance = RuntimeInstantiation(program.binding, program.universeArguments, program.genericArguments)
        PureRuntimeFunction.create(instance, implementation, runtimeTypes, indexSources).also {
            it.checkExecutableClosure()
        }
    }

    fun bind(valueArguments: List<LymTerm>): CheckedPureInvocation = program.bind(valueArguments, visibleNames, implementation, runtimeTypes)

    internal companion object {
        @JvmSynthetic
        fun create(
            program: PureSpecialization,
            implementation: LymKernel,
            visibleNames: Set<LName>,
            runtimeTypes: RuntimeTypeBindings,
            indexSources: IndexValueSources,
        ): PureExecutionEntry = PureExecutionEntry(program, implementation, visibleNames, runtimeTypes, indexSources)
    }
}

/** A checked function after supplying its closed universe and generic arguments. */
internal class PureSpecialization private constructor(
    val binding: ProgramBinding,
    private val publication: LymKernel,
    val universeArguments: List<CoreLevel>,
    val genericArguments: List<LymTerm>,
    val valueSignature: LymTerm,
) {
    val sir: SirFunction get() = binding.sir

    fun bind(
        valueArguments: List<LymTerm>, visibleNames: Set<LName>, implementation: LymKernel, runtimeTypes: RuntimeTypeBindings,
    ): CheckedPureInvocation {
        val values = java.util.List.copyOf(valueArguments)
        val valueCount = sir.parameterTypes.size - sir.genericParameterCount
        if (values.size != valueCount) reject(sir.name, "expected $valueCount value arguments")
        val checker = publication.copy()
        val context = CoreContext.empty
        var type = valueSignature
        for ((index, value) in values.withIndex()) {
            val parameter = type as LymTerm.Pi
            checkInput(sir.name, value, visibleNames)
            checker.checkTerm(context, value, parameter.domain)
            if (sir.genericParameterCount + index !in sir.ghostParameters && !checker.isErasedRuntimeBinding(context, parameter.domain)) {
                checker.checkDataValue(sir.name, value, parameter.domain, runtimeTypes)
            }
            type = parameter.codomain.instantiateArguments(listOf(value))
        }
        if (checker.isErasedRuntimeBinding(context, type)) {
            reject(sir.name, "result has no runtime value")
        }
        val arguments = genericArguments + values
        val callee: LymTerm = LymTerm.Const(sir.name, universeArguments)
        val application = arguments.fold(callee, LymTerm::App)
        return CheckedPureInvocation.create(sir.name, arguments, application, type, implementation, visibleNames, runtimeTypes)
    }

    companion object {
        fun create(
            binding: ProgramBinding,
            publication: LymKernel,
            universeArguments: List<CoreLevel>,
            genericArguments: List<LymTerm>,
        ): PureSpecialization {
            val sir = binding.sir
            val levels = java.util.List.copyOf(universeArguments)
            val generics = java.util.List.copyOf(genericArguments)
            if (levels.size != sir.universeParameters.size || levels.any { it.maxParameterId >= 0 }) {
                reject(sir.name, "expected ${sir.universeParameters.size} closed universe arguments")
            }
            if (generics.size != sir.genericParameterCount) {
                reject(sir.name, "expected ${sir.genericParameterCount} generic arguments")
            }
            val definition = checkNotNull(publication.environment.lookup(sir.name))
            if (definition.transparency != CoreTransparency.TRANSPARENT) {
                reject(sir.name, "checked implementation cannot compute")
            }
            val checker = publication.copy()
            val normalizedLevels = levels.map(CoreLevel::normalize)
            var signature = definition.type.instantiateLevels(sir.universeParameters.zip(normalizedLevels).toMap())
            for (argument in generics) {
                if (argument.maxLooseBVarIndex >= 0 || argument.maxUniverseParameterId >= 0) {
                    reject(sir.name, "generic arguments must be closed")
                }
                val binder = signature as LymTerm.Pi
                checker.checkTerm(CoreContext.empty, argument, binder.domain)
                signature = binder.codomain.instantiateArguments(listOf(argument))
            }
            return PureSpecialization(binding, publication, normalizedLevels, generics, signature)
        }
    }
}

/** Checked static terms may need a caller's context to determine a layout. Its binders supply no runtime operands. */
@ConsistentCopyVisibility
internal data class ScopedRuntimeArguments private constructor(
    val context: CoreContext, val arguments: List<LymTerm>,
    /** Absolute Core slots mapped to the source declaration's type parameter indices. */
    val typeParameters: Map<Int, Int>,
    val nominalSlots: Map<Int, Int>,
) {
    val closed: List<LymTerm?> = arguments.map(LymTerm::closedRuntimeArgument)

    fun forCallee(forwarded: Set<Int>): ScopedRuntimeArguments? {
        if (arguments.indices.none { it !in forwarded && arguments[it].maxLooseBVarIndex >= 0 }) return null
        if (nominalSlots.isEmpty()) return this
        val referenced = mutableSetOf<Int>()
        fun retain(term: LymTerm, depth: Int) {
            for (relative in 0..minOf(term.maxLooseBVarIndex, depth - 1)) {
                if (term.usesOuterBinder(relative)) referenced.add(depth - relative - 1)
            }
        }
        for (argument in arguments) retain(argument, context.size)
        for (slot in context.size - 1 downTo 0) {
            if (slot in referenced) retain(checkNotNull(context.lookup(context.size - slot - 1)).type, slot)
        }
        // All formal static arguments are substituted in the caller's context.
        // The layouts of these arguments keep their original runtime binder identities.
        return copy(typeParameters = typeParameters.filterKeys { it in referenced },
            nominalSlots = nominalSlots.filterKeys { it in referenced })
    }

    companion object {
        fun ifOpen(
            context: CoreContext, arguments: List<LymTerm>, typeParameters: Map<Int, Int> = emptyMap(),
            nominalSlots: Map<Int, Int> = typeParameters,
        ): ScopedRuntimeArguments? = if (arguments.none { it.maxLooseBVarIndex >= 0 }) null else {
            ScopedRuntimeArguments(context, java.util.List.copyOf(arguments),
                java.util.Map.copyOf(typeParameters), java.util.Map.copyOf(nominalSlots))
        }
    }
}

private fun LymTerm.closedRuntimeArgument(): LymTerm? = takeIf { maxLooseBVarIndex < 0 && maxUniverseParameterId < 0 }

/** A runtime signature can leave irrelevant indices abstract while specializing types and known constants. */
internal data class RuntimeInstantiation(
    val binding: ProgramBinding,
    val universes: List<CoreLevel>,
    val generics: List<LymTerm?>,
    val ordinaryAliases: Map<Int, Int> = emptyMap(),
    val openTypes: Set<Int> = emptySet(),
    val scopedArguments: ScopedRuntimeArguments? = null,
) {
    val levels = binding.sir.universeParameters.zip(universes).toMap()
    val ambientContext = scopedArguments?.context ?: CoreContext.empty
    private val varyingIndices = binding.body.structuralReturn?.varyingIndices.orEmpty()

    fun inScope(term: LymTerm, depth: Int): LymTerm = instantiate(term, depth, varyingIndices)

    /** A closed entry argument belongs to the domain at the supplied prefix,
     * even though the body keeps all recursive indices abstract. */
    fun checkedEntryArgument(checker: LymKernel, context: CoreContext, index: Int, domain: LymTerm): LymTerm? {
        val known = generics[index] ?: return null
        val initial = if (index in varyingIndices) {
            instantiate(binding.sir.parameterTypes[index], context.size, emptySet())
        } else domain
        checker.checkTerm(context, known, initial)
        return known
    }

    private fun instantiate(term: LymTerm, depth: Int, abstractIndices: Set<Int>): LymTerm {
        val specialized = term.instantiateLevels(levels)
        if (specialized.maxLooseBVarIndex < 0 || scopedArguments == null && generics.all { it == null }) return specialized
        val sourceDepth = depth - ambientContext.size
        val arguments = List(sourceDepth) { index ->
            // Even a closed first call must use a layout valid at every recursive index.
            if (index in abstractIndices) return@List bound(sourceDepth - 1 - index)
            generics.getOrNull(index) ?: scopedArguments?.arguments?.getOrNull(index)?.weaken(sourceDepth)
                ?: bound(sourceDepth - 1 - index)
        }
        return specialized.instantiateArguments(arguments)
    }
}

/** An ordinary runtime body in a pinned installation, including private closure factories. */
class PureRuntimeFunction private constructor(
    private val source: Source,
    private val snapshot: LymKernel,
    runtimeParameters: List<RuntimeParameter>,
    override val resultType: RuntimeValueType,
    sourceContext: CoreContext,
    private val runtimeTypes: RuntimeTypeBindings,
    private val indexSources: IndexValueSources,
    ordinaryAliases: Map<Int, Int>,
    private val typeParameters: Map<Int, Int>,
    private val nominalSlots: Map<Int, Int>,
) : RuntimeCallTarget {
    private sealed interface Source {
        val name: LName
        val body: CheckedProgramBody
        val returned: SirValue
        val ambientDepth: Int

        data class Installed(val instance: RuntimeInstantiation) : Source {
            override val name get() = instance.binding.name
            override val body get() = instance.binding.body
            override val returned get() = instance.binding.sir.returned
            override val ambientDepth get() = instance.ambientContext.size
        }

        data class Lifted(override val name: LName, val expression: CheckedPureExpression) : Source {
            override val body get() = expression.body
            override val returned get() = expression.value
            override val ambientDepth get() = expression.scope.context.size - expression.scope.sourceSize
        }
    }

    private val instance = (source as? Source.Installed)?.instance
    val declaration: SirFunction? get() = instance?.binding?.sir
    val sir: SirFunction get() = checkNotNull(declaration) { "ordinary entry '$name' has no source declaration" }
    val returned: SirValue get() = source.returned
    override val name: LName get() = source.name
    override val runtimeParameters: List<RuntimeParameter> = java.util.List.copyOf(runtimeParameters)
    override val typeBinders: Set<Int> = java.util.Set.copyOf(typeParameters.values)
    override val intrinsic: IntrinsicOperation? get() = instance?.binding?.definition?.let(snapshot.environment::intrinsicOf)
    val valueScope = RuntimeValueScope(sourceContext, ambientDepth = source.ambientDepth)
    private val indexSlots = buildMap {
        runtimeParameters.forEachIndexed { slot, parameter -> put(parameter.sourceIndex, slot) }
        for ((index, ordinary) in ordinaryAliases) put(index, getValue(ordinary))
    }
    val requiresProofArguments = declaration?.let { sir ->
        runtimeParameters.count { it.sourceIndex >= sir.genericParameterCount } != sir.parameterTypes.size - sir.genericParameterCount
    } ?: false

    private val valueTypes = ConcurrentHashMap<RuntimeValueSite<SirValue>, RuntimeValueType>().apply {
        if (source is Source.Lifted) put(RuntimeValueSite(returned, emptyList()), resultType)
    }
    private val loops = ConcurrentHashMap<RuntimeValueSite<SirValue.Let>, RuntimePureLoop>()
    private val matchApplications = ConcurrentHashMap<RuntimeValueSite<SirValue.Apply>, RuntimeMatch>()
    private val stableFields = ConcurrentHashMap<RuntimeValueSite<SirValue.StableField>, CheckedNominalStableField>()
    private val emptyEliminationTypes = ConcurrentHashMap<RuntimeValueSite<SirValue>, Optional<RuntimeValueType>>()
    private val indexedRecursions = ConcurrentHashMap<RuntimeValueSite<SirValue.RecursorCall>, RuntimeIndexedRecursion>()
    private val calls = ConcurrentHashMap<RuntimeValueSite<SirValue.Call>, RuntimeCall>()
    private val indices = ConcurrentHashMap<Int, RuntimeIndex>()
    private val constructors = ConcurrentHashMap<Pair<RuntimeDataType, LName>, RuntimeConstructorShape>()
    val structuralMatch: RuntimeMatch? by lazy {
        source.body.structuralReturn?.let { match(it.match, valueScope, it) }
    }
    private val sizeType by lazy {
        snapshot.copy().runtimeType(CoreContext.empty, LymTerm.Const(CorePrelude.SIZE), runtimeTypes) as? RuntimeDataType
            ?: reject(name, "array length needs a supported Size layout")
    }

    private fun authoredInScope(term: LymTerm, depth: Int): LymTerm = when (source) {
        is Source.Installed -> source.instance.inScope(term, depth)
        is Source.Lifted -> source.expression.scope.rebase(term, depth)
    }

    // Checked expression facts already use the actual Core scope, including effect-only binders.
    private fun checkedInScope(term: LymTerm, depth: Int): LymTerm = instance?.inScope(term, depth) ?: term

    fun runtimeCall(call: SirValue.Call, scope: RuntimeValueScope = valueScope): RuntimeCall {
        val key = RuntimeValueSite(call, scope.bindings)
        return calls.computeIfAbsent(key) {
            val checked = source.body.runtimeCalls[key] ?: reject(name, "call site is outside the runtime value scope")
            checked.quotient?.let {
                return@computeIfAbsent it.resolve(checked.call, snapshot.copy(), runtimeTypes, scope.context, typeParameters) { term ->
                    checkedInScope(term, scope.context.size)
                }
            }
            val instanceLevels = call.universes.map { it.substituteParams(instance?.levels.orEmpty()).normalize() }
            val arguments = checked.call.genericArguments.map { authoredInScope(it, scope.context.size) }
            val scopedArguments = if (checked.target is ProgramBinding) {
                ScopedRuntimeArguments.ifOpen(scope.context, arguments, typeParameters, nominalSlots)
            } else {
                null
            }
            val generics = scopedArguments?.closed ?: arguments.map(LymTerm::closedRuntimeArgument)
            val checker by lazy(LazyThreadSafetyMode.NONE, snapshot::copy)
            resolveRuntimeCall(checked, instanceLevels, generics, snapshot, runtimeTypes, indexSources,
                forwardTypeArguments = typeParameters.isNotEmpty(), scopedArguments = scopedArguments,
                typeOfInstantiated = { type ->
                    checker.runtimeTypeArgument(scope.context, checkedInScope(type, scope.context.size), runtimeTypes, typeParameters,
                        nominalSlots)
                }) { index ->
                checker.runtimeTypeArgument(scope.context, arguments[index], runtimeTypes, typeParameters, nominalSlots)
            }
        }
    }

    fun recursiveCall(call: SirValue.RecursiveCall, scope: RuntimeValueScope): RuntimeCall {
        val structural = source.body.structuralReturn
        if (structural == null || RuntimeValueSite(call, scope.bindings) !in structural.calls) {
            reject(name, "recursive call needs a checked structural entry on the same induction family")
        }
        val subject = structural.subjectParameter
        val smaller = SirValue.Local(call.field)
        val type = runtimeSlot(subject)?.let { runtimeParameters[it].type }
        if (type == null || scope.localType(call.field) != type || checkedType(call, scope) != resultType) {
            reject(name, "recursive call changes the runtime layout of its subject or result")
        }
        val arguments = runtimeParameters.map { parameter ->
            when {
                parameter.sourceIndex == subject -> smaller
                parameter.sourceIndex < sir.genericParameterCount ->
                    SirValue.IndexUse(parameter.sourceIndex, (parameter.sourceIndex + 1).toString())
                else -> call.arguments[structural.argumentIndex(parameter.sourceIndex)]
            }
        }
        return RuntimeCall(this, arguments, openTypeSlots().associateWith(::RuntimeTypeParameter))
    }

    fun runtimeSlot(sourceIndex: Int, scope: RuntimeValueScope = valueScope): Int? = indexSlots[scope.parameterSource(sourceIndex)]

    /** Extend the checked lexical scope and give the data binding its erased layout. */
    fun bind(value: SirValue.Let, scope: RuntimeValueScope): Pair<RuntimeValueType?, RuntimeValueScope> {
        val type = authoredInScope(value.type, scope.context.size)
        if (value.initializer is SirValue.Ghost) return null to scope.inside(value).extend(type, null)
        val checker = snapshot.copy()
        val runtimeType = if (checker.isErasedRuntimeBinding(scope.context, type)) null else {
            checker.runtimeType(scope.context, type, runtimeTypes, typeParameters)
                ?: reject(name, "local binding needs a supported runtime layout")
        }
        return runtimeType to scope.inside(value).extend(type, runtimeType)
    }

    fun loop(value: SirValue.Let, scope: RuntimeValueScope): RuntimePureLoop? {
        val site = RuntimeValueSite(value, scope.bindings)
        val checked = source.body.loops[site] ?: return null
        return loops.computeIfAbsent(site) {
            val step = checked.step
            val headerStart = scope.inside(step).extend(authoredInScope(step.binders.single(), scope.context.size), null)
            val exitStart = scope.inside(value).extend(authoredInScope(value.type, scope.context.size), null)
            val header = checked.header.fold(headerStart) { local, binding -> bind(binding, local).second }
            val after = checked.output.fold(exitStart) { local, binding -> bind(binding, local).second }
            val retained = checked.header.indices.filter { position ->
                header.localSlot(headerStart.context.size - source.ambientDepth + position) != null
            }
            val guard = checked.guardBindings.lastOrNull()?.body ?: checked.header.lastOrNull()?.body ?: checked.step.body
            RuntimePureLoop(retained.map(checked.initial::get), header.runtimeLocals.drop(scope.runtimeLocals.size),
                header, checked.guardBindings.firstOrNull() ?: guard, guard, checked.guard, checked.guardArguments,
                checked.next, checked.stoppedBody,
                retained.map(checked.nextValues::get), checked.continuation, after)
        }
    }

    fun loopGuard(loop: RuntimePureLoop, scope: RuntimeValueScope): RuntimeControlMatch {
        val match = matchCases(loop.guardMatch, scope, null)
        if (loop.guardArguments.isEmpty()) return match
        val arguments = loop.guardArguments.map { operand ->
            when (operand) {
                is SirValue.Local, is SirValue.IndexUse -> RuntimeMatchArgument(typeOf(operand, scope), operand)
                else -> null
            }
        }
        return RuntimeControlMatch(match.subject, match.subjectType, applyMatchCases(match, arguments))
    }

    private fun applyMatchCases(match: RuntimeControlMatch, arguments: List<RuntimeMatchArgument?>): List<RuntimeMatchCase> {
        val forwarded = arguments.filterNotNull()
        return match.cases.map { branch ->
            val lambda = branch.body as SirValue.Lambda
            var inner = branch.scope.inside(lambda)
            for ((binder, argument) in lambda.binders.zip(arguments)) {
                inner = inner.extend(authoredInScope(binder, inner.context.size), argument?.type)
            }
            RuntimeMatchCase(branch.constructor, lambda.body, inner, forwarded)
        }
    }

    /** Enter the checked lambda spine without adding runtime slots for proofs or types. */
    fun bindLambda(value: SirValue.Lambda, scope: RuntimeValueScope): Pair<List<RuntimeCallable>, RuntimeValueScope> {
        var type = typeOf(value, scope)
        var inner = scope.inside(value)
        val layers = value.binders.map { binder ->
            val step = type as? RuntimeCallable ?: reject(name, "lambda has no supported runtime signature")
            type = step.result
            inner = inner.extend(authoredInScope(binder, inner.context.size), step.parameter)
            step
        }
        return layers to inner
    }

    fun typeOf(value: SirValue, scope: RuntimeValueScope = valueScope): RuntimeValueType = when (value) {
        is SirValue.Local -> scope.localType(value.index) ?: runtimeSlot(value.index, scope)?.let { runtimeParameters[it].type }
            ?: reject(name, "binding ${value.index + 1} has no runtime value source")
        is SirValue.IndexUse -> runtimeIndex(value).type
        is SirValue.Natural -> RuntimeDataType(value.family)
        is SirValue.Text, is SirValue.Constructor, is SirValue.Lambda, is SirValue.Match, is SirValue.StableField -> checkedType(value, scope)
        is SirValue.NominalUpcast -> checkedType(value, scope)
        is SirValue.SameRef -> RuntimeDataType(CorePrelude.BOOL)
        is SirValue.Projection -> {
            val projection = projectionOf(value, scope)
            checkNotNull(projection.receiverType.record).fields[projection.slot].type
        }
        is SirValue.Call -> if (forwardedOperand(value, scope) != null) checkedType(value, scope)
            else arrayLength(value, scope)?.type ?: runtimeCall(value, scope).resultType
        is SirValue.RecursorCall -> emptyEliminationType(value, scope) ?: indexedRecursionOf(value, scope)?.worker?.resultType
            ?: reject(name, "explicit eliminator '${value.name}' needs a checked runtime lowering")
        is SirValue.Let -> {
            val checked = loop(value, scope)
            if (checked == null) {
                val (_, bodyScope) = bind(value, scope)
                typeOf(value.body, bodyScope)
            } else typeOf(checked.continuation, checked.after)
        }
        is SirValue.Proof -> reject(name, "proof operand has no runtime value")
        is SirValue.TypeValue -> reject(name, "type operand has no runtime value")
        is SirValue.Ghost -> reject(name, "ghost operand has no runtime value")
        is SirValue.MatchedValue -> scope.matchedType(value.match) ?: reject(name, "matched value is outside its runtime case")
        is SirValue.RecursiveCall -> recursiveCall(value, scope).resultType
        is SirValue.Apply -> arrayRead(value, scope)?.receiverType?.array?.element ?: application(value, scope).result
    }

    private fun checkedType(value: SirValue, scope: RuntimeValueScope): RuntimeValueType =
        valueTypes.computeIfAbsent(RuntimeValueSite(value, scope.bindings)) { site ->
            val type = source.body.valueTypes[site] ?: reject(name, "value is outside its checked runtime scope")
            snapshot.copy().runtimeType(scope.context, checkedInScope(type, scope.context.size), runtimeTypes, typeParameters, nominalSlots)
                ?: reject(name, "value has no supported runtime type")
        }

    /** A checked empty elimination with an erased proof subject needs only its actual result layout. */
    fun emptyEliminationType(value: SirValue, scope: RuntimeValueScope): RuntimeValueType? {
        if (value !is SirValue.Match && value !is SirValue.RecursorCall) return null
        val site = RuntimeValueSite(value, scope.bindings)
        val subject = source.body.emptyEliminationSubjects[site] ?: return null
        return emptyEliminationTypes.computeIfAbsent(site) {
            val subjectType = checkedInScope(subject, scope.context.size)
            if (snapshot.copy().isProposition(scope.context, subjectType)) Optional.of(checkedType(value, scope))
            else Optional.empty()
        }.orElse(null)
    }

    /** Resolve the retained index and branch from the checked recursor application. */
    fun indexedRecursionOf(value: SirValue.RecursorCall, scope: RuntimeValueScope): RuntimeIndexedRecursion? {
        val site = RuntimeValueSite(value, scope.bindings)
        val checked = source.body.erasedRecursions[site] ?: return null
        indexedRecursions[site]?.let { return it }
        val checker = snapshot.copy()
        val recursor = checked.recursor
        val index = value.arguments[recursor.indexArgumentOffset]
        val branch = value.arguments[recursor.caseArgumentOffset] as SirValue.Lambda

        val indexType = typeOf(index, scope)
        val resultType = checkedType(value, scope)
        val worker = RuntimeIndexedRecursor(recursor.recursorName.child("\$indexedWorker"), indexType, resultType)
        fun checkedTerm(context: CoreContext, term: LymTerm): LymTerm = checkedInScope(term, context.size)
        fun layout(context: CoreContext, type: LymTerm): RuntimeValueType? =
            checker.runtimeType(context, type, runtimeTypes, typeParameters)

        val motiveIndex = checkedTerm(scope.context, checked.motiveIndexType)
        val atIndex = scope.context.extend(null, motiveIndex)
        val atWitness = atIndex.extend(null, checkedTerm(atIndex, checked.motiveWitnessType))
        if (layout(scope.context, motiveIndex) != indexType || layout(atWitness, checkedTerm(atWitness, checked.motiveResultType)) != resultType) {
            reject(name, "erased recursion needs one supported runtime layout for every index and result")
        }

        var inner = scope.inside(branch)
        for ((position, binder) in branch.binders.withIndex()) {
            val type = authoredInScope(binder, inner.context.size)
            val expected = when (position) {
                checked.shape.indexField -> indexType
                checked.shape.recursiveField -> null
                else -> worker.callbackType
            }
            if (expected != null && layout(inner.context, type) != expected) {
                reject(name, "erased recursion changes a retained branch binder's runtime layout")
            }
            inner = inner.extend(type, expected)
        }
        val resolved = RuntimeIndexedRecursion(worker, index, branch, inner)
        return indexedRecursions.putIfAbsent(site, resolved) ?: resolved
    }

    fun construction(value: SirValue.Constructor, scope: RuntimeValueScope): RuntimeConstruction {
        val type = checkedType(value, scope) as? RuntimeDataType ?: reject(name, "constructor needs a data type")
        val constructor = constructorOf(type, value.name)
            ?: reject(name, "constructor '${value.name}' needs a runtime field layout")
        return runtimeConstruction(value, type, constructor)
            ?: reject(name, "constructor '${value.name}' changes the checked boundary between type arguments and fields")
    }

    fun match(value: SirValue.Match, scope: RuntimeValueScope): RuntimeMatch = match(value, scope, null)

    private fun match(value: SirValue.Match, scope: RuntimeValueScope, structural: CheckedStructuralReturn?): RuntimeMatch {
        val match = matchCases(value, scope, structural)
        val result = if (structural != null) resultType else checkedType(value, scope)
        return RuntimeMatch(match.subject, match.subjectType, result, match.cases)
    }

    private fun matchCases(
        value: SirValue.Match, scope: RuntimeValueScope, structural: CheckedStructuralReturn?,
    ): RuntimeControlMatch {
        val type = typeOf(value.subject, scope) as? RuntimeDataType ?: reject(name, "match needs a runtime data subject")
        if (type.name != value.family || type.array != null || value.cases.isEmpty()) {
            reject(name, "match requires a supported runtime case layout")
        }
        val cases = value.cases.map { branch ->
            val positions = source.body.caseFields.getValue(branch)
            val constructor = constructorOf(type, branch.constructor)
                ?: reject(name, "constructor '${branch.constructor}' needs a runtime field layout")
            val byBinder = constructor.fields.associate { field -> positions[field.sourceIndex] to field.type }
            var inner = scope.inside(branch, type)
            for ((binder, logicalType) in branch.binders.withIndex()) {
                // Recursive hypotheses and erased fields only extend the logical context.
                inner = inner.extend(authoredInScope(logicalType, inner.context.size), byBinder[binder])
            }
            val body = if (structural != null && structural.otherParameters.isNotEmpty()) {
                val closure = branch.body as SirValue.Lambda
                inner = forwardCaseParameters(closure, structural.otherParameters, inner)
                closure.body
            } else branch.body
            RuntimeMatchCase(constructor, body, inner)
        }
        return RuntimeControlMatch(value.subject, type, cases)
    }

    private fun forwardCaseParameters(value: SirValue.Lambda, parameters: List<Int>, scope: RuntimeValueScope): RuntimeValueScope {
        var type = typeOf(value, scope)
        var inner = scope.inside(value)
        for ((parameter, binder) in parameters.zip(value.binders)) {
            val step = type as? RuntimeCallable ?: reject(name, "recursive case has no supported runtime signature")
            val incoming = runtimeSlot(parameter)?.let { runtimeParameters[it].type }
            if (incoming != step.parameter) reject(name, "recursive case changes a parameter's runtime layout")
            inner = inner.forward(authoredInScope(binder, inner.context.size), parameter)
            type = step.result
        }
        if (type != resultType) reject(name, "recursive case changes the result's runtime layout")
        return inner
    }

    fun runtimeIndex(use: SirValue.IndexUse): RuntimeIndex = indices.computeIfAbsent(use.index) { index ->
        runtimeSlot(index)?.let { slot ->
            return@computeIfAbsent RuntimeIndex.Parameter(slot, runtimeParameters[slot].type)
        }
        val specialization = instance ?: missingIndexValue(name, use)
        val value = specialization.generics.getOrNull(index)?.let(indexSources::constant)
        if (value != null) {
            val checker = snapshot.copy()
            val logicalType = checker.infer(CoreContext.empty, value)
            val type = checker.runtimeType(CoreContext.empty, logicalType, runtimeTypes) as? RuntimeDataType
                ?: reject(name, "type index '${use.spelling}' needs a supported runtime data type")
            return@computeIfAbsent RuntimeIndex.Constant(checker.runtimeConstant(type, value, runtimeTypes)
                ?: reject(name, "type index '${use.spelling}' needs a runtime layout for its constant"))
        }
        val source = indexSources.arrayLength(specialization.binding, index) ?: missingIndexValue(name, use)
        val receiver = SirValue.Local(source.receiverIndex)
        val sourceType = typeOf(receiver)
        val slot = source.stableSlot ?: return@computeIfAbsent lengthOf(receiver, source.family, sourceType)
        val owner = sourceType as? RuntimeNominalType ?: reject(name, "array length needs a nominal receiver")
        lengthOf(receiver, source.family, owner.stableFieldType(slot), CheckedNominalStableField(owner, slot))
    }

    fun application(value: SirValue.Apply, scope: RuntimeValueScope): RuntimeApplication {
        val callable = typeOf(value.function, scope) as? RuntimeCallable
            ?: reject(name, "application needs a runtime function value")
        return runtimeApplication(callable, value.arguments) ?: reject(name, "application exceeds the checked runtime signature")
    }

    /** Enter a selected arm directly when its entire lambda only forwards erased or already evaluated operands. */
    fun matchApplication(value: SirValue.Apply, scope: RuntimeValueScope): RuntimeMatch? {
        val selected = value.function as? SirValue.Match ?: return null
        if (selected.cases.isEmpty() || value.arguments.isEmpty() || selected.cases.any {
                (it.body as? SirValue.Lambda)?.binders?.size != value.arguments.size
            }) return null
        val site = RuntimeValueSite(value, scope.bindings)
        matchApplications[site]?.let { return it }
        val signature = typeOf(selected, scope)
        var result = signature
        val arguments = value.arguments.map { operand ->
            val step = (result as? RuntimeCallable)?.takeIf { it.effectApplications == 0 } ?: return null
            result = step.result
            val parameter = step.parameter ?: return@map null
            if (operand !is SirValue.Local && operand !is SirValue.IndexUse && operand !is SirValue.MatchedValue) return null
            if (typeOf(operand, scope) != parameter) return null
            RuntimeMatchArgument(parameter, operand)
        }
        val match = matchCases(selected, scope, null)
        if (match.cases.any { typeOf(it.body, it.scope) != signature }) return null
        val applied = RuntimeMatch(match.subject, match.subjectType, result, applyMatchCases(match, arguments))
        return matchApplications.putIfAbsent(site, applied) ?: applied
    }

    /** A checked proof elimination may forward data only at matching concrete call-site layouts. */
    fun forwardedOperand(call: SirValue.Call, scope: RuntimeValueScope): SirValue? {
        val operand = source.body.runtimeCalls[RuntimeValueSite(call, scope.bindings)]?.forwardedOperand ?: return null
        if (typeOf(operand, scope) != checkedType(call, scope)) {
            reject(name, "proof elimination in '${call.name}' changes the runtime layout of its forwarded argument")
        }
        return operand
    }

    /** A call whose published binding explicitly provides native array length. */
    fun arrayLength(call: SirValue.Call, scope: RuntimeValueScope = valueScope): RuntimeArrayLength? {
        val binding = arrayBinding(call, scope, ArrayOperation.LENGTH) ?: return null
        val receiver = call.arguments.single()
        return lengthOf(receiver, binding.receiverFamily, typeOf(receiver, scope))
    }

    fun arrayTabulation(call: SirValue.Call, scope: RuntimeValueScope = valueScope): RuntimeArrayTabulation? {
        val layout = arrayBinding(call, scope, ArrayOperation.TABULATE)?.layout ?: return null
        val target = runtimeCall(call, scope).target
        val type = target.resultType as? RuntimeDataType
            ?: reject(name, "tabulation needs an array result")
        val (length, callback) = call.arguments
        val callable = typeOf(callback, scope) as? RuntimeCallable
            ?: reject(name, "tabulation needs a runtime callback")
        val index = callable.parameter as? RuntimeDataType
        if (type.name != layout.family || type.array?.element != callable.result ||
            typeOf(length, scope) != sizeType || index?.record?.fields?.singleOrNull() != RuntimeField(0, sizeType)) {
            reject(name, "tabulation changes the checked array or callback layout")
        }
        return RuntimeArrayTabulation(type, sizeType, length, callable, callback)
    }

    private fun arrayBinding(call: SirValue.Call, scope: RuntimeValueScope, operation: ArrayOperation): CheckedArrayBinding? =
        (source.body.runtimeCalls[RuntimeValueSite(call, scope.bindings)]?.target as? ProgramBinding)
            ?.arrayBinding?.takeIf { it.operation == operation }

    private fun lengthOf(
        receiver: SirValue, family: LName, receiverType: RuntimeValueType?, projection: CheckedNominalStableField? = null,
    ): RuntimeArrayLength {
        val type = receiverType as? RuntimeDataType
            ?: reject(name, "array length needs a data receiver")
        if (type.name != family || (type.array == null && type.indexedArray == null)) {
            reject(name, "array length changes the checked receiver layout")
        }
        return RuntimeArrayLength(type, receiver, sizeType, projection)
    }

    /** A saturated use of a declaration whose read equations were checked when it was installed. */
    fun arrayRead(value: SirValue.Apply, scope: RuntimeValueScope = valueScope): RuntimeArrayRead? {
        val call = value.function as? SirValue.Call ?: return null
        val layout = arrayBinding(call, scope, ArrayOperation.READ)?.layout ?: return null
        if (value.arguments.size != 1) return null
        val (receiver, index) = call.arguments
        val type = typeOf(receiver, scope) as? RuntimeDataType
            ?: reject(name, "array read needs a data receiver")
        if (type.name != layout.family || type.array == null) reject(name, "array read changes the checked receiver layout")
        return RuntimeArrayRead(type, receiver, index)
    }

    /** A saturated use of a declaration with checked persistent replacement equations. */
    fun arrayUpdate(value: SirValue.Apply, scope: RuntimeValueScope = valueScope): RuntimeArrayUpdate? {
        val call = value.function as? SirValue.Call ?: return null
        val layout = arrayBinding(call, scope, ArrayOperation.UPDATE)?.layout ?: return null
        if (value.arguments.size != 1) return null
        val (receiver, index, replacement) = call.arguments
        val type = typeOf(receiver, scope) as? RuntimeDataType
            ?: reject(name, "array update needs a data receiver")
        val update = RuntimeArrayUpdate(type, receiver, index, replacement)
        if (type.name != layout.family || type.array?.element != typeOf(replacement, scope) ||
            typeOf(index, scope) != update.indexType || typeOf(value, scope) != type) {
            reject(name, "array update changes the checked array or replacement layout")
        }
        return update
    }

    fun projectionOf(value: SirValue.Projection, scope: RuntimeValueScope = valueScope): RuntimeProjection {
        val type = typeOf(value.receiver, scope) as? RuntimeDataType
            ?: reject(name, "receiver of '${value.field.projection}' has no runtime record shape")
        val family = snapshot.environment.lookupInductive(type.name) as? LRecordClass
            ?: reject(name, "receiver of '${value.field.projection}' has no runtime record shape")
        return type.retainedProjection(family, value.field)
            ?: reject(name, "field '${value.field.projection}' has no runtime value")
    }

    fun stableFieldOf(value: SirValue.StableField, scope: RuntimeValueScope = valueScope): CheckedNominalStableField =
        stableFields.computeIfAbsent(RuntimeValueSite(value, scope.bindings)) { site ->
            val read = source.body.stableFields[site] ?: reject(name, "stable field is outside its checked runtime scope")
            val receiverType = checkedInScope(read.receiverType, scope.context.size)
            val owner = runtimeTypes.nominalLayouts.resolveScoped(scope.context, receiverType, nominalSlots)
                ?: reject(name, "stable field receiver has no supported runtime nominal type")
            if (typeOf(value.receiver, scope) !== owner || owner.stableFieldType(read.slot) != typeOf(value, scope)) {
                reject(name, "stable field changes its checked receiver or result layout")
            }
            CheckedNominalStableField(owner, read.slot)
        }

    fun nominalUpcastOf(value: SirValue.NominalUpcast, scope: RuntimeValueScope = valueScope): CheckedNominalConversion {
        val view = source.body.nominalUpcasts[RuntimeValueSite(value, scope.bindings)]
            ?: reject(name, "upcast is outside its checked runtime scope")
        val source = runtimeTypes.nominalLayouts.resolveMonomorphic(view.sourceType)
            ?: reject(name, "upcast source has no supported runtime nominal type")
        val target = runtimeTypes.nominalLayouts.resolveMonomorphic(view.targetType)
            ?: reject(name, "upcast target has no supported runtime nominal type")
        if (typeOf(value.receiver, scope) !== source) reject(name, "upcast changes its checked receiver layout")
        return CheckedNominalConversion(value.receiver, source, target)
    }

    /** Check the runtime bodies reached by erasure. Intrinsic calls already have checked parameter and result layouts. */
    @JvmSynthetic
    internal fun checkExecutableClosure() {
        val pending = ArrayDeque(listOf(this@PureRuntimeFunction))
        val visited = hashSetOf<PureRuntimeFunction>()
        while (pending.isNotEmpty()) {
            val function = pending.removeFirst()
            if (function.intrinsic != null || !visited.add(function)) continue
            val match = function.structuralMatch
            if (match == null) function.checkValueSources(function.returned, function.valueScope, pending)
            else function.checkMatchSources(match, function.valueScope, pending)
        }
    }

    private fun checkMatchSources(
        match: RuntimeControlMatch, scope: RuntimeValueScope, pending: ArrayDeque<PureRuntimeFunction>, iteration: RuntimePureLoop? = null,
    ) {
        checkValueSources(match.subject, scope, pending)
        for (branch in match.cases) {
            for (argument in branch.forwarded) checkValueSources(argument.operand, scope, pending)
            checkValueSources(branch.body, branch.scope, pending, iteration)
        }
    }

    private fun checkValueSources(
        value: SirValue, scope: RuntimeValueScope, pending: ArrayDeque<PureRuntimeFunction>, iteration: RuntimePureLoop? = null,
    ) {
        if (iteration != null) {
            if (value === iteration.next) {
                for (operand in iteration.nextValues) checkValueSources(operand, scope, pending)
                return
            }
            if (value === iteration.exit) return
            if (value === iteration.guard) return checkMatchSources(loopGuard(iteration, scope), scope, pending, iteration)
        }
        when (value) {
            is SirValue.Let -> {
                val checked = loop(value, scope)
                if (checked != null) {
                    for (operand in checked.initial) checkValueSources(operand, scope, pending)
                    checkValueSources(checked.step, checked.header, pending, checked)
                    return checkValueSources(checked.continuation, checked.after, pending, iteration)
                }
                val (type, bodyScope) = bind(value, scope)
                if (type != null) checkValueSources(value.initializer, scope, pending)
                checkValueSources(value.body, bodyScope, pending, iteration)
            }
            is SirValue.Constructor -> {
                for (operand in construction(value, scope).operands) checkValueSources(operand, scope, pending)
            }
            is SirValue.Projection -> {
                projectionOf(value, scope)
                checkValueSources(value.receiver, scope, pending)
            }
            is SirValue.StableField -> {
                stableFieldOf(value, scope)
                checkValueSources(value.receiver, scope, pending)
            }
            is SirValue.NominalUpcast -> {
                nominalUpcastOf(value, scope)
                checkValueSources(value.receiver, scope, pending)
            }
            is SirValue.SameRef -> {
                checkValueSources(value.left, scope, pending)
                checkValueSources(value.right, scope, pending)
            }
            is SirValue.Call -> {
                forwardedOperand(value, scope)?.let { return checkValueSources(it, scope, pending) }
                arrayLength(value, scope)?.let { return checkValueSources(it.receiver, scope, pending) }
                arrayTabulation(value, scope)?.let {
                    checkValueSources(it.length, scope, pending)
                    return checkValueSources(it.callback, scope, pending)
                }
                val call = runtimeCall(value, scope)
                val local = call.target as? PureRuntimeFunction
                if (local != null) pending.addLast(local)
                for (argument in call.arguments) checkValueSources(argument, scope, pending)
            }
            is SirValue.Lambda -> {
                val (_, bodyScope) = bindLambda(value, scope)
                checkValueSources(value.body, bodyScope, pending)
            }
            is SirValue.Match -> if (emptyEliminationType(value, scope) == null) {
                checkMatchSources(match(value, scope), scope, pending, iteration)
            }
            is SirValue.RecursorCall -> {
                val recursion = indexedRecursionOf(value, scope)
                if (recursion == null) typeOf(value, scope) else {
                    checkValueSources(recursion.index, scope, pending)
                    checkValueSources(recursion.branch.body, recursion.branchScope, pending)
                }
            }
            is SirValue.RecursiveCall -> {
                for (argument in recursiveCall(value, scope).arguments) checkValueSources(argument, scope, pending)
            }
            is SirValue.Apply -> {
                matchApplication(value, scope)?.let { return checkMatchSources(it, scope, pending) }
                arrayUpdate(value, scope)?.let {
                    checkValueSources(it.receiver, scope, pending)
                    checkValueSources(it.index, scope, pending)
                    return checkValueSources(it.replacement, scope, pending)
                }
                val read = arrayRead(value, scope)
                if (read == null) {
                    val applied = application(value, scope)
                    checkValueSources(value.function, scope, pending)
                    for (argument in applied.arguments) checkValueSources(argument, scope, pending)
                } else {
                    checkValueSources(read.receiver, scope, pending)
                    checkValueSources(read.index, scope, pending)
                }
            }
            else -> typeOf(value, scope)
        }
    }

    private fun constructorOf(type: RuntimeDataType, name: LName): RuntimeConstructorShape? {
        val key = type to name
        constructors[key]?.let { return it }
        val fields = snapshot.copy().runtimeConstructorFields(type, name, runtimeTypes) ?: return null
        val constructor = RuntimeConstructorShape(name, fields)
        return constructors.putIfAbsent(key, constructor) ?: constructor
    }

    /** A scalar host adapter has to supply every field of the checked constructors. */
    fun scalarConstructorsOf(classifier: String): List<RuntimeConstructorShape>? {
        val checker = snapshot.copy()
        val name = LName(classifier)
        val type = checker.runtimeType(CoreContext.empty, LymTerm.Const(name), runtimeTypes) as? RuntimeDataType ?: return null
        if (type.shape != null) return null
        val family = checkNotNull(snapshot.environment.lookupInductive(name))
        val fieldCounts = family.recursor.constructorCases.associate { it.constructorName to it.fieldCount }
        return java.util.List.copyOf(family.constructors.map { constructor ->
            val shape = constructorOf(type, constructor.name) ?: return null
            if (shape.fields.size != fieldCounts.getValue(constructor.name)) return null
            shape
        })
    }

    override fun equals(other: Any?): Boolean = this === other || other is PureRuntimeFunction &&
        source == other.source && snapshot === other.snapshot

    override fun hashCode(): Int = 31 * System.identityHashCode(snapshot) + source.hashCode()

    internal companion object {
        @JvmSynthetic
        fun create(
            instance: RuntimeInstantiation,
            snapshot: LymKernel,
            runtimeTypes: RuntimeTypeBindings,
            indexSources: IndexValueSources,
        ): PureRuntimeFunction {
            val binding = instance.binding
            val sir = binding.sir
            val checker = snapshot.copy()
            val definition = checkNotNull(snapshot.environment.lookup(sir.name))
            if (definition.transparency != CoreTransparency.TRANSPARENT) reject(sir.name, "checked implementation cannot compute")
            var context = instance.ambientContext
            val ordinary = ArrayList<RuntimeParameter>()
            val captured = ArrayList<RuntimeParameter>()
            val typeParameters = instance.scopedArguments?.typeParameters.orEmpty().toMutableMap()
            val nominalSlots = instance.scopedArguments?.nominalSlots.orEmpty() +
                (0 until sir.genericParameterCount).associateBy { context.size + it }
            val captures = indexSources.capturedIndices(binding)
            if (binding.body.structuralReturn?.varyingIndices.orEmpty().any { it in binding.referencedIndexBinders }) {
                reject(sir.name, "recursive call cannot retain a changing family index as runtime data")
            }
            fun carrier(index: Int, domain: LymTerm): RuntimeParameter {
                return RuntimeParameter(index, runtimeParameterType(checker, context, domain, runtimeTypes, sir.name, index,
                    typeParameters, nominalSlots))
            }
            for ((index, type) in sir.parameterTypes.withIndex()) {
                val domain = instance.inScope(type, context.size)
                if (index < sir.genericParameterCount) {
                    val known = instance.checkedEntryArgument(checker, context, index, domain)
                    if (index in instance.openTypes && checker.isGenericRuntimeTypeBinder(context, domain)) {
                        typeParameters[context.size] = index
                    }
                    if (index in captures && known?.let(indexSources::constant) == null) {
                        captured.add(carrier(index, domain))
                    }
                } else if (index !in sir.ghostParameters && !checker.isErasedRuntimeBinding(context, domain)) {
                    ordinary.add(carrier(index, domain))
                }
                context = context.extend(null, domain)
            }
            val result = checker.runtimeType(context, instance.inScope(sir.returnType, context.size), runtimeTypes, typeParameters,
                nominalSlots)
                ?: reject(sir.name, "result has no supported runtime data type")
            val ordinaryByIndex = ordinary.associateBy { it.sourceIndex }
            val aliases = buildMap {
                for ((index, type) in captured) {
                    val slot = instance.ordinaryAliases[index] ?: continue
                    if (ordinaryByIndex[slot]?.type == type) put(index, slot)
                }
            }
            return PureRuntimeFunction(Source.Installed(instance), snapshot, ordinary + captured.filterNot { it.sourceIndex in aliases },
                result, context, runtimeTypes, indexSources, aliases, typeParameters, nominalSlots)
        }

        fun lift(
            name: LName, expression: CheckedPureExpression, snapshot: LymKernel,
            runtimeTypes: RuntimeTypeBindings, indexSources: IndexValueSources,
            typeParameters: Map<Int, Int>, nominalSlots: Map<Int, Int>,
        ): PureRuntimeFunction {
            val scope = expression.scope
            val context = scope.context
            val checker = snapshot.copy()
            val parameters = expression.captures.map { index ->
                val slot = checkNotNull(scope.coreSlot(index, context.size)) { "lambda capture is outside its checked source scope" }
                val relative = context.size - 1 - slot
                val domain = checkNotNull(context.lookup(relative)).type.weaken(relative + 1)
                RuntimeParameter(index, runtimeParameterType(checker, context, domain, runtimeTypes, name, index,
                    typeParameters, nominalSlots))
            }
            val resultType = expression.body.valueTypes.getValue(RuntimeValueSite(expression.value, emptyList()))
            val result = checker.runtimeType(context, resultType, runtimeTypes, typeParameters, nominalSlots) as? RuntimeCallable
                ?: reject(name, "lambda has no supported runtime signature")
            return PureRuntimeFunction(Source.Lifted(name, expression), snapshot, parameters, result,
                context, runtimeTypes, indexSources, emptyMap(), typeParameters, nominalSlots)
        }
    }
}

private fun runtimeParameterType(
    checker: LymKernel, context: CoreContext, domain: LymTerm, types: RuntimeTypeBindings, name: LName, index: Int,
    typeParameters: Map<Int, Int>, nominalSlots: Map<Int, Int> = typeParameters,
): RuntimeValueType = checker.runtimeType(context, domain, types, typeParameters, nominalSlots)
    ?: reject(name, "parameter ${index + 1} has no supported runtime data type")

class CheckedPureInvocation private constructor(
    private val name: LName,
    arguments: List<LymTerm>,
    private val application: LymTerm,
    private val type: LymTerm,
    private val implementation: LymKernel,
    private val visibleNames: Set<LName>,
    private val runtimeTypes: RuntimeTypeBindings,
) {
    val arguments: List<LymTerm> = java.util.List.copyOf(arguments)

    fun normalizeCall(): LymTerm = implementation.copy().normalize(CoreContext.empty, type, application)

    fun certify(result: LymTerm): PureResultCertificate {
        checkInput(name, result, visibleNames)
        val checker = implementation.copy()
        val context = CoreContext.empty
        checker.checkTerm(context, result, type)
        checker.checkDataValue(name, result, type, runtimeTypes)
        val sort = checker.whnf(context, checker.infer(context, type)) as LymTerm.Sort
        if (!checker.isDefEq(context, type, application, result)) {
            reject(name, "submitted result differs from the checked call")
        }
        val proposition = CorePrelude.eqType(type, application, result, sort.level)
        val proof = CorePrelude.eqRefl(type, application, sort.level)
        checker.checkTerm(context, proof, proposition)
        val axioms = checker.environment.trustedAxiomsOf(termDependencies(proposition, proof))
        return PureResultCertificate.issue(this, result, proposition, proof, axioms)
    }

    internal companion object {
        @JvmSynthetic
        fun create(
            name: LName,
            arguments: List<LymTerm>,
            application: LymTerm,
            type: LymTerm,
            implementation: LymKernel,
            visibleNames: Set<LName>,
            runtimeTypes: RuntimeTypeBindings,
        ): CheckedPureInvocation = CheckedPureInvocation(
            name, arguments, application, type, implementation, visibleNames, runtimeTypes,
        )
    }
}

class PureResultCertificate private constructor(
    val invocation: CheckedPureInvocation,
    val result: LymTerm,
    val proposition: LymTerm,
    val proof: LymTerm,
    val axioms: Set<LName>,
) {
    internal companion object {
        @JvmSynthetic
        fun issue(
            invocation: CheckedPureInvocation,
            result: LymTerm,
            proposition: LymTerm,
            proof: LymTerm,
            axioms: Set<LName>,
        ): PureResultCertificate = PureResultCertificate(invocation, result, proposition, proof, axioms)
    }
}

private fun reject(name: LName, reason: String): Nothing =
    throw CoreKernelException("execution entry '$name': $reason")

internal fun checkInput(name: LName, term: LymTerm, visibleNames: Set<LName>) {
    if (term.maxLooseBVarIndex >= 0 || term.maxUniverseParameterId >= 0) {
        reject(name, "arguments and results must be closed")
    }
    val hidden = termDependencies(term, null).firstOrNull { it !in visibleNames }
    if (hidden != null) reject(name, "input refers to unavailable declaration '$hidden'")
}

/** A closed neutral term may be valid in logic without supplying a runtime value. */
private fun LymKernel.checkDataValue(entry: LName, term: LymTerm, expectedType: LymTerm, runtimeTypes: RuntimeTypeBindings) {
    dataValueProblem(term, expectedType, runtimeTypes)?.let { reject(entry, it) }
}

internal fun LymKernel.dataValueProblem(term: LymTerm, expectedType: LymTerm, runtimeTypes: RuntimeTypeBindings): String? {
    val pending = ArrayDeque(listOf(term to expectedType))
    val context = CoreContext.empty
    while (pending.isNotEmpty()) {
        val (value, logicalType) = pending.removeLast()
        if (value is LymTerm.Literal) continue
        val type = whnf(context, logicalType)
        if (type is LymTerm.Pi && value is LymTerm.Lam) continue
        var typeHead = type
        while (typeHead is LymTerm.App) typeHead = typeHead.function
        val family = (typeHead as? LymTerm.Const)?.let { environment.lookupInductive(it.name) }
            ?: return "runtime value has an unsupported type"
        if (runtimeTypes.nominalLayouts.contains(family.name)) {
            return "runtime nominal value needs a reference to a checked allocation"
        }

        val (constant, operands) = value.constantApplication()
            ?: return "runtime input must be a concrete constructor value of '${family.name}'"
        val constructor = family.constructors.singleOrNull { it.name == constant.name }
            ?: return "runtime input must be a concrete constructor value of '${family.name}'"
        val ghosts = runtimeTypes.ghostsOf(constructor.name)
        val levels = constructor.declaration.universeParameters.zip(constant.levels).toMap()
        var signature = constructor.type.instantiateLevels(levels)
        for ((index, operand) in operands.withIndex()) {
            val binder = signature as LymTerm.Pi
            if (index >= family.parameterCount && index !in ghosts && !isErasedRuntimeBinding(context, binder.domain)) {
                pending.addLast(operand to binder.domain)
            }
            signature = binder.codomain.instantiateArguments(listOf(operand))
        }
    }
    return null
}
