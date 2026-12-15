package lymc.installation

import java.math.BigInteger
import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.dataUniverse
import lymc.core.instantiateArguments
import lymc.core.instantiateLevels
import lymc.core.isTypeBinding
import lymc.core.leq
import lymc.core.level
import lymc.core.max
import lymc.core.normalize
import lymc.core.prop
import lymc.core.succ
import lymc.core.substituteParams
import lymc.core.termDependencies
import lymc.core.type
import lymc.core.universeParam
import lymc.core.weaken
import lymc.signature.NominalFieldName
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalExceptionView
import lymc.sir.NominalObservation
import lymc.sir.NominalUpcast
import lymc.sir.NominalParentShape
import lymc.sir.ReferenceProtocol
import lymc.sir.NominalParameter
import lymc.sir.NominalStableFieldOperand
import lymc.sir.NominalStorage
import lymc.sir.RecordFieldBinding
import lymc.sir.SirHeapReceiver
import lymc.sir.SirValue
import lymc.sir.isEffectStaticDataType
import lymc.sir.nominalTypeHead
import lymc.sir.preludeText

internal typealias StableFieldResolver = (CoreContext, LymTerm, String) -> NominalStableFieldOperand?
internal typealias NominalUpcastResolver = (CoreContext, LymTerm, LymTerm) -> CheckedNominalUpcast?

internal data class CheckedStableFieldRead(val receiverType: LymTerm, val slot: Int)

/** Recover the operand of the exact installed getter without reducing away the read. */
internal fun checkStableFieldRead(
    value: SirValue.StableField, term: LymTerm, context: CoreContext, kernel: LymKernel,
    resolve: StableFieldResolver, reject: (String) -> Nothing, checkReceiver: (SirValue, LymTerm) -> Unit,
): CheckedStableFieldRead {
    val application = term as? LymTerm.App ?: reject("stable field read omits its receiver")
    val receiver = application.argument
    val receiverType = kernel.whnf(context, kernel.infer(context, receiver))
    val field = resolve(context, receiverType, value.field.spelling)
    if (field == null || field.field != value.field || application.function != field.accessor) {
        reject("stable field read does not apply the installed getter of '${value.field.owner}.${value.field.spelling}'")
    }
    checkReceiver(value.receiver, receiver)
    return CheckedStableFieldRead(receiverType, field.slot)
}

class CheckedNominalField internal constructor(
    val spelling: String,
    val type: LymTerm,
    val key: LymTerm,
    val privateToOwner: Boolean,
    val storageOwner: LName,
)

class CheckedStableField internal constructor(
    val receiverOwner: LName,
    val spelling: String,
    val type: LymTerm,
    val getter: LymTerm.Const,
    val privateToOwner: Boolean,
    val storageOwner: LName,
    val storageSlot: Int,
)

class CheckedNominalStableLayout internal constructor(
    val type: LymTerm.Const,
    val initializer: LymTerm.Const,
    internal val classViews: LymTerm.Const,
    val parentView: LymTerm.Const?,
    internal val parentMetadata: LymTerm.Const?,
    internal val metadataAccessor: LymTerm.Const,
    fields: List<CheckedStableField>,
) {
    val fields: List<CheckedStableField> = java.util.List.copyOf(fields)
}

internal class CheckedNominalStorage(
    val bodyType: LymTerm.Const,
    val bodyConstructor: LymTerm.Const,
    val descriptor: LymTerm.Const,
    val separatedFieldLayout: LymTerm.Const,
    val bodyAccessors: List<LymTerm.Const> = emptyList(),
    val bodyInitializer: LymTerm.Const? = null,
)

internal data class NominalLayoutEvidence(val descriptor: LName, val theorem: LName)

/** The source reference type and, when owned or public, its checked heap layout. */
class CheckedNominalClass internal constructor(
    val name: LName,
    val referenceConstructor: LymTerm.Const,
    val addressAccessor: LymTerm.Const,
    private val storage: CheckedNominalStorage?,
    val stable: CheckedNominalStableLayout?,
    val constructor: NominalParentShape,
    internal val parent: CheckedNominalClass?,
    typeParameters: List<CoreBinding>,
    val storageUniverse: CoreLevel,
    mutableArguments: List<Int>,
    fields: List<CheckedNominalField>,
    generatedNames: Set<LName>,
    parentArguments: List<CheckedParentArgument>? = null,
    internal val importedInterface: Boolean = false,
    parentInitializers: Set<LName> = emptySet(),
    internal val virtualAllocationDescriptor: LymTerm.Const? = null,
    private val heapRankParameter: CoreLevel.Param? = null,
    val opaqueConstructor: LName? = null,
    referenceNames: Set<LName> = generatedNames,
    val indexed: Boolean = false,
    internal val parentType: LymTerm? = parent?.let { LymTerm.Const(it.name) },
    inheritedFields: List<CheckedNominalField> = emptyList(),
    val referenceProtocol: ReferenceProtocol? = null,
    observations: List<NominalObservation> = emptyList(),
    observationLayout: List<CheckedNominalField> = fields,
    /** Checked inputs for committing private layouts and member owners to an implementation identity. */
    internal val sourceRecipe: NominalClassRecipe? = null,
) {
    val observations: List<NominalObservation> = java.util.List.copyOf(observations)
    internal val invariants = observations.filter { it.invariant }.sortedBy { it.privateToOwner }
    val fields: List<CheckedNominalField> = java.util.List.copyOf(fields)
    internal val storedFields: List<CheckedNominalField> = java.util.List.copyOf(inheritedFields + fields)
    internal val parentInitializers: Set<LName> = java.util.Set.copyOf(parentInitializers)
    internal val parentArguments: List<CheckedParentArgument>? = parentArguments?.let { java.util.List.copyOf(it) }
    val typeParameters: List<CoreBinding> = java.util.List.copyOf(typeParameters)
    val parametric: Boolean get() = typeParameters.isNotEmpty() || referenceConstructor.levels.isNotEmpty()
    val hasVirtualSlots: Boolean get() = virtualAllocationDescriptor != null
    val referenceOnly: Boolean get() = importedInterface && opaqueConstructor != null
    val exportsOpaqueReference: Boolean get() = !importedInterface && opaqueConstructor != null
    val bodyType: LymTerm.Const get() = checkNotNull(storage).bodyType
    val bodyConstructor: LymTerm.Const get() = checkNotNull(storage).bodyConstructor
    internal val bodyAccessors: List<LymTerm.Const> get() = checkNotNull(storage).bodyAccessors
    internal val bodyInitializer: LymTerm.Const? get() = checkNotNull(storage).bodyInitializer
    val descriptor: LymTerm.Const get() = descriptorAt(storageUniverse, emptyMap())
    val separatedFieldLayout: LymTerm.Const get() = separatedFieldLayoutAt(storageUniverse, emptyMap())
    internal val layoutEvidence: NominalLayoutEvidence? = storage?.let {
        NominalLayoutEvidence(it.descriptor.name, it.separatedFieldLayout.name)
    }
    internal val referenceNames: Set<LName> = java.util.Set.copyOf(referenceNames)

    internal fun descriptorAt(workRank: CoreLevel, levels: Map<Int, CoreLevel>): LymTerm.Const =
        atHeapRank(checkNotNull(storage).descriptor, workRank, levels)

    internal fun separatedFieldLayoutAt(workRank: CoreLevel, levels: Map<Int, CoreLevel>): LymTerm.Const =
        atHeapRank(checkNotNull(storage).separatedFieldLayout, workRank, levels)

    private fun atHeapRank(template: LymTerm.Const, workRank: CoreLevel, levels: Map<Int, CoreLevel>): LymTerm.Const {
        val storage = storageUniverse.substituteParams(levels).normalize()
        val heap = workRank.normalize()
        if (!storage.leq(heap) || heapRankParameter == null && storage != heap) {
            throw CoreKernelException("nominal layout '$name' is unavailable at heap universe $heap")
        }
        val arguments = if (heapRankParameter == null) levels else levels + (heapRankParameter.id to heap)
        return LymTerm.Const(template.name, template.levels.map { it.substituteParams(arguments).normalize() })
    }
    /** Authored constructor argument indices in the order of the stored mutable fields. */
    val mutableArguments: List<Int> = java.util.List.copyOf(mutableArguments)
    /** Authored constructor argument indices for this class's own stable fields. */
    val stableArguments: List<Int> = java.util.List.copyOf(constructor.parameters.indices.filter {
        constructor.parameters[it].storage == NominalStorage.STABLE
    })
    internal val generatedNames: Set<LName> = java.util.Set.copyOf(generatedNames)
    internal val layoutEquations: Set<LName> = buildSet {
        storage?.let { add(it.descriptor.name) }
        virtualAllocationDescriptor?.let { add(it.name) }
        stable?.let {
            add(it.initializer.name)
            add(it.classViews.name)
            it.parentView?.let { view -> add(view.name) }
            it.fields.forEach { field -> add(field.getter.name) }
        }
    }

    /** Property slots never participate in source field lookup or grant
     * write access. The proof reads the original field key. */
    internal fun observationName(index: Int): NominalFieldName {
        val parameter = constructor.parameters[index]
        val spelling = if (referenceOnly || parameter.privateToOwner) "\$observed$index" else parameter.spelling
        return NominalFieldName(name, spelling)
    }

    internal val projectionFields: Map<NominalFieldName, CheckedNominalField> = buildMap {
        for (property in observations) for (index in property.inputs) {
            val parameter = constructor.parameters[index]
            if ((referenceOnly || parameter.privateToOwner) && parameter.storage != NominalStorage.STABLE) {
                put(observationName(index), observationLayout.single { it.spelling == parameter.spelling })
            }
        }
    }

    internal val publicProjectionFields: Set<NominalFieldName> = observations.asSequence()
        .filterNot { it.privateToOwner }.flatMap { it.inputs }.map(::observationName).filter { it in projectionFields }.toSet()

    /** A public identity observation of a closed field supplies its exact
     * runtime value to a signed entry check. A derived property does not
     * make its representation inputs executable. The ordinal belongs to
     * the provider, even if a consumer sees only a subset of the fields. */
    val guardSlots: Map<NominalFieldName, Int> = java.util.Map.copyOf(buildMap {
        for (property in observations) {
            val index = property.inputs.singleOrNull() ?: continue
            if (property.privateToOwner || property.snapshots.isNotEmpty() || property.body != bound(0)) continue
            val key = observationName(index)
            val field = projectionFields[key] ?: continue
            if (field.type.maxLooseBVarIndex < 0 && field.type.maxUniverseParameterId < 0) put(key, index)
        }
    })

    internal fun sourceField(spelling: String, memberOwner: CheckedNominalClass? = null): CheckedNominalField? {
        val own = fields.singleOrNull { it.spelling == spelling }
        val field = own ?: return storedFields.singleOrNull { it.spelling == spelling && !it.privateToOwner }
        if (field.privateToOwner && memberOwner !== this) {
            throw CoreKernelException("field '$name.$spelling' is private to '$name'")
        }
        return field
    }

    internal val hasPublicLayout: Boolean
        get() {
            if (constructor.parameters.any { it.privateToOwner }) return false
            return if (parent == null) constructor.parameters.none { it.storage == NominalStorage.ARGUMENT }
            else parentInitializers.isNotEmpty()
        }

    internal fun publicLayout(): PublishedNominalClass {
        val visible = observations.filterNot { it.privateToOwner }
        if (opaqueConstructor != null) {
            val parameters = constructor.parameters.map { it.copy(storage = NominalStorage.ARGUMENT, privateToOwner = false) }
            val universes = referenceConstructor.levels.map { (it as CoreLevel.Param).id }
            return PublishedNominalClass(name, false, parameters, typeParameters = typeParameters,
                universeParameters = universes, opaqueConstructor = opaqueConstructor, observations = visible)
        }
        if (!hasPublicLayout) {
            throw CoreKernelException("public interface for '$name' needs a separate nominal ABI declaration")
        }
        val universes = referenceConstructor.levels.map { (it as CoreLevel.Param).id }
        return PublishedNominalClass(name, constructor.open, constructor.parameters, parentType, typeParameters, universes,
            referenceProtocol = referenceProtocol, observations = visible)
    }
}

/** A canonical slot resolved through the declarations of the allocated class. */
internal class CheckedVirtualSlotSelection(
    val method: LName,
    val implementationOwner: CheckedNominalClass,
    val program: EffectCallBinding,
    val declaration: EffectCallBinding,
) {
    val slot: LName = checkNotNull(program.virtualMethod).slot
    val localWorker: LName? get() = (program as? CheckedEffectProgram)?.sir?.name
}

internal fun resolveNominalVirtualSlots(
    layout: CheckedNominalClass,
    declaredMethods: (CheckedNominalClass) -> Iterable<Map.Entry<LName, EffectCallBinding>>,
): List<CheckedVirtualSlotSelection> {
    if (!layout.hasVirtualSlots) return emptyList()
    val slots = mutableMapOf<LName, Triple<LName, CheckedNominalClass, EffectCallBinding>>()
    val declarations = mutableMapOf<LName, EffectCallBinding>()
    // A thin override still owns its slot, even without a Core worker in this module graph.
    for (owner in generateSequence(layout) { it.parent }) {
        for ((method, program) in declaredMethods(owner)) {
            val slot = checkNotNull(program.virtualMethod).slot
            slots.putIfAbsent(slot, Triple(method, owner, program))
            if (method == slot) declarations[slot] = program
        }
    }
    return java.util.List.copyOf(slots.toSortedMap().map { (slot, implementation) ->
        val (method, owner, program) = implementation
        CheckedVirtualSlotSelection(method, owner, program, declarations.getValue(slot))
    })
}

/** A checked nominal template application. Specialized terms remain in the caller's context. */
internal class CheckedNominalInstance private constructor(
    val layout: CheckedNominalClass,
    val type: LymTerm,
    val storageUniverse: CoreLevel,
    val levels: Map<Int, CoreLevel>,
    val arguments: List<LymTerm>,
) {
    val parameterDomains: List<LymTerm> by lazy {
        layout.typeParameters.mapIndexed { index, binding ->
            binding.type.instantiateLevels(levels).instantiateArguments(arguments.take(index))
        }
    }

    fun specialize(type: LymTerm): LymTerm = type.instantiateLevels(levels).instantiateArguments(arguments)

    fun apply(declaration: LymTerm.Const): LymTerm = arguments.fold(declaration.instantiateLevels(levels), LymTerm::App)

    fun parent(): LymTerm? = layout.parentType?.let(::specialize)

    /** Carry the checked superclass instantiation along each actual parent edge. */
    fun ancestry(kernel: LymKernel, context: CoreContext): Sequence<CheckedNominalInstance> = generateSequence(this) { current ->
        val parent = current.layout.parent ?: return@generateSequence null
        instantiate(kernel, context, parent, checkNotNull(current.parent()))
    }

    fun descriptorAt(workRank: CoreLevel): LymTerm =
        arguments.fold(layout.descriptorAt(workRank, levels) as LymTerm, LymTerm::App)

    fun separatedFieldLayoutAt(workRank: CoreLevel): LymTerm =
        arguments.fold(layout.separatedFieldLayoutAt(workRank, levels) as LymTerm, LymTerm::App)

    companion object {
        /** Check a fully applied nominal head against the actual caller telescope. */
        fun instantiate(kernel: LymKernel, context: CoreContext, layout: CheckedNominalClass, type: LymTerm): CheckedNominalInstance? {
            val (head, arguments) = type.constantApplication() ?: return null
            if (head.name != layout.name || arguments.size != layout.typeParameters.size ||
                head.levels.size != layout.referenceConstructor.levels.size) return null
            val levels = layout.referenceConstructor.levels.map { (it as CoreLevel.Param).id }.zip(head.levels).toMap()
            val storageUniverse = layout.storageUniverse.substituteParams(levels).normalize()
            kernel.checkTerm(context, type, type(storageUniverse))
            return CheckedNominalInstance(layout, type, storageUniverse, levels, arguments)
        }
    }
}

/** A checked nominal view uses the receiver's registered allocation and retains its exact address. */
internal class CheckedNominalView(
    private val source: CheckedNominalInstance,
    target: CheckedNominalInstance,
    private val reference: LymTerm.Const,
) : NominalExceptionView {
    private val sourceName = preludeText(source.layout.name.value)
    private val targetName = preludeText(target.layout.name.value)
    private val address = source.apply(source.layout.addressAccessor)
    private val metadata = source.apply(checkNotNull(source.layout.stable).metadataAccessor)
    private val constructor = target.apply(target.layout.referenceConstructor)
    override val metadataType: LymTerm = target.apply(checkNotNull(target.layout.stable).type)
    override fun replyType(universe: CoreLevel): LymTerm =
        LymTerm.App(LymTerm.Const(option, listOf(universe)), metadataType)

    override fun operation(system: LymTerm, receiver: LymTerm, universe: CoreLevel): LymTerm {
        val levels = listOf(universe)
        val descriptor = LymTerm.App(source.descriptorAt(universe), LymTerm.App(metadata, receiver))
        val contents = apply(EffectCore.objectValue, levels, descriptor)
        val original = listOf(system, contents, LymTerm.App(address, receiver)).fold(
            reference.copy(levels = listOf(level(0), universe)) as LymTerm, LymTerm::App)
        return apply(request, levels, system, metadataType, descriptor, original, sourceName, targetName)
    }

    override fun narrow(receiver: LymTerm, metadata: LymTerm): LymTerm =
        LymTerm.App(LymTerm.App(constructor, LymTerm.App(address, receiver)), metadata)

    internal fun references(): Set<LName> =
        termDependencies(operation(bound(1), bound(0), level(0)), narrow(bound(1), bound(0))) +
            setOf(option, option.child("rec"), option.child("none"), option.child("some"))

    companion object {
        internal val option = LName("lym.core.Option")
        internal val request = LName("lym.program.computation.HeapOp.view")
    }
}

/** An installed ancestor view transports identity and metadata through each checked parent. */
internal class CheckedNominalUpcast(
    val sourceType: LymTerm, val targetType: LymTerm, parents: List<LymTerm>,
) : NominalUpcast {
    private val parents = java.util.List.copyOf(parents)
    val references: Set<LName> = parents.flatMapTo(linkedSetOf()) { termDependencies(it, null) }

    override fun apply(receiver: LymTerm): LymTerm = parents.fold(receiver) { current, view ->
        LymTerm.App(view, current)
    }

    fun receiverOf(term: LymTerm): LymTerm? {
        var current = term
        for (view in parents.asReversed()) {
            val application = current as? LymTerm.App ?: return null
            if (application.function != view) return null
            current = application.argument
        }
        return current
    }
}

internal fun checkNominalUpcast(
    value: SirValue.NominalUpcast, term: LymTerm, context: CoreContext, kernel: LymKernel,
    resolve: NominalUpcastResolver, reject: (String) -> Nothing, checkReceiver: (SirValue, LymTerm) -> Unit,
): CheckedNominalUpcast {
    val view = resolve(context, value.sourceType, value.targetType) ?: reject("upcast needs a checked ancestor view")
    val receiver = view.receiverOf(term) ?: reject("upcast changes the checked parent view")
    if (!kernel.isTypeDefEq(context, kernel.infer(context, receiver), view.sourceType) ||
        !kernel.isTypeDefEq(context, kernel.infer(context, term), view.targetType)) {
        reject("upcast changes the actual source or target type")
    }
    checkReceiver(value.receiver, receiver)
    return view
}

private data class NominalMember(
    val type: LymTerm,
    val reader: LymTerm,
    val writer: LymTerm,
    val lens: LymTerm,
    val projection: LymTerm,
) {
    fun weaken(depth: Int) = NominalMember(type.weaken(depth), reader.weaken(depth), writer.weaken(depth),
        lens.weaken(depth), projection.weaken(depth))
}

private class NominalTelescope(private val binders: List<CoreBinding>, val universeParameters: List<Int>) {
    private val levels = universeParameters.map(::universeParam)
    private val arguments = binders.indices.reversed().map(::bound)

    fun constant(name: LName) = LymTerm.Const(name, levels)

    fun applied(name: LName, depth: Int = 0): LymTerm =
        arguments.fold(constant(name) as LymTerm) { head, argument -> LymTerm.App(head, argument.weaken(depth)) }

    fun pi(type: LymTerm): LymTerm = binders.foldRight(type) { binder, body -> LymTerm.Pi(binder.nameHint, binder.type, body) }
    fun lambda(term: LymTerm): LymTerm = binders.foldRight(term) { binder, body -> LymTerm.Lam(binder.nameHint, binder.type, body) }
}

/** Reconstruct an image from the registered array layout, never from a
 * type supplied by the producer. This runs for source, replay and imports. */
internal class NominalSnapshotLayouts(
    private val kernel: LymKernel, private val lookup: (LName) -> CheckedNominalClass?,
    private val accessor: (LName) -> RecordFieldBinding?,
) {
    fun image(scope: CoreContext, value: LymTerm, path: SirHeapReceiver.Parameter): LymTerm {
        val subject = path.select(kernel, scope, value, accessor)
        val type = kernel.whnf(scope, kernel.infer(scope, subject))
        val owner = nominalTypeHead(type)?.name?.let(lookup)
        val actual = owner?.takeIf { it.indexed }?.let { CheckedNominalInstance.instantiate(kernel, scope, it, type) }
            ?: throw CoreKernelException("a snapshot property needs a checked indexed object")
        return indexedObject(scope, actual).arrayType
    }
}

internal fun installNominalClass(
    name: LName,
    recipe: NominalClassRecipe,
    parent: CheckedNominalClass?,
    parentType: LymTerm?,
    kernel: LymKernel,
    checkLayoutTheorem: (UncheckedDeclaration) -> Unit, snapshots: NominalSnapshotLayouts,
    declaresVirtualSlots: Boolean = false,
    opaqueConstructor: LName? = null,
    indexed: Boolean = false,
    bundledPrelude: Boolean = false,
): CheckedNominalClass = installNominalLayout(name, recipe.parameters, recipe.open, recipe.typeParameters,
    recipe.universeParameters, parent, parentType, recipe.parent?.arguments, kernel, checkLayoutTheorem, declaresVirtualSlots = declaresVirtualSlots,
    opaqueConstructor = opaqueConstructor, indexed = indexed, bundledPrelude = bundledPrelude, referenceProtocol = recipe.referenceProtocol,
    observations = recipe.observations, snapshots = snapshots, sourceRecipe = recipe)

internal fun restoreNominalClass(
    specification: PublishedNominalClass, parent: CheckedNominalClass?, kernel: LymKernel,
    checkLayoutTheorem: (UncheckedDeclaration) -> Unit, declaresVirtualSlots: Boolean, snapshots: NominalSnapshotLayouts,
): CheckedNominalClass {
    if (specification.parent != parent?.name) {
        throw CoreKernelException("class '${specification.name}' needs its declared parent layout")
    }
    return installNominalLayout(specification.name, specification.fields, specification.open, specification.typeParameters,
        specification.universeParameters, parent, specification.parentType, null, kernel, checkLayoutTheorem, importedInterface = true,
        declaresVirtualSlots = declaresVirtualSlots, snapshots = snapshots,
        opaqueConstructor = specification.opaqueConstructor, referenceProtocol = specification.referenceProtocol, observations = specification.observations)
}

private fun installNominalLayout(
    name: LName, parameters: List<NominalParameter>, open: Boolean, generics: List<CoreBinding>, universes: List<Int>,
    parent: CheckedNominalClass?, parentType: LymTerm?, parentInputs: List<LymTerm>?, kernel: LymKernel,
    checkLayoutTheorem: (UncheckedDeclaration) -> Unit, snapshots: NominalSnapshotLayouts,
    importedInterface: Boolean = false,
    declaresVirtualSlots: Boolean = false,
    opaqueConstructor: LName? = null,
    indexed: Boolean = false,
    bundledPrelude: Boolean = false,
    referenceProtocol: ReferenceProtocol? = null,
    observations: List<NominalObservation> = emptyList(),
    sourceRecipe: NominalClassRecipe? = null,
): CheckedNominalClass {
    fun reject(detail: String): Nothing = throw CoreKernelException("class '$name': $detail")
    val generatedNames = mutableSetOf<LName>()
    if (referenceProtocol != null) {
        if (!open || parameters.isNotEmpty() || parent != null || generics.isNotEmpty() || universes.isNotEmpty() ||
            declaresVirtualSlots || opaqueConstructor != null || indexed) reject("invalid checked reference protocol layout")
        val names = referenceProtocol.members.map { it.spelling }
        if (names.distinct().size != names.size || names.any { spelling ->
                spelling.isEmpty() || spelling.any { it in ".$/\\" || it.isWhitespace() || it.isISOControl() }
            }) reject("invalid or duplicate reference protocol member names")
        for (member in referenceProtocol.members) {
            if (member.type.maxUniverseParameterId >= 0 || kernel.whnf(CoreContext.empty,
                    kernel.infer(CoreContext.empty, member.type)) !is LymTerm.Sort) reject("invalid signature for '${member.spelling}'")
        }
    }
    if (parent?.referenceProtocol != null && (generics.isNotEmpty() || universes.isNotEmpty())) {
        reject("a reference protocol needs a non-generic implementation")
    }
    val referenceOnly = importedInterface && opaqueConstructor != null
    if (referenceOnly && (open || parent != null || declaresVirtualSlots ||
            parameters.any { it.storage != NominalStorage.ARGUMENT })) {
        reject("published constructor needs a final address-only reference")
    }
    // For opaque observed classes replay the logical descriptor at the
    // constructor telescope, while keeping the physical slots provider-only.
    val reconstruct = referenceOnly && observations.any { it.inputs.isNotEmpty() }
    val mutableOnly = indexed || referenceOnly || !open && parent == null && parameters.all { it.storage == NominalStorage.MUTABLE }
    val names = parameters.map { it.spelling }
    if ((mutableOnly && names.isEmpty()) || names.distinct().size != names.size ||
        names.any { spelling -> spelling.isEmpty() || spelling.any { it in ".$/\\" || it.isWhitespace() || it.isISOControl() } }) {
        reject("invalid primary field names")
    }
    if (universes.any { it < 0 } || universes.distinct().size != universes.size) reject("invalid universe parameters")
    val parametric = generics.isNotEmpty() || universes.isNotEmpty()
    val family = NominalTelescope(generics, universes)
    var context = CoreContext.empty
    for (binder in generics) {
        val valid = if (referenceOnly) binder.type is LymTerm.Sort || kernel.isEffectStaticDataType(context, binder.type)
            else kernel.whnf(context, kernel.infer(context, binder.type)) is LymTerm.Sort
        if (!valid) {
            reject("class parameter '${binder.nameHint}' does not have a type")
        }
        context = context.extend(binder.nameHint, binder.type)
    }

    fun record(record: LName, layout: List<Pair<String, LymTerm>>, universe: CoreLevel): LRecordClass {
        val signature = layout.foldRightIndexed(family.applied(record, depth = layout.size)) { index, field, rest ->
            LymTerm.Pi(field.first, field.second.weaken(index), rest)
        }
        kernel.checkInductive(UncheckedRecordClass(record, family.pi(type(universe)),
            listOf(UncheckedConstructor(record.child("\$make"), family.pi(signature))), layout.map { it.first },
            universeParameters = universes, parameterCount = generics.size))
        return checkNotNull(kernel.environment.lookupInductive(record) as? LRecordClass).also { installed ->
            generatedNames.add(installed.name)
            generatedNames.add(installed.constructorName)
            generatedNames.add(installed.recursor.recursorName)
            generatedNames.addAll(installed.projectionNames)
        }
    }

    fun recordAccessors(record: LRecordClass): List<RecordFieldBinding> = installRecordAccessors(record, kernel, emptySet()).also { bindings ->
        bindings.mapTo(generatedNames) { it.accessor }
    }

    val referenceNames = mutableSetOf<LName>()
    fun installReference(metadataType: LymTerm?, universe: CoreLevel): Pair<LRecordClass, List<LymTerm.Const>> {
        val prior = generatedNames.toSet()
        val reference = record(name, listOf("\$address" to LymTerm.Const(CorePrelude.NAT)) +
            listOfNotNull(metadataType?.let { "\$metadata" to it }), universe)
        val accessors = recordAccessors(reference).map { family.constant(it.accessor) }
        referenceNames.addAll(generatedNames - prior)
        return reference to accessors
    }
    // Address-only references have a closed layout independently of the types stored at their addresses.
    val addressOnly = if (mutableOnly) installReference(null, level(0)) else null

    val parentInstance = parent?.let { base ->
        CheckedNominalInstance.instantiate(kernel, context, base, checkNotNull(parentType))
            ?: reject("the parent needs an applied checked nominal type")
    }
    var rank = parentInstance?.storageUniverse ?: level(0)
    var stableRank = rank
    for ((spelling, fieldType, storage, privateToOwner) in parameters) {
        if (privateToOwner && storage == NominalStorage.ARGUMENT) reject("constructor argument '$spelling' is not a field")
        if (referenceOnly && kernel.isTypeBinding(context, fieldType)) {
            reject("published constructor argument '$spelling' needs a value type")
        }
        val sort = kernel.whnf(context, kernel.infer(context, fieldType)) as? LymTerm.Sort
        val fieldRank = sort?.level?.normalize()?.dataUniverse()
            ?: reject("field '$spelling' must have a data type")
        if (!parametric && fieldRank != level(0)) reject("field '$spelling' must have a closed data type in Type")
        if (indexed || reconstruct || storage != NominalStorage.ARGUMENT) rank = rank.max(fieldRank)
        if (storage == NominalStorage.STABLE) stableRank = stableRank.max(fieldRank)
    }
    if (observations.isNotEmpty()) {
        if (referenceProtocol != null || indexed || open || parent != null) reject("logical properties need a final class without inheritance")
        val names = parameters.mapTo(hashSetOf()) { it.spelling }
        for (observation in observations) {
            val label = observation.spelling
            if (observation.invariant && (observation.type != prop() || opaqueConstructor == null ||
                    parameters.isEmpty() || parameters.any { kernel.isTypeBinding(context, it.type) } ||
                    !referenceOnly && parameters.any { !it.privateToOwner || it.storage != NominalStorage.MUTABLE })) {
                reject("class invariant '$label' needs a proposition over closed private mutable storage")
            }
            if (label.isBlank() || label.any { it in ".$/" || it.isWhitespace() || it.isISOControl() } || !names.add(label)) {
                reject("invalid or duplicate logical property '$label'")
            }
            if (observation.inputs != observation.inputs.distinct().sorted()) reject("invalid inputs for logical property '$label'")
            if (kernel.whnf(context, kernel.infer(context, observation.type)) !is LymTerm.Sort) reject("invalid type for '$label'")
            var fields = context
            for ((depth, index) in observation.inputs.withIndex()) {
                val field = parameters.getOrNull(index) ?: reject("unknown field input for '$label'")
                if (field.storage == NominalStorage.ARGUMENT && !referenceOnly) reject("logical property '$label' needs stored fields")
                fields = fields.extend(field.spelling, field.type.weaken(depth))
            }
            if (observation.snapshots.isNotEmpty()) {
                if (observation.invariant) reject("class invariant '$label' needs direct field inputs")
                if (observation.snapshots.distinct().size != observation.snapshots.size) reject("duplicate snapshot input for '$label'")
                for (selection in observation.snapshots) {
                    val index = observation.inputs.getOrNull(selection.index) ?: reject("unknown snapshot input for '$label'")
                    if (parameters[index].storage == NominalStorage.STABLE) reject("a snapshot needs a mutable reference field")
                    val value = fields.termAt(context.size + selection.index)
                    fields = fields.extend("snapshot", snapshots.image(fields, value, selection))
                }
            }
            kernel.checkTerm(fields, observation.body, observation.type.weaken(fields.size - context.size))
        }
    }
    val immutable = parameters.filter { it.storage == NominalStorage.STABLE }
    val mutable = parameters.indices.filter { reconstruct || parameters[it].storage == NominalStorage.MUTABLE }
    val mutableFields = mutable.map { parameters[it] }
    val parentArguments = parentInstance?.let { applied ->
        val base = applied.layout
        if (!base.constructor.open || base.stable == null) {
            reject("the parent must be an open class with a checked constructor layout")
        }
        val own = parameters.filter { it.storage != NominalStorage.ARGUMENT }.map { it.spelling }.toSet()
        if (base.stable.fields.any { !it.privateToOwner && it.spelling in own } ||
            base.storedFields.any { !it.privateToOwner && it.spelling in own }) {
            reject("a primary field hides an inherited field")
        }
        if (importedInterface) return@let null
        val inputs = checkNotNull(parentInputs)
        val expected = base.constructor.argumentTypes.map { applied.specialize(it).weaken(parameters.size) }
        if (inputs.size != expected.size) reject("wrong number of parent constructor arguments")
        val argumentScope = parameters.fold(context) { scope, parameter -> scope.extend(parameter.spelling, parameter.type) }
        val checked = inputs.zip(expected).map { (argument, type) ->
            kernel.checkTerm(argumentScope, argument, type)
            when {
                argument is LymTerm.BVar && argument.index < parameters.size -> CheckedParentArgument.Parameter(parameters.lastIndex - argument.index)
                argument.maxLooseBVarIndex < 0 && argument.maxUniverseParameterId < 0 -> CheckedParentArgument.Closed(argument)
                else -> null
            }
        }
        checked.filterNotNull().takeIf { arguments -> arguments.size == expected.size }
    }

    val unit = LymTerm.Const(CorePrelude.UNIT)
    val metadata = LymTerm.Const(CorePrelude.UNIT.child("unit"))
    val owner = preludeText(name.value)
    val levels = listOf(rank)
    val viewType = LymTerm.Const(heap("ObjectClassView"), levels)
    val listRank = rank.succ()
    fun define(name: LName, signature: LymTerm, value: LymTerm, telescope: NominalTelescope = family): LymTerm.Const {
        kernel.checkDeclaration(UncheckedDeclaration(name, telescope.pi(signature), telescope.lambda(value),
            universeParameters = telescope.universeParameters))
        generatedNames.add(name)
        return telescope.constant(name)
    }
    val parentStorage = parent?.stable
    val parentStorageType = parentStorage?.let { checkNotNull(parentInstance).apply(it.type) }
    val builtinException = bundledPrelude && generateSequence(parent) { it.parent }.any { it.name == exceptionRoot }
    val parentInitializers = linkedSetOf<LName>()
    val constructorInputs = parameters.indices.reversed().map(::bound)
    fun initializerType(type: LymTerm): LymTerm =
        parameters.foldRightIndexed(type.weaken(parameters.size)) { index, parameter, result ->
            LymTerm.Pi(parameter.spelling, parameter.type.weaken(index), result)
        }
    fun initializerBody(value: LymTerm): LymTerm =
        parameters.foldRightIndexed(value) { index, parameter, result ->
            LymTerm.Lam(parameter.spelling, parameter.type.weaken(index), result)
        }
    fun parentValue(spelling: String, result: LymTerm, initialize: () -> LymTerm): LymTerm {
        if (builtinException) return initialize()
        val initializer = name.child(spelling)
        val signature = initializerType(result)
        if (importedInterface) {
            kernel.installPinnedCoreInterface(listOf(CoreInterfaceEntry.Signature(initializer, family.pi(signature), universes,
                theorem = false, axioms = emptySet())))
            generatedNames.add(initializer)
        } else {
            define(initializer, signature, initializerBody(initialize()))
        }
        parentInitializers.add(initializer)
        return constructorInputs.fold(family.applied(initializer, parameters.size), LymTerm::App)
    }
    val stable = if (mutableOnly) null else {
        val storage = record(name.child("\$stable"), listOfNotNull(parentStorageType?.let { "\$parent" to it }) +
            immutable.map { it.spelling to it.type }, stableRank)
        val stableType = family.applied(storage.name)
        val accessors = recordAccessors(storage).map { family.constant(it.accessor) }
        val values = parameters.withIndex().filter { it.value.storage == NominalStorage.STABLE }.map { (index, _) ->
            bound(parameters.lastIndex - index)
        }
        val inheritedMetadata = parentStorage?.let { checked ->
            val base = checkNotNull(parentInstance)
            parentValue("\$initParent", checkNotNull(parentStorageType)) {
                checkNotNull(parentInputs).fold(base.apply(checked.initializer).weaken(parameters.size), LymTerm::App)
            }
        }
        val initialized = (listOfNotNull(inheritedMetadata) + values)
            .fold(family.applied(storage.constructorName, parameters.size), LymTerm::App)
        val initializer = define(name.child("\$initStable"), initializerType(stableType), initializerBody(initialized))

        val inheritedViews = parentStorage?.let {
            val base = checkNotNull(parentInstance)
            val parentMetadata = LymTerm.App(family.applied(accessors.first().name, depth = 1), bound(0))
            val rows = LymTerm.App(base.apply(it.classViews).weaken(1), parentMetadata)
            if (base.storageUniverse == rank) rows
            else apply(heap("widenObjectClassViews"), listOf(base.storageUniverse, rank), rows)
        } ?: nominalList(viewType, listRank, emptyList())
        val view = apply(heap("ObjectClassView.intro"), levels, owner, stableType.weaken(1), bound(0))
        val views = define(name.child("\$classViews"),
            LymTerm.Pi(stableType, apply(LName("lym.core.List"), listOf(listRank), viewType)),
            LymTerm.Lam(stableType, apply(LName("lym.core.List.cons"), listOf(listRank), viewType, view, inheritedViews)))
        StableStorage(family.constant(storage.name), initializer, views, accessors)
    }

    val (reference, referenceAccessors) = addressOnly ?: installReference(stable?.let { family.applied(it.type.name) }, stableRank)
    val address = referenceAccessors.first()
    if (indexed) {
        val initial = parameters.singleOrNull()
        val array = LName("lym.collections.array.Array")
        val expected = apply(array, listOf(rank), bound(1), bound(0))
        if (open || parent != null || declaresVirtualSlots || opaqueConstructor == null || generics.size != 2 ||
            initial?.storage != NominalStorage.ARGUMENT || initial.type != expected || generics[1].type != LymTerm.Const(CorePrelude.SIZE)) {
            reject("the bundled indexed layout requires a final class and one Array<A,n> initializer")
        }
        val heapRank = CoreLevel.Param(generateSequence(0, Int::inc).first { it !in universes })
        val layout = NominalTelescope(generics, universes + heapRank.id)
        val at = rank.max(heapRank)
        val descriptor = define(name.child("\$descriptor"), LymTerm.Const(heap("ObjectDescription"), listOf(at, at)),
            apply(heap("indexedArrayDescription"), listOf(rank, heapRank), bound(1), bound(0)), layout)
        val constructor = define(name.child("\$initIndexed"), LymTerm.Pi(initial.type, initial.type.weaken(1)),
            LymTerm.Lam(initial.type, bound(0)))
        val described = layout.applied(descriptor.name)
        val separation = layout.constant(name.child("\$separatedFieldLayout"))
        val memberType = apply(heap("ObjectMemberProjection"), listOf(at), initial.type)
        val proof = nominalFieldSeparation(at, initial.type, described, memberType, emptyList())
        val proposition = apply(heap("SeparatedObjectFieldLayout"), listOf(at), described)
        checkLayoutTheorem(UncheckedDeclaration(separation.name, layout.pi(proposition), layout.lambda(proof),
            universeParameters = layout.universeParameters))
        generatedNames.add(separation.name)
        val storage = CheckedNominalStorage(LymTerm.Const(array, listOf(rank)), constructor, descriptor, separation)
        return CheckedNominalClass(name, family.constant(reference.constructorName), address, storage, null,
            NominalParentShape(false, parameters), null, generics, rank, listOf(0), emptyList(), generatedNames,
            heapRankParameter = heapRank, opaqueConstructor = opaqueConstructor, referenceNames = referenceNames, indexed = true)
    }
    if (referenceOnly && !reconstruct) {
        return CheckedNominalClass(name, family.constant(reference.constructorName), address, null,
            null, NominalParentShape(false, parameters), null, generics, rank, emptyList(), emptyList(),
            generatedNames, importedInterface = true, opaqueConstructor = opaqueConstructor, referenceNames = referenceNames,
            observations = observations)
    }
    val stableLayout = stable?.let { storage ->
        val sourceType = family.applied(name)
        val ownMetadata = LymTerm.App(family.applied(referenceAccessors.last().name, depth = 1), bound(0))
        val parentView = parentInstance?.let { inherited ->
            val sameAddress = LymTerm.App(family.applied(address.name, depth = 1), bound(0))
            val parentMetadata = LymTerm.App(family.applied(storage.accessors.first().name, depth = 1), ownMetadata)
            val constructor = inherited.apply(inherited.layout.referenceConstructor).weaken(1)
            define(name.child("\$parentView"), LymTerm.Pi(sourceType, inherited.type.weaken(1)),
                LymTerm.Lam(sourceType, LymTerm.App(LymTerm.App(constructor, sameAddress), parentMetadata)))
        }
        fun field(
            spelling: String, type: LymTerm, value: LymTerm, storageOwner: LName, storageSlot: Int,
            privateToOwner: Boolean = false,
        ): CheckedStableField {
            val getter = define(name.child("\$stableField\$$spelling"), LymTerm.Pi(sourceType, type.weaken(1)),
                LymTerm.Lam(sourceType, value))
            return CheckedStableField(name, spelling, type, getter, privateToOwner, storageOwner, storageSlot)
        }
        val inherited = parentStorage?.fields.orEmpty().filterNot { it.privateToOwner }.map { member ->
            val base = checkNotNull(parentInstance)
            val view = LymTerm.App(family.applied(checkNotNull(parentView).name, depth = 1), bound(0))
            field(member.spelling, base.specialize(member.type), LymTerm.App(base.apply(member.getter).weaken(1), view),
                member.storageOwner, member.storageSlot)
        }
        val ownAccessors = if (parentStorage == null) storage.accessors else storage.accessors.drop(1)
        val own = immutable.zip(ownAccessors).mapIndexed { slot, (parameter, read) ->
            field(parameter.spelling, parameter.type, LymTerm.App(family.applied(read.name, depth = 1), ownMetadata),
                name, slot, parameter.privateToOwner)
        }
        val parentMetadata = storage.accessors.firstOrNull().takeIf { parentStorage != null }
        CheckedNominalStableLayout(storage.type, storage.initializer, storage.views, parentView, parentMetadata,
            referenceAccessors.last(), inherited + own)
    }

    val inheritedFields = parentInstance?.let { base ->
        base.layout.storedFields.map { field ->
            CheckedNominalField(field.spelling, base.specialize(field.type), field.key, field.privateToOwner, field.storageOwner)
        }
    }.orEmpty()
    val ownerFields = mutableFields.map { (spelling, fieldType, _, privateToOwner) ->
        CheckedNominalField(spelling, fieldType,
            apply(heap("ObjectFieldKey.intro"), emptyList(), owner, preludeText(spelling)), privateToOwner, name)
    }
    val fields = inheritedFields.mapIndexed { slot, field -> "\$inherited$slot" to field.type } +
        ownerFields.map { it.spelling to it.type }
    val body = if (fields.isEmpty()) null else record(name.child("\$body"), fields, rank)
    val bodyType = body?.let { family.constant(it.name) } ?: unit
    val openedBody = body?.let { family.applied(it.name) } ?: unit
    val constructor = body?.let { family.constant(it.constructorName) } ?: metadata
    val accessors = body?.let(::recordAccessors).orEmpty().map { family.constant(it.accessor) }
    val bodyInitializer = if (inheritedFields.isEmpty()) null else {
        val base = checkNotNull(parentInstance)
        val parentBody = parentValue("\$initParentBody", base.apply(base.layout.bodyType)) {
            val inputs = checkNotNull(parentInputs)
            val initialize = base.layout.bodyInitializer
            if (initialize != null) inputs.fold(base.apply(initialize).weaken(parameters.size), LymTerm::App)
            else base.layout.mutableArguments.map(inputs::get)
                .fold(base.apply(base.layout.bodyConstructor).weaken(parameters.size), LymTerm::App)
        }
        val inheritedValues = base.layout.bodyAccessors.map { accessor ->
            LymTerm.App(base.apply(accessor).weaken(parameters.size), parentBody)
        }
        val values = inheritedValues + mutable.map(constructorInputs::get)
        val initialized = values.fold(family.applied(constructor.name, parameters.size), LymTerm::App)
        define(name.child("\$initBody"), initializerType(openedBody), initializerBody(initialized))
    }
    val keyType = LymTerm.Const(heap("ObjectFieldKey"))
    val hasVirtualSlots = declaresVirtualSlots || parent?.hasVirtualSlots == true
    val heapRankParameter = if (hasVirtualSlots) null else {
        CoreLevel.Param(generateSequence(0, Int::inc).first { it !in universes })
    }
    val layoutFamily = heapRankParameter?.let { NominalTelescope(generics, universes + it.id) } ?: family
    val layoutRank = heapRankParameter?.let(rank::max) ?: rank
    val layoutLevels = listOf(layoutRank)
    val layoutListRank = layoutRank.succ()
    val members = (inheritedFields + ownerFields).mapIndexed { index, field ->
        val reader = family.applied(accessors[index].name)
        val updated = accessors.mapIndexed { slot, getter ->
            if (slot == index) bound(0) else LymTerm.App(family.applied(getter.name, depth = 2), bound(1))
        }.fold(family.applied(constructor.name, depth = 2), LymTerm::App)
        val writer = LymTerm.Lam(openedBody, LymTerm.Lam(field.type.weaken(1), updated))
        val law = LymTerm.Lam(openedBody, LymTerm.Lam(field.type.weaken(1),
            CorePrelude.eqRefl(field.type.weaken(2), bound(0), layoutListRank)))
        val lens = apply(heap("StoreLens.intro"), listOf(layoutRank, layoutRank), openedBody, field.type, reader, writer, law)
        val key = apply(LName("lym.core.Option.some"), listOf(level(0)), keyType, field.key)
        NominalMember(field.type, reader, writer, lens,
            apply(heap("ObjectMemberProjection.intro"), layoutLevels, openedBody, field.type, lens, key))
    }
    val stableType = stable?.let { family.applied(it.type.name) } ?: unit
    val metadataDepth = if (stable == null) 0 else 1
    val stableInLayout = stableType.weaken(metadataDepth)
    val bodyInLayout = openedBody.weaken(metadataDepth)
    val actualMetadata = if (stable == null) metadata else bound(0)
    val layoutViewType = LymTerm.Const(heap("ObjectClassView"), layoutLevels)
    val views = if (stable == null) {
        nominalList(layoutViewType, layoutListRank,
            listOf(apply(heap("ObjectClassView.intro"), layoutLevels, owner, stableInLayout, actualMetadata)))
    } else {
        val authored = LymTerm.App(family.applied(stable.views.name, depth = 1), actualMetadata)
        if (heapRankParameter == null) authored else
            apply(heap("widenObjectClassViews"), listOf(rank, heapRankParameter), authored)
    }
    val memberType = apply(heap("ObjectMemberProjection"), layoutLevels, bodyInLayout)
    val layoutMembers = if (stable == null) members else members.map { it.weaken(metadataDepth) }
    val bodyFamily = LymTerm.Lam(stableInLayout, bodyInLayout.weaken(1))
    val memberProjections = nominalList(memberType, layoutListRank, layoutMembers.map { it.projection })
    fun describe(viewRows: LymTerm, addedBinders: Int): LymTerm =
        apply(heap("ObjectDescription.partitioned"), listOf(layoutRank, layoutRank), stableInLayout.weaken(addedBinders),
            actualMetadata.weaken(addedBinders), bodyFamily.weaken(addedBinders), viewRows, memberProjections.weaken(addedBinders))
    val descriptionType = LymTerm.Const(heap("ObjectDescription"), listOf(layoutRank, layoutRank))
    fun metadataPi(term: LymTerm): LymTerm = if (stable == null) term else LymTerm.Pi(stableType, term)
    fun metadataLam(term: LymTerm): LymTerm = if (stable == null) term else LymTerm.Lam(stableType, term)
    fun describeMetadata(descriptor: LymTerm.Const): LymTerm {
        val applied = layoutFamily.applied(descriptor.name, metadataDepth)
        return if (stable == null) applied else LymTerm.App(applied, actualMetadata)
    }
    val virtualAllocationDescriptor = if (hasVirtualSlots) {
        val rowType = apply(LName("lym.core.List"), listOf(listRank), viewType)
        // The first row must remain the most specific source class view.
        val combined = apply(preludeName("lym.collections.listAppend"), listOf(listRank), viewType, views.weaken(1), bound(0))
        define(name.child("\$allocationDescriptor"), metadataPi(LymTerm.Pi(rowType, descriptionType)),
            metadataLam(LymTerm.Lam(rowType, describe(combined, addedBinders = 1))))
    } else null
    val ordinaryDescription = virtualAllocationDescriptor?.let { extended ->
        LymTerm.App(describeMetadata(extended), nominalList(viewType, listRank, emptyList()))
    } ?: describe(views, addedBinders = 0)
    val descriptor = define(name.child("\$descriptor"), metadataPi(descriptionType), metadataLam(ordinaryDescription), layoutFamily)
    val described = describeMetadata(descriptor)
    val proof = nominalFieldSeparation(layoutRank, bodyInLayout, described, memberType, layoutMembers)
    val proposition = apply(heap("SeparatedObjectFieldLayout"), layoutLevels, described)
    val separation = layoutFamily.constant(name.child("\$separatedFieldLayout"))
    checkLayoutTheorem(UncheckedDeclaration(separation.name, layoutFamily.pi(metadataPi(proposition)),
        layoutFamily.lambda(metadataLam(proof)), universeParameters = layoutFamily.universeParameters))
    generatedNames.add(separation.name)
    val storage = CheckedNominalStorage(bodyType, constructor, descriptor, separation, accessors, bodyInitializer)
    return CheckedNominalClass(name, family.constant(reference.constructorName), address, storage,
        stableLayout, NominalParentShape(open, parameters), parent, generics, rank, if (reconstruct) emptyList() else mutable,
        if (reconstruct) emptyList() else ownerFields, generatedNames, parentArguments, importedInterface = importedInterface,
        parentInitializers = parentInitializers, virtualAllocationDescriptor = virtualAllocationDescriptor,
        heapRankParameter = heapRankParameter,
        opaqueConstructor = opaqueConstructor?.takeUnless { parameters.any { kernel.isTypeBinding(context, it.type) } },
        referenceNames = referenceNames, parentType = parentType, inheritedFields = inheritedFields, referenceProtocol = referenceProtocol,
        observations = observations, observationLayout = ownerFields, sourceRecipe = sourceRecipe)
}

private data class StableStorage(
    val type: LymTerm.Const,
    val initializer: LymTerm.Const,
    val views: LymTerm.Const,
    val accessors: List<LymTerm.Const>,
)

private data class ProductSuffix(val shape: LymTerm, val storage: LymTerm, val packed: LymTerm)

/** Use a proof-only product of the existing getters to account for every registered member. */
private fun nominalFieldSeparation(
    universe: CoreLevel,
    body: LymTerm,
    descriptor: LymTerm,
    memberType: LymTerm,
    members: List<NominalMember>,
): LymTerm {
    val rank = listOf(universe)
    val sort = universe.succ()
    val listRank = listOf(sort)
    val pairRank = listOf(sort, sort)
    val pair = LName("lym.core.Pair")
    if (members.isEmpty()) {
        val shape = apply(heap("ObjectProductShape.leaf"), rank, CorePrelude.natLiteral(BigInteger.ZERO), body)
        val pack = LymTerm.Lam(body, bound(0))
        val empty = apply(heap("ObjectProductMemberLayout.empty"), rank, body, shape, pack)
        return apply(heap("separatedObjectFieldLayoutFromProduct"), rank, descriptor, shape, pack, empty)
    }
    // Location numbers describe the suffix after the member in the installed registry.
    val numbers = members.indices.map { CorePrelude.natLiteral(BigInteger.valueOf((members.lastIndex - it).toLong())) }
    val leaves = members.mapIndexed { index, member ->
        apply(heap("ObjectProductShape.leaf"), rank, numbers[index], member.type)
    }
    val suffixes = ArrayList<ProductSuffix>(members.size)
    for (index in members.indices.reversed()) {
        val member = members[index]
        val read = LymTerm.App(member.reader.weaken(1), bound(0))
        val rest = suffixes.lastOrNull()
        suffixes += if (rest == null) {
            ProductSuffix(leaves[index], member.type, read)
        } else {
            ProductSuffix(apply(heap("ObjectProductShape.branch"), rank, leaves[index], rest.shape),
                apply(pair, pairRank, member.type, rest.storage),
                apply(pair.child("intro"), pairRank, member.type.weaken(1), rest.storage.weaken(1), read, rest.packed))
        }
    }
    suffixes.reverse()
    val product = suffixes.first()
    val pack = LymTerm.Lam(body, product.packed)

    var listed = apply(LName("lym.core.List.nil"), listRank, memberType)
    var layout = apply(heap("ObjectProductMemberLayout.empty"), rank, body, product.shape, pack)
    for (index in members.indices.reversed()) {
        val member = members[index]
        val leaf = apply(heap("ObjectProductSlot.leaf"), rank, numbers[index], member.type)
        var slot = if (index == members.lastIndex) leaf
            else apply(heap("ObjectProductSlot.left"), rank, leaves[index], suffixes[index + 1].shape, leaf)
        for (outer in index - 1 downTo 0) {
            slot = apply(heap("ObjectProductSlot.right"), rank, leaves[outer], suffixes[outer + 1].shape, slot)
        }
        val slotType = CorePrelude.eqRefl(type(universe), member.type, sort.succ())
        val lens = apply(heap("productMemberLens"), rank, product.shape, member.type, slot, slotType)
        val getterAgrees = LymTerm.Lam(body, CorePrelude.eqRefl(member.type.weaken(1), LymTerm.App(member.reader.weaken(1), bound(0)), sort))
        val updated = LymTerm.App(LymTerm.App(member.writer.weaken(2), bound(1)), bound(0))
        val packedUpdate = LymTerm.App(pack.weaken(2), updated)
        val setterAgrees = LymTerm.Lam(body, LymTerm.Lam(member.type.weaken(1),
            CorePrelude.eqRefl(product.storage.weaken(2), packedUpdate, sort)))
        val agreement = apply(heap("ObjectProductMemberAgreement.intro"), rank, body, product.storage, member.type,
            pack, member.lens, lens, getterAgrees, setterAgrees)
        val ordinal = CorePrelude.eqRefl(LymTerm.Const(CorePrelude.NAT), numbers[index])
        layout = apply(heap("ObjectProductMemberLayout.located"), rank, body, product.shape, pack, listed,
            member.projection, slot, ordinal, slotType, agreement, layout)
        listed = apply(LName("lym.core.List.cons"), listRank, memberType, member.projection, listed)
    }
    return apply(heap("separatedObjectFieldLayoutFromProduct"), rank, descriptor, product.shape, pack, layout)
}

private fun heap(name: String) = preludeName("lym.program.heap.$name")

private fun apply(name: LName, levels: List<CoreLevel>, vararg arguments: LymTerm): LymTerm =
    arguments.fold(LymTerm.Const(name, levels) as LymTerm, LymTerm::App)

private fun nominalList(element: LymTerm, level: CoreLevel, elements: List<LymTerm>): LymTerm {
    val levels = listOf(level)
    val empty = apply(LName("lym.core.List.nil"), levels, element)
    return elements.foldRight(empty) { item, tail ->
        apply(LName("lym.core.List.cons"), levels, element, item, tail)
    }
}
