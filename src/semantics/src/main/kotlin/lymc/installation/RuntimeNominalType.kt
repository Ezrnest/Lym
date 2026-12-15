package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.normalize
import lymc.core.outerBinders
import lymc.sir.NominalMemberKind
import lymc.sir.SirValue
import lymc.sir.isEffectTypeParameter
import lymc.sir.nominalTypeHead

internal data class ScopedNominalArguments(
    val typeArguments: List<RuntimeValueType>, val openArguments: Map<Int, LymTerm>, val hasOpenErasedArguments: Boolean,
)

private data class ScopedNominalKey(
    val declaration: CheckedNominalClass, val levels: List<CoreLevel>, val arguments: ScopedNominalArguments,
)

/** An exact installed heap type. Specialized ordinals are local to its layout resolver. */
class RuntimeNominalType internal constructor(
    internal val instance: CheckedNominalInstance,
    val specialization: Int?,
    private val layouts: RuntimeNominalLayouts,
    private val context: CoreContext = CoreContext.empty,
    private val typeParameters: Map<Int, Int> = emptyMap(),
    private val staticSlots: Map<Int, Int> = typeParameters,
    scopedArguments: ScopedNominalArguments? = null,
) : RuntimeValueType {
    val declaration: CheckedNominalClass get() = instance.layout
    val name: LName get() = declaration.name
    val referenceOnly: Boolean get() = declaration.referenceOnly
    val importedConstructor: Boolean get() = declaration.importedInterface && declaration.parent != null
    val importedGenericClass: Boolean get() = declaration.importedInterface && declaration.parametric && !referenceOnly
    internal val virtualSlots: List<CheckedVirtualSlotSelection> by lazy { layouts.virtualSlotsOf(declaration) }
    val hasVirtualSlots: Boolean get() = virtualSlots.isNotEmpty()
    /** The declaring worker and every applied receiver use the same runtime class and virtual slot. */
    val genericVirtualDeclaration: RuntimeNominalType? by lazy {
        if (declaration.parametric && declaration.hasVirtualSlots) layouts.virtualDeclaration(declaration) else null
    }
    val virtualMembers: List<CheckedRuntimeVirtualMember> by lazy {
        java.util.List.copyOf(virtualSlots.map { slot ->
            val chain = generateSequence(this) { it.parent }.toList()
            val owner = chain.first { it.declaration === slot.implementationOwner }
            val root = chain.first { it.name == slot.declaration.nominalOwner }
            val signature = checkNotNull(slot.declaration.sourceInterface.virtualSignatureAt(root.instance))
            CheckedRuntimeVirtualMember(slot.slot, slot.method, checkNotNull(slot.program.virtualMethod).kind, owner,
                virtualSignature(signature.arguments.parameterTypes, signature.returnType)) {
                slot.localWorker?.let(layouts.virtualWorkerOf)
            }
        })
    }
    val argumentTypes: List<LymTerm> = if (referenceOnly) emptyList()
        else java.util.List.copyOf(declaration.constructor.argumentTypes.map(instance::specialize))
    // A reference-only client gets a sparse read view, never constructor
    // arguments. Keep its local field index distinct from the provider slot.
    private val visibleGuards = declaration.guardSlots.entries.sortedBy { it.value }
    val fieldNames: List<String> = java.util.List.copyOf(if (referenceOnly) visibleGuards.map { it.key.spelling }
        else declaration.fields.map { it.spelling })
    val fieldTypes: List<LymTerm> = java.util.List.copyOf(if (referenceOnly) visibleGuards.map {
        instance.specialize(declaration.projectionFields.getValue(it.key).type)
    } else declaration.fields.map { instance.specialize(it.type) })

    fun guardSlot(slot: Int): Int? = when {
        referenceOnly -> visibleGuards[slot].value
        declaration.exportsOpaqueReference -> declaration.mutableArguments[slot].takeIf { it in declaration.guardSlots.values }
        else -> null
    }
    val stableFieldTypes: List<LymTerm> = java.util.List.copyOf(declaration.stable?.fields.orEmpty().map { instance.specialize(it.type) })

    /** Authored type arguments of an instance of a shared nominal template. */
    val typeArguments: List<RuntimeValueType> by lazy {
        scopedArguments?.typeArguments ?: layouts.nominalArguments(instance, CoreContext.empty, emptyMap())?.typeArguments.orEmpty()
    }

    val hasOpenErasedArguments: Boolean = scopedArguments?.hasOpenErasedArguments == true
    internal val hasOpenArguments: Boolean get() = hasOpenErasedArguments || runtimeTypeParametersOf(typeArguments).isNotEmpty()

    private fun memberType(type: LymTerm): RuntimeValueType? = layouts.memberType(type, context, typeParameters, staticSlots)

    private val runtimeArguments by lazy { argumentTypes.map(::memberType) }
    private val runtimeFields by lazy { fieldTypes.map(::memberType) }
    private val runtimeStableFields by lazy { stableFieldTypes.map(::memberType) }
    /** A present plan assigns every omitted argument to fixed storage in the public declaration. */
    val erasedStorage: Map<Int, Int>? by lazy {
        if (referenceOnly) return@lazy null
        val storage = layouts.sharedStorage(declaration) ?: return@lazy null
        storage.erasedArguments.takeIf { storage.fixedArguments.all { (slot, type) -> runtimeArguments[slot] == type } }
    }
    /** Calling conventions for functions stored through both generic and specialized views. */
    val callableStorage: Map<Int, RuntimeCallable> by lazy {
        if (erasedStorage == null) emptyMap() else layouts.sharedStorage(declaration)?.callables.orEmpty()
    }
    val isException: Boolean by lazy { generateSequence(declaration) { it.parent }.last().name == exceptionRoot }

    val parent: RuntimeNominalType? by lazy {
        instance.parent()?.let { type ->
            checkNotNull(if (type.maxLooseBVarIndex < 0) layouts.resolve(type) else layouts.resolveScoped(context, type, staticSlots))
        }
    }

    val parentConstructor: List<RuntimeParentArgument>? by lazy {
        val inherited = parent ?: return@lazy null
        val arguments = declaration.parentArguments ?: return@lazy null
        java.util.List.copyOf(arguments.mapIndexed { slot, argument ->
            when (argument) {
                is CheckedParentArgument.Parameter -> RuntimeParentArgument.Parameter(argument.slot)
                is CheckedParentArgument.Closed -> {
                    val constant = layouts.constructorConstant(inherited.argumentTypes[slot], argument.value) ?: return@lazy null
                    RuntimeParentArgument.Constant(constant)
                }
            }
        })
    }

    fun argumentType(slot: Int): RuntimeValueType? = runtimeArguments.getOrNull(slot)
    fun fieldType(slot: Int): RuntimeValueType? = runtimeFields.getOrNull(slot)
    fun stableFieldType(slot: Int): RuntimeValueType? = runtimeStableFields.getOrNull(slot)

    internal fun virtualSignature(parameters: List<LymTerm>, result: LymTerm): RuntimeVirtualSignature =
        RuntimeVirtualSignature(parameters, result, context) { scope, type -> layouts.memberType(type, scope, typeParameters, staticSlots) }
}

/** Storage from an open class declaration, independent of any use of its constructor. */
class RuntimeNominalClassTemplate internal constructor(
    val declaration: CheckedNominalClass, constructorStorage: List<RuntimeNominalArgumentStorage>,
) {
    val constructorStorage: List<RuntimeNominalArgumentStorage> = java.util.List.copyOf(constructorStorage)
}

sealed interface RuntimeNominalArgumentStorage {
    data class Fixed(val type: RuntimeValueType) : RuntimeNominalArgumentStorage
    data class Erased(val slot: Int) : RuntimeNominalArgumentStorage
}

/** A signed source slot signature and the locally admitted runtime types of its operands. */
class RuntimeVirtualSignature internal constructor(
    argumentTypes: List<LymTerm>, val returnType: LymTerm, initial: CoreContext, resolve: (CoreContext, LymTerm) -> RuntimeValueType?,
) {
    val argumentTypes: List<LymTerm> = java.util.List.copyOf(argumentTypes)
    private val layouts by lazy {
        var scope = initial
        val parameters = this.argumentTypes.map { type ->
            resolve(scope, type).also { scope = scope.extend(null, type) }
        }
        parameters to resolve(scope, returnType)
    }

    fun runtimeArgumentTypeOf(index: Int): RuntimeValueType? = layouts.first.getOrNull(index)
    fun runtimeReturnType(): RuntimeValueType? = layouts.second
}

/** An installed slot selected for this nominal class, with its exact declaring view. */
class CheckedRuntimeVirtualMember internal constructor(
    val slot: LName, val method: LName, val kind: NominalMemberKind, val owner: RuntimeNominalType,
    val signature: RuntimeVirtualSignature, openImplementation: () -> CheckedEffectExecutionEntry?,
) {
    val argumentTypes: List<LymTerm> get() = signature.argumentTypes
    val returnType: LymTerm get() = signature.returnType
    fun runtimeArgumentTypeOf(index: Int): RuntimeValueType? = signature.runtimeArgumentTypeOf(index)
    fun runtimeReturnType(): RuntimeValueType? = signature.runtimeReturnType()

    val implementation: CheckedEffectExecutionEntry? by lazy(openImplementation)
}

/** Kernel-checked operands to the actual parent's source constructor. */
internal sealed interface CheckedParentArgument {
    data class Parameter(val slot: Int) : CheckedParentArgument
    data class Closed(val value: LymTerm) : CheckedParentArgument
}

/** Evaluated constructor inputs in the enclosing class or closed data supplied to its parent. */
sealed interface RuntimeParentArgument {
    data class Parameter(val slot: Int) : RuntimeParentArgument
    data class Constant(val value: RuntimeConstant) : RuntimeParentArgument
}

/** An installed projection with its receiver and the class that owns the actual storage. */
class CheckedNominalStableField internal constructor(val owner: RuntimeNominalType, slot: Int) {
    val storageOwner: RuntimeNominalType
    val storageSlot: Int

    init {
        val selected = checkNotNull(owner.declaration.stable).fields[slot]
        storageOwner = generateSequence(owner) { it.parent }.first { it.name == selected.storageOwner }
        storageSlot = selected.storageSlot
    }
}

/** An ancestor view of the same installed runtime reference. */
class CheckedNominalConversion internal constructor(
    val receiver: SirValue, val source: RuntimeNominalType, val target: RuntimeNominalType,
)

internal class RuntimeNominalLayouts(
    private val kernel: LymKernel,
    private val publicKernel: LymKernel,
    private val findClass: (LName) -> CheckedNominalClass?,
    val virtualSlotsOf: (CheckedNominalClass) -> List<CheckedVirtualSlotSelection>,
    val virtualWorkerOf: (LName) -> CheckedEffectExecutionEntry?,
    private val typeBindings: () -> RuntimeTypeBindings,
) {
    private val exact = mutableMapOf<LymTerm, RuntimeNominalType>()
    private val byClass = mutableMapOf<CheckedNominalClass, MutableList<RuntimeNominalType>>()
    private val scoped = mutableMapOf<ScopedNominalKey, MutableList<RuntimeNominalType>>()
    private val shared = mutableMapOf<CheckedNominalClass, SharedNominalStorage?>()

    @Synchronized
    fun checkingKernel(): LymKernel = kernel.copy()

    fun contains(name: LName): Boolean = findClass(name) != null

    /** Specialize signed field types under an already checked, normalized receiver type. */
    fun publicStableFieldsOf(checker: LymKernel, context: CoreContext, applied: LymTerm): Map<Int, LymTerm> {
        val declaration = nominalTypeHead(applied)?.name?.let(findClass) ?: return emptyMap()
        val fields = declaration.stable?.fields ?: return emptyMap()
        val instance = CheckedNominalInstance.instantiate(checker, context, declaration, applied) ?: return emptyMap()
        return buildMap {
            fields.forEachIndexed { slot, field ->
                if (!field.privateToOwner) put(slot, instance.specialize(field.type))
            }
        }
    }

    fun resolveMonomorphic(type: LymTerm): RuntimeNominalType? = resolve(type, monomorphic = true)

    fun resolve(type: LymTerm): RuntimeNominalType? = resolve(type, monomorphic = false)

    fun virtualDeclaration(declaration: CheckedNominalClass): RuntimeNominalType {
        val parameters = declaration.typeParameters
        val scope = parameters.fold(CoreContext.empty) { context, binder -> context.extend(binder.nameHint, binder.type) }
        val owner = LymTerm.Const(declaration.name, declaration.referenceConstructor.levels)
        val applied = parameters.indices.reversed().fold(owner as LymTerm) { type, index -> LymTerm.App(type, bound(index)) }
        return checkNotNull(resolveScoped(scope, applied, parameters.indices.associateWith { it })) {
            "cannot represent generic virtual class '${declaration.name}' in its declared scope"
        }
    }

    /** Resolve an open receiver in its checked telescope, while retaining the owning class's storage plan. */
    @Synchronized
    fun resolveScoped(context: CoreContext, type: LymTerm, staticSlots: Map<Int, Int>): RuntimeNominalType? {
        if (type.maxLooseBVarIndex >= context.size) return null
        if (type.maxLooseBVarIndex < 0) return resolve(type)
        val applied = kernel.whnf(context, type)
        if (applied.maxLooseBVarIndex < 0) return resolve(applied)
        val head = nominalTypeHead(applied) ?: return null
        val declaration = findClass(head.name) ?: return null
        val checked = CheckedNominalInstance.instantiate(kernel, context, declaration, applied) ?: return null
        val normalized = checked.arguments.mapIndexed { slot, actual ->
            if (actual.maxLooseBVarIndex < 0 || actual is LymTerm.BVar) return@mapIndexed actual
            val reduced = kernel.whnf(context, actual)
            val domain = checked.parameterDomains[slot]
            if (reduced.maxLooseBVarIndex < 0 || reduced is LymTerm.BVar || isEffectTypeParameter(domain)) reduced
            else kernel.normalize(context, domain, reduced)
        }
        val instance = if (normalized == checked.arguments) checked else {
            // Index expressions may carry unused local bindings even when the value itself is closed.
            val normalizedType = normalized.fold(head as LymTerm, LymTerm::App)
            if (normalizedType.maxLooseBVarIndex < 0) return resolve(normalizedType)
            CheckedNominalInstance.instantiate(kernel, context, declaration, normalizedType) ?: return null
        }
        // Classification probes fields with no static slots. An argument still
        // open after reduction cannot be a fixed field. Asking for its owner's
        // shared storage here could re-enter the classification of that owner.
        if (staticSlots.isEmpty()) return null
        val typeSlots = staticSlots.filterKeys { slot ->
            isEffectTypeParameter(checkNotNull(context.lookup(context.size - slot - 1)).type)
        }
        val arguments = nominalArguments(instance, context, staticSlots, typeSlots) ?: return null
        if (arguments.openArguments.isEmpty()) return null
        val key = ScopedNominalKey(declaration, head.levels.map(CoreLevel::normalize), arguments)
        val candidates = scoped.getOrPut(key, ::mutableListOf)
        candidates.firstOrNull { candidate ->
            instance.arguments.indices.all { slot ->
                // Open arguments have already been matched in authored scope. The other arguments can share their physical layout.
                slot in arguments.openArguments || sameClosedArgument(
                    instance.parameterDomains[slot], candidate.instance.arguments[slot], instance.arguments[slot],
                )
            }
        }?.let { return it }
        val layouts = byClass.getOrPut(declaration, ::mutableListOf)
        return RuntimeNominalType(instance, layouts.size, this, context, typeSlots, staticSlots, arguments).also {
            layouts.add(it)
            candidates.add(it)
        }
    }

    private fun sameClosedArgument(domain: LymTerm, left: LymTerm, right: LymTerm): Boolean =
        left == right || if (isEffectTypeParameter(domain)) kernel.isTypeDefEq(CoreContext.empty, left, right)
        else kernel.isDefEq(CoreContext.empty, left, right)

    @Synchronized
    private fun resolve(type: LymTerm, monomorphic: Boolean): RuntimeNominalType? {
        if (type.maxLooseBVarIndex >= 0 || type.maxUniverseParameterId >= 0) return null
        val applied = kernel.whnf(CoreContext.empty, type)
        val declaration = nominalTypeHead(applied)?.name?.let(findClass) ?: return null
        if (monomorphic && declaration.parametric) return null
        exact[applied]?.let { return it }
        val instance = CheckedNominalInstance.instantiate(kernel, CoreContext.empty, declaration, applied) ?: return null
        if (instance.storageUniverse != level(0) && !declaration.hasScopedRuntimeArguments()) return null
        val layouts = byClass.getOrPut(declaration, ::mutableListOf)
        val admitted = layouts.firstOrNull {
            it.instance.type.maxLooseBVarIndex < 0 && kernel.isTypeDefEq(CoreContext.empty, it.instance.type, applied)
        }
            ?: RuntimeNominalType(instance, layouts.size.takeIf { declaration.parametric }, this).also(layouts::add)
        exact[applied] = admitted
        return admitted
    }

    fun memberType(type: LymTerm): RuntimeValueType? =
        resolve(type) ?: checkingKernel().runtimeType(CoreContext.empty, type, typeBindings())

    fun memberType(type: LymTerm, context: CoreContext, typeParameters: Map<Int, Int>, staticSlots: Map<Int, Int>): RuntimeValueType? =
        if (type.maxLooseBVarIndex < 0) memberType(type)
        else checkingKernel().runtimeType(context, type, typeBindings(), typeParameters, staticSlots)

    private fun CheckedNominalClass.hasScopedRuntimeArguments(): Boolean =
        parametric && (referenceOnly || sharedStorage(this) != null)

    fun nominalArguments(
        instance: CheckedNominalInstance, context: CoreContext, staticSlots: Map<Int, Int>, typeSlots: Map<Int, Int> = staticSlots,
    ): ScopedNominalArguments? {
        if (!instance.layout.hasScopedRuntimeArguments()) return null
        val types = mutableListOf<RuntimeValueType>()
        val open = mutableMapOf<Int, LymTerm>()
        val referencedSlots = mutableSetOf<Int>()
        // The layout key must retain the actual index expression, in a scope independent of later locals.
        val authored = object : AbstractList<LymTerm>() {
            override val size: Int get() = context.size
            override fun get(index: Int): LymTerm = bound(staticSlots.getValue(index))
        }
        for ((index, argument) in instance.arguments.withIndex()) {
            val domain = instance.parameterDomains[index]
            val isType = isEffectTypeParameter(domain)
            if (domain is LymTerm.Sort && !isType) return null
            if (argument.maxLooseBVarIndex >= 0) {
                for (binder in argument.outerBinders()) {
                    referencedSlots.add(staticSlots[context.size - 1 - binder] ?: return null)
                }
                open[index] = argument.instantiateArguments(authored)
            }
            if (isType) types.add(memberType(argument, context, typeSlots, staticSlots) ?: return null)
        }
        val represented = runtimeTypeParametersOf(types)
        return ScopedNominalArguments(java.util.List.copyOf(types), java.util.Map.copyOf(open), referencedSlots.any { it !in represented })
    }

    @Synchronized
    fun sharedStorage(declaration: CheckedNominalClass): SharedNominalStorage? {
        if (declaration !in shared) shared[declaration] = classifyStorage(declaration)
        return shared[declaration]
    }

    fun publicTemplate(declaration: CheckedNominalClass): RuntimeNominalClassTemplate? {
        val storage = sharedStorage(declaration) ?: return null
        val arguments = declaration.constructor.argumentTypes.indices.map { slot ->
            storage.erasedArguments[slot]?.let { RuntimeNominalArgumentStorage.Erased(it) }
                ?: RuntimeNominalArgumentStorage.Fixed(storage.fixedArguments.getValue(slot))
        }
        return RuntimeNominalClassTemplate(declaration, arguments)
    }

    private fun classifyStorage(declaration: CheckedNominalClass): SharedNominalStorage? {
        if (!declaration.parametric) return SharedNominalStorage(emptyMap(), emptyMap())
        if (declaration.parent != null) return null
        val telescope = declaration.typeParameters
        val context = telescope.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
        val bindings = typeBindings()
        val fixed = linkedMapOf<Int, RuntimeValueType>()
        val erased = linkedMapOf<Int, Int>()
        val callables = linkedMapOf<Int, RuntimeCallable>()
        val typeSlots = telescope.indices.filter { isEffectTypeParameter(telescope[it].type) }.associateWith { it }
        for ((slot, type) in declaration.constructor.argumentTypes.withIndex()) {
            val known = publicKernel.runtimeType(context, type, bindings)
            if (known != null) {
                fixed[slot] = known
                continue
            }
            val normalized = publicKernel.whnf(context, type)
            if (normalized.maxLooseBVarIndex < 0 && normalized.maxUniverseParameterId < 0) return null
            if (publicKernel.isErasedRuntimeBinding(context, normalized)) return null
            // The object slot alone cannot adapt a concrete function interface
            // to a generic one. Fix the callable carrier in the owner's scope.
            if (normalized is LymTerm.Pi || nominalTypeHead(normalized)?.name == lymc.sir.EffectCallbackType.handle) {
                val callable = publicKernel.runtimeType(context, normalized, bindings, typeSlots, emptyMap()) as? RuntimeCallable
                if (callable != null && callable.nominalReferences().none()) callables[slot] = callable
            }
            erased[slot] = if (normalized is LymTerm.BVar) telescope.lastIndex - normalized.index else telescope.size + slot
        }
        return SharedNominalStorage(java.util.Map.copyOf(fixed), java.util.Map.copyOf(erased), java.util.Map.copyOf(callables))
    }

    fun constructorConstant(type: LymTerm, term: LymTerm): RuntimeConstant? {
        val checker = checkingKernel()
        val context = CoreContext.empty
        val bindings = typeBindings()
        val layout = checker.runtimeType(context, type, bindings) as? RuntimeDataType ?: return null
        return checker.runtimeConstant(layout, checker.normalize(context, type, term), bindings)
    }
}

internal class SharedNominalStorage(
    val fixedArguments: Map<Int, RuntimeValueType>, val erasedArguments: Map<Int, Int>,
    val callables: Map<Int, RuntimeCallable> = emptyMap(),
)
