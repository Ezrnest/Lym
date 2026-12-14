package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.equivalentTo
import lymc.core.level
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.IndexedObjectOperand
import lymc.sir.IndexedBackingProjection
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalArraySlotProjection
import lymc.sir.NominalFieldOperand

private val array = LName("lym.collections.array.Array")
private val index = LName("lym.collections.array.Index")
private val arrayBody = preludeName("lym.program.heap.objectArrayBody")
private val widenArrayBody = preludeName("lym.program.heap.widenArrayBody")
private val checkedArrayOperations = LName("lym.program.heap.ObjectArrayBody.indexed")
private val fieldView = LName("lym.program.heap.nominalFieldView")
private val selectedField = LName("lym.program.heap.registry.selectedObjectField")
private val certifyField = LName("lym.program.heap.certifyObjectField")
private val projectField = LName("lym.program.places.fieldProjection")
private val projectSlot = LName("lym.program.places.Projection.indexed")
private val rawProjection = LName("lym.program.places.rawProjection")
private val reference = EffectCore.reference.child("intro")
private val indexValue = index.child("value").child("\$accessor")
private val sizeToNat = CorePrelude.SIZE.child("toNat").child("\$accessor")
private val indexedRoot = LName("lym.program.places.indexedArrayRoot")
private val indexedSlot = LName("lym.program.places.indexedProjection")
private val indexedAccess = LName("lym.program.heap.indexedArrayAccess")
internal val indexedObjectReferences = setOf(indexedRoot, indexedSlot, rawProjection, EffectCore.inspect,
    EffectCore.update, EffectCore.objectValue, reference, indexedAccess)
internal val nominalArraySlotReferences = setOf(EffectCore.inspect, EffectCore.update, EffectCore.objectValue, reference,
    fieldView, selectedField, certifyField, projectField, projectSlot, arrayBody, widenArrayBody, rawProjection, CorePrelude.EQ,
    LName("lym.program.heap.ObjectFieldKey"))

internal val nominalArraySlotAddressReferences = setOf(indexValue, sizeToNat,
    preludeName("lym.program.computation.resolvePlace"), LName("lym.program.computation.RawProjection.path.\$accessor"),
    EffectCore.reference.child("id").child("\$accessor"))

internal fun nominalArraySlotOffset(indexType: LymTerm, offset: LymTerm): LymTerm {
    val (_, parameters) = checkNotNull(indexType.constantApplication())
    return applyConstant(sizeToNat, emptyList(), listOf(applyConstant(indexValue, emptyList(), listOf(parameters.single(), offset))))
}

private data class ArraySlotType(val element: LymTerm, val length: LymTerm, val universe: CoreLevel)

private fun checkedArrayArguments(kernel: LymKernel, context: CoreContext, type: LymTerm): ArraySlotType? {
    val (head, arguments) = kernel.whnf(context, type).constantApplication() ?: return null
    if (head.name != array || arguments.size != 2) return null
    val universe = head.levels.singleOrNull() ?: return null
    return ArraySlotType(arguments[0], arguments[1], universe)
}

private fun indexAt(length: LymTerm): LymTerm = LymTerm.App(LymTerm.Const(index), length)

internal fun nominalArrayIndexType(kernel: LymKernel, context: CoreContext, fieldType: LymTerm): LymTerm? =
    checkedArrayArguments(kernel, context, fieldType)?.let { indexAt(it.length) }

private fun indexedProjection(
    context: CoreContext, instance: CheckedNominalInstance, universe: CoreLevel, system: LymTerm,
    receiver: LymTerm, index: LymTerm?, array: LymTerm, scope: CoreContext,
): NominalArraySlotProjection {
    val added = scope.size - context.size
    val (element, length) = instance.arguments.map { it.weaken(added) }
    val levels = listOf(instance.storageUniverse, universe)
    val arrayPath = applyConstant(indexedRoot, levels, listOf(element, length))
    val path = if (index == null) arrayPath else applyConstant(indexedSlot, levels, listOf(element, length, index))
    val result = if (index == null) array.weaken(added) else element
    val descriptor = instance.descriptorAt(universe).weaken(added)
    val whole = applyConstant(EffectCore.objectValue, listOf(universe), listOf(descriptor))
    val address = LymTerm.App(instance.apply(instance.layout.addressAccessor).weaken(added), receiver)
    val ref = applyConstant(reference, listOf(level(0), universe), listOf(system, whole, address))
    val raw = applyConstant(rawProjection, listOf(universe), listOf(whole, result, path))
    val backing = index?.let { IndexedBackingProjection(array.weaken(added), length, arrayPath,
        applyConstant(indexedAccess, levels, listOf(element, length)), it) }
    return NominalArraySlotProjection(listOf(system, whole, result, ref, raw), address, path, backing)
}

internal fun indexedObject(context: CoreContext, instance: CheckedNominalInstance): IndexedObjectOperand {
    val backing = instance.specialize(instance.layout.constructor.argumentTypes.single())
    return IndexedObjectOperand(backing, instance.storageUniverse, instance.apply(instance.layout.addressAccessor)) { scope, universe, system, receiver ->
        indexedProjection(context, instance, universe, system, receiver, null, backing, scope)
    }
}

internal fun indexedObjectSlot(kernel: LymKernel, context: CoreContext, instance: CheckedNominalInstance): NominalArraySlotOperand {
    val backing = instance.specialize(instance.layout.constructor.argumentTypes.single())
    val (element, length, universe) = checkNotNull(checkedArrayArguments(kernel, context, backing))
    val offsetType = indexAt(length)
    val dictionary = applyConstant(arrayBody, listOf(universe), listOf(element, length))
    val operations = kernel.whnf(context, dictionary).constantApplication()
    if (operations?.first?.name != checkedArrayOperations || operations.second.size != 7) {
        throw CoreKernelException("expected the checked Array backing operations")
    }
    val (read, write) = operations.second.drop(3)
    return NominalArraySlotOperand(element, offsetType, read, write, instance.storageUniverse) { scope, rank, system, receiver, offset ->
        kernel.checkTerm(scope, offset, offsetType.weaken(scope.size - context.size))
        indexedProjection(context, instance, rank, system, receiver, offset, backing, scope)
    }
}

/** Build the registered projection from the checked field, rather than from the authored address. */
internal fun nominalArraySlot(
    kernel: LymKernel, context: CoreContext, instance: CheckedNominalInstance, member: NominalFieldOperand,
): NominalArraySlotOperand? {
    val (element, length, backingUniverse) = checkedArrayArguments(kernel, context, member.type) ?: return null
    val indexType = indexAt(length)
    val dictionary = applyConstant(arrayBody, listOf(backingUniverse), listOf(element, length))
    val backingOperations = kernel.whnf(context, dictionary).constantApplication()
    if (backingOperations?.first?.name != checkedArrayOperations || backingOperations.second.size != 7) {
        throw CoreKernelException("expected the checked Array backing operations")
    }
    val (read, write) = backingOperations.second.drop(3)
    val layout = instance.layout
    val metadataAccessor = layout.stable?.metadataAccessor?.let(instance::apply)
    return NominalArraySlotOperand(element, indexType, read, write, instance.storageUniverse) { scope, universe, system, receiver, offset ->
        val rank = listOf(universe)
        val added = scope.size - context.size
        check(added >= 0) { "array request precedes the checked field scope" }
        kernel.checkTerm(scope, offset, indexType.weaken(added))
        val actualDescriptor = instance.descriptorAt(universe).weaken(added)
        val actual = metadataAccessor?.let { LymTerm.App(actualDescriptor, LymTerm.App(it.weaken(added), receiver)) }
            ?: actualDescriptor
        val backing = member.type.weaken(added)
        val key = member.key.weaken(added)
        val elementType = element.weaken(added)
        val view = applyConstant(fieldView, rank, listOf(backing, key))
        val candidate = applyConstant(selectedField, rank, listOf(actual, view, LymTerm.Const(LName("lym.core.True.intro"))))
        val certify = applyConstant(certifyField, rank, listOf(actual, view, candidate))
        val registered = withProjectionEquality(kernel, scope, certify)
        val named = applyConstant(projectField, rank, listOf(actual, view, registered, key))
        val field = withProjectionEquality(kernel, scope, named)
        val whole = applyConstant(EffectCore.objectValue, rank, listOf(actual))
        val lengthValue = length.weaken(added)
        val actualDictionary = dictionary.weaken(added)
        val operations = if (backingUniverse.equivalentTo(universe)) actualDictionary else
            applyConstant(widenArrayBody, listOf(backingUniverse, universe), listOf(backing, elementType, lengthValue, actualDictionary))
        val projected = applyConstant(projectSlot, rank,
            listOf(whole, backing, elementType, lengthValue, field, operations, offset))
        val raw = applyConstant(rawProjection, rank, listOf(whole, elementType, projected))
        val address = LymTerm.App(member.addressAccessor.weaken(added), receiver)
        val ref = applyConstant(reference, listOf(level(0), universe), listOf(system, whole, address))
        NominalArraySlotProjection(listOf(system, whole, elementType, ref, raw), address, projected,
            IndexedBackingProjection(backing, lengthValue, field, operations, offset, key))
    }
}

private fun withProjectionEquality(kernel: LymKernel, scope: CoreContext, partial: LymTerm): LymTerm {
    fun reject(): Nothing = throw CoreKernelException("the array field is not registered at its declared type and key")
    val binder = kernel.whnf(scope, kernel.infer(scope, partial)) as? LymTerm.Pi ?: reject()
    val (head, operands) = kernel.whnf(scope, binder.domain).constantApplication() ?: reject()
    if (head.name != CorePrelude.EQ || operands.size != 3 || head.levels.size != 1) reject()
    val (type, left, right) = operands
    if (!kernel.isDefEq(scope, type, left, right)) reject()
    return LymTerm.App(partial, CorePrelude.eqRefl(type, kernel.whnf(scope, right), head.levels.single()))
}
