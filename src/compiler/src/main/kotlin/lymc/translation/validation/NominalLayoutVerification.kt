package lymc.translation.validation

import lymc.installation.CheckedEffectExecutionEntry
import lymc.installation.CheckedRuntimeVirtualMember
import lymc.installation.RuntimeNominalArgumentStorage
import lymc.installation.RuntimeNominalClassTemplate
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeParentArgument
import lymc.mir.MirNominalArgumentStorage
import lymc.mir.MirNominalClassTemplate
import lymc.mir.MirNominalLayout
import lymc.mir.MirNominalType
import lymc.mir.MirParentConstructor
import lymc.mir.MirValue
import lymc.mir.effectReply
import lymc.translation.hasRuntimeStorage
import lymc.translation.mirConstructorTypes
import lymc.translation.mirExceptionMessage
import lymc.translation.mirIdentity
import lymc.translation.mirOrigin
import lymc.translation.mirParameters
import lymc.translation.mirPrimaryFields
import lymc.translation.toMirType
import lymc.translation.mirStableFields
import lymc.translation.mirVirtualKind
import lymc.translation.referencedNominalTypes
import lymc.installation.nominalReferences
import lymc.translation.toEffectResult
import lymc.translation.toMirStorageType

internal fun checkNominalLayout(
    initial: RuntimeNominalType,
    layouts: Map<MirNominalType, MirNominalLayout>,
    checked: MutableMap<MirNominalType, RuntimeNominalType>,
    followVirtual: ((Int, CheckedEffectExecutionEntry, CheckedRuntimeVirtualMember) -> Unit)? = null,
    reject: (String) -> Nothing,
) {
    val pending = ArrayDeque(listOf(initial))
    while (pending.isNotEmpty()) {
        val source = pending.removeFirst()
        val identity = source.mirIdentity()
        val previous = checked.putIfAbsent(identity, source)
        if (previous != null) {
            if (previous != source) reject("conflicting installed layout for '${source.name}'")
            continue
        }
        if (!source.referenceOnly && !source.hasRuntimeStorage()) reject("unsupported primary storage for '${source.name}'")
        val candidate = layouts[identity] ?: reject("missing layout for '${source.name}'")
        if (candidate.origin != source.mirOrigin()) reject("changed reference origin of '${source.name}'")
        val declaration = source.declaration
        if (candidate.parent != source.parent?.mirIdentity() || candidate.open != declaration.constructor.open ||
            candidate.referenceProtocol != (declaration.referenceProtocol != null)) {
            reject("changed class ancestry of '${source.name}'")
        }
        if (candidate.callableStorage != source.callableStorage.mapValues { it.value.toMirType() }) {
            reject("changed generic function storage of '${source.name}'")
        }
        if (candidate.erasedStorage != source.erasedStorage) {
            reject("changed erased constructor storage of '${source.name}'")
        }
        if (candidate.importedGenericClass != source.importedGenericClass || candidate.virtualDeclaration != source.genericVirtualDeclaration?.mirIdentity()) {
            reject("changed generic constructor origin of '${source.name}'")
        }
        val exceptionMessage = source.mirExceptionMessage()
        if (candidate.isException != source.isException || candidate.exceptionMessage != exceptionMessage) {
            reject("changed nominal exception layout for '${source.name}'")
        }
        val fields = source.mirPrimaryFields() ?: reject("unsupported primary field layout for '${source.name}'")
        if (candidate.fields != fields) reject("changed primary field layout for '${source.name}'")
        val stable = source.mirStableFields() ?: reject("unsupported stable field layout for '${source.name}'")
        if (candidate.stableFields != stable) reject("changed stable field layout for '${source.name}'")
        if (candidate.constructorParameters != source.mirConstructorTypes() ||
            candidate.mutableArguments != declaration.mutableArguments) reject("changed constructor layout for '${source.name}'")
        val members = source.virtualMembers.filter { it.owner.mirIdentity() == identity }
        if (candidate.virtualMembers.size != members.size) reject("changed virtual slots of '${source.name}'")
        for ((member, actual) in members.zip(candidate.virtualMembers)) {
            val parameters = member.signature.mirParameters(pending::addLast, reject)
            val result = member.runtimeReturnType().toEffectResult(pending::addLast)
                ?: reject("unsupported virtual result of '${member.method}'")
            if (actual.slot != member.slot.value || actual.kind != member.mirVirtualKind() ||
                actual.parameters != parameters || actual.result != result.effectReply()) {
                reject("changed virtual slot '${member.slot}' of '${source.name}'")
            }
            val worker = member.implementation
            if (worker == null) {
                if (actual.worker != null) reject("added a local worker for imported slot '${member.slot}'")
            } else {
                val index = actual.worker ?: reject("missing worker for virtual slot '${member.slot}'")
                val follow = followVirtual ?: reject("runtime layout for '${source.name}' needs checked virtual dispatch")
                follow(index, worker, member)
            }
        }
        val usesParentConstructor = source.parent != null && exceptionMessage == null
        when (val parent = candidate.parentConstructor) {
            null -> if (usesParentConstructor) reject("missing parent constructor for '${source.name}'")
            MirParentConstructor.Imported -> if (!usesParentConstructor || !source.importedConstructor) {
                reject("changed constructor origin for '${source.name}'")
            }
            is MirParentConstructor.Local -> {
                val arguments = source.parentConstructor?.takeIf { usesParentConstructor && !source.importedConstructor }
                    ?: reject("changed constructor origin for '${source.name}'")
                if (parent.arguments.size != arguments.size) reject("changed parent constructor signature for '${source.name}'")
                for ((slot, expected) in arguments.withIndex()) when (expected) {
                    is RuntimeParentArgument.Parameter -> if (parent.arguments[slot] != MirValue.Parameter(expected.slot)) {
                        reject("changed parent constructor argument ${slot + 1} for '${source.name}'")
                    }
                    is RuntimeParentArgument.Constant -> checkRuntimeConstant(expected.value, parent.arguments[slot]) {
                        reject("parent constructor argument ${slot + 1} for '${source.name}' $it")
                    }
                }
            }
        }
        pending.addAll(source.referencedNominalTypes())
    }
}

internal fun checkNominalTemplates(
    sources: List<RuntimeNominalClassTemplate>, candidates: List<MirNominalClassTemplate>,
    checkLayout: (RuntimeNominalType) -> Unit, reject: (String) -> Nothing,
) {
    if (sources.map { it.declaration.name.value } != candidates.map { it.owner }) {
        reject("changed public nominal class templates")
    }
    for ((source, candidate) in sources.zip(candidates)) {
        val declaration = source.declaration
        val name = declaration.name
        if (candidate.open != declaration.constructor.open) reject("changed class modality of '$name'")
        val mutable = declaration.mutableArguments.zip(declaration.fields).toMap()
        val stable = declaration.stable?.fields.orEmpty().associateBy { declaration.stableArguments[it.storageSlot] }
        if (candidate.constructorStorage.size != source.constructorStorage.size) {
            reject("changed constructor storage arity of '$name'")
        }
        for ((slot, expected) in source.constructorStorage.withIndex()) {
            val field = candidate.fields[slot]
            val stableField = stable[slot]
            val spelling = stableField?.spelling ?: mutable.getValue(slot).spelling
            val guard = declaration.exportsOpaqueReference && slot in declaration.guardSlots.values
            if (field.spelling != spelling || field.argumentSlot != slot || field.stable != (stableField != null) || field.guard != guard) {
                reject("changed public field '$name.$spelling' or its constructor slot")
            }
            val actual = candidate.constructorStorage[slot]
            when (expected) {
                is RuntimeNominalArgumentStorage.Erased -> {
                    if (actual != MirNominalArgumentStorage.Erased(expected.slot)) {
                        reject("changed erased constructor storage of '$name.$spelling'")
                    }
                }
                is RuntimeNominalArgumentStorage.Fixed -> {
                    val type = expected.type
                    val storage = type.toMirStorageType()
                        ?: reject("unsupported storage of '$name.$spelling'")
                    if (actual != MirNominalArgumentStorage.Fixed(storage)) {
                        reject("changed fixed constructor storage of '$name.$spelling'")
                    }
                    type.nominalReferences().forEach(checkLayout)
                }
            }
        }
    }
}
