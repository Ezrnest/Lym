package lymc.toolchain

import java.io.DataInputStream
import java.io.DataOutputStream
import lymc.artifact.ArtifactIdentity
import lymc.artifact.BoundedBytes
import lymc.artifact.CoreInterfaceCodec
import lymc.artifact.CoreTermCodec
import lymc.artifact.format
import lymc.artifact.readCount
import lymc.artifact.readRequiredString
import lymc.artifact.readString
import lymc.artifact.readTag
import lymc.artifact.writeString
import lymc.core.CoreInterfaceEntry
import lymc.core.LName
import lymc.core.CoreBinding
import lymc.core.LymTerm
import lymc.installation.PublishedEffectSignature
import lymc.installation.PublishedVirtualAccessAdmission
import lymc.installation.PublishedModuleInterface
import lymc.installation.PublishedNominalClass
import lymc.installation.PublishedVirtualMethod
import lymc.signature.CallPhase
import lymc.signature.CallableSignature
import lymc.signature.ParameterField
import lymc.sir.CallableContract
import lymc.sir.CallableGuarantees
import lymc.sir.NominalMemberKind
import lymc.sir.NominalParameter
import lymc.sir.NominalStorage
import lymc.sir.RecordFieldBinding

/** Source interface metadata and separately encoded compile-time Core support. */
internal object LibraryInterfaceCodec {
    private const val tacticImplementationVersion = 1
    private const val ruleGroupVersion = 2
    private const val workerVersion = 3
    private const val defaultDecisionVersion = 4

    fun encode(surface: PublishedModuleInterface, includeTactics: Boolean = true): ByteArray {
        val implementations = if (includeTactics) surface.tacticImplementations else emptyMap()
        val metadata = BoundedBytes(LogicLibraryCodec.maxBytes)
        val writer = ReplayWriter(metadata)
        with(writer) {
            values(surface.effects.sortedBy { it.name }) { effect ->
                val contract = effect.contract
                val signature = contract.signature
                name(effect.name)
                term(contract.type)
                writeInt(signature.explicitParameterCount - signature.genericParameterCount)
                writeInt(signature.genericParameterCount)
                requirements(signature.requirements)
                writeBoolean(contract.guarantees.pure)
                require(effect.returnedClosureDepth >= 0 && (!effect.returnsNormalClosure || contract.guarantees.noThrow))
                // The run receipt for a single reply is independent of the nested-depth marker.
                require(!effect.returnsContractedClosure || effect.returnedClosureDepth == 1)
                require(!effect.forwardsValueClosure || effect.returnsNormalClosure && !effect.returnsContractedClosure)
                val valueFlag = if (effect.forwardsValueClosure) 16 else 0
                when (effect.returnedClosureDepth) {
                    0 -> writeByte(if (contract.guarantees.noThrow) 1 else 0)
                    1 -> writeByte(if (effect.returnsContractedClosure) 11 else 3 or valueFlag)
                    else -> {
                        writeByte(7 or valueFlag)
                        writeInt(effect.returnedClosureDepth)
                    }
                }
                optional(contract.access, ::interfaceAccess)
                values(contract.postconditions, ::effectPost)
                optional(effect.nominalOwner, ::name)
                values(effect.axioms.sorted(), ::name)
                values(signature.contextParameters, ::writeInt)
                optional(effect.virtualMethod) { method ->
                    writeByte(method.kind.ordinal)
                    name(method.slot)
                    optional(method.predecessor, ::name)
                }
                writeBoolean(contract.guarantees.terminating)
                effectParameterFlags(contract.guarantees.certifiedResult, signature.ghostParameters)
                values(effect.universeParameters, ::writeInt)
                values(contract.exceptions, ::name)
                values(contract.entryObservations) { observation -> entryPath(observation.parameter, observation.projection) }
                values(effect.virtualAccessAdmissions) { admission ->
                    writeInt(admission.parameter)
                    name(admission.slot)
                }
            }
            values(surface.signatures.toSortedMap().entries) { (name, signature) ->
                name(name)
                callableSignature(signature)
            }
            values(surface.accessors.sortedBy { it.projection }) { binding ->
                name(binding.family)
                name(binding.projection)
                name(binding.accessor)
                writeBoolean(binding.isGhost)
            }
            values(surface.ghostParameters.toSortedMap().entries) { (name, positions) ->
                name(name)
                values(positions.sorted(), ::writeInt)
            }
            values(surface.nominalClasses.sortedBy { it.name }) { nominal ->
                name(nominal.name)
                writeBoolean(nominal.open)
                when (val parent = nominal.parentType) {
                    null -> writeByte(0)
                    is LymTerm.Const if parent.levels.isEmpty() -> {
                        writeByte(1)
                        name(parent.name)
                    }
                    else -> {
                        writeByte(2)
                        term(parent)
                    }
                }
                values(nominal.universeParameters, ::writeInt)
                values(nominal.typeParameters) { parameter ->
                    writeString(parameter.nameHint)
                    term(parameter.type)
                }
                values(nominal.fields) { field ->
                    writeString(field.spelling)
                    term(field.type)
                    writeByte(field.storage.ordinal)
                }
                optional(nominal.opaqueConstructor, ::name)
                when {
                    nominal.observations.isNotEmpty() -> {
                        writeByte(2)
                        observations(nominal.observations)
                    }
                    else -> optional(nominal.referenceProtocol, ::referenceProtocol)
                }
            }
            values(surface.pureNominalOwners.toSortedMap().entries) { (member, owner) ->
                name(member)
                name(owner)
            }
            values(surface.purePostconditions.toSortedMap().entries) { (callable, theorem) ->
                name(callable)
                name(theorem)
            }
            val admitted = surface.effects.filter { it.callbackFieldAdmissions.isNotEmpty() }.sortedBy { it.name }
            val hasDecisions = surface.defaultDecisions.isNotEmpty()
            val hasWorkers = surface.workerIdentities.isNotEmpty() || hasDecisions
            val hasGroups = surface.ruleGroups.isNotEmpty() || hasWorkers
            if (admitted.isNotEmpty() || implementations.isNotEmpty() || hasGroups) values(admitted) { effect ->
                name(effect.name)
                values(effect.callbackFieldAdmissions) { field ->
                    writeInt(field.parameter)
                    nominalField(field.field)
                }
            }
            if (implementations.isNotEmpty() || hasGroups) {
                writeInt(when {
                    hasDecisions -> defaultDecisionVersion
                    hasWorkers -> workerVersion
                    hasGroups -> ruleGroupVersion
                    else -> tacticImplementationVersion
                })
                values(implementations.toSortedMap().entries) { (entry, implementation) ->
                    name(entry)
                    val bytes = CoreInterfaceCodec().encode(implementation)
                    writeInt(bytes.size)
                    write(bytes)
                }
                if (hasGroups) values(surface.ruleGroups.toSortedMap().entries) { (group, members) ->
                    name(group)
                    values(members, ::name)
                }
                if (hasWorkers) values(surface.workerIdentities.toSortedMap().entries) { (worker, identity) ->
                    name(worker)
                    writeString(identity)
                }
                if (hasDecisions) values(surface.defaultDecisions.toSortedMap().entries) { (program, proposition) ->
                    name(program)
                    name(proposition)
                }
            }
        }
        val core = CoreInterfaceCodec().encode(surface.core)
        val terms = CoreTermCodec().encode(writer.roots)
        val bytes = BoundedBytes(LogicLibraryCodec.maxBytes)
        DataOutputStream(bytes).apply {
            writeInt(core.size)
            write(core)
            writeInt(terms.size)
            write(terms)
            metadata.writeTo(this)
        }
        return bytes.toByteArray()
    }

    fun decode(input: DataInputStream, sourceParameters: Map<LName, Int> = emptyMap()): PublishedModuleInterface {
        val core = CoreInterfaceCodec().decode(input.readNBytes(input.readCount(input.available())))
        val terms = CoreTermCodec().decode(input.readNBytes(input.readCount(input.available()))).roots
        return with(ReplayReader(input, terms)) {
            val effects = values {
                val name = name()
                val type = term()
                val count = index()
                format(count <= 100_000, "invalid public effect parameter count")
                val typeCount = index()
                format(typeCount <= 100_000, "invalid public effect type parameter count")
                val requirements = requirements()
                val pure = flag()
                val normalGuarantees = readUnsignedByte()
                format(normalGuarantees in listOf(0, 1, 3, 7, 11, 19, 23), "invalid public normal exit guarantees")
                val returnedClosureDepth = when (normalGuarantees and 15) {
                    7 -> index().also { format(it > 1, "invalid public returned closure depth") }
                    3, 11 -> 1
                    else -> 0
                }
                val noThrow = normalGuarantees != 0
                val access = optional(::interfaceAccess)
                val postconditions = values(::effectPost)
                val owner = optional(::name)
                val axioms = values(::name).toSet()
                val contextParameters = values(::index)
                val virtualMethod = optional { PublishedVirtualMethod(readTag(NominalMemberKind.entries), name(), optional(::name)) }
                val terminating = flag()
                val (certifiedResult, ghostParameters) = effectParameterFlags()
                val guarantees = CallableGuarantees(pure, noThrow, terminating = terminating, certifiedResult = certifiedResult)
                val universes = values(::index)
                val exceptions = values(::name)
                val entryObservations = values(::entryPath)
                val virtualAccess = values { PublishedVirtualAccessAdmission(index(), name()) }
                val signature = CallableSignature(CallPhase.EFFECTFUL, typeCount, typeCount + count, requirements,
                    contextParameters, ghostParameters)
                val contract = CallableContract.effect(type, signature, guarantees, access, postconditions,
                    exceptions = exceptions, entryObservations = entryObservations)
                PublishedEffectSignature(name, contract, owner, axioms, virtualMethod, universeParameters = universes,
                    returnedClosureDepth = returnedClosureDepth, virtualAccessAdmissions = virtualAccess,
                    returnsContractedClosure = normalGuarantees == 11, forwardsValueClosure = normalGuarantees and 16 != 0)
            }
            val signatures = unique(values { name() to callableSignature() })
            val accessors = values { RecordFieldBinding(name(), name(), name(), flag()) }
            val ghosts = unique(values { name() to values(::index).toSet() })
            val nominalClasses = values {
                val owner = name()
                val open = flag()
                val parent = when (readUnsignedByte()) {
                    0 -> null
                    1 -> LymTerm.Const(name())
                    2 -> term()
                    else -> throw IllegalArgumentException("invalid nominal parent encoding")
                }
                val universes = values(::index)
                val parameters = values { CoreBinding(readString(), term()) }
                val fields = values {
                    NominalParameter(readRequiredString(), term(), readTag(NominalStorage.entries))
                }
                val opaqueConstructor = optional(::name)
                val tag = readUnsignedByte()
                format(tag in 0..2, "invalid nominal member encoding")
                val protocol = if (tag == 1) referenceProtocol() else null
                val properties = if (tag == 2) observations().also {
                    format(it.isNotEmpty(), "empty logical property encoding")
                } else emptyList()
                PublishedNominalClass(owner, open, fields, parent, parameters, universes, opaqueConstructor, protocol, properties)
            }
            val pureNominalOwners = unique(values { name() to name() })
            val purePostconditions = unique(values { name() to name() })
            val callbackFields = if (available() == 0) emptyMap() else unique(values {
                name() to values { ParameterField(index(), nominalField()) }
            })
            format(effects.mapTo(hashSetOf()) { it.name }.containsAll(callbackFields.keys) &&
                callbackFields.values.all { it.isNotEmpty() && it.toSet().size == it.size }, "invalid public callback field admissions")
            val extension = if (available() == 0) null else readInt()
            val tacticImplementations = if (extension == null) emptyMap() else {
                format(extension in tacticImplementationVersion..defaultDecisionVersion, "unsupported interface extension")
                unique(values {
                    val entry = name()
                    val implementation = CoreInterfaceCodec().decode(readNBytes(readCount(available())))
                    format(implementation.isNotEmpty(), "empty implementation for source tactic '$entry'")
                    entry to implementation
                }).also { format(extension != tacticImplementationVersion || it.isNotEmpty(), "empty source tactic implementation section") }
            }
            val groups = if (extension == null || extension < ruleGroupVersion) emptyMap() else {
                unique(values { name() to values(::name) }).also {
                    format(extension != ruleGroupVersion || it.isNotEmpty(), "empty rule group section")
                }
            }
            val workers = if (extension == null || extension < workerVersion) emptyMap() else {
                unique(values { name() to ArtifactIdentity.parse(readRequiredString()).hex })
                    .also { format(extension != workerVersion || it.isNotEmpty(), "empty worker identity section") }
            }
            val decisions = if (extension != defaultDecisionVersion) emptyMap() else {
                unique(values { name() to name() }).also { format(it.isNotEmpty(), "empty default decision section") }
            }
            val linked = core.mapNotNullTo(hashSetOf()) { entry -> when (entry) {
                is CoreInterfaceEntry.Definition -> entry.declaration.name
                is CoreInterfaceEntry.Signature -> entry.name.takeUnless { entry.theorem }
                else -> null
            } }
            format(workers.keys == effects.mapNotNullTo(hashSetOf()) {
                it.name.takeIf { name -> name.child("\$linkedEntry") in linked }
            }, "invalid linked worker identities; republish with this toolchain")
            // The public source table already carries each constructor's authored generic prefix.
            val constructorParameters = buildMap {
                for (entry in core.filterIsInstance<CoreInterfaceEntry.Inductives>()) for (family in entry.block.inductives) {
                    if (family.indexCount == 0) continue
                    for (ctor in family.constructors) {
                        val count = sourceParameters[ctor.name] ?: continue
                        if (count > family.parameterCount) put(ctor.name, count)
                    }
                }
            }
            format(available() == 0, "trailing library interface bytes")
            val admittedEffects = effects.map { effect ->
                callbackFields[effect.name]?.let { effect.copy(callbackFieldAdmissions = it) } ?: effect
            }
            PublishedModuleInterface(core, admittedEffects, signatures, accessors, ghosts, nominalClasses, pureNominalOwners,
                purePostconditions, constructorParameters, tacticImplementations, groups, workers, decisions)
        }
    }

    private fun <K, V> unique(values: List<Pair<K, V>>): Map<K, V> = values.toMap().also {
        format(it.size == values.size, "duplicate public interface declaration")
    }
}
