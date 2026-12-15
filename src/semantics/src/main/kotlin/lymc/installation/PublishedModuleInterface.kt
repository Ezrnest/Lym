package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreInterfaceEntry
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.termDependencies
import lymc.signature.CallRequirement
import lymc.signature.CallableSignature
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.NominalObservation
import lymc.sir.NominalParameter
import lymc.sir.NominalStorage
import lymc.sir.ReferenceProtocol
import lymc.sir.RecordFieldBinding
import lymc.sir.SirFieldPost
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirValuePost
import lymc.sir.nominalTypeHead
import lymc.sir.preludeText

/** The logical part of a library. Executable bindings are supplied separately by the target linker. */
class PublishedModuleInterface(
    core: List<CoreInterfaceEntry>,
    val effects: List<PublishedEffectSignature>,
    val signatures: Map<LName, CallableSignature>,
    val accessors: List<RecordFieldBinding>,
    val ghostParameters: Map<LName, Set<Int>>,
    val nominalClasses: List<PublishedNominalClass> = emptyList(),
    pureNominalOwners: Map<LName, LName> = emptyMap(),
    purePostconditions: Map<LName, LName> = emptyMap(),
    constructorParameters: Map<LName, Int> = emptyMap(),
    tacticImplementations: Map<LName, List<CoreInterfaceEntry>> = emptyMap(),
    ruleGroups: Map<LName, List<LName>> = emptyMap(),
    workerIdentities: Map<LName, String> = emptyMap(),
    defaultDecisions: Map<LName, LName> = emptyMap(),
) {
    val core: List<CoreInterfaceEntry> = java.util.List.copyOf(core)
    val pureNominalOwners: Map<LName, LName> = java.util.Map.copyOf(pureNominalOwners)
    val purePostconditions: Map<LName, LName> = java.util.Map.copyOf(purePostconditions)
    val constructorParameters: Map<LName, Int> = java.util.Map.copyOf(constructorParameters)
    val tacticImplementations: Map<LName, List<CoreInterfaceEntry>> =
        java.util.Map.copyOf(tacticImplementations.mapValues { java.util.List.copyOf(it.value) })
    val ruleGroups: Map<LName, List<LName>> =
        java.util.Map.copyOf(ruleGroups.mapValues { java.util.List.copyOf(it.value) })
    val workerIdentities: Map<LName, String> = java.util.Map.copyOf(workerIdentities)
    /** Public deciding program to its proposition. Authority and argument positions are checked on import. */
    val defaultDecisions: Map<LName, LName> = java.util.Map.copyOf(defaultDecisions)
}

internal fun CoreInterfaceEntry.providedName(): LName = when (this) {
    is CoreInterfaceEntry.Signature -> name
    is CoreInterfaceEntry.Definition -> declaration.name
    is CoreInterfaceEntry.Inductives -> block.inductives.first().name
    is CoreInterfaceEntry.Regenerate -> name
}

private suspend fun SequenceScope<LName>.callRequirements(requirements: List<CallRequirement>) {
    for (runtime in requirements.mapNotNull { it.runtime }) {
        yield(LName(runtime.decision))
        for (argument in runtime.decisionStaticArguments) yieldAll(termDependencies(argument, null))
        for (argument in runtime.decisionArguments) when (argument) {
            is RuntimeDecisionArgument.Parameter -> yieldAll(argument.projections)
            is RuntimeDecisionArgument.Observation -> yieldAll(argument.projections)
            is RuntimeDecisionArgument.Literal -> yieldAll(termDependencies(argument.term, null))
        }
        yield(LName(runtime.failure.owner))
        for (argument in runtime.failure.arguments) when (argument) {
            is RuntimeRequirementArgument.Parameter -> Unit
            is RuntimeRequirementArgument.Literal -> yieldAll(termDependencies(argument.term, null))
            is RuntimeRequirementArgument.SourceText -> yieldAll(termDependencies(preludeText(argument.value), null))
        }
    }
}

internal fun CallableSignature.interfaceReferences(): Sequence<LName> = sequence {
    callRequirements(requirements)
    for (path in observedFields) yield(path.field.owner)
}

/** References from retained clauses and equations, collected as part of projecting the checked surface. */
class ModuleInterfaceProjection internal constructor(
    val surface: PublishedModuleInterface, private val externalCoreReferences: Set<LName>,
) {
    fun references(): Sequence<LName> = sequence {
        yieldAll(externalCoreReferences)
        for (members in surface.ruleGroups.values) yieldAll(members)
        yieldAll(surface.pureNominalOwners.values)
        yieldAll(surface.defaultDecisions.values)
        for (accessor in surface.accessors) {
            yield(accessor.family)
            yield(accessor.accessor)
            yield(accessor.projection)
        }
        for (clazz in surface.nominalClasses) clazz.opaqueConstructor?.let { yield(it) }
        for (signature in surface.signatures.values) yieldAll(signature.interfaceReferences())
        for (effect in surface.effects) {
            val contract = effect.contract
            yieldAll(termDependencies(effect.type, null))
            yieldAll(contract.exceptions)
            yieldAll(effect.axioms)
            effect.callbackFieldAdmissions.forEach { yield(it.field.owner) }
            effect.nominalOwner?.let { yield(it) }
            effect.virtualMethod?.let {
                yield(it.slot)
                it.predecessor?.let { predecessor -> yield(predecessor) }
            }
            for (path in contract.access?.reads.orEmpty() + contract.access?.modifies.orEmpty()) {
                yieldAll(path.recordProjections)
                yieldAll(path.fields.asSequence().map { it.owner })
            }
            for (observation in contract.entryObservations) {
                (observation.projection as? SirHeapProjection.Field)?.let { yield(it.field.owner) }
            }
            for (postcondition in contract.postconditions) when (postcondition) {
                is SirFieldPost -> yield(postcondition.field.field.owner)
                is SirValuePost -> yieldAll(termDependencies(postcondition.proposition, null))
                is SirHeapPost -> {
                    yieldAll(termDependencies(postcondition.proposition, null))
                    for (observation in postcondition.observations) {
                        yieldAll(observation.receiver.projections)
                        (observation.projection as? SirHeapProjection.Field)?.let { yield(it.field.owner) }
                    }
                }
            }
            callRequirements(contract.signature.requirements)
        }
    }
}

/** Checked class telescope, authored constructor slots and either shared or provider-owned storage. */
class PublishedNominalClass(
    val name: LName, val open: Boolean, fields: List<NominalParameter>, val parentType: LymTerm? = null,
    typeParameters: List<CoreBinding> = emptyList(), universeParameters: List<Int> = emptyList(),
    val opaqueConstructor: LName? = null,
    val referenceProtocol: ReferenceProtocol? = null,
    observations: List<NominalObservation> = emptyList(),
) {
    val observations: List<NominalObservation> = java.util.List.copyOf(observations)
    val fields: List<NominalParameter> = java.util.List.copyOf(fields)
    val typeParameters: List<CoreBinding> = java.util.List.copyOf(typeParameters)
    val universeParameters: List<Int> = java.util.List.copyOf(universeParameters)
    val parametric: Boolean get() = typeParameters.isNotEmpty() || universeParameters.isNotEmpty()
    val parent: LName? = parentType?.let { requireNotNull(nominalTypeHead(it)).name }
    internal val declaredTypes get() = typeParameters.map { it.type } + fields.map { it.type } + listOfNotNull(parentType) +
        referenceProtocol?.members.orEmpty().map { it.type } + observations.flatMap { listOf(it.type, it.body) }

    init {
        require(this.observations.none { it.privateToOwner }) { "published class '$name' exposes a private observation" }
        require(this.fields.none { it.privateToOwner }) { "published class '$name' exposes a private field" }
        if (opaqueConstructor == null) {
            require(parent != null || (open || this.fields.isNotEmpty()) && this.fields.none { it.storage == NominalStorage.ARGUMENT }) {
                "published class '$name' needs public constructor storage"
            }
        } else {
            require(!open && parent == null && opaqueConstructor == name.child("\$construct") &&
                this.fields.isNotEmpty() && this.fields.all { it.storage == NominalStorage.ARGUMENT }) {
                "published class '$name' needs a final constructor signature with provider-owned storage"
            }
        }
    }
}
