package lymc.installation

import lymc.core.CheckedCoreImplementation
import lymc.core.CoreContext
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreInterfaceRegeneration
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.CoreRecursor
import lymc.core.CoreRecursorMotivePolicy
import lymc.core.CoreTransparency
import lymc.core.LDeclaration
import lymc.core.LDeclarationKind
import lymc.core.LInductiveClass
import lymc.core.LName
import lymc.core.LRecordClass
import lymc.core.LymEnvironment
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedInductiveBlock
import lymc.core.bound
import lymc.core.equivalentTo
import lymc.core.firstUniverseParameterOutside
import lymc.core.instantiateArguments
import lymc.core.instantiateArgumentsUnder
import lymc.core.instantiateLevels
import lymc.core.level
import lymc.core.max
import lymc.core.normalize
import lymc.core.projectCoreImplementation
import lymc.core.sourceCoreImplementation
import lymc.core.projectCoreInterface
import lymc.core.replayTheoremClosure
import lymc.core.sameStructure
import lymc.core.shareSubterms
import lymc.core.termDependencies
import lymc.core.trustedAxiomsOf
import lymc.core.type
import lymc.core.universeParam
import lymc.core.usesOuterBinder
import lymc.core.weaken
import lymc.intrinsic.FixedWidthInteger
import lymc.intrinsic.IntrinsicOperation
import lymc.signature.CallPhase
import lymc.signature.firstDependentInput
import lymc.signature.NominalFieldName
import lymc.signature.ParameterField
import lymc.signature.preludeMember
import lymc.signature.preludeName
import lymc.sir.CallableContract
import lymc.sir.NominalObservationInput
import lymc.sir.NominalObservationOperand
import lymc.sir.NominalSnapshotOperand
import lymc.sir.NominalStorage
import lymc.sir.RuntimeDecisionProjection
import lymc.sir.SirHeapReceiver
import lymc.sir.preludeText
import lymc.sir.purePostconditionOwner
import lymc.signature.CallableSignature
import lymc.signature.RuntimeDecisionArgument
import lymc.signature.RuntimeRequirementArgument
import lymc.sir.EffectCallOperands
import lymc.sir.EffectLoopOperands
import lymc.sir.EffectMeasure
import lymc.sir.EffectRecursionOrder
import lymc.sir.EffectLoopArguments
import lymc.sir.EffectValueRefinement
import lymc.sir.EffectRegionResult
import lymc.sir.EffectCallSignature
import lymc.sir.LinkedEntrySignature
import lymc.sir.EffectArgumentTelescope
import lymc.sir.NominalMemberKind
import lymc.sir.NominalSuperMethod
import lymc.sir.nominalMemberWorker
import lymc.sir.ExceptionAncestry
import lymc.sir.NominalAllocationOperand
import lymc.sir.NominalAllocationTerms
import lymc.sir.NominalArraySlotOperand
import lymc.sir.NominalVirtualSlot
import lymc.sir.EffectBoundMethod
import lymc.sir.EffectCallbackType
import lymc.sir.RegisteredEffectCallback
import lymc.sir.AdaptedEffectCallback
import lymc.sir.NominalClassRecipe
import lymc.sir.IndexedObjectOperand
import lymc.sir.IndexedCall
import lymc.sir.checkedIndexedCall
import lymc.sir.ReferenceIdentity
import lymc.sir.NominalConstructorCall
import lymc.sir.NominalUpcast
import lymc.sir.NominalExceptionView
import lymc.sir.RuntimeFailureOperand
import lymc.sir.NominalFieldOperand
import lymc.sir.NominalStableFieldOperand
import lymc.sir.EffectLiteralWorkerCandidate
import lymc.sir.PartialLoopWorkerCandidate
import lymc.sir.NominalParentShape
import lymc.sir.PureNominalMember
import lymc.sir.RecordFieldBinding
import lymc.sir.SirAccessPath
import lymc.sir.EffectCore
import lymc.sir.VirtualEffectCall
import lymc.sir.VirtualEntryView
import lymc.sir.VirtualSlotSignature
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectPost
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValuePost
import lymc.sir.SirValue
import lymc.sir.SirFieldPost
import lymc.sir.SirFieldPostKind
import lymc.sir.SirHeapPost
import lymc.sir.SirPostExit
import lymc.sir.SirHeapProjection
import lymc.sir.SirLoopControl
import lymc.sir.SirFunction
import lymc.sir.nominalTypeHead
import lymc.sir.effectRegionExitsAtCalls
import lymc.sir.effectTerminators
import lymc.sir.effectCallInstances
import lymc.sir.isEffectStaticDataType
import lymc.sir.isEffectStaticParameterTelescope
import lymc.sir.effectPayloadUniverse
import lymc.sir.EffectCallInstance
import lymc.sir.RuntimeGuardCallee

internal val exceptionRoot = LName("lym.core.Exception")
internal val runtimeExceptionClass = lymc.sir.defaultExceptionClass
private val trueProposition = LName("lym.core.True")
private val effectConditionReferences = setOf(
    EffectCore.computation.child("rec"), trueProposition, trueProposition.child("intro"), CorePrelude.FALSE_PROP,
    LName("lym.logic.And"), LName("lym.logic.And.intro"),
    LName("lym.program.computation.HeapOp"), LName("lym.program.identity.Fn"),
)
private val normalExitReferences = effectConditionReferences + setOf(
    workerNormalExits, checkedWorkerNormalExits, LName("lym.program.semantics.normalExitCondition"),
)
private val purityReferences = effectConditionReferences + effectRequestCondition
private val fieldPostReferences = effectConditionReferences + setOf(
    LName("lym.program.computation.Exit"), LName("lym.program.computation.Exit.ok"), LName("lym.program.computation.Exit.failed"),
    LName("lym.program.semantics.Heap"), LName("lym.program.semantics.exitCondition"),
    LName("lym.program.semantics.WorkerExitLaw"), LName("lym.program.semantics.WorkerFromHeap"),
    LName("lym.program.semantics.nativeHeapLayouts"), LName("lym.program.semantics.nativeFieldFact"),
    LName("lym.program.semantics.nominalFieldHolds"), LName("lym.program.heap.nominalFieldView"),
    LName("lym.program.semantics.workerDoneExit"), LName("lym.program.semantics.workerRaiseExit"),
    LName("lym.program.semantics.workerRequestExit"), LName("lym.program.semantics.workerRequestReplyExit"),
    LName("lym.program.semantics.workerBindExit"), LName("lym.program.semantics.workerHandleExit"),
    LName("lym.program.semantics.bindWorkerPost"), LName("lym.program.semantics.handleWorkerPost"),
    LName("lym.program.semantics.startWorkerFrom"), LName("lym.program.semantics.readEstablishesReply"),
    LName("lym.program.semantics.readKeepsHeapFact"), LName("lym.program.semantics.writeKeepsLayoutsAt"),
    LName("lym.program.semantics.writeEstablishesFieldAt"), LName("lym.program.semantics.writeKeepsSiblingAt"),
    LName("lym.program.semantics.writeKeepsDistinctFieldAt"), LName("lym.program.semantics.writeKeepsSeparateReceiverAt"),
    LName("lym.program.semantics.allocateKeepsLayoutsAt"), LName("lym.program.semantics.allocateKeepsFieldAt"),
    LName("lym.program.semantics.nominalFieldKeysApart"), LName("lym.program.semantics.atomicReplyWeakenPre"),
    LName("lym.logic.And.left"), LName("lym.logic.And.right"), CorePrelude.EQ, CorePrelude.EQ_REFL,
) + readOnlyHeapReferences + addressSeparationReferences

class EffectPostconditionException internal constructor(
    val owner: LName, val index: Int, message: String, cause: CoreKernelException,
) :
    RuntimeException(message, cause)

/** Local proof terms. Replay must independently check their types and scope, including a private completion for heap proofs.
 * With measured peer calls, termination carries the member step. The group proof is always reconstructed. */
class EffectProofs(
    val normalExits: EffectNormalProof?, val dataAccess: LymTerm?, postconditions: List<LymTerm>, val purity: LymTerm? = null,
    val publicObservation: EffectObservationProof? = null, val termination: LymTerm? = null,
    completionPoints: List<LymTerm> = emptyList(), literalWorkers: List<EffectProofs> = emptyList(),
) {
    val literalWorkers: List<EffectProofs> = java.util.List.copyOf(literalWorkers)
    /** Open terms in deterministic proof traversal order. The worker reconstructs every goal and scope. */
    val completionPoints: List<LymTerm> = java.util.List.copyOf(completionPoints)
    val postconditions: List<LymTerm> = java.util.List.copyOf(postconditions)
}

/** Replay uses the handler premises selected when this proof was constructed. */
data class EffectNormalProof(
    val term: LymTerm, val usesUnprunedHandlers: Boolean = false, val returnedClosure: LymTerm? = null,
    val measuredFieldNormal: LymTerm? = null,
    val measuredFieldCompletion: LymTerm? = null,
    val returnedClosureCompletion: LymTerm? = null,
    val returnedValueClosure: LymTerm? = null,
)

/** A stored structural projection. Linked exit views are derived from the replayed normal-exit certificate. */
data class EffectObservationProof(val computation: LymTerm, val proof: LymTerm)

/** A candidate for atomic installation with its other recursive workers. */
class RecursiveEffectWorker(
    val sir: SirEffectFunction,
    val definition: UncheckedDeclaration,
    val exported: Boolean,
    val loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
    val noThrow: Boolean = false,
    val supplied: EffectProofs? = null,
    val access: SirDeclaredAccess? = null,
    val postconditions: List<SirEffectPost> = emptyList(),
    val terminating: Boolean = false,
)

private data class EffectCertificate(val name: LName, val proof: LymTerm)

private data class EffectCompletionCertificates(
    val termination: EffectCertificate,
    val goal: EffectCompletionGoal,
    val references: Set<LName>,
    val points: List<LymTerm>,
)

internal sealed interface CheckedEffectAccess {
    val theorem: LName
    val policy: CheckedAccessPolicy
    val virtualAdmissions: List<PublishedVirtualAccessAdmission> get() = emptyList()
    val callbackPolicies: Map<Int, CheckedAccessPolicy> get() = emptyMap()

    data class Worker(
        override val theorem: LName, override val policy: CheckedAccessPolicy, val linked: LinkedWorkerRequirements?,
        override val virtualAdmissions: List<PublishedVirtualAccessAdmission>,
        override val callbackPolicies: Map<Int, CheckedAccessPolicy>,
        val allocation: ConstructorAllocation?,
    ) : CheckedEffectAccess

    data class Group(
        override val theorem: LName, override val policy: CheckedAccessPolicy, val identity: CheckedEffectGroup,
    ) : CheckedEffectAccess
}

internal sealed interface CheckedEffectNormal {
    val theorem: LName

    data class Portable(override val theorem: LName) : CheckedEffectNormal
    data class Linked(override val theorem: LName, val requirements: LinkedWorkerRequirements) : CheckedEffectNormal
    data class Group(val member: GroupNormalWorker, val iterations: Map<LName, GroupNormalWorker>) : CheckedEffectNormal {
        override val theorem: LName get() = member.theorem
    }
}
internal data class CheckedEffectPurity(val theorem: LName, val linked: LinkedWorkerRequirements?)
internal data class CheckedReturnedClosure(
    val theorem: LName, val requirements: LinkedWorkerRequirements, val measuredField: CheckedFieldCallbackAdmission? = null,
    /** Number of consecutive, separately certified direct factory returns in this installation. */
    val depth: Int = 1,
)

private data class CertifiedLinkedAccess(
    val theorem: LName, val calls: LinkedWorkerCalls, val context: CoreContext, val proposition: LymTerm, val references: Set<LName>,
)
private data class EffectAccessCertificate(
    val certificate: EffectCertificate, val access: CheckedEffectAccess, val linkedAccess: CertifiedLinkedAccess?,
)
private data class CertifiedLinkedExit(val judgment: LinkedNormalExit, val references: Set<LName>)
private data class EffectNormalCertificate(
    val certificate: EffectCertificate, val normal: CheckedEffectNormal, val linkedExit: CertifiedLinkedExit? = null,
    val usesUnprunedHandlers: Boolean = false,
)
private data class EffectPurityCertificate(val certificate: EffectCertificate, val purity: CheckedEffectPurity)
private data class EffectFieldCertificate(val certificate: EffectCertificate, val post: CheckedEffectFieldPost)
private data class EffectValueCertificate(val certificate: EffectCertificate, val predicate: LymTerm.Lam)
private class PreparedValuePostLink(val calls: LinkedWorkerCalls, val references: Set<LName>)

internal class CheckedEffectGroup(members: List<LName>) {
    val members: List<LName> = java.util.List.copyOf(members)
}

private class PreparedEffectGroup(
    val identity: CheckedEffectGroup,
    val workers: Map<LName, SirEffectFunction>,
    val escaping: Set<LName>,
    val normalClaims: Set<LName>,
    val protections: Map<LName, List<Int>>,
    val arguments: Map<LName, EffectArgumentTelescope>,
    val measuredPeers: PendingMeasuredPeers?,
)

/** Local to the atomic recursive declaration. No member can be published before the induction closes. */
private class PendingMeasuredPeers(val jointAccess: Set<LName>) {
    val workers = mutableListOf<CheckedLinkedWorkers>()
    val references = measuredGroupReferences.toMutableSet()
    val policies = linkedMapOf<LName, CheckedAccessPolicy>()
}

internal sealed interface EffectCallBinding {
    val name: LName
    val sourceInterface: CheckedEffectInterface
    val nominalOwner: LName?
    val constructorOwner: LName?
    val virtualMethod: PublishedVirtualMethod?
    val mayEscape: Boolean
    val accessPolicy: CheckedAccessPolicy?
    val callbackPolicies: Map<Int, CheckedAccessPolicy>
    val virtualAccessAdmissions: List<PublishedVirtualAccessAdmission>
    val fieldPostconditions: List<CheckedFieldPostcondition>
    val publicNominalAdmissions: List<CheckedNominalAdmission>
    val hasNormalExitProof: Boolean get() = sourceInterface.noThrow
    val returnedClosureDepth: Int
    val returnsContractedClosure: Boolean
    val forwardsValueClosure: Boolean
    val returnsNormalClosure: Boolean get() = returnedClosureDepth > 0
    val returnedMeasuredField: CheckedFieldCallbackAdmission? get() = null
}

internal class ImportedEffectCall(
    override val name: LName,
    override val sourceInterface: CheckedEffectInterface,
    override val nominalOwner: LName?,
    override val virtualMethod: PublishedVirtualMethod?,
    override val accessPolicy: CheckedAccessPolicy?,
    fieldPostconditions: List<CheckedFieldPostcondition>,
    axioms: Set<LName>,
    val publication: String?,
    override val constructorOwner: LName? = null,
    override val publicNominalAdmissions: List<CheckedNominalAdmission> = emptyList(),
    override val returnedClosureDepth: Int = 0,
    val callbackFieldAdmissions: List<CheckedFieldCallbackAdmission> = emptyList(),
    override val virtualAccessAdmissions: List<PublishedVirtualAccessAdmission> = emptyList(),
    override val callbackPolicies: Map<Int, CheckedAccessPolicy> = emptyMap(),
    override val returnsContractedClosure: Boolean = false,
    override val forwardsValueClosure: Boolean = false,
) : EffectCallBinding {
    override val mayEscape: Boolean get() = sourceInterface.errorBound != null
    override val fieldPostconditions = java.util.List.copyOf(fieldPostconditions)
    val axioms: Set<LName> = java.util.Set.copyOf(axioms)

    fun withPublicNominalAdmissions(admissions: List<CheckedNominalAdmission>): ImportedEffectCall =
        ImportedEffectCall(name, sourceInterface, nominalOwner, virtualMethod, accessPolicy, fieldPostconditions,
            axioms, publication, constructorOwner, admissions, returnedClosureDepth, callbackFieldAdmissions, virtualAccessAdmissions,
            callbackPolicies, returnsContractedClosure, forwardsValueClosure)
}

internal class CheckedStaticEffectWorker(val points: CheckedEffectPoints, val proofReferences: Set<LName>)

internal class CheckedEffectProgram(
    /** Registration and linking use the signed member name. The implementation remains private. */
    override val name: LName,
    val sir: SirEffectFunction,
    override val sourceInterface: CheckedEffectInterface,
    directTargets: Collection<LName>,
    recursiveTargets: Collection<LName>,
    override val mayEscape: Boolean,
    val normalExits: CheckedEffectNormal?,
    val dataAccess: CheckedEffectAccess?,
    val postconditions: List<CheckedEffectFieldPost>,
    val requests: Map<SirEffectTerminator.Request, CheckedHeapRequest>,
    val calls: CheckedEffectCalls,
    val values: CheckedEffectValues,
    override val nominalOwner: LName?,
    val purity: CheckedEffectPurity?,
    val partialLoops: List<CheckedPartialLoopWorker>,
    val hasPartialDeployment: Boolean,
    val recursiveGroup: CheckedEffectGroup?,
    val hasRecursiveDeployment: Boolean,
    override val virtualMethod: PublishedVirtualMethod?,
    val publicObservation: LName?,
    val typeSlots: List<Int>,
    override val constructorOwner: LName?,
    val termination: LName? = null,
    val valuePostTheorems: List<LName> = emptyList(),
    val heapPostTheorems: List<LName> = emptyList(),
    val indexedCall: IndexedCall? = null,
    val staticLeaf: CheckedStaticEffectWorker? = null,
    override val publicNominalAdmissions: List<CheckedNominalAdmission> = emptyList(),
    val returnedClosure: CheckedReturnedClosure? = null,
    val measuredFieldNormal: CheckedMeasuredFieldNormal? = null,
    val measuredFieldCompletion: CheckedMeasuredFieldCompletion? = null,
    val returnedClosureCompletion: ClosureCompletionCertificate? = null,
    val returnedValueClosure: CheckedReturnedClosure? = null,
) : EffectCallBinding {
    override val returnsContractedClosure get() = returnedClosureCompletion is ReturnedContractCertificate
    override val forwardsValueClosure get() = !returnsContractedClosure && returnedValueClosure != null
    override val accessPolicy get() = dataAccess?.policy
    override val callbackPolicies get() = dataAccess?.callbackPolicies.orEmpty()
    override val virtualAccessAdmissions = dataAccess?.virtualAdmissions.orEmpty()
    override val fieldPostconditions = postconditions.map(CheckedEffectFieldPost::condition)
    override val returnedClosureDepth get() = returnedClosure?.takeIf { it.measuredField == null }?.depth ?: 0
    override val returnedMeasuredField get() = returnedClosure?.measuredField
    override val hasNormalExitProof get() = normalExits != null
    /** Targets needing their own published capability in this worker's environment. */
    val directTargets: List<LName> = java.util.List.copyOf(directTargets)
    /** Actual group calls, in order of their hidden handles in the checked worker. */
    val recursiveTargets: List<LName> = java.util.List.copyOf(recursiveTargets)
    val executionTargets: List<LName> = java.util.List.copyOf(
        (this.directTargets + sir.staticCalls.sorted() + this.recursiveTargets +
            calls.boundSignatures.filterValues { it.allocationSlot == null }.keys).distinct())
    internal val virtualNormalTargets: List<LName> get() =
        (normalExits as? CheckedEffectNormal.Linked)?.requirements?.factoryNormals.orEmpty()
            .filter { calls.boundSignatures[it]?.allocationSlot != null }
    val hasDirectImplementation: Boolean get() = virtualMethod == null
}

internal class ProgramBinding(
    val sir: SirFunction,
    val definition: LDeclaration,
    postcondition: LName?,
    val body: CheckedProgramBody,
    val arrayBinding: CheckedArrayBinding?,
    override val nominalOwner: LName? = null,
    val pureLoopRunner: Boolean = false,
) : PureCallBinding {
    override val name get() = sir.name
    override val contract = CallableContract.ordinary(definition.type, sir.callSignature, postcondition)
    override val parameterTypes get() = sir.parameterTypes
    override val returnType get() = sir.returnType
    val hasIndexUses: Boolean = body.indexUses.isNotEmpty() || body.calls.any { (it.target as? ProgramBinding)?.hasIndexUses == true }
    val referencedIndexBinders: Set<Int> = buildSet {
        body.indexUses.forEach { add(it.index) }
        for (site in body.calls) {
            for (source in site.reusable) {
                if (source != null && source.rootBinder < sir.genericParameterCount) add(source.rootBinder)
            }
        }
    }
}

class CheckedProofReplay internal constructor(
    val certificates: Map<LName, CheckedModule>,
    val opaqueTheorems: Set<LName>,
    val axioms: Set<LName>,
)

/** Checked type and available evidence for one declaration owned by this module. */
class CheckedDeclarationEvidence internal constructor(
    val name: LName,
    val kind: LDeclarationKind,
    val type: LymTerm,
    /** A locally stored proof for this declaration's own Core name. */
    val localProofAvailable: Boolean,
    val trustedAxioms: Set<LName>,
)

/** Only a completed kernel transaction can issue this immutable publication. */
class CheckedModule private constructor(
    val name: String,
    private val checked: LymKernel,
    val exports: Set<LName>,
    val trustedAxioms: Set<LName>,
    private val certificates: Map<LName, LymTerm>,
    private val programs: Map<LName, ProgramBinding>,
    private val publishedPureCalls: Map<LName, ImportedPureCall>,
    private val effectPrograms: Map<LName, EffectCallBinding>,
    private val logicalSignatures: Map<LName, CallableSignature>,
    private val recordAccessors: Map<LName, RecordFieldBinding>,
    private val nominalClasses: Map<LName, CheckedNominalClass>,
    private val decisions: Map<LName, CheckedDecision>,
    private val ghostParameters: Map<LName, Set<Int>>,
    private val constructorParameters: Map<LName, Int>,
    private val tacticImplementations: Map<LName, CheckedCoreImplementation>,
    private val ruleGroups: Map<LName, List<LName>>,
    internal val imports: List<CheckedModule>,
    private val interfaceImports: Set<LName>?,
    private val deploymentSupport: Set<LName>,
) {
    val kernelRules: List<String> get() = checked.environment.primitiveRuleIds

    private val implementation by lazy { checked.implementationKernel() }
    private val declaredVirtualMethods by lazy {
        effectPrograms.entries.filter { it.value.virtualMethod != null }.groupBy { checkNotNull(it.value.nominalOwner) }
    }
    private val virtualWorkers by lazy {
        declaredVirtualMethods.values.flatten().mapNotNull { it.value as? CheckedEffectProgram }.associateBy { it.sir.name }
    }
    private val virtualWorkerEntries by lazy {
        val roots = executionModules().flatMap { owner -> owner.virtualWorkers.values.map { worker -> owner to worker } }
        openEffectExecutionGraph(roots)
    }
    private val classOwners by lazy {
        buildMap {
            for (module in executionModules()) for (layout in module.nominalClasses.values) putIfAbsent(layout, module)
        }
    }
    private val nominalLayouts: RuntimeNominalLayouts by lazy {
        val classes = buildMap {
            for (module in executionModules()) for ((name, layout) in module.nominalClasses) {
                if (!layout.indexed) putIfAbsent(name, layout)
            }
        }
        RuntimeNominalLayouts(implementation.copy(), checked.copy(), classes::get, ::virtualSlotsOf, { virtualWorkerEntries[it] }) { runtimeTypes }
    }
    private val runtimeTypes: RuntimeTypeBindings by lazy {
        val modules = listOf(this) + imports
        val arrays = modules.asSequence().flatMap { it.programs.values.asSequence() }
            .mapNotNull { it.arrayBinding?.layout }.associateBy { it.family }
        val indexedArray = modules.asSequence().flatMap { it.nominalClasses.values.asSequence() }
            .firstOrNull { it.indexed }?.name
        RuntimeTypeBindings(arrays, ghostParameters, nominalLayouts, checked, indexedArray = indexedArray, constructorParameters = constructorParameters)
    }

    /** The public type, with the authored telescope for effect declarations. */
    fun typeOf(name: LName): LymTerm? =
        if (name in exports) effectPrograms[name]?.sourceInterface?.type
            ?: checked.environment.lookup(recordAccessors[name]?.accessor ?: name)?.type else null

    /** A public field's checked identity, excluding its generated implementation name. */
    fun recordProjectionOf(name: LName): RecordFieldBinding? =
        recordAccessors[name]?.takeIf { name in exports && it.projection == name }

    /** Includes checked private and generated declarations needed to track ownership at publication. */
    fun ownsDeclaration(name: LName): Boolean {
        if (name in deploymentSupport) return false
        if (name in effectPrograms || name in recordAccessors || name in ruleGroups) return true
        val declaration = checked.environment.lookup(name) ?: return false
        return imports.none { it.checked.environment.lookup(name) === declaration }
    }

    private fun externalDeclaration(name: LName): Boolean =
        name in deploymentSupport || imports.any { it.checked.environment.lookup(name) != null }

    /** Inspect a source declaration's checked facts without replaying its proof or exposing a body. */
    fun localDeclarationEvidence(name: LName): CheckedDeclarationEvidence? {
        val coreName = recordAccessors[name]?.accessor ?: name
        val declaration = checked.environment.lookup(coreName) ?: return null
        if (declaration.kind == LDeclarationKind.IMPORTED_DEFINITION || declaration.kind == LDeclarationKind.IMPORTED_THEOREM ||
            imports.any { it.checked.environment.lookup(coreName) === declaration }) return null
        return CheckedDeclarationEvidence(declaration.name, declaration.kind, declaration.type,
            coreName in certificates, java.util.Set.copyOf(declarationAxioms(name)))
    }

    /** A theorem's context slots govern source application only. Its proof
     * stays opaque and there is no corresponding execution entry. */
    fun theoremSignatureOf(name: LName): CallableSignature? = logicalSignatures[name]?.takeIf {
        when (checked.environment.lookup(name)?.kind) {
            LDeclarationKind.CHECKED_THEOREM, LDeclarationKind.IMPORTED_THEOREM -> true
            else -> false
        }
    }

    fun effectInterfaceOf(name: LName): CheckedEffectInterface? =
        effectPrograms[name]?.sourceInterface?.takeIf { name in exports }

    /** The authored interface of a locally checked effect declaration, including file-private declarations. */
    fun localEffectDeclarationInterface(name: LName): CheckedEffectInterface? =
        (effectPrograms[name] as? CheckedEffectProgram)?.sourceInterface

    /** Eligibility for source clients to use the published contract independently of the worker body. */
    fun hasOpaqueEffectBodyForClients(name: LName): Boolean {
        val worker = effectPrograms[name] as? CheckedEffectProgram ?: return false
        return !checked.hasVisibleEquation(name) && worker.sourceInterface.noThrow && !worker.mayEscape &&
            worker.sir.coreErrorType == null && worker.sir.errorType == null && worker.indexedCall == null &&
            worker.returnedClosure == null && worker.fieldCallbackNormalAdmissions().isEmpty() &&
            worker.publicNominalAdmissions.isEmpty() && worker.virtualAccessAdmissions.isEmpty()
    }

    fun virtualMethodOf(name: LName): PublishedVirtualMethod? =
        effectPrograms[name]?.virtualMethod?.takeIf { name in exports }

    internal fun virtualSlotsOf(layout: CheckedNominalClass): List<CheckedVirtualSlotSelection> {
        val slots = resolveNominalVirtualSlots(layout) { owner ->
            classOwners.getValue(owner).declaredVirtualMethods[owner.name].orEmpty()
        }
        check(!layout.hasVirtualSlots || slots.isNotEmpty()) { "missing installed virtual slots for '${layout.name}'" }
        return slots
    }

    fun hasPropOnlyElimination(family: LName): Boolean =
        checked.environment.lookupInductive(family)?.recursor?.motivePolicy == CoreRecursorMotivePolicy.PROP_ONLY

    /** The checked telescope fixes the total arity and the uniform prefix.
     * The source interface supplies the split between additional parameters
     * and fields. A record exposes every field, including the ghost ones. */
    fun visitConstructorInputs(owner: LName, visit: (name: LName, arity: Int, prefix: IntRange) -> Unit) {
        val family = checked.environment.lookupInductive(owner) ?: return
        for (case in family.recursor.constructorCases) {
            if (case.inductiveName != owner) continue
            val name = case.constructorName
            val arity = family.parameterCount + case.fieldCount
            val last = if (family is LRecordClass) family.parameterCount else ghostParameters[name]?.minOrNull() ?: arity
            visit(name, arity, family.parameterCount..last)
        }
    }

    /** A public nested recursor has already passed the container checks in
     * its defining module. Only provisional names need local permissions. */
    fun hasCheckedFamilyMember(owner: LName, member: LName, local: (LName) -> Boolean): Boolean {
        val family = checked.environment.lookupInductive(owner) ?: return false
        val nested = family.nestedRecursor
        if (nested?.recursorName == member) {
            fun published(name: LName) = name in exports ||
                interfaceImports?.contains(name) != false && imports.any { name in it.exports }
            return published(member) || nested.traversalRecursors.all { published(it) || local(it) }
        }
        return family is LRecordClass && member in family.projectionNames
    }

    /** A source package may offer only an initial sequence of checked record values as parent roles. */
    fun supportsRecordParents(projections: Set<LName>): Boolean {
        if (projections.isEmpty()) return true
        val groups = projections.groupBy { name ->
            val field = recordAccessors[name] ?: return false
            if (field.projection != name || field.isGhost) return false
            field.family
        }
        val kernel = checked.copy()
        return groups.all { (owner, fields) ->
            val record = kernel.environment.lookupInductive(owner) as? LRecordClass ?: return false
            record.projectionNames.take(fields.size).all { it in projections } &&
                kernel.hasRecordPrefix(record, fields.size)
        }
    }

    /** Public source metadata may refer to a builder by declaration identity even in a thin library. */
    fun programSignatureOf(name: LName): CallableSignature? =
        if (name in exports) (programs[name] ?: publishedPureCalls[name])?.signature else null

    fun publicRecordArity(name: LName): Int? {
        if (name !in exports && (interfaceImports?.contains(name) == false || imports.none { name in it.exports })) return null
        return (checked.environment.lookupInductive(name) as? LRecordClass)?.parameterCount
    }

    /** Published derived members are separate declarations with an actual receiver of
     * the declaring record type. Check its generic arguments in the installed telescope. */
    fun supportsDerivedMember(
        name: LName, owner: LName, generics: Int, arity: Int, sourceLast: Boolean, theorem: Boolean,
    ): Boolean {
        val count = publicRecordArity(owner) ?: return false
        if (!ownsDeclaration(owner) || !ownsDeclaration(name) || count > generics) return false
        val declaration = checked.environment.lookup(name) ?: return false
        if (declaration.kind.theorem != theorem) return false
        if (!theorem) {
            val signature = programSignatureOf(name) ?: logicalSignatures[name] ?: return false
            if (signature.genericParameterCount != generics || signature.authoredParameterCount != generics + arity + 1)
                return false
        }
        val slot = generics + if (sourceLast) arity else 0
        var type = declaration.type
        for (i in 0..generics + arity) {
            val pi = type as? LymTerm.Pi ?: return false
            if (i == slot) {
                var domain = pi.domain
                for (j in count - 1 downTo 0) {
                    val app = domain as? LymTerm.App ?: return false
                    if (app.argument != bound(slot - 1 - j)) return false
                    domain = app.function
                }
                if ((domain as? LymTerm.Const)?.name != owner) return false
            }
            type = pi.codomain
        }
        return true
    }

    /** Reconstruct the relation and its operand telescope from the checked decision type.
     * An archive cannot register a partial application or the decision for another field. */
    fun supportsMemberDecision(name: LName, relation: LName, generics: Int): Boolean {
        var type = typeOf(name) ?: return false
        var operands = -generics - 1
        while (type is LymTerm.Pi) {
            type = type.codomain
            operands++
        }
        if (operands < 0) return false
        val (family, terms) = type.constantApplication() ?: return false
        if (family.name != LName("lym.logic.Decidable")) return false
        val (head, arguments) = terms.singleOrNull()?.constantApplication() ?: return false
        val accessor = recordAccessors[head.name] ?: imports.firstNotNullOfOrNull { it.recordAccessors[head.name] }
        val projection = accessor?.projection ?: head.name
        if (projection.value.substringAfterLast('.') != relation.value) return false
        val ownerName = projection.value.substringBeforeLast('.', "")
        if (ownerName.isEmpty()) return false
        val owner = checked.environment.lookupInductive(LName(ownerName)) as? LRecordClass ?: return false
        if (arguments.size != owner.parameterCount + 1 + operands) return false
        if (!arguments[owner.parameterCount].usesOuterBinder(operands)) return false
        return (0 until operands).all { i -> arguments[arguments.lastIndex - i] == bound(i) }
    }

    fun supportsDictionaryOutputs(name: LName, outputs: Set<Int>): Boolean {
        val family = checked.environment.lookupInductive(name) as? LRecordClass ?: return false
        return outputs.isNotEmpty() && outputs.all { it in family.parameterBinders.indices } &&
            firstDependentInput(family.parameterBinders, outputs) == null
    }

    fun nominalClassOf(name: LName): CheckedNominalClass? =
        nominalClasses[name]?.takeIf { name in exports }

    /** Public class constructors defined by this module, including those unused by exported programs. */
    fun publicRuntimeClasses(): List<RuntimeNominalType> = nominalClasses.values.mapNotNull { layout ->
        if (layout.name !in exports || layout.importedInterface || !layout.hasPublicLayout) return@mapNotNull null
        when {
            !layout.parametric -> checkNotNull(nominalLayouts.resolveMonomorphic(LymTerm.Const(layout.name)))
            layout.hasVirtualSlots -> nominalLayouts.virtualDeclaration(layout)
            else -> null
        }
    }

    /** Public final generic constructors issued by this module, whether or not an instance is used. */
    fun publicRuntimeClassTemplates(): List<RuntimeNominalClassTemplate> = nominalClasses.values.mapNotNull { layout ->
        if (layout.name !in exports || layout.importedInterface || !layout.parametric || !layout.hasPublicLayout ||
            layout.indexed || layout.hasVirtualSlots) {
            return@mapNotNull null
        }
        nominalLayouts.publicTemplate(layout)
            ?: throw CoreKernelException("public constructor for '${layout.name}' needs a shared runtime storage layout")
    }

    /** Inspect the installed SIR through the implementation view. */
    fun effectProgramOf(name: LName): SirEffectFunction? =
        (effectPrograms[name] as? CheckedEffectProgram)?.takeIf { name in exports && it.hasDirectImplementation }?.sir

    /** Select a single exported program from this publication. */
    fun executableOf(name: LName): CheckedExecutable? = if (name in exports) localExecutableOf(name) else null

    /** Select a pure implementation proven equivalent in the exported theorem's checked environment. */
    fun checkExecutionConversion(
        source: LName, implementation: LName, theorem: LName, erasedProofParameters: Set<Int> = emptySet(),
    ): CheckedExecutionConversion {
        if (theorem !in exports) throw CoreKernelException("no exported conversion theorem '$theorem'")
        val modules = executionModules()
        fun program(name: LName): CheckedExecutable.Pure =
            modules.firstNotNullOfOrNull { it.executableOf(name) as? CheckedExecutable.Pure }
                ?: throw CoreKernelException("execution conversion needs a checked pure entry '$name'")
        return CheckedExecutionConversion.check(checked.copy(), program(source), program(implementation), theorem,
            erasedProofParameters.toSet())
    }

    /** Select library roots, whose checked callers supply any static premises. */
    fun libraryExecutablesOf(
        names: Collection<LName>, includeRuntimeDecisions: Boolean = false,
        includeNominalConstructors: Boolean = false,
    ): Map<LName, CheckedExecutable> {
        val selected = names.filter { it in exports }.toMutableSet()
        if (includeNominalConstructors) {
            nominalClasses.values.filter { it.name in exports && it.exportsOpaqueReference }
                .mapNotNullTo(selected) { it.opaqueConstructor }
        }
        if (includeRuntimeDecisions) {
            val decisions = selected.flatMap { name ->
                val signature = programs[name]?.signature ?: effectPrograms[name]?.sourceInterface?.callSignature
                signature?.requirements.orEmpty().mapNotNull { it.runtime?.decision?.let(::LName) }
            }
            selected.addAll(decisions.filter { it in exports && it in programs })
        }
        val effectRoots = selected.mapNotNull { (effectPrograms[it] as? CheckedEffectProgram)?.takeIf(CheckedEffectProgram::hasDirectImplementation) }
        val entries by lazy { openEffectExecutionEntries(effectRoots) }
        val visibleNames by lazy(LazyThreadSafetyMode.NONE) { executionNames() }
        val effectNames = effectRoots.mapTo(hashSetOf()) { it.sir.name }
        return buildMap {
            for (name in selected) {
                val pure = programs[name]
                if (pure != null) put(name, CheckedExecutable.Pure(openProgram(pure, visibleNames)))
                else if (name in effectNames) put(name, CheckedExecutable.Effect(name) { entries.getValue(name) })
            }
        }
    }

    /** Select a locally checked implementation for a target bound to its declaration in source. */
    fun localExecutableOf(name: LName): CheckedExecutable? {
        programs[name]?.let { return CheckedExecutable.Pure(openProgram(it)) }
        return (effectPrograms[name] as? CheckedEffectProgram)?.takeIf(CheckedEffectProgram::hasDirectImplementation)?.let { program ->
            CheckedExecutable.Effect(name) { openEffectExecutionEntry(program) }
        }
    }

    /** Open the frozen source worker and its checked layouts for target-independent lowering. */
    fun effectExecutionEntryOf(name: LName): CheckedEffectExecutionEntry? =
        (effectPrograms[name] as? CheckedEffectProgram)?.takeIf { name in exports && it.hasDirectImplementation }?.let(::openEffectExecutionEntry)

    /** Project only the public logical meaning and compiler metadata needed by source consumers. */
    fun publicationInterface(): PublishedModuleInterface = publicationProjection().surface

    private fun ownedCoreNames(): Set<LName> =
        checked.environment.allDeclarations().mapNotNullTo(linkedSetOf()) { declaration ->
            declaration.name.takeUnless(::externalDeclaration)
        }

    /** Only an original interface declaration present in the referring scope counts.
     * A fresh, private step of an isolated proof may bear an unrelated module's name. */
    fun publishedCoreUsage(references: Map<CheckedModule, Set<LName>>): PublishedCoreUsage {
        check(interfaceImports != null)
        val owned = ownedCoreNames()
        val reached = owned.filter { symbol ->
            val original = checked.environment.lookup(symbol)
            references.any { (scope, names) ->
                symbol in names && scope.checked.environment.lookup(symbol) === original
            }
        }
        return PublishedCoreUsage(owned.size, reached.sorted())
    }

    fun publicationProjection(identifyWorker: ((List<WorkerDeclaration>) -> String)? = null): ModuleInterfaceProjection {
        val owned = ownedCoreNames()
        val publishedClasses = nominalClasses.values.filter { it.name in exports }.map { it to it.publicLayout() }
        val constructorNames = publishedClasses.mapNotNullTo(hashSetOf()) { it.second.opaqueConstructor }
        val callbackReferences = linkedSetOf<LName>()
        val effects = effectPrograms.filterKeys { it in exports || it in constructorNames }.map { (name, program) ->
            val source = program.sourceInterface
            for (path in source.callbackPaths()) {
                callbackReferences.addAll(path.recordProjections)
                path.fields.mapTo(callbackReferences) { it.owner }
            }
            PublishedEffectSignature(name, source.contract, program.nominalOwner, declarationAxioms(name),
                program.virtualMethod, source.universeParameters, program.returnedClosureDepth,
                program.fieldCallbackNormalAdmissions().map { it.path }, program.virtualAccessAdmissions, program.returnsContractedClosure,
                program.forwardsValueClosure)
        }
        val privateStorage = publishedClasses.filter { it.second.opaqueConstructor != null }
            .flatMapTo(hashSetOf()) { (layout, _) -> layout.generatedNames - layout.referenceNames }
        val regenerateClasses = publishedClasses.map { (layout, published) ->
            val references = published.declaredTypes.flatMapTo(mutableSetOf()) { type -> termDependencies(type, null) }
            published.parent?.let(references::add)
            for (snapshot in published.observations.flatMap { it.snapshots }) {
                for (step in snapshot.projections) references.add(recordAccessors[step]?.accessor ?: step)
            }
            CoreInterfaceRegeneration(published.name, layout.generatedNames - privateStorage, references)
        }
        val effectAxioms = effects.flatMapTo(mutableSetOf()) { it.axioms }.intersect(owned)
        val pureCalls = (programs.values.asSequence() + publishedPureCalls.values.asSequence())
            .filter { it.name in exports }.toList()
        val purePostconditions = pureCalls.mapNotNull { call ->
            call.postcondition?.let { call.name to it }
        }.toMap()
        val coreRoots = (exports - effects.map { it.name }.toSet() - ruleGroups.keys) + effectAxioms + purePostconditions.values
        val accessors = recordAccessors.values.filter { it.projection in exports }.distinct()
        val signatures = buildMap {
            putAll(logicalSignatures.filterKeys { it in exports })
            for (call in pureCalls) put(call.name, call.signature)
        }
        val pureNominalOwners = pureCalls.mapNotNull { call -> call.nominalOwner?.let { call.name to it } }.toMap()
        val publicOwned = owned - privateStorage
        val core = checked.projectCoreInterface(publicOwned,
            coreRoots + accessors.map { it.accessor }, checked.selectedInterfaceEquations(publicOwned), regenerateClasses)
        val publicEntries = core.entries.associateBy { it.providedName() }
        val workerIdentities = if (identifyWorker == null) emptyMap() else buildMap {
            for (effect in effects) {
                val symbol = effect.name.child("\$linkedEntry")
                if (symbol !in publicEntries || effectPrograms[effect.name] !is CheckedEffectProgram) continue
                val entry = checkNotNull(checked.environment.lookup(symbol))
                put(effect.name, identifyWorker(workerDeclarations(effect.name, entry)))
            }
        }
        val tacticReferences = linkedSetOf<LName>()
        val tacticBodies = buildMap {
            for ((name, signature) in signatures) {
                if (signature.tacticReferenceParameters == null || checked.environment.lookup(name)?.value == null) continue
                val implementation = checked.projectCoreImplementation(publicOwned, setOf(name), regenerateClasses)
                val support = implementation.entries.filter { entry ->
                    val published = publicEntries[entry.providedName()]
                    published == null || entry is CoreInterfaceEntry.Definition && published is CoreInterfaceEntry.Signature
                }
                if (support.isNotEmpty()) {
                    put(name, support)
                    tacticReferences.addAll(implementation.externalReferences)
                }
            }
        }
        val surface = PublishedModuleInterface(core.entries, effects, signatures, accessors, ghostParameters.filterKeys { it in exports },
            publishedClasses.map { it.second }, pureNominalOwners = pureNominalOwners, purePostconditions = purePostconditions,
            constructorParameters = constructorParameters.filterKeys { it in exports }, tacticImplementations = tacticBodies,
            ruleGroups = ruleGroups.filterKeys { it in exports }, workerIdentities = workerIdentities,
            defaultDecisions = decisions.filterKeys { it in exports }.mapValues { it.value.proposition })
        return ModuleInterfaceProjection(surface, core.externalReferences + tacticReferences + callbackReferences)
    }

    private fun openEffectExecutionEntry(program: CheckedEffectProgram): CheckedEffectExecutionEntry {
        val name = program.sir.name
        if (program.sir.arguments.requirements.isNotEmpty() || program.sir.arguments.entryObservations.isNotEmpty()) {
            throw CoreKernelException("execution entry '$name' needs a checked source call supplying its static preconditions")
        }
        return openEffectExecutionEntries(listOf(program)).getValue(name)
    }

    private fun openEffectExecutionEntries(roots: List<CheckedEffectProgram>): Map<LName, CheckedEffectExecutionEntry> =
        openEffectExecutionGraph(roots.map { this to it })

    private fun openEffectExecutionGraph(
        roots: List<Pair<CheckedModule, CheckedEffectProgram>>,
    ): Map<LName, CheckedEffectExecutionEntry> {
        val modules = executionModules()
        val seen = roots.mapTo(mutableSetOf()) { it.second.name }
        val pending = ArrayDeque<Pair<CheckedModule, EffectCallBinding>>(roots)
        val workers = mutableListOf<CheckedEffectExecutionGraph.Worker>()
        val scopes = mutableMapOf<CheckedModule, Set<LName>>()
        while (pending.isNotEmpty()) {
            val (owner, installed) = pending.removeFirst()
            val worker = CheckedEffectExecutionGraph.Worker(installed, owner.implementation,
                scopes.getOrPut(owner, owner::executionNames), owner.runtimeTypes.withNominalLayouts(nominalLayouts))
            workers += worker
            for (target in worker.targets) {
                if (!seen.add(target)) continue
                val resolved = modules.firstNotNullOfOrNull { module ->
                    module.effectPrograms[target]?.let { module to it }
                } ?: throw CoreKernelException("no installed effectful declaration '$target'")
                pending.addLast(resolved)
            }
        }
        val graph = CheckedEffectExecutionGraph(workers, nominalLayouts::resolve)
        return roots.withIndex().associate { (index, root) -> root.second.sir.name to (graph.memberAt(index) as CheckedEffectExecutionEntry) }
    }

    /** Expose defaults through the proposition or the nominal types selected by the client. */
    fun defaultDecisions(authorities: Set<LName>): List<CheckedDecision> =
        decisions.values.filter { decision -> decision.program in exports && decision.authorities.any { it in authorities } }

    fun programOf(name: LName): CheckedProgram? = programs[name]?.takeIf { name in exports }?.let(::openProgram)

    private fun openProgram(program: ProgramBinding, visibleNames: Set<LName> = executionNames()): CheckedProgram =
        CheckedProgram.fromInstalled(program, publication = checked, implementation = implementation,
            visibleNames = visibleNames, runtimeTypes = runtimeTypes)

    /** Open an explicitly declared Core computation without assigning it a heap interpretation. */
    fun computationOf(
        name: LName, universeArguments: List<CoreLevel> = emptyList(), arguments: List<LymTerm> = emptyList(),
    ): CheckedComputation {
        requireCoreComputation(name)
        return CheckedComputation.open(name, universeArguments, arguments, checked, implementation, executionNames())
    }

    /** Prepare an explicitly declared linked computation in its own code image. */
    fun linkedComputationOf(
        name: LName, initialState: LymTerm? = null, universeArguments: List<CoreLevel> = emptyList(),
        arguments: List<LymTerm> = emptyList(),
    ): ComputationExecution {
        requireCoreComputation(name)
        val entry = openComputationDefinition(name, universeArguments, arguments, checked, implementation, executionNames(), linkedComputationFamily)
        return ComputationMachine.linked(entry, initialState)
    }

    private fun requireCoreComputation(name: LName) {
        if (name !in exports) throw CoreKernelException("no exported computation '$name'")
        if (name in effectPrograms) throw CoreKernelException("source program '$name' needs a checked source entry")
    }

    /** Prepare the installed source worker for standalone reference execution from an empty state. */
    fun effectRunOf(name: LName, arguments: List<LymTerm> = emptyList()): ComputationExecution =
        effectDispatchImage(name).run(arguments, executionNames())

    /** Check deployment of an exported worker's access law for arbitrary source arguments and entry heap. */
    fun linkedEffectAccessOf(name: LName): CheckedLinkedAccess {
        val image = effectDispatchImage(name)
        if (image.entry.dataAccess == null) throw CoreKernelException("no linked access law for '$name'")
        return checkEffectLinkAccess(image, image.openBody())
    }

    /** Check deployment of an exported worker's normal exit law. */
    fun linkedEffectNormalExitsOf(name: LName): CheckedLinkedNormalExits {
        val image = effectDispatchImage(name)
        if (image.entry.normalExits == null) throw CoreKernelException("no linked normal exit law for '$name'")
        return checkEffectLinkNormalExits(image, image.openBody())
    }

    /** Check the source worker's purity after installation of the exact linked names. */
    fun linkedEffectPurityOf(name: LName): CheckedLinkedPurity {
        val image = effectDispatchImage(name)
        if (image.entry.purity == null) throw CoreKernelException("no linked purity law for '$name'")
        return checkEffectLinkPurity(image, image.openBody())
    }

    /** Check deployment of the exported worker's field postconditions for arbitrary entry arguments and registry. */
    fun linkedEffectFieldPostconditionsOf(name: LName): List<CheckedLinkedFieldPostcondition> {
        val image = effectDispatchImage(name)
        if (image.entry.postconditions.isEmpty()) return emptyList()
        val body = image.openBody()
        return image.entry.postconditions.map { checkLinkedFieldPostcondition(image, body, it) }
    }

    private fun effectDispatchImage(name: LName, deployed: Set<CheckedModule> = emptySet()): EffectDispatchImage {
        val entry = (effectPrograms[name] as? CheckedEffectProgram)?.takeIf { name in exports && it.virtualMethod == null }
            ?: throw CoreKernelException("no exported effectful program '$name'")
        val modules = executionModules()
        return dispatchImage(entry, checked, deployed, { implementation },
            { target -> modules.firstNotNullOfOrNull { it.effectPrograms[target] as? CheckedEffectProgram } },
            { projection -> modules.firstNotNullOfOrNull { it.recordAccessors[projection]?.accessor } })
    }

    private fun executionModules(): Set<CheckedModule> {
        val modules = linkedSetOf<CheckedModule>()
        fun collect(module: CheckedModule) {
            if (modules.add(module)) module.imports.forEach(::collect)
        }
        collect(this)
        return modules
    }

    private fun executionNames(): Set<LName> = buildSet {
        for (module in listOf(this@CheckedModule) + imports) {
            addAll(module.exports - module.effectPrograms.keys)
            for (projection in module.exports) module.recordAccessors[projection]?.let { add(it.accessor) }
        }
    }

    fun axiomsOf(name: LName): Set<LName>? = if (name in exports) declarationAxioms(name) else null

    private fun declarationAxioms(name: LName): Set<LName> {
        (effectPrograms[name] as? ImportedEffectCall)?.let { return it.axioms }
        if (trustedAxioms.isEmpty()) return emptySet()
        ruleGroups[name]?.let { return checked.environment.trustedAxiomsOf(it.toSet()) }
        val modules = executionModules()
        val roots = certificatesOf(name, modules).ifEmpty { listOf(recordAccessors[name]?.accessor ?: name) }.toMutableSet()
        // A thin interface retains the postcondition's trust dependencies without a replayable certificate.
        publishedPureCalls[name]?.postcondition?.let(roots::add)
        return buildSet {
            for (program in deployedEffectPrograms(name, modules)) {
                when (program) {
                    is ImportedEffectCall -> addAll(program.axioms)
                    is CheckedEffectProgram -> {
                        roots.add(program.sir.name)
                        program.partialLoops.mapTo(roots) { it.name }
                    }
                }
            }
            addAll(checked.environment.trustedAxiomsOf(roots))
        }
    }

    private fun deployedEffectPrograms(name: LName, modules: Collection<CheckedModule>): Set<EffectCallBinding> {
        val entry = effectPrograms[name] ?: return emptySet()
        return deploymentClosure(entry) { target -> modules.firstNotNullOfOrNull { it.effectPrograms[target] } }
    }

    /** Replay the original proof at its recorded publication scope. */
    fun replay(name: LName) {
        val roots = replayRoots(name, listOf(this))
        val verifier = checked.copy()
        for (theorem in roots) {
            val proof = certificates[theorem] ?: throw CoreKernelException("no exported theorem certificate for '$theorem'")
            verifier.replayTheorem(checkNotNull(verifier.environment.lookup(theorem)), proof)
        }
    }

    /** Replay a local proof closure, recording imported opaque statements that it uses. */
    fun replayDependencies(name: LName): CheckedProofReplay {
        val modules = executionModules()
        val roots = replayRoots(name, modules)
        val owners = linkedMapOf<LName, CheckedModule>()
        val replay = checked.replayTheoremClosure(roots) { theorem ->
            val declaration = checked.environment.lookup(theorem)
            val owner = modules.firstOrNull {
                theorem in it.certificates && it.checked.environment.lookup(theorem) === declaration
            } ?: return@replayTheoremClosure null
            owners[theorem] = owner
            owner.certificates.getValue(theorem)
        }
        check(owners.size == replay.certificateCount)
        return CheckedProofReplay(java.util.Collections.unmodifiableMap(owners), replay.opaqueTheorems, replay.axioms)
    }

    /** A deployment registers the entire recursive group, even peers without a call from this entry. */
    private fun workerClosure(target: LName): Set<LName> =
        deployedEffectPrograms(target, listOf(this)).filterIsInstance<CheckedEffectProgram>().mapTo(linkedSetOf()) { it.name }

    fun workerEvidenceDeclarations(target: LName): List<WorkerDeclaration> {
        val entry = checked.environment.lookup(target.child("\$linkedEntry"))
            ?: throw CoreKernelException("no checked linked entry for '$target'")
        return workerDeclarations(target, entry)
    }

    /** A checked theorem's original proof may be needed inside a private static argument.
     * The caller still checks the substituted candidate in its own public environment. */
    internal fun workerEquation(name: LName): UncheckedDeclaration? {
        val declaration = checked.environment.lookup(name) ?: return null
        val body = when (declaration.kind) {
            LDeclarationKind.CHECKED_DEFINITION -> declaration.value
            LDeclarationKind.CHECKED_THEOREM -> certificates[name]
            else -> null
        } ?: return null
        return UncheckedDeclaration(name, declaration.type, body, universeParameters = declaration.universeParameters)
    }

    private val workerTypes by lazy {
        WorkerTypes(checked.environment, nominalClasses.values, exports, ghostParameters, constructorParameters, ::ownsDeclaration) { step ->
            recordAccessors[step]?.accessor ?: imports.firstNotNullOfOrNull { it.recordAccessors[step]?.accessor } ?: step
        }
    }

    internal val workerTypeSupport by lazy { workerTypes.implementationNames() }

    private fun workerDeclarations(
        target: LName, entry: lymc.core.DeclarationShape, deployed: Set<CheckedModule> = emptySet(),
    ): List<WorkerDeclaration> {
        val roots = workerClosure(target).flatMapTo(linkedSetOf()) { listOf(it) + certificatesOf(it, listOf(this)) }
        return checked.environment.workerDeclarations(entry, roots, certificates, workerTypes, programs, effectPrograms, exports) { name ->
            externalDeclaration(name) || deployed.any { it.ownsDeclaration(name) }
        }
    }

    /** Reinstall the operation graph, clauses and proof terms in a separate transaction. Only
     * selected public layouts and declared imports are available before checking the private inputs.
     * Build the computation from the new dispatch image, never from the imported observation. */
    fun verifyWorkerEvidence(
        target: LName, selection: WorkerSelection, resolve: (LName) -> VerifiedWorkerEvidence,
        install: InstallationTransaction.((LName) -> Unit) -> Unit,
    ): VerifiedWorkerEvidence {
        val symbol = target.child("\$linkedEntry")
        val entry = checked.environment.lookup(symbol)
        if (interfaceImports == null || target !in exports || effectPrograms[target] !is ImportedEffectCall ||
            entry == null || !ownsDeclaration(symbol)) {
            throw CoreKernelException("no published linked computation for '$target'")
        }
        // Regenerate the provider's layouts. Importing the provider itself here would also
        // import the very effect contract and public observation that are being checked.
        val visibleImports = interfaceImports
        val regenerate = selection.regenerate
        val declaredLayouts = selection.declaredLayouts
        val publicLayouts = regenerate + declaredLayouts
        if (regenerate.any { it in declaredLayouts } || publicLayouts.any { it !in exports || it !in nominalClasses }) {
            throw CoreKernelException("unknown public worker layout for '$target'")
        }
        val layouts = regenerate.associateWith { nominalClasses.getValue(it).publicLayout() }.toMutableMap()
        val replay = check(name, imports, emptySet(), {}, visibleImports, prelude = null) {
            // A public field may itself use a checked local family. Rebuild the pinned class
            // at its declaration position, between that family and the first worker using it.
            file(visibleImports) {
                install { layout ->
                    val spec = layouts.remove(layout) ?: throw CoreKernelException("unexpected worker layout '$layout'")
                    workerLayout(spec)
                }
            }
            if (layouts.isNotEmpty()) throw CoreKernelException("missing worker layout '${layouts.keys.first()}'")
            for (family in selection.families) registerConstructorParameters(family, selection.staticParameters)
            if (constructorParameters != selection.staticParameters) throw CoreKernelException("invalid worker constructor parameters")
        }
        val program = replay.effectPrograms[target] as? CheckedEffectProgram
            ?: throw CoreKernelException("missing worker implementation for '$target'")
        val closure = replay.workerClosure(target)
        // Installing an owner with private storage necessarily regenerates its public constructor.
        val constructors = declaredLayouts.mapNotNullTo(hashSetOf()) { nominalClasses[it]?.opaqueConstructor }
        if (target !in replay.exports || replay.effectPrograms.keys.any { it !in closure && it !in constructors }) {
            throw CoreKernelException("unrelated worker implementation for '$target'")
        }
        val type = program.logicalEntryType()
            ?: throw CoreKernelException("unsupported linked computation for '$target'")
        val links = WorkerLinks(replay.effectPrograms, closure, imports, resolve)
        val image = replay.effectDispatchImage(target, links.modules)
        val external = links.modules.filterNot { it.name in selection.publishedTogether }
        val rebuilt = image.logicalEntry(symbol, type, external)
        if (links.modules.isNotEmpty()) {
            if (external.size == links.modules.size) rebuilt.checkIn(replay.checked.copy())
            else image.kernel.checkDeclaration(rebuilt.declaration)
        }
        val body = entry.value
        if (!type.sameStructure(entry.type) || rebuilt.exposesRequest != (body != null) ||
            body != null && !body.sameStructure(checkNotNull(rebuilt.declaration.value))) {
            throw CoreKernelException("worker implementation differs from the publication for '$target'")
        }
        val implementation = replay.workerDeclarations(target, rebuilt.declaration, links.modules)
        val included = implementation.mapTo(hashSetOf()) { it.name }
        val required = implementation.mapNotNull { it.family }
        if (required.mapTo(hashSetOf()) { it.family.name } != selection.families) {
            throw CoreKernelException("missing or unrelated worker family for '$target'")
        }
        for (family in required) {
            val name = family.family.name
            if (!family.matchesPublication(workerTypes.family(name))) {
                throw CoreKernelException("worker family '$name' differs from the publication for '$target'")
            }
        }
        if (replay.programs.keys.any { it !in included }) {
            throw CoreKernelException("unrelated worker helper for '$target'")
        }
        checked.environment.checkWorkerLogic(selection, implementation)
        val authored = closure + replay.programs.keys + selection.theorems + selection.definitions
        if (authored.any { (it in replay.exports) != (it in exports) }) {
            throw CoreKernelException("worker implementation differs from the publication for '$target': declaration visibility")
        }
        for (name in replay.nominalClasses.keys) {
            if (name !in included) throw CoreKernelException("unrelated worker layout '$name' for '$target'")
            if ((name in exports) != (name in publicLayouts)) {
                throw CoreKernelException("worker layout '$name' differs from its published visibility")
            }
        }
        val surface = replay.publicationInterface()
        val signature = surface.effects.single { it.name == target }
        val obligations = replay.certificates.keys.intersect(included) - selection.theorems
        val dependencies = replay.checked.environment.evidenceReport(
            target, selection.theorems, closure + obligations, { replay.workerTypes.references(it, it in declaredLayouts) }, links.entries)
        return VerifiedWorkerEvidence(signature, surface.nominalClasses.filter { it.name in declaredLayouts },
            dependencies, implementation, this, links.modules + replay)
    }

    /** Reconstruct the declaration selection from an original interface in the defining scope. */
    fun proofInterface(surface: PublishedModuleInterface, target: LName, evidence: List<EvidenceDeclaration>): ProofInterface? =
        checked.environment.selectProofInterface(surface, target, evidence, nominalClasses)

    /** Export only the local proofs and private equations needed beyond the pinned interface. */
    fun exportTheoremEvidence(target: LName, surface: PublishedModuleInterface): List<EvidenceDeclaration> {
        if (target !in certificates || checked.environment.lookup(target)?.kind != LDeclarationKind.CHECKED_THEOREM) {
            throw CoreKernelException("no exported theorem certificate for '$target'")
        }
        if (surface.core.none { it is CoreInterfaceEntry.Signature && it.theorem && it.name == target }) {
            throw CoreKernelException("no published theorem signature for '$target'")
        }
        // Layout definitions belong to the class bundle, including initializers sealed on publication.
        val generated = nominalClasses.values.flatMapTo(hashSetOf()) { it.generatedNames }
        return checked.collectEvidence(target, surface, certificates) { name ->
            name in generated || imports.any { it.checked.environment.lookup(name) != null }
        }
    }

    /** Transparent equations can depend on signatures without a public source spelling. */
    fun ownsPublishedTheorem(target: LName): Boolean =
        interfaceImports != null && checked.environment.lookup(target)?.kind == LDeclarationKind.IMPORTED_THEOREM &&
            ownsDeclaration(target)

    /** Recheck a selected proof on a fresh transaction, never making its private helpers public. */
    fun verifyTheoremEvidence(target: LName, evidence: List<EvidenceDeclaration>): VerifiedTheoremEvidence {
        if (!ownsPublishedTheorem(target)) {
            throw CoreKernelException("expected a published theorem '$target' in '$name'")
        }
        fun requireLocal(symbol: LName) {
            if (imports.any { it.checked.environment.lookup(symbol) != null || symbol in it.exports }) {
                throw CoreKernelException("cannot replace imported declaration '$symbol'")
            }
        }
        fun requirePrivate(symbol: LName) {
            requireLocal(symbol)
            if (checked.environment.lookup(symbol) != null || symbol in exports) {
                throw CoreKernelException("cannot replace published declaration '$symbol'")
            }
        }
        val supplied = hashSetOf<LName>()
        for (item in evidence) {
            for (block in item.inductives) {
                if (block.inductives.isEmpty()) throw CoreKernelException("empty inductive evidence for '${item.name}'")
                for (member in block.inductives) {
                    requirePrivate(member.name)
                    if (!supplied.add(member.name)) throw CoreKernelException("duplicate evidence for '${member.name}'")
                }
            }
            val symbol = item.name
            if (!supplied.add(symbol)) throw CoreKernelException("duplicate evidence for '$symbol'")
            requireLocal(symbol)
            val signature = checked.environment.lookup(symbol)
            if (signature == null && symbol !in exports) continue // Fresh private helper on the isolated fork.
            if (!item.theorem) throw CoreKernelException("cannot replace published declaration '$symbol'")
            if (signature?.kind != LDeclarationKind.IMPORTED_THEOREM ||
                signature.universeParameters != item.universes || !signature.type.sameStructure(item.type)) {
                throw CoreKernelException("certificate does not match published theorem '$symbol'")
            }
        }
        if (target !in supplied) throw CoreKernelException("missing certificate for '$target'")
        val verified = check(name, imports, emptySet(), {}, interfaceImports, prelude = null) {
            installTheoremEvidence(checked, evidence, supplied, ::requirePrivate)
        }
        return verified.checked.environment.evidenceReport(target, supplied, publication = checked.environment)
    }

    private fun replayRoots(name: LName, modules: Collection<CheckedModule>): List<LName> {
        if (name in exports) {
            val roots = certificatesOf(name, modules)
            if (roots.isNotEmpty()) return roots
            if (name in certificates) return listOf(name)
        }
        throw CoreKernelException("no exported theorem certificate for '$name'")
    }

    private fun certificatesOf(name: LName, modules: Collection<CheckedModule>): List<LName> = programs[name]?.postcondition?.let(::listOf)
        ?: (effectPrograms[name] as? CheckedEffectProgram)?.let {
            normalExitCertificates(it, modules) + listOfNotNull(it.dataAccess?.theorem, it.purity?.theorem, it.publicObservation, it.termination) +
                it.postconditions.map(CheckedEffectFieldPost::theorem) + it.valuePostTheorems + it.heapPostTheorems
        }.orEmpty()

    private fun normalExitCertificates(entry: CheckedEffectProgram, modules: Collection<CheckedModule>): List<LName> = buildSet {
        val pending = ArrayDeque(listOf(entry))
        while (pending.isNotEmpty()) {
            val program = pending.removeFirst()
            val normal = program.normalExits ?: continue
            if (!add(normal.theorem)) continue
            // These premises are supplied by the linker. The kernel follows ordinary proof references itself.
            val returned = program.returnedClosure
            returned?.let { add(it.theorem) }
            program.returnedClosureCompletion?.let { add(it.theorem) }
            program.returnedValueClosure?.let { add(it.theorem) }
            program.measuredFieldNormal?.let { add(it.theorem) }
            program.measuredFieldCompletion?.let { add(it.theorem) }
            val calls = (returned?.requirements?.calls.orEmpty().map(EffectCallInstance::target)) + when (normal) {
                is CheckedEffectNormal.Portable -> emptyList()
                is CheckedEffectNormal.Linked -> normal.requirements.calls.map(EffectCallInstance::target) + program.virtualNormalTargets
                is CheckedEffectNormal.Group -> {
                    addAll(normal.iterations.values.map { it.theorem })
                    (listOf(normal.member) + normal.iterations.values).flatMap {
                        it.calls.peers.filterNot(normal.iterations::containsKey) + it.calls.external.map(EffectCallInstance::target) +
                            it.calls.workerPremises?.calls.orEmpty().map(EffectCallInstance::target)
                    }
                }
            }
            for (target in calls) {
                modules.firstNotNullOfOrNull { it.effectPrograms[target] as? CheckedEffectProgram }?.let(pending::addLast)
            }
        }
    }.toList()

    internal companion object {
        /** The public environment keeps exactly its original imports. Only this
         * private dispatch image may consult rechecked implementation bodies. */
        fun dispatchImage(
            entry: CheckedEffectProgram, publication: LymKernel, deployed: Collection<CheckedModule>,
            local: () -> LymKernel, program: (LName) -> CheckedEffectProgram?, accessor: (LName) -> LName?,
        ): EffectDispatchImage {
            if (deployed.isEmpty()) return EffectDispatchImage(entry, publication, local(), program, accessor)
            val view = publication.copy()
            for (provider in deployed) view.importFrom(provider.checked)
            return EffectDispatchImage(entry, publication, view.implementationKernel(),
                { name -> program(name) ?: deployed.firstNotNullOfOrNull { it.effectPrograms[name] as? CheckedEffectProgram } },
                { name -> accessor(name) ?: deployed.firstNotNullOfOrNull { it.recordAccessors[name]?.accessor } })
        }

        fun sourceDeployment(
            entry: CheckedEffectProgram, find: (LName) -> EffectCallBinding?,
            resolve: (LName) -> VerifiedWorkerEvidence,
        ): Set<CheckedModule> = buildSet {
            for (call in deploymentClosure(entry, find)) if (call is ImportedEffectCall) {
                val supplied = resolve(call.name)
                if (supplied.signature.name != call.name || supplied.publisher.effectPrograms[call.name] !== call) {
                    throw CoreKernelException("wrong deployment for '${call.name}' in '${entry.name}'")
                }
                addAll(supplied.deployment)
            }
        }

        fun check(
            name: String,
            imports: List<CheckedModule>,
            explicitAxioms: Set<LName>,
            checkpoint: () -> Unit,
            visibleImports: Set<LName>?,
            prelude: PreludeOrigin?,
            resolveWorker: ((LName) -> VerifiedWorkerEvidence)? = null,
            build: InstallationTransaction.() -> Unit,
        ): CheckedModule {
            val kernel = LymKernel.create()
            for (dependency in imports) kernel.importFrom(dependency.checked)
            val importedClasses = buildMap {
                for (dependency in imports) for ((symbol, layout) in dependency.nominalClasses) {
                    if (symbol in dependency.exports) put(symbol, layout)
                }
            }
            // A directly imported class can inherit a method from a transitive ancestor.
            val ancestors = importedClasses.values.asSequence().flatMap { layout ->
                generateSequence(layout.parent) { it.parent }.map { it.name }
            }.filterNot(importedClasses::containsKey).toSet()
            val directImports = imports.toSet()
            val ancestorModules = if (ancestors.isEmpty()) emptyMap() else buildMap {
                val visited = directImports.toMutableSet()
                for (dependency in imports) for (module in dependency.executionModules()) {
                    if (!visited.add(module)) continue
                    val owns = ancestors.filterTo(mutableSetOf(), module.nominalClasses::containsKey)
                    if (owns.isNotEmpty()) put(module, owns)
                }
            }
            val callableImports = directImports + ancestorModules.keys
            fun needsCallable(module: CheckedModule, owner: LName?): Boolean =
                module in directImports || owner != null && ancestorModules[module]?.contains(owner) == true
            val importedPrograms = buildMap {
                for (dependency in callableImports) for ((symbol, program) in dependency.programs) {
                    if (symbol in dependency.exports && needsCallable(dependency, program.nominalOwner)) putIfAbsent(symbol, program)
                }
            }
            val importedPureCalls = buildMap {
                for (dependency in callableImports) for ((symbol, program) in dependency.publishedPureCalls) {
                    if (needsCallable(dependency, program.nominalOwner)) putIfAbsent(symbol, program)
                }
            }
            val importedAccessors = buildMap {
                for (dependency in imports) for ((name, accessor) in dependency.recordAccessors) {
                    if (accessor.projection in dependency.exports) put(name, accessor)
                }
            }
            val importedLogicalSignatures = buildMap {
                for (dependency in imports) for ((symbol, signature) in dependency.logicalSignatures) {
                    if (symbol in dependency.exports) put(symbol, signature)
                }
            }
            val importedTacticImplementations = buildMap {
                for (dependency in imports) putAll(dependency.tacticImplementations)
            }
            val importedGhosts = buildMap { imports.forEach { putAll(it.ghostParameters) } }
            val importedEffects = buildMap {
                for (dependency in callableImports) for ((symbol, program) in dependency.effectPrograms) {
                    val constructorOwner = program.constructorOwner
                    val authority = constructorOwner ?: symbol
                    if (authority in dependency.exports && needsCallable(dependency, constructorOwner ?: program.nominalOwner)) {
                        putIfAbsent(symbol, program)
                    }
                }
            }
            val importedDecisions = buildMap {
                for (dependency in imports) for ((symbol, decision) in dependency.decisions) {
                    if (symbol in dependency.exports) put(symbol, decision)
                }
            }
            val importedExports = imports.flatMapTo(mutableSetOf()) { it.exports }
            if (visibleImports != null) importedExports.retainAll(visibleImports)
            val importedGroups = buildMap {
                for (dependency in imports) for ((group, members) in dependency.ruleGroups) {
                    if (group !in dependency.exports || group !in importedExports) continue
                    if (kernel.environment.lookup(group) != null || put(group, members) != null) {
                        throw CoreKernelException("conflicting imported rule group '$group'")
                    }
                }
            }
            val tx = InstallationTransaction(kernel, importedExports,
                explicitAxioms, checkpoint, importedPrograms = importedPrograms, importedAccessors = importedAccessors,
                importedLogicalSignatures = importedLogicalSignatures, importedGhosts = importedGhosts, importedClasses = importedClasses,
                importedEffects = importedEffects, importedDecisions = importedDecisions, importedPureCalls = importedPureCalls,
                prelude = prelude, importedTacticImplementations = importedTacticImplementations, importedRuleGroups = importedGroups,
                resolveWorker = resolveWorker)
            try {
                tx.build()
                val publication = tx.seal()
                val axioms = buildSet {
                    publication.environment.allDeclarations().filter { it.kind == LDeclarationKind.TRUSTED_AXIOM }
                        .mapTo(this) { it.name }
                    imports.forEach { addAll(it.trustedAxioms) }
                    tx.effectPrograms.values.filterIsInstance<ImportedEffectCall>().forEach { addAll(it.axioms) }
                }
                return CheckedModule(name, publication, java.util.Set.copyOf(tx.exports), java.util.Set.copyOf(axioms),
                    java.util.Map.copyOf(tx.certificates), java.util.Map.copyOf(tx.programs),
                    java.util.Map.copyOf(tx.publishedPureCalls),
                    java.util.Map.copyOf(tx.effectPrograms),
                    java.util.Map.copyOf(tx.logicalSignatures), java.util.Map.copyOf(tx.recordAccessors),
                    java.util.Map.copyOf(tx.nominalClasses),
                    java.util.Map.copyOf(tx.decisions), java.util.Map.copyOf(importedGhosts + tx.ghostParameters),
                    buildMap {
                        for (dependency in imports) putAll(dependency.constructorParameters)
                        putAll(tx.constructorParameters)
                    }, java.util.Map.copyOf(tx.tacticImplementations), java.util.Map.copyOf(tx.ruleGroups), imports, visibleImports,
                    java.util.Set.copyOf(tx.deploymentSupport))
            } finally {
                tx.close()
            }
        }
    }
}

/** Only a publication shipped by the selected toolchain can supply opaque bootstrap theorems. */
enum class PreludeOrigin { SOURCE, PUBLICATION }

/** Successful snapshots remain usable after a later check replaces the current module. */
class ModuleInstallation(private val resolveWorker: ((LName) -> VerifiedWorkerEvidence)? = null) {
    private val modules = mutableMapOf<String, CheckedModule>()

    @Synchronized fun lookup(name: String): CheckedModule? = modules[name]

    /** Admit an existing publication after its exact dependencies have been installed in this request. */
    @Synchronized fun reuse(module: CheckedModule) {
        checkImports(module.name, dependencyClosure(module.name, module.imports))
        val previous = modules.putIfAbsent(module.name, module)
        if (previous != null && previous !== module) {
            throw CoreKernelException("cannot reuse '${module.name}' over a different publication")
        }
    }

    fun install(
        name: String,
        imports: List<CheckedModule> = emptyList(),
        explicitAxioms: Set<LName> = emptySet(),
        checkpoint: () -> Unit = {},
        build: InstallationTransaction.() -> Unit,
    ): CheckedModule = install(name, imports, explicitAxioms, checkpoint, visibleImports = null, prelude = null, build = build)

    fun installBundledPrelude(
        name: String,
        origin: PreludeOrigin = PreludeOrigin.SOURCE,
        checkpoint: () -> Unit = {},
        build: InstallationTransaction.() -> Unit,
    ): CheckedModule {
        require(name == "<prelude>") { "bundled Prelude installation requires the Prelude module" }
        return install(name, emptyList(), emptySet(), checkpoint, visibleImports = null, prelude = origin, build = build)
    }

    /**
     * Restore the declared import view for the public interface while retaining the complete
     * checked dependency environment for kernel conversion and trust dependencies.
     */
    fun installInterface(
        name: String,
        imports: List<CheckedModule>,
        visibleImports: Set<LName>,
        publicNames: Set<LName>,
        surface: PublishedModuleInterface,
        checkpoint: () -> Unit = {},
        publication: String? = null,
        decisionScopes: Map<LName, Set<LName>> = emptyMap(),
    ): CheckedModule = install(name, imports, emptySet(), checkpoint, java.util.Set.copyOf(visibleImports), prelude = null) {
        importPublishedInterface(publicNames, surface, publication, decisionScopes)
    }

    private fun install(
        name: String,
        imports: List<CheckedModule>,
        explicitAxioms: Set<LName>,
        checkpoint: () -> Unit,
        visibleImports: Set<LName>?,
        prelude: PreludeOrigin?,
        build: InstallationTransaction.() -> Unit,
    ): CheckedModule {
        require(name.isNotBlank()) { "empty module name" }
        val dependencies = java.util.List.copyOf(imports)
        val closure = dependencyClosure(name, dependencies)
        val previous = synchronized(this) {
            checkImports(name, closure)
            modules[name]
        }
        val next = CheckedModule.check(name, dependencies, java.util.Set.copyOf(explicitAxioms), checkpoint, visibleImports,
            prelude, resolveWorker.takeIf { visibleImports == null && prelude == null }, build)
        synchronized(this) {
            checkImports(name, closure)
            if (modules[name] !== previous) throw CoreKernelException("concurrent publication of '$name'")
            modules[name] = next
        }
        return next
    }

    private fun dependencyClosure(name: String, imports: List<CheckedModule>): Set<CheckedModule> {
        val closure = linkedSetOf<CheckedModule>()
        val pending = ArrayDeque(imports)
        while (pending.isNotEmpty()) {
            val dependency = pending.removeLast()
            if (dependency.name == name) throw CoreKernelException("import cycle at '$name'")
            if (closure.add(dependency)) pending.addAll(dependency.imports)
        }
        return closure
    }

    private fun checkImports(name: String, closure: Set<CheckedModule>) {
        for (module in closure) if (modules[module.name] !== module) {
            throw CoreKernelException("stale or foreign import '${module.name}' of '$name'")
        }
    }
}

/** A source file may resume after a sibling installs one of its forward dependencies. */
class InstallationFileScope internal constructor(
    private val transaction: InstallationTransaction,
    visibleNames: Set<LName>,
    private val packageDeclarations: Set<LName>?,
    private val decisionReexports: Map<LName, Set<LName>>,
    sharedNames: Set<LName>,
) {
    // Package names are frozen once by the producer. Keep mutable imports supplied
    // by other callers isolated too, and extend only this file after a successful check.
    private val shared = java.util.Set.copyOf(sharedNames)
    private val names = visibleNames.toMutableSet()
    private val opaque = mutableSetOf<LName>()

    internal operator fun contains(name: LName): Boolean = name in names || name in shared
    internal fun shared(name: LName): Boolean = name in shared

    internal fun visibleNames(): Sequence<LName> = names.asSequence() + shared.asSequence().filterNot(names::contains)

    internal fun allowsDecision(program: LName, authority: LName): Boolean =
        packageDeclarations == null || authority in packageDeclarations || authority in decisionReexports[program].orEmpty()

    fun <T> declaration(build: InstallationTransaction.() -> T): T = declaration(null, build = build)

    fun <T> declaration(
        onEquationRead: ((LName) -> Unit)?, includeLocalEquations: Boolean = false, build: InstallationTransaction.() -> T,
    ): T = transaction.checkInFile(this, names, opaque, onEquationRead, includeLocalEquations, build)
}

data class NominalMemberDeclaration(val spelling: String, val exported: Boolean, val kind: NominalMemberKind = NominalMemberKind.FINAL)

/** Capabilities for a single method of a class being installed in this source declaration. */
class NominalMemberScope internal constructor(
    val name: LName,
    val workerName: LName,
    val inheritedVirtualArguments: EffectArgumentTelescope?,
    val checksInheritedVirtualEntry: Boolean,
    private val superMethod: (CoreContext, LymTerm, String) -> NominalSuperMethod?,
    private val fieldAt: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand?,
    private val observationAt: (CoreContext, LymTerm, String) -> NominalObservationOperand?,
    private val stableFieldAt: (CoreContext, LymTerm, String) -> NominalStableFieldOperand?,
    private val slotAt: (CoreContext, NominalFieldName?, LymTerm) -> NominalArraySlotOperand?,
    private val installPure: (SirFunction, UncheckedDeclaration, UncheckedDeclaration?, Boolean) -> Unit,
    private val install: (
        SirEffectFunction, UncheckedDeclaration, Boolean, SirDeclaredAccess?, List<SirEffectPost>, EffectProofs?, ScopedProofSearch?,
        List<PartialLoopWorkerCandidate>, Boolean,
    ) -> EffectProofs,
) {
    private var active = true
    internal var installed = false
        private set

    fun querySuperMethod(context: CoreContext, receiver: LymTerm, spelling: String): NominalSuperMethod? {
        check(active) { "inactive nominal member scope" }
        return superMethod(context, receiver, spelling)
    }

    fun queryField(context: CoreContext, field: NominalFieldName, type: LymTerm): NominalFieldOperand? {
        check(active) { "inactive nominal member scope" }
        return fieldAt(context, field, type)
    }

    fun queryObservation(scope: CoreContext, receiverType: LymTerm, spelling: String): NominalObservationOperand? {
        check(active) { "inactive nominal member scope" }
        return observationAt(scope, receiverType, spelling)
    }

    fun queryStableField(scope: CoreContext, receiverType: LymTerm, spelling: String): NominalStableFieldOperand? {
        check(active) { "inactive nominal member scope" }
        return stableFieldAt(scope, receiverType, spelling)
    }

    fun queryArraySlot(context: CoreContext, field: NominalFieldName?, type: LymTerm): NominalArraySlotOperand? {
        check(active) { "inactive nominal member scope" }
        return slotAt(context, field, type)
    }

    fun effectProgram(
        sir: SirEffectFunction, definition: UncheckedDeclaration, noThrow: Boolean,
        access: SirDeclaredAccess?, postconditions: List<SirEffectPost>, supplied: EffectProofs? = null,
        normalExitSearch: ScopedProofSearch? = null,
        loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
        terminating: Boolean = false,
    ): EffectProofs {
        check(active && !installed) { "inactive or already installed nominal member '$name'" }
        return install(sir, definition, noThrow, access, postconditions, supplied, normalExitSearch, loopWorkers, terminating)
            .also { installed = true }
    }

    fun program(
        sir: SirFunction, definition: UncheckedDeclaration, certificate: UncheckedDeclaration?, exportEquation: Boolean,
    ) {
        check(active && !installed) { "inactive or already installed nominal member '$name'" }
        installPure(sir, definition, certificate, exportEquation)
        installed = true
    }

    internal fun close() { active = false }
}

/** Callbacks elaborate on a private fork. Only these submission methods own the checking kernel. */
class InstallationTransaction internal constructor(
    private var kernel: LymKernel,
    private val importedExports: Set<LName>,
    private val explicitAxioms: Set<LName>,
    private val checkpoint: () -> Unit,
    private val outer: InstallationTransaction? = null,
    private val fileScope: InstallationFileScope? = null,
    private val importedPrograms: Map<LName, ProgramBinding> = emptyMap(),
    private val importedAccessors: Map<LName, RecordFieldBinding> = emptyMap(),
    private val importedLogicalSignatures: Map<LName, CallableSignature> = emptyMap(),
    private val importedGhosts: Map<LName, Set<Int>> = emptyMap(),
    private val importedClasses: Map<LName, CheckedNominalClass> = emptyMap(),
    private val importedEffects: Map<LName, EffectCallBinding> = emptyMap(),
    private val importedDecisions: Map<LName, CheckedDecision> = emptyMap(),
    private val importedPureCalls: Map<LName, ImportedPureCall> = emptyMap(),
    private val prelude: PreludeOrigin? = outer?.prelude,
    private val importedTacticImplementations: Map<LName, CheckedCoreImplementation> = emptyMap(),
    private val importedRuleGroups: Map<LName, List<LName>> = emptyMap(),
    private val resolveWorker: ((LName) -> VerifiedWorkerEvidence)? = outer?.resolveWorker,
) {
    private val bundledPrelude get() = prelude != null
    private val priorEnvironment = kernel.environment
    private val owner = Thread.currentThread()
    private var open = true
    private var checking = false
    internal val exports = linkedSetOf<LName>()
    internal val deploymentSupport = linkedSetOf<LName>()
    internal val certificates = linkedMapOf<LName, LymTerm>()
    internal val programs = linkedMapOf<LName, ProgramBinding>()
    internal val publishedPureCalls = linkedMapOf<LName, ImportedPureCall>()
    internal val effectPrograms = linkedMapOf<LName, EffectCallBinding>()
    internal val logicalSignatures = linkedMapOf<LName, CallableSignature>()
    internal val tacticImplementations = linkedMapOf<LName, CheckedCoreImplementation>()
    internal val ruleGroups = linkedMapOf<LName, List<LName>>()
    internal val recordAccessors = linkedMapOf<LName, RecordFieldBinding>()
    internal val nominalClasses = linkedMapOf<LName, CheckedNominalClass>()
    private val nominalProjections = mutableMapOf<LName, CheckedNominalClass>()
    private val importedNominalProjections = buildMap<LName, CheckedNominalClass> {
        val indexed = mutableSetOf<CheckedNominalClass>()
        for (layout in importedClasses.values) {
            for (ancestor in generateSequence(layout) { it.parent }.takeWhile(indexed::add)) {
                indexNominalProjections(ancestor)
            }
        }
    }
    internal val decisions = linkedMapOf<LName, CheckedDecision>()
    internal val ghostParameters = linkedMapOf<LName, Set<Int>>()
    internal val constructorParameters = linkedMapOf<LName, Int>()
    private val localNames = mutableSetOf<LName>()
    private val virtualWorkerNames = mutableSetOf<LName>()
    private val fileTheorems = mutableListOf<LName>()
    private val opaque = mutableListOf<LName>()
    private val equations = mutableListOf<LName>()

    val environment: LymEnvironment get() { ensureOpen(); return kernel.environment }

    fun queryKernel(): LymKernel { ensureOpen(); return kernel.copy() }

    /** The source asks for the linked entry itself. Kernel installation rebuilds this definition on replay. */
    fun queryLinkedEntry(name: LName, snapshot: LymKernel): LinkedEntrySignature? {
        ensureOpen()
        val symbol = name.child("\$linkedEntry")
        val program = findEffectProgram(name) ?: return null
        if (snapshot.environment.lookup(symbol) == null) {
            val entry = linkedEntryDefinition(name, symbol, snapshot) ?: return null
            entry.checkIn(snapshot)
        }
        val declared = checkNotNull(snapshot.environment.lookup(symbol))
        val expected = when (program) {
            is CheckedEffectProgram -> program.logicalEntryType()
            is ImportedEffectCall -> program.logicalEntryType(declared.type) { hasNominalAncestor(it, exceptionRoot, checkVisibility = false) }
        }
        if (expected == null || !snapshot.isTypeDefEq(CoreContext.empty, declared.type, expected)) {
            throw CoreKernelException("published linked entry '$name' disagrees with its effect signature")
        }
        return LinkedEntrySignature(symbol, program.sourceInterface.arguments.entryObservations.map { checkNotNull(it.field) })
    }

    private fun linkedEntryDefinition(name: LName, symbol: LName, scope: LymKernel): LogicalEffectEntry? {
        val program = findEffectProgram(name) as? CheckedEffectProgram ?: return null
        val type = program.logicalEntryType() ?: return null
        if (program.virtualMethod != null) return null
        val deployed = resolveWorker?.let { CheckedModule.sourceDeployment(program, ::findEffectProgram, it) }.orEmpty()
        val image = CheckedModule.dispatchImage(program, scope, deployed, scope::implementationKernel,
            { findEffectProgram(it) as? CheckedEffectProgram }, { findRecordAccessor(it)?.accessor })
        return image.logicalEntry(symbol, type, deployed, (outer ?: this).priorEnvironment)
    }

    /** A descriptor and its layout theorem are checked together and share their actual arguments. */
    fun queryNominalLayoutEvidence(context: CoreContext, goal: LymTerm): LymTerm? {
        ensureOpen()
        val (family, arguments) = goal.constantApplication() ?: return null
        if (family.name != LName("lym.program.heap.SeparatedObjectFieldLayout") || arguments.size != 1) return null
        val names = fileScope?.visibleNames() ?: importedExports.asSequence()
        val layouts = names.mapNotNull(::findNominalClass).filter { referenceVisible(it.name) }
            .mapNotNull(CheckedNominalClass::layoutEvidence).associateBy(NominalLayoutEvidence::descriptor)
        if (layouts.isEmpty()) return null
        val checker = kernel.copy()
        // Expose the checked descriptor application without expanding it into unrelated record operations.
        checker.finishModule(layouts.keys, emptySet(), emptySequence())
        val descriptor = checker.whnf(context, arguments.single()).constantApplication() ?: return null
        val (head, operands) = descriptor
        val theorem = layouts[head.name]?.theorem ?: return null
        val proof = operands.fold(LymTerm.Const(theorem, head.levels) as LymTerm, LymTerm::App)
        kernel.checkTerm(context, proof, goal)
        return proof
    }

    private fun nominalLayoutTheoremOwner(symbol: LName): LName? {
        if (!symbol.value.endsWith(".\$separatedFieldLayout")) return null
        val owner = LName(symbol.value.substringBeforeLast('.'))
        return owner.takeIf { findNominalClass(it)?.layoutEvidence?.theorem == symbol }
    }

    /** The toolchain has authenticated the selected external publication before entering this transaction. */
    internal fun importPublishedInterface(
        publicNames: Set<LName>, surface: PublishedModuleInterface, publication: String?,
        decisionScopes: Map<LName, Set<LName>>,
    ): Unit = submit {
        check(outer == null) { "a published interface belongs to its module transaction" }
        val pendingClasses = surface.nominalClasses.associateBy { it.name }.toMutableMap()
        val virtualOwners = surface.effects.asSequence().filter { it.virtualMethod != null }.mapNotNull { it.nominalOwner }.toSet()
        if (pendingClasses.size != surface.nominalClasses.size || !publicNames.containsAll(pendingClasses.keys)) {
            throw CoreKernelException("invalid published nominal class declarations")
        }
        val restoredClasses = mutableMapOf<LName, CheckedNominalClass>()
        // During regeneration the module's public classes are staged, so
        // publicName cannot yet resolve their generated getters. Accept only
        // getters rebuilt from public fields of preceding checked layouts.
        val publicGetters = mutableSetOf<LName>()
        fun visibleSelector(step: LName) = step in publicNames || step in publicGetters || publicName(step)
        val accessors = surface.accessors.associateBy { it.accessor }
        val imported = kernel.installPinnedCoreInterface(surface.core) { name, staged ->
            val specification = pendingClasses.remove(name) ?: throw CoreKernelException("unexpected published nominal class '$name'")
            val parent = specification.parent?.let { ancestor ->
                val layout = if (ancestor in publicNames) restoredClasses[ancestor] else {
                    checkReferences(LymTerm.Const(ancestor))
                    checkPublicReferences(name, LymTerm.Const(ancestor))
                    findNominalClass(ancestor)
                }
                layout ?: throw CoreKernelException("public class '$name' has unavailable parent '$ancestor'")
            }
            for (snapshot in specification.observations.flatMap { it.snapshots }) {
                for (step in snapshot.projections) if (!visibleSelector(step)) {
                    throw CoreKernelException("public property of '$name' exposes private declaration '$step'")
                }
            }
            val layout = restoreNominalClass(specification, parent, staged,
                checkLayoutTheorem = { admitTheorem(it, staged) },
                declaresVirtualSlots = name in virtualOwners,
                snapshots = NominalSnapshotLayouts(staged, ::findNominalClass) { accessors[it] ?: findRecordAccessor(it) })
            if (layout.generatedNames.any { it != name && it in publicNames }) {
                throw CoreKernelException("public interface exposes generated class members of '$name'")
            }
            restoredClasses[name] = layout
            for (field in layout.stable?.fields.orEmpty()) if (!field.privateToOwner) publicGetters.add(field.getter.name)
            layout.layoutEquations
        }
        if (pendingClasses.isNotEmpty()) throw CoreKernelException("public interface omits a nominal class recipe")
        restoredClasses.values.forEach(::registerNominalLayout)
        localNames.addAll(imported)
        // A selected equation may contain an exact parent chain across regenerated layouts.
        val publicTypeNames = publicNames + surface.accessors.map { it.accessor }
        fun checkSupportType(name: LName, type: LymTerm) {
            if (name !in publicTypeNames) checkReferences(type)
        }
        for (entry in surface.core) when (entry) {
            is CoreInterfaceEntry.Signature -> checkSupportType(entry.name, entry.type)
            is CoreInterfaceEntry.Definition -> {
                checkSupportType(entry.declaration.name, entry.declaration.type)
                entry.declaration.value?.let { checkReferences(it) }
            }
            is CoreInterfaceEntry.Inductives -> for (recipe in entry.block.inductives) {
                checkSupportType(recipe.name, recipe.type)
                for (constructor in recipe.constructors) checkSupportType(constructor.name, constructor.type)
                val family = checkNotNull(kernel.environment.lookupInductive(recipe.name))
                val nested = family.nestedRecursor
                if (nested != null && nested.recursorName in publicNames &&
                    (family.recursor.recursorName !in publicNames || family.constructors.any { it.name !in publicNames } ||
                        family is LRecordClass && !publicNames.containsAll(family.projectionNames) ||
                        nested.traversalRecursors.any { it !in publicNames && it !in importedExports })) {
                    throw CoreKernelException("published nested recursor '${nested.recursorName}' exposes a private member")
                }
            }
            is CoreInterfaceEntry.Regenerate -> Unit
        }
        for (specification in surface.nominalClasses) for (type in specification.declaredTypes) checkReferences(type)
        for (binding in surface.accessors) {
            val family = kernel.environment.lookupInductive(binding.family) as? LRecordClass
            if (binding.projection !in publicNames || binding.accessor !in imported || binding.family !in imported ||
                family == null || binding.projection !in family.projectionNames) {
                throw CoreKernelException("inconsistent public projection '${binding.projection}'")
            }
            recordAccessors[binding.projection] = binding
            recordAccessors[binding.accessor] = binding
        }
        if (!publicNames.containsAll(surface.signatures.keys) || !publicNames.containsAll(surface.ghostParameters.keys)) {
            throw CoreKernelException("callable metadata outside the published interface")
        }
        if (surface.pureNominalOwners.keys.any { surface.signatures[it]?.phase != CallPhase.PROGRAM }) {
            throw CoreKernelException("nominal member metadata requires a published pure callable")
        }
        if (surface.purePostconditions.any { (name, theorem) ->
            surface.signatures[name]?.phase != CallPhase.PROGRAM || theorem !in imported || theorem in publicNames
        }) {
            throw CoreKernelException("public postcondition metadata requires a signature and its published theorem")
        }
        for ((name, signature) in surface.signatures) {
            val declaration = kernel.environment.lookup(name)
            if (name in imported && declaration?.kind == LDeclarationKind.IMPORTED_THEOREM) {
                installTheoremSignature(name, declaration.type, signature)
                continue
            }
            if (declaration == null || name !in imported ||
                declaration.kind !in setOf(LDeclarationKind.IMPORTED_DEFINITION, LDeclarationKind.CHECKED_DEFINITION)) {
                throw CoreKernelException("invalid public callable '$name'")
            }
            when (signature.phase) {
                CallPhase.PROGRAM -> {
                    val ownerName = surface.pureNominalOwners[name]
                    val postcondition = surface.purePostconditions[name]?.let { checkNotNull(kernel.environment.lookup(it)) }
                    val call = ImportedPureCall.install(declaration, signature, kernel, ownerName, postcondition)
                    checkOrdinaryEntryFields(name, signature, call.parameterTypes) { it in publicNames || publicName(it) }
                    if (ownerName != null) {
                        val owner = restoredClasses[ownerName]
                            ?: throw CoreKernelException("public member '$name' has unavailable nominal owner '$ownerName'")
                        if (name.value.substringBeforeLast('.') != ownerName.value) {
                            throw CoreKernelException("public member '$name' differs from its declared owner '$ownerName'")
                        }
                        checkNominalMemberReceiver(owner, name, signature, call.parameterTypes)
                    }
                    publishedPureCalls[name] = call
                }
                CallPhase.LOGIC_ONLY -> {
                    kernel.checkCallableTelescope(name, declaration.type, signature)
                    logicalSignatures[name] = signature
                }
                CallPhase.EFFECTFUL -> throw CoreKernelException("public effect '$name' requires an effect signature")
            }
        }
        for ((name, proposition) in surface.defaultDecisions) {
            val program = publishedPureCalls[name]?.takeIf { it.nominalOwner == null }
                ?: throw CoreKernelException("public default decision '$name' needs a top-level program")
            decisions[name] = try {
                checkDecisionBinding(kernel, program, proposition) { authority ->
                    authority in imported && authority in publicNames && authority in decisionScopes[name].orEmpty()
                }
            } catch (failure: DecisionBindingException) {
                throw CoreKernelException("invalid default decision '$name': ${failure.message}")
            }
        }
        restoredClasses.values.forEach(::checkReferenceProtocolImplementation)
        installGhostParameters(imported.asSequence().mapNotNull(kernel.environment::lookupInductive), surface.ghostParameters)
        val constructors = restoredClasses.values.mapNotNull { layout ->
            layout.opaqueConstructor?.let { it to layout }
        }.toMap().toMutableMap()
        for (signature in surface.effects) {
            val name = signature.name
            val virtual = signature.virtualMethod
            val constructorOwner = constructors.remove(name)
            if (name !in publicNames && constructorOwner == null || constructorOwner != null && name in publicNames ||
                name in imported || findEffectProgram(name) != null || priorEnvironment.lookup(name) != null ||
                virtual != null && signature.nominalOwner == null ||
                kernel.whnf(CoreContext.empty, kernel.infer(CoreContext.empty, signature.type)) !is LymTerm.Sort) {
                throw CoreKernelException("invalid public effect signature '$name'")
            }
            if (virtual != null && kernel.environment.lookup(nominalMemberWorker(name, virtual.kind)) != null) {
                throw CoreKernelException("public virtual member '$name' exposes its private worker")
            }
            if (signature.axioms.any { kernel.environment.lookup(it)?.trusted != true }) {
                throw CoreKernelException("invalid axiom dependency of imported effect signature '$name'")
            }
            val exceptions = signature.contract.exceptions
            for (exception in exceptions) if (exception != runtimeExceptionClass &&
                exception !in publicNames && !publicName(exception)) {
                throw CoreKernelException("public exception bound of '$name' exposes private declaration '$exception'")
            }
            val (roots, errorBound) = checkedExceptionBound(name, signature.contract.guarantees.noThrow, exceptions)
            if (roots != exceptions) throw CoreKernelException("noncanonical public exception bound of '$name'")
            fun publicField(context: CoreContext, field: NominalFieldName, type: LymTerm): NominalFieldOperand {
                if (field.owner !in publicNames && !publicName(field.owner)) {
                    throw CoreKernelException("public contract '$name' exposes private declaration '${field.owner}'")
                }
                return findNominalField(field, type, checkVisibility = false, context = context)
                    ?: throw CoreKernelException("no public field '${field.owner}.${field.spelling}' in contract '$name'")
            }
            val observationLayouts = HeapObservationLayouts({ context, field, type ->
                if (field.owner !in publicNames && !publicName(field.owner)) {
                    throw CoreKernelException("public contract '$name' exposes private declaration '${field.owner}'")
                }
                findObservedField(context, field, type, checkVisibility = false)
            }, ::observedIndexedObject, recordAccessor = { accessor ->
                findRecordAccessor(accessor)?.takeIf { it.projection in publicNames || publicName(it.projection) }
            })
            val source = CheckedEffectInterface.imported(signature, kernel, errorBound, observationLayouts)
            fun publicSelection(projection: LName) {
                if (!visibleSelector(projection)) {
                    throw CoreKernelException("public contract '$name' exposes private declaration '$projection'")
                }
            }
            val paths = source.access?.reads.orEmpty() + source.access?.modifies.orEmpty() + source.callbackPaths()
            for (path in paths) path.recordProjections.forEach(::publicSelection)
            for (claim in source.postconditions.filterIsInstance<SirHeapPost>()) {
                for (input in claim.observations) input.receiver.projections.forEach(::publicSelection)
            }
            if (ReferencePublication.check(kernel, source.access, source.arguments, ::findNominalClass) != null && virtual != null) {
                throw CoreKernelException("#noescape is unavailable on a virtual slot")
            }
            if (constructorOwner != null) {
                if (signature.nominalOwner != null || virtual != null) {
                    throw CoreKernelException("public constructor '$name' changes the class call convention")
                }
                checkNominalConstructorSignature(constructorOwner, source)
            }
            signature.nominalOwner?.let { ownerName ->
                val owner = restoredClasses[ownerName]
                    ?: throw CoreKernelException("public effect signature '$name' has unavailable nominal owner '$ownerName'")
                if (name.value.substringBeforeLast('.') != ownerName.value) {
                    throw CoreKernelException("public effect signature '$name' differs from its declared nominal owner '$ownerName'")
                }
                checkEffectMemberReceiver(owner, name, source.arguments)
            }
            val parameterTypes = source.arguments.parameterTypes
            val callbackFields = if (signature.callbackFieldAdmissions.isEmpty()) emptyList() else {
                if (!source.noThrow || virtual != null || normalCallbackParameters(source.arguments).isNotEmpty()) {
                    throw CoreKernelException("invalid callback field admissions of '$name'")
                }
                var context = source.arguments.typeParameters.fold(CoreContext.empty) { scope, binding ->
                    scope.extend(binding.nameHint, binding.type)
                }
                val scopes = parameterTypes.map { type -> context.also { context = context.extend(null, type) } }
                signature.callbackFieldAdmissions.map { path ->
                    val scope = scopes.getOrNull(path.parameter)
                        ?: throw CoreKernelException("callback field of '$name' has no actual parameter")
                    val field = publicField(scope, path.field, parameterTypes[path.parameter])
                    val shape = EffectCallbackType.shape(kernel.whnf(scope, field.type))
                    if (shape?.errorType != EffectCallbackType.publicError) {
                        throw CoreKernelException("callback field of '$name' needs a checked #nothrow type")
                    }
                    CheckedFieldCallbackAdmission(path.parameter, path.field, checkNotNull(findNominalClass(path.field.owner)))
                }
            }
            fun accessPolicyFor(parameters: List<LymTerm>, access: SirDeclaredAccess) =
                checkedAccessPolicy(kernel, parameters, access,
                    typeParameters = source.arguments.typeParameters,
                    constructorResult = source.returnType.takeIf { constructorOwner != null },
                    indexedAt = ::observedIndexedObject, recordAccessor = observationLayouts.recordAccessor,
                    receiverAddressAt = { context, type -> findNominalAddress(context, type, checkVisibility = false) },
                    resolve = { context, field, type ->
                        observationLayouts.field(context, field, type)
                            ?: throw CoreKernelException("no public location '${field.owner}.${field.spelling}' in contract '$name'")
                    })
            val accessPolicy = source.access?.takeIf { it.reads != null || it.modifies != null }?.let { accessPolicyFor(parameterTypes, it) }
            val callbackPolicies = source.callbackAccessPolicies(::accessPolicyFor)
            val fieldPostconditions = source.postconditions.filterIsInstance<SirFieldPost>().map { claim ->
                checkedFieldPostcondition(source.arguments, source.returnType, claim, ::publicField)
            }
            val heapPosts = source.postconditions.filterIsInstance<SirHeapPost>()
            if (heapPosts.isNotEmpty()) {
                val arguments = source.arguments
                val prefix = arguments.typeParameters.fold(CoreContext.empty) { context, binder ->
                    context.extend(binder.nameHint, binder.type)
                }
                val parameters = arguments.workerDomains.fold(prefix) { context, type -> context.extend(null, type) }
                val normalScope = parameters.extend("result", arguments.resultInWorkerScope(source.returnType))
                for (postcondition in heapPosts) {
                    val postScope = if (postcondition.exit == SirPostExit.RETURNED) normalScope else {
                        if (errorBound == null || virtual != null) {
                            throw CoreKernelException("invalid exception postcondition in public effect signature '$name'")
                        }
                        parameters.extend("error", LymTerm.Const(errorBound))
                    }
                    checkHeapPostcondition(kernel, postScope, prefix.size, parameterTypes.size, postcondition, observationLayouts)
                }
            }
            effectPrograms[name] = ImportedEffectCall(name, source, signature.nominalOwner, virtual,
                accessPolicy, fieldPostconditions, signature.axioms, publication, constructorOwner?.name,
                returnedClosureDepth = signature.returnedClosureDepth, callbackFieldAdmissions = callbackFields,
                virtualAccessAdmissions = signature.virtualAccessAdmissions, returnsContractedClosure = signature.returnsContractedClosure,
                forwardsValueClosure = signature.forwardsValueClosure,
                callbackPolicies = if (accessPolicy == null) emptyMap() else callbackPolicies)
            localNames.add(name)
        }
        if (constructors.isNotEmpty()) throw CoreKernelException("public interface omits a nominal constructor signature")
        for ((group, members) in surface.ruleGroups) {
            if (group !in publicNames) throw CoreKernelException("rule group '$group' outside the public interface")
            installRuleGroup(group, members, exported = true, publishedNames = publicNames)
        }
        if (publicNames.any { it !in imported && it !in effectPrograms && it !in recordAccessors && it !in ruleGroups }) {
            throw CoreKernelException("public interface omits a declaration")
        }
        if (surface.constructorParameters.isNotEmpty()) {
            for (name in publicNames) checkConstructorParameters(name, surface.constructorParameters)
            if (constructorParameters != surface.constructorParameters) throw CoreKernelException("invalid published constructor parameters")
        }
        exports.addAll(publicNames)
        for ((name, entries) in surface.tacticImplementations) {
            if (name !in publicNames || logicalSignatures[name]?.tacticReferenceParameters == null || entries.isEmpty()) {
                throw CoreKernelException("invalid implementation for source tactic '$name'")
            }
            val implementation = kernel.checkCoreImplementation(entries, imported)
            if (!implementation.implements(name) && !kernel.hasVisibleEquation(name)) {
                throw CoreKernelException("compile-time implementation does not supply source tactic '$name'")
            }
            val references = implementation.externalReferences
            val equationSupport by lazy { equationSupport(references) }
            for (reference in references) {
                if (!referenceVisible(reference) && reference !in equationSupport) rejectInvisibleReference(reference)
            }
            tacticImplementations[name] = implementation
        }
        for (call in publishedPureCalls.values) {
            val postcondition = call.postcondition ?: continue
            checkPublicReferences(call.name, checkNotNull(kernel.environment.lookup(postcondition)).type)
        }
        for ((name, owner) in surface.pureNominalOwners) {
            checkInheritedMethod(restoredClasses.getValue(owner), name.value.substringAfterLast('.'))
        }
        for (signature in surface.effects) {
            val owner = signature.nominalOwner ?: continue
            val layout = restoredClasses.getValue(owner)
            val kind = signature.virtualMethod?.kind ?: NominalMemberKind.FINAL
            val selected = resolveVirtualMethod(layout, signature.name, kind, exported = true)
            if (selected != signature.virtualMethod) throw CoreKernelException("invalid virtual slot of '${signature.name}'")
            if (selected != null) {
                val member = effectPrograms.getValue(signature.name)
                checkInheritedVirtualArguments(layout, signature.name, selected, member.sourceInterface.arguments)
                checkVirtualInterface(layout, signature.name, member.sourceInterface, member.accessPolicy, selected)
            }
        }
        for (signature in surface.effects) {
            val program = effectPrograms.getValue(signature.name) as ImportedEffectCall
            val source = program.sourceInterface
            val admissions = publicNominalAdmissions(source.arguments, source.returnType, source.universeParameters,
                source.noThrow, source.pure, source.access, source.postconditions,
                entry = signature.nominalOwner == null && program.constructorOwner == null,
                accessesVirtualSlots = program.virtualAccessAdmissions.isNotEmpty())
            if (program.virtualAccessAdmissions.isNotEmpty()) {
                val permitted = admissions.map { PublishedVirtualAccessAdmission(it.parameter, it.call.slot) }.toSet()
                if (program.accessPolicy == null || program.virtualAccessAdmissions.size != program.virtualAccessAdmissions.toSet().size ||
                    program.virtualAccessAdmissions.any { it !in permitted }) {
                    throw CoreKernelException("invalid checked virtual access admissions of '${program.name}'")
                }
            }
            if (admissions.isNotEmpty()) effectPrograms[signature.name] = program.withPublicNominalAdmissions(admissions)
        }
        for (layout in restoredClasses.values) for (field in layout.constructor.parameters) {
            checkPublicReferences(layout.name, field.type)
        }
    }

    fun queryCallable(name: LName): CallableSignature? {
        ensureOpen()
        return findPureCallBinding(name)?.signature ?: findEffectProgram(name)?.sourceInterface?.callSignature
            ?: findLogicalSignature(name)
    }

    fun queryTacticImplementation(name: LName): CheckedCoreImplementation? {
        ensureOpen()
        val implementation = findTacticImplementation(name) ?: return null
        // An entry currently being used in its own file has its ordinary equations.
        return implementation.takeUnless { it.implements(name) && kernel.hasVisibleEquation(name) }
    }

    fun queryRuleGroup(name: LName): List<LName>? {
        ensureOpen()
        return if (visibleInFile(name)) findRuleGroup(name) else null
    }

    private fun findRuleGroup(name: LName): List<LName>? =
        ruleGroups[name] ?: outer?.findRuleGroup(name) ?: importedRuleGroups[name]

    /** A group authorizes only its checked theorem constants, never their short names or private dependencies. */
    private fun visibleRuleMember(name: LName): Boolean {
        if (priorEnvironment.lookup(name)?.kind?.theorem != true) return false
        val owner = outer ?: this
        return owner.ruleGroups.any { (group, members) -> visibleInFile(group) && name in members } ||
            owner.importedRuleGroups.any { (group, members) -> visibleInFile(group) && name in members }
    }

    fun canUseEliminator(name: LName): Boolean {
        ensureOpen()
        return referenceVisible(name)
    }

    private fun findTacticImplementation(name: LName): CheckedCoreImplementation? =
        tacticImplementations[name] ?: outer?.findTacticImplementation(name) ?: importedTacticImplementations[name]

    fun queryPurePostcondition(name: LName): LName? {
        ensureOpen()
        return findPureCallBinding(name)?.postcondition
    }

    /** Discover installed defaults through the proposition and direct type arguments visible at this use. */
    fun queryDecisions(proposition: LName, authorities: Set<LName>): List<CheckedDecision> {
        ensureOpen()
        return installedDecisions().filter { decision ->
            decision.proposition == proposition && decisionVisible(decision) &&
                decision.authorities.any { it in authorities && decisionNameVisible(it) }
        }.sortedBy { it.program.value }.toList()
    }

    private fun installedDecisions(): Sequence<CheckedDecision> =
        decisions.values.asSequence() + (outer?.installedDecisions() ?: importedDecisions.values.asSequence())

    private fun findDecision(name: LName): CheckedDecision? =
        decisions[name] ?: outer?.findDecision(name) ?: importedDecisions[name]

    private fun visibleInFile(name: LName): Boolean = fileScope?.contains(name) ?: (name in importedExports)

    private fun decisionNameVisible(name: LName): Boolean = visibleInFile(name) || name in localNames

    private fun decisionVisible(decision: CheckedDecision): Boolean =
        (decisionNameVisible(decision.program) || publicName(decision.program)) &&
            decision.authorities.any(::decisionNameVisible)

    private fun findLogicalSignature(name: LName): CallableSignature? =
        logicalSignatures[name] ?: outer?.findLogicalSignature(name) ?: importedLogicalSignatures[name]

    private fun findEffectProgram(name: LName): EffectCallBinding? =
        findModuleEffectProgram(name) ?: findImportedEffectProgram(name)

    private fun findModuleEffectProgram(name: LName): EffectCallBinding? =
        effectPrograms[name] ?: outer?.findModuleEffectProgram(name)

    private fun findImportedEffectProgram(name: LName): EffectCallBinding? =
        importedEffects[name] ?: outer?.findImportedEffectProgram(name)

    fun queryEffectCall(name: LName): EffectCallSignature? {
        ensureOpen()
        return findEffectCall(name)
    }

    private fun findEffectCall(
        name: LName, forFactory: Boolean = false, superFrom: CheckedNominalClass? = null,
    ): EffectCallSignature? {
        val own = findModuleEffectProgram(name)
        val local = own as? CheckedEffectProgram
        val program = own ?: findImportedEffectProgram(name) ?: return null
        if (program.virtualMethod != null) {
            val selected = if (forFactory) null else findNominalMethod(superFrom?.parent, name.value.substringAfterLast('.'))
            if (selected?.name != name) throw CoreKernelException("virtual member '$name' needs checked receiver dispatch")
        }
        val source = program.sourceInterface
        val nominalOwner = program.nominalOwner
        val constructorOwner = program.constructorOwner
        when {
            constructorOwner != null -> {
                if (forFactory) throw CoreKernelException("nominal constructor '$name' needs a direct call")
                checkReference(constructorOwner)
            }
            nominalOwner != null && publicName(name) -> checkReference(nominalOwner)
            else -> checkReference(name)
        }
        val projection = EffectCore.publishedCode.child("owner")
        val ownerAccessor = findRecordAccessor(projection)
            ?: throw CoreKernelException("direct invocation needs the checked PublishedCode.owner projection")
        val errorBound = if (local == null) source.errorBound?.let { LymTerm.Const(it) }
            else local.sir.coreErrorType as? LymTerm.Const
        return EffectCallSignature(name, source.arguments, source.returnType, preludeText(name.value),
            LymTerm.Const(ownerAccessor.accessor, listOf(level(0))), errorBound,
            mayEscape = if (local == null) source.errorBound != null else local.mayEscape,
            nominalOwner = nominalOwner,
            workerCarrier = if (forFactory) (program as? CheckedEffectProgram)?.sir?.coreErrorType else null,
            universeParameters = source.universeParameters, contract = source.contract,
            indexedCall = (program as? CheckedEffectProgram)?.indexedCall,
            staticLeaf = !forFactory && local?.staticLeaf != null && kernel.hasVisibleEquation(name))
    }

    private fun checkEffectMemberReceiver(owner: CheckedNominalClass, name: LName, arguments: EffectArgumentTelescope) {
        checkNominalMemberReceiver(owner, name, arguments.callSignature,
            arguments.typeParameters.map { it.type } + arguments.parameterTypes)
    }

    private fun checkNominalConstructorSignature(owner: CheckedNominalClass, source: CheckedEffectInterface) {
        val name = checkNotNull(owner.opaqueConstructor)
        val generics = owner.typeParameters
        val parameters = owner.constructor.parameters
        val reference = LymTerm.Const(owner.name, owner.referenceConstructor.levels)
        val result = generics.indices.fold(reference as LymTerm) { type, index ->
            LymTerm.App(type, bound(parameters.size + generics.lastIndex - index))
        }
        val access = source.access
        if (name != owner.name.child("\$construct") || !source.noThrow || !source.terminating || source.pure ||
            access?.reads?.isEmpty() != true || access.modifies?.isEmpty() != true || access.noEscape.isNotEmpty() ||
            source.postconditions != owner.initializationPosts(source.arguments) || source.arguments.entryObservations.isNotEmpty() ||
            source.arguments.requirements.any { it.runtime != null || it.name != null } ||
            source.arguments.requirements.take(owner.invariants.size) != owner.initializationRequirements() ||
            !owner.referenceOnly && source.arguments.requirements.size != owner.invariants.size ||
            source.callSignature.contextParameters.isNotEmpty() || source.returnType != result ||
            source.universeParameters != owner.referenceConstructor.levels.map { (it as CoreLevel.Param).id } ||
            source.arguments.typeParameters.map { it.type } != generics.map { it.type } ||
            source.arguments.parameterTypes != parameters.mapIndexed { index, parameter -> parameter.type.weaken(index) } ||
            source.parameterNames.drop(generics.size) != parameters.map { it.spelling }) {
            throw CoreKernelException("public constructor '$name' changes the class constructor signature")
        }
    }

    private fun findPureCallBinding(name: LName): PureCallBinding? =
        programs[name] ?: publishedPureCalls[name] ?: outer?.findPureCallBinding(name) ?:
        importedPrograms[name] ?: importedPureCalls[name] ?: findKernelQuotientCall(name)

    private fun findKernelQuotientCall(name: LName): KernelQuotientCall? =
        if (bundledPrelude && visibleInFile(name)) KernelQuotientCall.find(kernel, name) else null

    fun queryPureNominalMember(ownerName: LName, spelling: String): PureNominalMember? {
        ensureOpen()
        val owner = findNominalClass(ownerName)
        if (owner?.referenceProtocol?.members?.any { it.spelling == spelling } == true) {
            throw CoreKernelException("reference protocol member '$ownerName.$spelling' needs checked pure receiver dispatch")
        }
        val selected = findNominalMethod(owner, spelling) ?: return null
        if (selected.phase != CallPhase.PROGRAM) return null
        checkReference(selected.name)
        return PureNominalMember(selected.name, selected.owner.typeParameters.size)
    }

    fun queryEffectNominalMember(ownerName: LName, spelling: String): EffectCallSignature? {
        ensureOpen()
        val selected = findNominalMethod(findNominalClass(ownerName), spelling) ?: return null
        if (selected.phase != CallPhase.EFFECTFUL) return null
        return findEffectCall(selected.name)
    }

    private fun checksSuperEntry(program: EffectCallBinding): Boolean {
        val slot = program.virtualMethod ?: return false
        if (program.sourceInterface.arguments.requirements.isEmpty()) return false
        val owner = checkNotNull(findNominalClass(checkNotNull(program.nominalOwner)))
        return program.sourceInterface.arguments.requiresVirtualReceiver() || checksInheritedVirtualEntry(owner, slot)
    }

    private fun superMethod(
        owner: CheckedNominalClass, context: CoreContext, receiver: LymTerm, spelling: String,
    ): NominalSuperMethod? {
        val selected = findNominalMethod(owner.parent, spelling) ?: return null
        val instance = CheckedNominalInstance.instantiate(kernel, context, owner, receiver) ?: return null
        val declaringType = instance.ancestry(kernel, context).first { it.layout === selected.owner }.type
        return when (selected.phase) {
            CallPhase.PROGRAM -> {
                checkReference(selected.name)
                NominalSuperMethod.Pure(declaringType, PureNominalMember(selected.name, selected.owner.typeParameters.size))
            }
            CallPhase.EFFECTFUL -> NominalSuperMethod.Effect(declaringType,
                checkNotNull(findEffectCall(selected.name, superFrom = owner)),
                checksSuperEntry(checkNotNull(findEffectProgram(selected.name))))
            else -> error("invalid class method phase")
        }
    }

    fun queryEffectNominalConstructor(ownerName: LName): NominalConstructorCall? {
        ensureOpen()
        val owner = findNominalClass(ownerName)?.takeIf {
            it.referenceOnly || it.indexed && !bundledPrelude || it.invariants.isNotEmpty()
        } ?: return null
        val name = checkNotNull(owner.opaqueConstructor)
        val signature = checkNotNull(findEffectCall(name))
        return NominalConstructorCall(signature, owner.constructor.parameters.map { it.spelling })
    }

    fun queryVirtualNominalMember(ownerName: LName, spelling: String): PublishedVirtualMethod? {
        ensureOpen()
        val method = findNominalMethod(findNominalClass(ownerName), spelling) ?: return null
        val virtual = findEffectProgram(method.name)?.virtualMethod ?: return null
        checkReference(method.name)
        return virtual
    }

    fun queryVirtualEffectCall(receiverType: LymTerm, spelling: String): VirtualEffectCall? {
        ensureOpen()
        return findVirtualEffectCall(receiverType, spelling)
    }

    private fun findVirtualEffectCall(receiverType: LymTerm, spelling: String): VirtualEffectCall? {
        val receiver = findRankZeroNominalInstance(receiverType) ?: return null
        val selected = findNominalMethod(receiver.layout, spelling) ?: return null
        val program = findEffectProgram(selected.name) ?: return null
        val member = program.virtualMethod ?: return null
        return virtualEffectCall(receiver, selected.name, program, member.slot)
    }

    private fun virtualEffectCall(receiver: CheckedNominalInstance, method: LName, program: EffectCallBinding, slot: LName): VirtualEffectCall {
        val signature = virtualSignature(CoreContext.empty, receiver, slot)
        val view = if (signature.checksEntryRequirements) {
            val owner = receiver.ancestry(kernel, CoreContext.empty).first { it.layout.name == program.nominalOwner }
            val source = program.sourceInterface
            val parent = if (owner === receiver) null else checkNotNull(findNominalUpcast(CoreContext.empty, receiver.type, owner.type))
            VirtualEntryView(source.contract, checkNotNull(source.virtualArgumentsAt(owner)), parent)
        } else null
        return VirtualEffectCall(method, slot, receiver.type, signature, receiver.apply(receiver.layout.addressAccessor), view)
    }

    private fun virtualSignature(scope: CoreContext, receiver: CheckedNominalInstance, slot: LName): VirtualSlotSignature {
        val declaration = checkNotNull(findEffectProgram(slot)) { "missing checked virtual slot '$slot'" }
        val owner = receiver.ancestry(kernel, scope).firstOrNull { it.layout.name == declaration.nominalOwner }
        return owner?.let(declaration.sourceInterface::virtualSignatureAt)
            ?: throw CoreKernelException("cannot apply virtual slot '$slot' at '${receiver.type}'")
    }

    /** The public schema is derived from the static view of each parameter, independently of worker use. */
    private fun publicNominalAdmissions(
        arguments: EffectArgumentTelescope, result: LymTerm, universes: List<Int>, noThrow: Boolean, pure: Boolean,
        access: SirDeclaredAccess?, postconditions: List<SirEffectPost>, entry: Boolean, accessesVirtualSlots: Boolean = false,
    ): List<CheckedNominalAdmission> {
        if (!entry || !noThrow || pure || access != null && !accessesVirtualSlots || postconditions.any { it !is SirValuePost } ||
            universes.isNotEmpty() || arguments.typeParameters.isNotEmpty() || normalCallbackParameters(arguments).isNotEmpty()) {
            return emptyList()
        }
        val admissions = buildList {
            for ((index, type) in arguments.parameterTypes.withIndex()) {
                val receiver = findRankZeroNominalInstance(type) ?: continue
                for (selection in resolveNominalVirtualSlots(receiver.layout, ::declaredVirtualMethods)) {
                    val slot = selection.slot
                    val method = selection.method
                    val call = virtualEffectCall(receiver, method, selection.program, slot)
                    if (!call.contract.guarantees.noThrow) continue
                    checkReference(method)
                    if (method != slot) checkReference(slot)
                    add(CheckedNominalAdmission(index, call))
                }
            }
        }
        if (admissions.isEmpty()) return admissions
        val parameters = arguments.parameterTypes.fold(CoreContext.empty) { context, type -> context.extend(null, type) }
        val resultSort = kernel.whnf(parameters, kernel.infer(parameters, result)) as LymTerm.Sort
        return admissions.takeIf { effectPayloadUniverse(arguments.argumentSort.max(resultSort.level)) == level(0) }.orEmpty()
    }

    private fun checkedVirtualAccess(call: VirtualEffectCall): CheckedVirtualAccessPolicy {
        val program = checkNotNull(findEffectProgram(call.slot))
        val access = program.accessPolicy?.takeIf { it.prefixes.isEmpty() }
            ?: throw CoreKernelException("virtual slot '${call.slot}' needs signed direct #reads and #modifies ranges")
        val receiver = checkNotNull(findRankZeroNominalInstance(call.receiverType))
        val owner = receiver.ancestry(kernel, CoreContext.empty).first { it.layout.name == program.nominalOwner }
        val view = if (receiver === owner) null else checkNotNull(findNominalUpcast(CoreContext.empty, receiver.type, owner.type))
        return CheckedVirtualAccessPolicy(access, owner, view)
    }

    private fun authoredNominalScope(owner: CheckedNominalClass): CoreContext =
        owner.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }

    private fun authoredNominalInstance(owner: CheckedNominalClass, scope: CoreContext): CheckedNominalInstance {
        val head = LymTerm.Const(owner.name, owner.referenceConstructor.levels)
        val type = (owner.typeParameters.lastIndex downTo 0).fold(head as LymTerm) { type, index -> LymTerm.App(type, bound(index)) }
        return checkNotNull(CheckedNominalInstance.instantiate(kernel, scope, owner, type))
    }

    private fun inheritedVirtualArguments(owner: CheckedNominalClass, slot: PublishedVirtualMethod?): EffectArgumentTelescope? {
        if (slot?.predecessor == null) return null
        val scope = authoredNominalScope(owner)
        val receiver = authoredNominalInstance(owner, scope)
        val signature = virtualSignature(scope, receiver, slot.slot)
        if (!signature.checksEntryRequirements) return signature.sourceArguments
        val predecessor = checkNotNull(findEffectProgram(slot.predecessor))
        val parent = receiver.ancestry(kernel, scope).first { it.layout.name == predecessor.nominalOwner }
        val telescope = checkNotNull(predecessor.sourceInterface.virtualArgumentsAt(parent))
        val local = scope.extend("this", receiver.type)
        val upcast = checkNotNull(findNominalUpcast(local, receiver.type.weaken(1), parent.type.weaken(1)))
        val view = upcast.apply(bound(0))
        return telescope.withRequirements(telescope.requirements.mapIndexed { index, premise ->
            val preceding = telescope.parameterTypes.lastIndex + index
            premise.copy(proposition = premise.proposition.weaken(1, under = preceding + 1)
                .instantiateArgumentsUnder(listOf(view), preceding))
        })
    }

    private fun checkInheritedVirtualArguments(
        owner: CheckedNominalClass, name: LName, slot: PublishedVirtualMethod, actual: EffectArgumentTelescope,
    ): EffectArgumentTelescope? {
        if (slot.predecessor == null || checksInheritedVirtualEntry(owner, slot)) return null
        return inheritedVirtualArguments(owner, slot)?.also { inherited ->
            if (actual.entryObservations != inherited.entryObservations || actual.requirements != inherited.requirements) {
                throw CoreKernelException("override '$name' changes the root slot's preconditions or entry observations")
            }
        }
    }

    private fun checksInheritedVirtualEntry(owner: CheckedNominalClass, slot: PublishedVirtualMethod?): Boolean {
        if (slot?.predecessor == null) return false
        val scope = authoredNominalScope(owner)
        return virtualSignature(scope, authoredNominalInstance(owner, scope), slot.slot).checksEntryRequirements
    }

    private fun checkVirtualWorkerEntry(
        sir: SirEffectFunction, owner: CheckedNominalClass?, slot: PublishedVirtualMethod?,
    ) {
        val signed = sir.virtualEntryRequirements
        val inherited = slot?.predecessor != null && checksInheritedVirtualEntry(checkNotNull(owner), slot)
        val own = slot != null && slot.predecessor == null && (sir.arguments.requiresVirtualReceiver() ||
            signed.withIndex().any { (index, premise) -> premise.proposition.usesOuterBinder(sir.parameterTypes.lastIndex + index) })
        val establishesEntry = inherited || own
        if (establishesEntry) {
            if (sir.arguments.requirements.isNotEmpty() || sir.arguments.entryObservations.isNotEmpty() || signed.any { it.runtime != null }) {
                throw CoreKernelException("worker '${sir.name}' needs to check independently of its virtual entry premises")
            }
        } else if (signed.isNotEmpty()) {
            throw CoreKernelException("worker '${sir.name}' has unsupported virtual entry premises")
        }
        if (signed.isEmpty()) return
        var context = authoredNominalScope(checkNotNull(owner))
        for (domain in sir.parameterTypes) context = context.extend(null, domain)
        for (premise in signed) {
            checkReferences(premise.proposition)
            if (premise.proposition.firstUniverseParameterOutside(sir.universeParameters) != null ||
                !kernel.isProposition(context, premise.proposition)) {
                throw CoreKernelException("signed virtual premise of '${sir.name}' must be a proposition")
            }
            context = context.extend(premise.name, premise.proposition)
        }
    }

    private data class InstalledNominalMethod(val name: LName, val owner: CheckedNominalClass, val phase: CallPhase)

    private fun findNominalMethod(receiver: CheckedNominalClass?, spelling: String): InstalledNominalMethod? {
        for (owner in generateSequence(receiver) { it.parent }) {
            val name = owner.name.child(spelling)
            if (findPureCallBinding(name)?.nominalOwner == owner.name) {
                return InstalledNominalMethod(name, owner, CallPhase.PROGRAM)
            }
            if (findEffectProgram(name)?.nominalOwner == owner.name) {
                return InstalledNominalMethod(name, owner, CallPhase.EFFECTFUL)
            }
        }
        return null
    }

    private fun checkInheritedMethod(owner: CheckedNominalClass, spelling: String) {
        val inherited = findNominalMethod(owner.parent, spelling) ?: return
        throw CoreKernelException("member '${owner.name.child(spelling)}' conflicts with inherited member '${inherited.name}'")
    }

    private fun resolveVirtualMethod(
        owner: CheckedNominalClass, name: LName, kind: NominalMemberKind, exported: Boolean,
    ): PublishedVirtualMethod? {
        val spelling = name.value.substringAfterLast('.')
        if (!kind.overrides) checkInheritedMethod(owner, spelling)
        if (!kind.virtual) return null
        if (!exported) throw CoreKernelException("virtual member '$name' needs a public slot declaration")
        if (hasNominalAncestor(owner.name, exceptionRoot, checkVisibility = false) ||
            kind.canBeOverridden && !owner.constructor.open) {
            throw CoreKernelException("virtual member '$name' needs a compatible ordinary class modality")
        }
        if (!kind.overrides) return PublishedVirtualMethod(kind, name, null)
        val inherited = findNominalMethod(owner.parent, spelling)
        val parent = inherited?.let { findEffectProgram(it.name)?.virtualMethod }
        if (inherited == null || parent == null || !parent.kind.canBeOverridden) {
            throw CoreKernelException("override '$name' needs an inherited open virtual slot")
        }
        if (!publicName(inherited.name)) throw CoreKernelException("override '$name' needs a public inherited slot")
        return PublishedVirtualMethod(kind, parent.slot, inherited.name)
    }

    private fun checkVirtualInterface(
        owner: CheckedNominalClass, name: LName, source: CheckedEffectInterface, access: CheckedAccessPolicy?, slot: PublishedVirtualMethod,
    ) {
        val authored = authoredNominalScope(owner)
        val receiver = authoredNominalInstance(owner, authored)
        val signature = source.virtualSignatureAt(receiver)
        if (!source.noThrow || signature == null || source.postconditions.any { it !is SirValuePost }) {
            throw CoreKernelException("virtual member '$name' needs #nothrow and receiver-independent arguments, result and preconditions")
        }
        val predecessor = slot.predecessor?.let { checkNotNull(findEffectProgram(it)) } ?: return
        val inherited = predecessor.sourceInterface
        if (inherited.terminating && !source.terminating) {
            throw CoreKernelException("override '$name' must preserve the declared termination guarantee of '${slot.predecessor}'")
        }
        val canonical = virtualSignature(authored, receiver, slot.slot)
        fun reject(): Nothing = throw CoreKernelException("override '$name' differs from the checked signature of '${slot.predecessor}'")
        if (canonical.checksEntryRequirements && (source.arguments.entryObservations.isNotEmpty() ||
                source.arguments.requirements.any { it.runtime != null })) reject()
        if (canonical.arguments.parameterTypes.size != signature.arguments.parameterTypes.size || inherited.pure && !source.pure) reject()
        var scope = authored
        for ((parent, child) in canonical.arguments.parameterTypes.zip(signature.arguments.parameterTypes)) {
            if (!kernel.isTypeDefEq(scope, parent, child)) reject()
            scope = scope.extend(null, child)
        }
        if (!kernel.isTypeDefEq(scope, canonical.returnType, signature.returnType)) reject()
        val inheritedReceiver = receiver.ancestry(kernel, authored).firstOrNull { it.layout.name == predecessor.nominalOwner } ?: reject()
        checkVirtualContractRefinement(kernel, name, source, access, inherited, predecessor.accessPolicy, inheritedReceiver,
            compareRequirements = canonical.checksEntryRequirements) { context, child, parent ->
            findNominalUpcast(context, child, parent) ?: reject()
        }
    }

    fun queryRecordAccessor(projection: LName): RecordFieldBinding? =
        queryRecordBinding(projection)?.takeIf { it.projection == projection }

    /** Checked association in either direction. Visibility remains attached to the source projection. */
    fun queryRecordBinding(name: LName): RecordFieldBinding? {
        ensureOpen()
        return findRecordAccessor(name)
    }

    fun queryRuntimeDecisionProjection(scope: CoreContext, accessor: LName, receiver: LymTerm): RuntimeDecisionProjection? {
        ensureOpen()
        return kernel.runtimeDecisionProjection(scope, accessor, receiver, ::findRecordAccessor)
    }

    private fun findRecordAccessor(name: LName): RecordFieldBinding? =
        recordAccessors[name] ?: outer?.findRecordAccessor(name) ?: importedAccessors[name]

    fun queryNominalClass(name: LName): CheckedNominalClass? {
        ensureOpen()
        val layout = findNominalClass(name) ?: return null
        checkReference(name)
        return layout
    }

    fun knowsNominalClass(name: LName): Boolean {
        ensureOpen()
        return findNominalClass(name) != null
    }

    fun queryNominalParent(context: CoreContext, type: LymTerm): NominalParentShape? {
        ensureOpen()
        val instance = findNominalInstance(type, context = context) ?: return null
        val constructor = instance.layout.constructor
        return NominalParentShape(constructor.open, constructor.parameters.map { it.copy(type = instance.specialize(it.type)) },
            instance.layout.referenceProtocol != null)
    }

    fun queryExceptionClass(name: LName): ExceptionAncestry? {
        val layout = queryNominalClass(name) ?: return null
        for (ancestor in generateSequence(layout) { it.parent }) {
            when (ancestor.name) {
                runtimeExceptionClass -> return ExceptionAncestry.RUNTIME_EXCEPTION
                exceptionRoot -> return ExceptionAncestry.EXCEPTION
            }
        }
        return null
    }

    private fun hasNominalAncestor(name: LName, ancestor: LName, checkVisibility: Boolean = true): Boolean {
        val layout = findNominalClass(name) ?: return false
        if (checkVisibility) checkReference(name)
        return generateSequence(layout) { it.parent }.any { it.name == ancestor }
    }

    fun queryExceptionView(sourceType: LymTerm, targetType: LymTerm): NominalExceptionView? {
        ensureOpen()
        return findExceptionView(sourceType, targetType)
    }

    fun queryExceptionUpcast(sourceType: LymTerm, targetType: LymTerm): NominalUpcast? {
        ensureOpen()
        return findExceptionUpcast(sourceType, targetType)
    }

    fun queryNominalUpcast(context: CoreContext, sourceType: LymTerm, targetType: LymTerm): NominalUpcast? {
        ensureOpen()
        return findNominalUpcast(context, sourceType, targetType)
    }

    private fun findExceptionUpcast(
        sourceType: LymTerm, targetType: LymTerm, signedFailureClasses: Set<LName> = emptySet(),
    ): CheckedNominalUpcast? = findNominalUpcast(CoreContext.empty, sourceType, targetType, signedFailureClasses, exception = true)

    private fun findNominalUpcast(
        context: CoreContext, sourceType: LymTerm, targetType: LymTerm,
        signedClasses: Set<LName> = emptySet(), exception: Boolean = false,
    ): CheckedNominalUpcast? {
        val sourceInstance = findNominalInstance(sourceType, checkVisibility = false, context = context) ?: return null
        val targetInstance = findNominalInstance(targetType, checkVisibility = false, context = context) ?: return null
        val source = sourceInstance.layout
        val target = targetInstance.layout
        if (source === target) return null
        if (exception && !hasNominalAncestor(target.name, exceptionRoot, checkVisibility = false)) return null
        val parents = mutableListOf<LymTerm>()
        var current = sourceInstance
        while (current.layout !== target) {
            parents += current.apply(current.layout.stable?.parentView ?: return null)
            val parent = current.layout.parent ?: return null
            current = CheckedNominalInstance.instantiate(kernel, context, parent, current.parent() ?: return null) ?: return null
        }
        if (!kernel.isTypeDefEq(context, current.type, targetInstance.type)) return null
        if (source.name !in signedClasses) checkReference(source.name)
        if (target.name !in signedClasses) checkReference(target.name)
        return CheckedNominalUpcast(sourceInstance.type, targetInstance.type, parents)
    }

    fun queryExceptionLineage(name: LName): List<LName> =
        generateSequence(queryNominalClass(name)) { it.parent }.map { it.name }.toList()

    private fun installedExceptionLineage(name: LName): List<LName> =
        generateSequence(findNominalClass(name)) { it.parent }.map { it.name }.toList()

    /** The carrier is just the common view used to transport the independently admitted roots. */
    private fun checkedExceptionBound(name: LName, noThrow: Boolean, declared: List<LName>): Pair<List<LName>, LName?> {
        if (noThrow) {
            if (declared.isNotEmpty()) throw CoreKernelException("program '$name' declares both #nothrow and #throws")
            return emptyList<LName>() to null
        }
        if (declared.all { it == runtimeExceptionClass }) return listOf(runtimeExceptionClass) to runtimeExceptionClass
        val lineages = (declared + runtimeExceptionClass).distinct().associateWith { error ->
            installedExceptionLineage(error).also { lineage ->
                if (exceptionRoot !in lineage) {
                    throw CoreKernelException("public exception bound of '$name' needs a nominal Exception class, got '$error'")
                }
            }
        }
        val roots = lineages.keys.filter { error -> lineages.getValue(error).drop(1).none(lineages::containsKey) }.sorted()
        val carrier = lineages.getValue(roots.first()).first { ancestor -> roots.all { ancestor in lineages.getValue(it) } }
        return roots to carrier
    }

    private fun findExceptionView(sourceType: LymTerm, targetType: LymTerm): CheckedNominalView? {
        val source = findRankZeroNominalInstance(sourceType) ?: return null
        val target = findRankZeroNominalInstance(targetType) ?: return null
        if (source.layout.stable == null || target.layout.stable == null ||
            !hasNominalAncestor(source.layout.name, exceptionRoot) ||
            generateSequence(target.layout.parent) { it.parent }.none { it === source.layout }) return null
        val reference = kernel.environment.lookupInductive(EffectCore.reference)?.constructors?.singleOrNull()
            ?: return null
        return CheckedNominalView(source, target, LymTerm.Const(reference.name, listOf(level(0), level(0))))
    }

    private fun findNominalClass(name: LName): CheckedNominalClass? =
        nominalClasses[name] ?: outer?.findNominalClass(name) ?: importedClasses[name]

    private fun registerNominalLayout(layout: CheckedNominalClass) {
        nominalClasses[layout.name] = layout
        nominalProjections.indexNominalProjections(layout)
    }

    /** Restore only an authenticated layout, without importing the issuer's worker signatures. */
    internal fun workerLayout(specification: PublishedNominalClass): Unit = submit {
        for (type in specification.declaredTypes) checkReferences(type)
        val parent = specification.parent?.let(::findNominalClass)
        for (observation in specification.observations) for (snapshot in observation.snapshots) {
            snapshot.projections.forEach(::checkReference)
        }
        val layout = restoreNominalClass(specification, parent, kernel, { admitTheorem(it) }, declaresVirtualSlots = false,
            snapshots = NominalSnapshotLayouts(kernel, ::findNominalClass, ::findRecordAccessor))
        registerNominalLayout(layout)
        recordName(layout.name, exported = true)
        equations.addAll(layout.layoutEquations)
    }

    private fun MutableMap<LName, CheckedNominalClass>.indexNominalProjections(layout: CheckedNominalClass) {
        val stable = layout.stable ?: return
        for (field in stable.fields) if (!field.privateToOwner) put(field.getter.name, layout)
        stable.parentView?.let { put(it.name, layout) }
    }

    private fun findNominalProjection(name: LName): CheckedNominalClass? =
        nominalProjections[name] ?: outer?.findNominalProjection(name) ?: importedNominalProjections[name]

    private fun nominalParentChain(term: LymTerm, compilerReferences: Set<LName>): CheckedParentViewChain? {
        var receiver = term
        var source: CheckedNominalClass? = null
        var target: CheckedNominalClass? = null
        while (receiver is LymTerm.App) {
            val (view, arguments) = receiver.function.constantApplication() ?: break
            if (view.name in compilerReferences) break
            val owner = findNominalProjection(view.name) ?: break
            if (owner.stable?.parentView?.name != view.name || arguments.size != owner.typeParameters.size) break
            val parent = checkNotNull(owner.parent)
            if (source != null && parent !== source) return null
            if (target == null) target = parent
            source = owner
            receiver = receiver.argument
        }
        return source?.let { CheckedParentViewChain(it.name, checkNotNull(target).name, receiver) }
    }

    fun queryObservation(scope: CoreContext, receiverType: LymTerm, spelling: String): NominalObservationOperand? {
        ensureOpen()
        return findObservation(scope, receiverType, spelling)
    }

    private fun findObservation(
        scope: CoreContext, receiverType: LymTerm, spelling: String, memberOwner: CheckedNominalClass? = null,
    ): NominalObservationOperand? {
        val owner = nominalTypeHead(receiverType)?.name ?: return null
        val layout = findNominalClass(owner) ?: return null
        val observation = layout.observations.singleOrNull { it.spelling == spelling } ?: return null
        checkReference(owner)
        if (observation.privateToOwner && memberOwner !== layout) {
            throw CoreKernelException("logical property '$owner.$spelling' is private to '$owner'")
        }
        val instance = CheckedNominalInstance.instantiate(kernel, scope, layout, receiverType) ?: return null
        val inputs = observation.inputs.map { index ->
            val parameter = layout.constructor.parameters[index]
            val field = layout.observationName(index)
            val getter = if (parameter.storage == NominalStorage.STABLE) {
                val stable = checkNotNull(layout.stable).fields.single { it.spelling == parameter.spelling }
                instance.apply(stable.getter)
            } else null
            val type = instance.specialize(parameter.type)
            NominalObservationInput(field, type, getter, if (getter == null) nominalArrayIndexType(kernel, scope, type) else null)
        }
        val snapshots = observation.snapshots.map { selection ->
            val inner = scope.extend("entryField", inputs[selection.index].type)
            val layout = NominalSnapshotLayouts(kernel, ::findNominalClass, ::findRecordAccessor)
            NominalSnapshotOperand(selection, layout.image(inner, bound(0), selection))
        }
        val body = observation.body.instantiateLevels(instance.levels)
            .instantiateArgumentsUnder(instance.arguments, inputs.size + snapshots.size)
        return NominalObservationOperand(inputs, body, snapshots)
    }

    /** Specialize the checked getter at the receiver type already reduced by source lookup. */
    fun queryStableField(scope: CoreContext, receiverType: LymTerm, spelling: String): NominalStableFieldOperand? {
        ensureOpen()
        return findStableField(scope, receiverType, spelling)
    }

    private fun findStableField(
        scope: CoreContext, receiverType: LymTerm, spelling: String, memberOwner: CheckedNominalClass? = null,
    ): NominalStableFieldOperand? {
        val owner = nominalTypeHead(receiverType)?.name ?: return null
        val layout = findNominalClass(owner) ?: return null
        val fields = layout.stable?.fields ?: return null
        val slot = fields.indexOfFirst { it.spelling == spelling }
        if (slot < 0) return null
        val field = fields[slot]
        checkReference(owner)
        if (field.privateToOwner && memberOwner !== layout) {
            throw CoreKernelException("field '$owner.$spelling' is private to '$owner'")
        }
        val instance = CheckedNominalInstance.instantiate(kernel, scope, layout, receiverType) ?: return null
        return NominalStableFieldOperand(NominalFieldName(owner, spelling), instance.apply(field.getter), instance.specialize(field.type), slot)
    }

    fun queryGuardProjection(context: CoreContext, field: NominalFieldName, receiverType: LymTerm): NominalFieldOperand? {
        ensureOpen()
        return findGuardProjection(context, field, receiverType)
    }

    private fun findGuardProjection(context: CoreContext, field: NominalFieldName, type: LymTerm): NominalFieldOperand? {
        val instance = findNominalInstance(type, true, context) ?: return null
        if (field !in instance.layout.guardSlots) return null
        return projectedField(instance, field, null)
    }

    fun queryNominalField(context: CoreContext, field: NominalFieldName, receiverType: LymTerm): NominalFieldOperand? {
        ensureOpen()
        return findNominalField(field, receiverType, context = context)
    }

    fun queryNominalAllocation(context: CoreContext, type: LymTerm): NominalAllocationOperand? {
        ensureOpen()
        return findNominalAllocation(type, context = context)
    }

    fun queryRuntimeFailure(owner: LName): RuntimeFailureOperand? {
        ensureOpen()
        val allocation = findRuntimeFailure(owner) ?: return null
        return RuntimeFailureOperand(allocation, installedExceptionLineage(owner)) { target ->
            findExceptionUpcast(allocation.nominalType, target, setOf(owner))
        }
    }

    private fun findRuntimeFailure(owner: LName): NominalAllocationOperand? {
        if (!hasNominalAncestor(owner, exceptionRoot, checkVisibility = false)) return null
        return findNominalAllocation(LymTerm.Const(owner), checkVisibility = false)
    }

    fun queryNominalArraySlot(context: CoreContext, field: NominalFieldName?, receiverType: LymTerm): NominalArraySlotOperand? {
        ensureOpen()
        return findNominalArraySlot(context, field, receiverType)
    }

    private fun findNominalArraySlot(
        context: CoreContext, field: NominalFieldName?, receiverType: LymTerm, memberOwner: CheckedNominalClass? = null,
    ): NominalArraySlotOperand? {
        val instance = findNominalInstance(receiverType, context = context) ?: return null
        if (field == null) return instance.takeIf { it.layout.indexed }?.let { indexedObjectSlot(kernel, context, it) }
        val member = nominalField(instance, field, memberOwner) ?: return null
        return nominalArraySlot(kernel, context, instance, member)
    }

    fun queryIndexedObject(context: CoreContext, receiverType: LymTerm): IndexedObjectOperand? {
        ensureOpen()
        return findIndexedObject(context, receiverType)
    }

    fun queryReferenceIdentity(context: CoreContext, left: LymTerm, right: LymTerm): ReferenceIdentity? {
        ensureOpen()
        return findReferenceIdentity(context, left, right)
    }

    private fun findReferenceIdentity(context: CoreContext, left: LymTerm, right: LymTerm): ReferenceIdentity? {
        val first = findNominalInstance(left, context = context) ?: return null
        val second = findNominalInstance(right, context = context) ?: return null
        if (!first.layout.sharesIdentityDomain(second.layout)) return null
        return ReferenceIdentity(first.apply(first.layout.addressAccessor), second.apply(second.layout.addressAccessor))
    }

    private fun nominalAddressApplication(value: LymTerm): Pair<CheckedNominalClass, List<LymTerm>>? {
        val (head, arguments) = value.constantApplication() ?: return null
        if (arguments.isEmpty()) return null
        val owner = LName(head.name.value.substringBeforeLast('.').substringBeforeLast('.'))
        val layout = findNominalClass(owner) ?: return null
        if (layout.addressAccessor.name != head.name || arguments.size != layout.typeParameters.size + 1) return null
        return layout to arguments
    }

    private fun nominalReferenceUse(term: LymTerm, slots: Boolean): CheckedNominalReferenceUse? {
        val identity = referenceIdentityOperands(term)
        if (identity != null) {
            val (first, leftOperands) = nominalAddressApplication(identity.first) ?: return null
            val (second, rightOperands) = nominalAddressApplication(identity.second) ?: return null
            if (!first.sharesIdentityDomain(second)) return null
            return CheckedNominalReferenceUse(listOf(first.name, second.name), leftOperands + rightOperands)
        }
        if (!slots) return null
        val (head, arguments) = term.constantApplication() ?: return null
        if (head.name != NominalFieldOperand.slotConstructor || head.levels.size != 1 || arguments.size != 6) return null
        val address = arguments[3] as? LymTerm.App ?: return null
        val (layout, inputs) = nominalAddressApplication(address) ?: return null
        val accessor = checkNotNull(address.constantApplication()).first
        val field = layout.fields.singleOrNull { !it.privateToOwner && it.key == arguments[2] } ?: return null
        val levels = layout.referenceConstructor.levels.map { (it as CoreLevel.Param).id }.zip(accessor.levels).toMap()
        val type = field.type.instantiateLevels(levels).instantiateArguments(inputs.dropLast(1))
        val member = NominalFieldOperand(NominalFieldName(layout.name, field.spelling), type, address.function, field.key)
        if (member.logicalSlot(address.argument, head.levels.single()) != term) return null
        return CheckedNominalReferenceUse(listOf(head.name, layout.name), inputs + type)
    }

    private fun findIndexedObject(context: CoreContext, receiverType: LymTerm): IndexedObjectOperand? =
        indexedLayout(context, receiverType)?.let { instance ->
            checkReference(instance.layout.name)
            indexedObject(context, instance)
        }

    private fun indexedLayout(context: CoreContext, receiverType: LymTerm): CheckedNominalInstance? =
        findNominalInstance(receiverType, checkVisibility = false, context = context)?.takeIf { it.layout.indexed }

    /** The operand of an imported logical property is resolved through its
     * checked layout. Source lookup and executable array operations retain
     * their own visibility checks. */
    private fun observedIndexedObject(context: CoreContext, receiverType: LymTerm): IndexedObjectOperand? =
        indexedLayout(context, receiverType)?.let { indexedObject(context, it) }

    private fun findNominalAddress(context: CoreContext, receiverType: LymTerm, checkVisibility: Boolean): LymTerm? =
        findNominalInstance(receiverType, checkVisibility, context)?.let { it.apply(it.layout.addressAccessor) }

    private fun authoredParameter(arguments: EffectArgumentTelescope, position: Int): Pair<CoreContext, LymTerm> {
        val parameter = arguments.parameterTypes.getOrNull(position)
            ?: throw CoreKernelException("effect signature has no value parameter at position $position")
        val types = arguments.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
        val scope = arguments.parameterTypes.take(position).fold(types) { prefix, type -> prefix.extend(null, type) }
        return scope to parameter
    }

    private fun findNominalInstance(
        type: LymTerm, checkVisibility: Boolean = true, context: CoreContext = CoreContext.empty,
    ): CheckedNominalInstance? {
        if (type.maxLooseBVarIndex >= context.size) return null
        val applied = kernel.whnf(context, type)
        val owner = nominalTypeHead(applied)?.name ?: return null
        val layout = findNominalClass(owner) ?: return null
        if (checkVisibility) checkReference(owner)
        return CheckedNominalInstance.instantiate(kernel, context, layout, applied)
    }

    private fun findRankZeroNominalInstance(
        type: LymTerm, checkVisibility: Boolean = true, context: CoreContext = CoreContext.empty,
    ): CheckedNominalInstance? {
        if (type.maxUniverseParameterId >= 0) return null
        return findNominalInstance(type, checkVisibility, context)?.takeIf { it.storageUniverse == level(0) }
    }

    private fun findNominalAllocation(
        type: LymTerm, checkVisibility: Boolean = true, context: CoreContext = CoreContext.empty,
    ): NominalAllocationOperand? {
        val instance = findNominalInstance(type, checkVisibility, context) ?: return null
        val layout = instance.layout
        if (layout.referenceOnly || layout.referenceProtocol != null || layout.hasVirtualSlots &&
            (instance.storageUniverse != level(0) || type.maxLooseBVarIndex >= 0 || type.maxUniverseParameterId >= 0)) return null
        val slots = nominalAllocationSlots(context, instance)
        val address = findRecordAccessor(EffectCore.reference.child("id"))
            ?: throw CoreKernelException("nominal allocation needs the checked Prelude reference address")
        val parameters = layout.constructor.parameters.map { it.copy(type = instance.specialize(it.type)) }
        val inheritedBody = layout.bodyInitializer
        val body = when {
            inheritedBody != null -> instance.apply(inheritedBody)
            layout.storedFields.isEmpty() && !layout.indexed -> layout.bodyConstructor
            else -> instance.apply(layout.bodyConstructor)
        }
        val bodyInputs = if (inheritedBody == null) layout.mutableArguments else parameters.indices.toList()
        return NominalAllocationOperand(instance.type, parameters,
            instance.apply(layout.descriptor), body, instance.apply(layout.referenceConstructor),
            LymTerm.Const(address.accessor, listOf(level(0), level(0))),
            layout.stable?.initializer?.let(instance::apply), bodyInputs,
            layout.virtualAllocationDescriptor?.let(instance::apply), slots, descriptorAt = instance::descriptorAt,
            separatedLayoutAt = if (slots.isEmpty()) instance::separatedFieldLayoutAt else null,
            storageUniverse = instance.storageUniverse)
    }

    private fun declaredVirtualMethods(owner: CheckedNominalClass): List<Map.Entry<LName, EffectCallBinding>> {
        val programs = if (nominalClasses[owner.name] === owner) effectPrograms
            else if (outer != null) return outer.declaredVirtualMethods(owner)
            else importedEffects
        return programs.entries.filter { (_, program) -> program.nominalOwner == owner.name && program.virtualMethod != null }
    }

    private fun nominalAllocationSlots(context: CoreContext, instance: CheckedNominalInstance): List<NominalVirtualSlot> {
        val layout = instance.layout
        if (!layout.hasVirtualSlots) return emptyList()
        val selected = resolveNominalVirtualSlots(layout, ::declaredVirtualMethods)
        if (selected.isEmpty()) throw CoreKernelException("class '${layout.name}' needs installed virtual slots before allocation")
        val accessor = checkNotNull(findRecordAccessor(EffectCore.publishedCode.child("owner")))
        val ownerAccessor = LymTerm.Const(accessor.accessor, listOf(level(0)))
        val ancestors = instance.ancestry(kernel, context).toList()
        return selected.map { slot ->
            val owner = ancestors.first { it.layout === slot.implementationOwner }
            val source = slot.program.sourceInterface
            val canonical = virtualSignature(context, instance, slot.slot)
            val workerArguments = if (canonical.checksEntryRequirements) source.arguments.withRequirements(emptyList()) else source.arguments
            val signature = EffectCallSignature(slot.method, workerArguments, source.returnType, preludeText(slot.method.value),
                ownerAccessor, nominalOwner = owner.layout.name, contract = source.contract, universeParameters = source.universeParameters)
                .instantiate(owner.arguments, source.universeParameters.map(owner.levels::getValue))
            val stable = owner.layout.stable
            val projections = if (stable == null) emptyList() else ancestors.takeWhile { it !== owner }.map {
                it.apply(checkNotNull(it.layout.stable?.parentMetadata))
            }
            NominalVirtualSlot(EffectBoundMethod.forAllocation(signature, slot.slot, canonical,
                owner.apply(owner.layout.referenceConstructor), stable?.type?.let(owner::apply)),
                stable != null, projections)
        }
    }

    /** Only heap proof inputs can resolve a property projection. The
     * executable correspondence checker still requires a genuine source field. */
    private fun findObservedField(
        context: CoreContext, field: NominalFieldName, type: LymTerm, memberOwner: CheckedNominalClass? = null,
        checkVisibility: Boolean = true,
    ): NominalFieldOperand? {
        val instance = findNominalInstance(type, checkVisibility, context) ?: return null
        return projectedField(instance, field, memberOwner)
    }

    private fun projectedField(
        instance: CheckedNominalInstance, field: NominalFieldName, memberOwner: CheckedNominalClass?,
    ): NominalFieldOperand? {
        val owner = instance.layout
        val projected = owner.projectionFields[field] ?: return nominalField(instance, field, memberOwner)
        if (field !in owner.publicProjectionFields && memberOwner !== owner) {
            throw CoreKernelException("unavailable logical property of '${owner.name}'")
        }
        return NominalFieldOperand(field, instance.specialize(projected.type), instance.apply(owner.addressAccessor),
            projected.key, instance.storageUniverse)
    }

    private fun findNominalField(
        field: NominalFieldName, receiverType: LymTerm, memberOwner: CheckedNominalClass? = null,
        checkVisibility: Boolean = true, context: CoreContext = CoreContext.empty,
    ): NominalFieldOperand? {
        val instance = findNominalInstance(receiverType, checkVisibility, context) ?: return null
        return nominalField(instance, field, memberOwner)
    }

    private fun nominalField(
        instance: CheckedNominalInstance, field: NominalFieldName, memberOwner: CheckedNominalClass?,
    ): NominalFieldOperand? {
        val layout = instance.layout
        if (layout.name != field.owner) return null
        val selected = layout.sourceField(field.spelling, memberOwner) ?: return null
        return NominalFieldOperand(field, instance.specialize(selected.type), instance.apply(layout.addressAccessor),
            selected.key, instance.storageUniverse)
    }

    fun queryGhostParameters(constructor: LName): Set<Int> {
        ensureOpen()
        return findGhostParameters(constructor)
    }

    private fun findGhostParameters(constructor: LName): Set<Int> =
        ghostParameters[constructor] ?: outer?.findGhostParameters(constructor) ?: importedGhosts[constructor].orEmpty()

    private fun owns(name: LName): Boolean = name in localNames || outer?.owns(name) == true

    /** Register the checked natural-number declarations assembled by the source bootstrap. */
    fun bindNaturalLiterals(): Unit = submit {
        val name = CorePrelude.NAT
        val family = kernel.environment.lookupInductive(name)
            ?: throw CoreKernelException("natural-literal bootstrap has no checked '$name' family")
        val zero = family.constructors.singleOrNull { it.name == name.child("Zero") }
        val next = family.constructors.singleOrNull { it.name == name.child("Succ") }
        if (zero == null || next == null) throw CoreKernelException("natural-literal bootstrap has incomplete constructors")
        kernel.registerNatPrimitives(family, zero, next)
    }

    /** Register the checked signed integer declarations assembled by the source bootstrap. */
    fun bindIntegerLiterals(): Unit = submit { kernel.registerIntPrimitives() }

    /** Register a checked fixed-width integer installed by the Prelude source transaction. */
    fun bindPreludeFixedWidthLiterals(kind: FixedWidthInteger): Unit = submit {
        val name = kind.preludeFamily
        if (name !in localNames) throw CoreKernelException("Prelude literal binding requires a locally checked '$name'")
        val range = preludeName("lym.core.wordSignedFits")
        if (kind.signed && range !in localNames) throw CoreKernelException("Prelude literal binding requires a locally checked '$range'")
        kernel.bindPreludeFixedWidthLiterals(kind, range)
    }

    /** Register the checked Float64 and Float64Bits layouts from this Prelude transaction. */
    fun bindPreludeFloat64Literals(nanPredicate: LName): Unit = submit {
        for (name in listOf(CorePrelude.FLOAT64, CorePrelude.FLOAT64_BITS, nanPredicate)) {
            if (name !in localNames) throw CoreKernelException("Prelude literal binding requires a locally checked '$name'")
        }
        kernel.bindPreludeFloat64Literals(nanPredicate)
    }

    /** Register the checked String, Char and List declarations from this Prelude transaction. */
    fun bindPreludeTextLiterals(): Unit = submit {
        for (name in listOf(LName("lym.core.String"), LName("lym.core.Char"), LName("lym.core.List"))) {
            if (name !in localNames) throw CoreKernelException("Prelude literal binding requires a locally checked '$name'")
        }
        kernel.bindPreludeTextLiterals()
    }

    /** Bind an intrinsic to the exact program that this source bootstrap transaction checked. */
    fun bindPreludeIntrinsic(operation: IntrinsicOperation, name: LName): Unit = submit {
        val definition = programs[name]?.definition
            ?: throw CoreKernelException("Prelude binding '$name' has no checked program in this transaction")
        kernel.bindPreludeIntrinsic(operation, definition)
    }

    private fun ensureOpen() {
        check(Thread.currentThread() === owner && open && !checking) { "inactive logic transaction" }
    }

    private inline fun <T> submit(action: () -> T): T {
        ensureOpen()
        checking = true
        var succeeded = false
        try {
            checkpoint()
            val result = action()
            succeeded = true
            return result
        } finally {
            checking = false
            if (!succeeded) open = false
        }
    }

    private fun checkReferences(
        type: LymTerm, value: LymTerm? = null, compilerReferences: Set<LName> = emptySet(),
        runtimeGuardEliminations: Map<LymTerm, CheckedRuntimeGuardReferences> = emptyMap(),
        checkedCallPacketTypes: Set<LymTerm> = emptySet(),
        inheritedBinders: Set<LymTerm> = emptySet(), staticCallApplications: Map<LymTerm, List<LymTerm>> = emptyMap(),
    ) {
        val references = termDependencies(type, value)
        for (reference in references) {
            val owner = linkedEntryOwner(reference) ?: continue
            if (kernel.environment.lookup(reference) == null) {
                if (findEffectProgram(owner) == null || !referenceVisible(owner)) rejectInvisibleReference(owner)
                val entry = linkedEntryDefinition(owner, reference, kernel)
                    ?: throw CoreKernelException("no checked linked entry for '$owner'")
                deploymentSupport.addAll(entry.checkIn(kernel))
                recordName(reference, false)
                // Only an actual checked request is an equation in a selected public logical view.
                (if (entry.exposesRequest) equations else opaque).add(reference)
            }
        }
        val equations by lazy { equationSupport(references) }
        checkScopedReferences(type, value, publicOnly = false, runtimeGuardEliminations, checkedCallPacketTypes,
            compilerReferences, inheritedBinders, references, staticCallApplications) { name ->
            if (name !in compilerReferences) {
                if (findEffectProgram(name) != null || isVirtualWorker(name)) {
                    throw CoreKernelException("effectful declaration '$name' needs a checked computation call")
                }
                if (!referenceVisible(name) && name !in equations) rejectInvisibleReference(name)
            }
        }
    }

    /** Inferred Core arguments can retain implementation names from an accessible equation. */
    private fun equationSupport(references: Set<LName>): Set<LName> = buildSet {
        val pending = ArrayDeque(references.filter(::referenceVisible))
        val seen = hashSetOf<LName>()
        while (pending.isNotEmpty()) {
            val name = pending.removeLast()
            if (!seen.add(name) || !kernel.hasVisibleEquation(name)) continue
            val declaration = checkNotNull(kernel.environment.lookup(name))
            for (dependency in termDependencies(checkNotNull(declaration.value), null)) {
                when (kernel.environment.lookup(dependency)?.kind) {
                    LDeclarationKind.CHECKED_DEFINITION, LDeclarationKind.IMPORTED_DEFINITION,
                    LDeclarationKind.KERNEL_DECLARATION -> {
                        if (add(dependency)) pending.addLast(dependency)
                    }
                    else -> Unit
                }
            }
        }
    }

    private fun isVirtualWorker(name: LName): Boolean = name in virtualWorkerNames || outer?.isVirtualWorker(name) == true

    private fun checkScopedReferences(
        type: LymTerm, value: LymTerm?, publicOnly: Boolean,
        runtimeGuardEliminations: Map<LymTerm, CheckedRuntimeGuardReferences> = emptyMap(),
        checkedCallPacketTypes: Set<LymTerm> = emptySet(),
        compilerReferences: Set<LName> = emptySet(),
        inheritedBinders: Set<LymTerm> = emptySet(),
        references: Set<LName> = termDependencies(type, value),
        staticCallApplications: Map<LymTerm, List<LymTerm>> = emptyMap(),
        check: (LName) -> Unit,
    ) {
        val available = mutableMapOf<LName, CheckedDecision>()
        val eliminators = mutableMapOf<LName, CoreRecursor>()
        var parentViews = false
        for (name in references) {
            val decision = findDecision(name)
            if (decision != null && decisionVisible(decision) && (!publicOnly || publicName(decision.program))) {
                available[decision.program] = decision
            }
            if (!parentViews && name !in compilerReferences && findNominalProjection(name)?.stable?.parentView?.name == name) {
                parentViews = true
            }
            if (!publicOnly) kernel.environment.lookupRecursorByName(name)?.let { eliminators[it.recursorName] = it }
        }
        val slots = NominalFieldOperand.slotConstructor in references
        val identity: ((LymTerm) -> CheckedNominalReferenceUse?)? = if (ReferenceIdentity.comparison in references || slots)
            { term -> nominalReferenceUse(term, slots) } else null
        if (available.isEmpty() && runtimeGuardEliminations.isEmpty() && checkedCallPacketTypes.isEmpty() &&
            inheritedBinders.isEmpty() && !parentViews && eliminators.isEmpty() && identity == null && staticCallApplications.isEmpty()
        ) {
            references.forEach(check)
        } else {
            checkScopedCoreReferences(kernel, type, value, available, ::decisionNameVisible, runtimeGuardEliminations,
                checkedCallPacketTypes, if (parentViews) { term -> nominalParentChain(term, compilerReferences) } else null,
                eliminators, inheritedBinders, identity, staticCallApplications, check)
        }
    }

    private fun checkReference(name: LName) {
        if (!referenceVisible(name)) rejectInvisibleReference(name)
    }

    private fun rejectInvisibleReference(name: LName): Nothing =
        throw CoreKernelException("declaration '$name' is not visible in this scope")

    private fun referenceVisible(name: LName): Boolean {
        if (priorEnvironment.lookup(name) != null) {
            val source = sourceNameOfReference(name)
            if (!visibleInFile(source)) {
                val owner = findPureCallBinding(source)?.nominalOwner ?: findEffectProgram(source)?.nominalOwner
                val visibleMember = owner != null && visibleInFile(owner) && publicName(name)
                val visibleLayout = nominalLayoutTheoremOwner(name)?.let(::visibleInFile) == true
                if (!visibleMember && !visibleLayout && !visibleEliminator(name) && !visibleRuleMember(name)) return false
            }
            // A provisional local name can be shared before its container has
            // been checked. Never confer more access than that container's recursor.
            val recursor = priorEnvironment.lookupRecursorByName(name)
            if (recursor != null && recursor.traversalRecursors.isNotEmpty() && !publicName(name) &&
                recursor.traversalRecursors.any { !publicName(it) && !referenceVisible(it) }) return false
        }
        return outer?.referenceVisible(name) != false
    }

    /** A generated elimination may use the published recursor of a visible inductive family. */
    private fun visibleEliminator(name: LName): Boolean {
        if (name !in importedExports && outer?.exports?.contains(name) != true) return false
        val family = priorEnvironment.lookupRecursorByName(name)?.inductiveName ?: return false
        return visibleInFile(family)
    }

    private fun sourceNameOfReference(name: LName): LName =
        linkedEntryOwner(name) ?: findRecordAccessor(name)?.projection
            ?: findNominalProjection(name)?.takeUnless { it.stable?.parentView?.name == name }?.name
            ?: name.purePostconditionOwner()?.takeIf { findPureCallBinding(it)?.postcondition == name }
            ?: name

    private fun publicName(name: LName): Boolean {
        val source = sourceNameOfReference(name)
        return source in exports || source in importedExports || outer?.publicName(source) == true
    }

    private fun checkPublicReferences(
        name: LName, signature: LymTerm, component: String = "signature", declaringType: LName? = null,
    ) =
        checkScopedReferences(signature, null, publicOnly = true) { reference ->
            if (reference != declaringType && !publicName(reference)) {
                throw CoreKernelException("public $component '$name' exposes private declaration '$reference'")
            }
            if (findEffectProgram(reference) != null) {
                throw CoreKernelException("public $component '$name' refers to the internal worker of '$reference'")
            }
        }

    private fun checkPublicEffectInterface(name: LName, source: CheckedEffectInterface) {
        checkPublicReferences(name, source.type)
        val access = source.access
        fun publicObservation(field: NominalFieldName) =
            publicName(field.owner) && findNominalClass(field.owner)?.publicProjectionFields?.contains(field) == true
        val paths = access?.reads.orEmpty() + access?.modifies.orEmpty() + source.callbackPaths()
        for (path in paths) for (member in path.recordProjections) {
            checkPublicReferences(name, LymTerm.Const(member), component = "contract")
        }
        val fields = paths.flatMap { it.fields }.filterNot(::publicObservation).toMutableSet()
        for (claim in source.postconditions) when (claim) {
            is SirValuePost -> checkPublicReferences(name, claim.proposition, component = "contract")
            is SirFieldPost -> fields.add(claim.field.field)
            is SirHeapPost -> {
                checkPublicReferences(name, claim.proposition, component = "contract")
                for (observation in claim.observations) {
                    for (member in observation.receiver.projections) {
                        checkPublicReferences(name, LymTerm.Const(member), component = "contract")
                    }
                    val field = (observation.projection as? SirHeapProjection.Field)?.field ?: continue
                    if (!publicObservation(field)) fields.add(field)
                }
            }
        }
        for (field in fields.distinct()) {
            if (!publicName(field.owner)) {
                throw CoreKernelException("public contract '$name' exposes private declaration '${field.owner}'")
            }
            val layout = checkNotNull(findNominalClass(field.owner))
            checkNotNull(layout.sourceField(field.spelling))
        }
    }

    private fun recordName(name: LName, exported: Boolean) {
        if (findRuleGroup(name) != null) throw CoreKernelException("declaration '$name' conflicts with a rule group")
        if (findEffectProgram(name)?.virtualMethod != null && kernel.environment.lookup(name) != null) {
            throw CoreKernelException("declaration '$name' conflicts with an installed virtual member")
        }
        localNames.add(name)
        if (exported) exports.add(name)
    }

    fun define(
        declaration: UncheckedDeclaration,
        exported: Boolean = true,
        exportEquation: Boolean = false,
        typeAlias: Boolean = false,
        signature: CallableSignature? = null,
    ): Unit = submit {
        installDefinition(declaration, exported, exportEquation, typeAlias)
        if (signature != null) {
            checkLogicalSignature(declaration, signature)
            if (exported && signature.tacticReferenceParameters != null) {
                if (exportEquation) {
                    checkPublicReferences(declaration.name, checkNotNull(declaration.value), component = "tactic equation")
                } else {
                    tacticImplementations[declaration.name] = kernel.sourceCoreImplementation(declaration.name) {
                        it in localNames || it in outer?.localNames.orEmpty()
                    }
                }
            }
            logicalSignatures[declaration.name] = signature
        }
    }

    private fun checkLogicalSignature(declaration: UncheckedDeclaration, signature: CallableSignature) {
        val name = declaration.name
        if (signature.phase != CallPhase.LOGIC_ONLY || declaration.trusted || declaration.value == null) {
            throw CoreKernelException("logical callable '$name' requires a checked compile-time body")
        }
        kernel.checkCallableTelescope(name, declaration.type, signature)
    }

    private data class CheckedDefinitionReferences(
        val compilerNames: Set<LName>,
        val runtimeGuardEliminations: Map<LymTerm, CheckedRuntimeGuardReferences>,
        val inheritedBinders: Set<LymTerm> = emptySet(),
        val staticCallApplications: Map<LymTerm, List<LymTerm>> = emptyMap(),
    )

    private fun installDefinition(
        declaration: UncheckedDeclaration,
        exported: Boolean,
        exportEquation: Boolean,
        typeAlias: Boolean = false,
        checkedCompilerReferences: Set<LName> = emptySet(),
        checkedCallPacketTypes: Set<LymTerm> = emptySet(),
        checkGeneratedReferences: (() -> CheckedDefinitionReferences)? = null,
    ) {
        if (checkGeneratedReferences == null) {
            checkReferences(declaration.type, declaration.value, checkedCompilerReferences, checkedCallPacketTypes = checkedCallPacketTypes)
        }
        if (declaration.trusted && declaration.name !in explicitAxioms) {
            throw CoreKernelException("undeclared trust for axiom '${declaration.name}'")
        }
        if (exportEquation && (declaration.value == null ||
                declaration.transparency != CoreTransparency.TRANSPARENT)) {
            throw CoreKernelException("no exportable transparent equation for '${declaration.name}'")
        }
        kernel.checkDeclaration(declaration)
        if (checkGeneratedReferences != null) {
            val generated = checkGeneratedReferences()
            checkReferences(declaration.type, declaration.value, checkedCompilerReferences + generated.compilerNames,
                generated.runtimeGuardEliminations,
                checkedCallPacketTypes, generated.inheritedBinders, generated.staticCallApplications)
        }
        if (typeAlias && exported) {
            val body = declaration.value ?: throw CoreKernelException("type alias '${declaration.name}' requires a body")
            checkPublicReferences(declaration.name, body)
        }
        recordName(declaration.name, exported)
        if (declaration.value != null) (if (exportEquation) equations else opaque).add(declaration.name)
    }

    /** Ordered search metadata has no type, equation, proof term or entry in the kernel. */
    fun ruleGroup(name: LName, members: List<LName>, exported: Boolean = true): Unit = submit {
        installRuleGroup(name, members, exported)
    }

    private fun installRuleGroup(
        name: LName, members: List<LName>, exported: Boolean, publishedNames: Set<LName>? = null,
    ) {
        if (kernel.environment.lookup(name) != null || findEffectProgram(name) != null || name in localNames ||
            name in outer?.localNames.orEmpty()) throw CoreKernelException("duplicate declaration '$name'")
        val ordered = java.util.List.copyOf(members)
        if (ordered.isEmpty() || ordered.toSet().size != ordered.size) {
            throw CoreKernelException("rule group '$name' requires distinct, nonempty theorem references")
        }
        for (member in ordered) {
            if (kernel.environment.lookup(member)?.kind?.theorem != true) {
                throw CoreKernelException("rule group '$name' expects a checked theorem, found '$member'")
            }
            val publishedHere = member in publishedNames.orEmpty()
            if (!publishedHere && !visibleInFile(member)) rejectInvisibleReference(member)
            if (!publishedHere && !publicName(member) &&
                (exported || fileScope?.shared(name) == true && !fileScope.shared(member))) {
                throw CoreKernelException("theorem '$member' is less visible than rule group '$name'")
            }
        }
        recordName(name, exported)
        ruleGroups[name] = ordered
    }

    fun theorem(
        declaration: UncheckedDeclaration, exported: Boolean = true, signature: CallableSignature? = null,
    ): Unit = submit {
        installTheorem(declaration, exported)
        if (signature != null) installTheoremSignature(declaration.name, declaration.type, signature)
    }

    private fun installTheoremSignature(name: LName, type: LymTerm, signature: CallableSignature) {
        if (signature.phase != CallPhase.LOGIC_ONLY || signature.contextParameters.isEmpty() ||
            signature.requirements.isNotEmpty() || signature.tacticReferenceParameters != null) {
            throw CoreKernelException("invalid theorem context signature for '$name'")
        }
        kernel.checkCallableTelescope(name, type, signature)
        logicalSignatures[name] = signature
    }

    internal fun installTheoremEvidence(
        publication: LymKernel, evidence: List<EvidenceDeclaration>, supplied: Set<LName>,
        requirePrivate: (LName) -> Unit,
    ): Unit = submit {
        val remaining = publication.environment.allDeclarations().mapNotNullTo(hashSetOf()) { declaration ->
            declaration.name.takeIf { priorEnvironment.lookup(it) == null }
        }
        fun requireSupport(owner: LName, references: Set<LName>) {
            val support = publication.theoremSupport(owner, references, kernel.environment, remaining, supplied)
            if (support.isNotEmpty()) {
                val installed = kernel.installPinnedCoreInterface(support)
                localNames.addAll(installed)
                remaining.removeAll(installed)
            }
        }
        for (item in evidence) {
            for (block in item.inductives) {
                requireSupport(block.inductives.first().name, block.externalTypes())
                // Only kernel-generated members enter this proof scope. Source accessors
                // are ordinary private definitions and must arrive as separate evidence.
                for (family in checkInductiveFamilies(block)) for (symbol in family.generatedMembers()) {
                    if (symbol != family.name) requirePrivate(symbol)
                    recordName(symbol, exported = false)
                }
            }
            val references = termDependencies(item.type, item.value)
            requireSupport(item.name, references)
            val declaration = UncheckedDeclaration(item.name, item.type, item.value, universeParameters = item.universes)
            try {
                if (item.theorem) installTheorem(declaration, exported = false)
                else installDefinition(declaration, exported = false, exportEquation = false)
            } catch (failure: CoreKernelException) {
                val opaque = references.filter { kernel.environment.lookup(it)?.kind == LDeclarationKind.IMPORTED_DEFINITION }
                if (opaque.isEmpty()) throw failure
                throw CoreKernelException("evidence for '${item.name}' references signature-only definitions " +
                    "${opaque.sorted()}: ${failure.message}", failure.missingDeclaration)
            }
            remaining.remove(item.name)
        }
    }

    private fun installTheorem(
        declaration: UncheckedDeclaration, exported: Boolean, checkedCompilerReferences: Set<LName> = emptySet(),
    ) {
        if (declaration.trusted) throw CoreKernelException("theorem '${declaration.name}' requires a checked proof")
        val proof = if (prelude == PreludeOrigin.PUBLICATION) null else declaration.value
        checkReferences(declaration.type, proof, checkedCompilerReferences)
        admitTheorem(declaration)
        if (proof != null) fileTheorems.add(declaration.name)
        recordName(declaration.name, exported)
    }

    private fun admitTheorem(declaration: UncheckedDeclaration, checker: LymKernel = kernel) {
        if (prelude == PreludeOrigin.PUBLICATION) {
            // The constructive bootstrap has no imports or axioms. Opt-in axioms are separate modules.
            checker.installImportedSignature(CoreInterfaceEntry.Signature(
                declaration.name, declaration.type, declaration.universeParameters, theorem = true, axioms = emptySet(),
            ))
            return
        }
        val proof = declaration.value ?: throw CoreKernelException("missing proof for '${declaration.name}'")
        checker.checkTheorem(declaration.name, declaration.type, proof, declaration.universeParameters)
        certificates[declaration.name] = proof
    }

    /** Check the body binding and every declared postcondition before publishing the function. */
    fun program(
        sir: SirFunction,
        definition: UncheckedDeclaration,
        certificate: UncheckedDeclaration? = null,
        exported: Boolean = true,
        exportEquation: Boolean = false,
        intrinsic: String? = null,
        decisionFor: LName? = null,
    ): Unit = installPureProgram(sir, definition, certificate, exported, exportEquation, intrinsic, decisionFor)

    private fun installPureProgram(
        sir: SirFunction, definition: UncheckedDeclaration, certificate: UncheckedDeclaration?,
        exported: Boolean, exportEquation: Boolean, intrinsic: String?, decisionFor: LName?, nominalOwner: LName? = null,
    ): Unit = submit {
        if (definition.trusted || definition.value == null) {
            throw CoreKernelException("program '${sir.name}' requires a checked body")
        }
        installDefinition(definition, exported, exportEquation)
        val checked = checkNotNull(kernel.environment.lookup(definition.name))
        val owner = nominalOwner?.let(::findNominalClass)
        checkOrdinaryEntryFields(sir.name, sir.callSignature, sir.parameterTypes) { !exported || publicName(it) }
        val body = checkProgramCorrespondence(sir, checked, kernel, ::findRecordAccessor, ::findPureCallBinding,
            stableFieldAt = { context, type, field -> findStableField(context, type, field, owner) },
            nominalUpcast = { context, source, target -> findNominalUpcast(context, source, target) },
            referenceIdentity = ::findReferenceIdentity,
            ghostParametersOf = ::findGhostParameters)
        checkRuntimeBindings(sir.name, sir.callSignature, sir.parameterTypes, exported, sir.universeParameters)
        val arrayBinding = intrinsic?.let { id ->
            if (id == "indexed.length") {
                val indexed = findNominalClass(IndexedObjectOperand.preludeName)?.takeIf { bundledPrelude && it.indexed }
                    ?: throw CoreKernelException("indexed.length needs the checked Prelude indexed layout")
                val backing = (findPureCallBinding(LName("lym.collections.array.arraySize")) as? ProgramBinding)?.arrayBinding?.layout
                    ?: throw CoreKernelException("indexed.length needs the checked immutable backing layout")
                return@let checkIndexedArrayLength(kernel, checked, sir, indexed, backing)
            }
            val operation = ArrayOperation.entries.singleOrNull { it.intrinsic == id }
                ?: throw CoreKernelException("unsupported native operation '$id'")
            val binding = checkArrayBinding(kernel, checked, sir, body, operation, ::findRecordAccessor)
            if (findGhostParameters(binding.layout.empty).isNotEmpty() || findGhostParameters(binding.layout.cons).isNotEmpty()) {
                throw CoreKernelException("native array constructors cannot declare ghost fields")
            }
            binding
        }
        val postcondition = sir.postcondition
        if (postcondition != null) {
            val candidate = certificate?.copy(universeParameters = java.util.List.copyOf(certificate.universeParameters))
                ?: throw ProgramPostconditionException("missing certificate for the postcondition of '${sir.name}'")
            checkProgramPostcondition(sir, postcondition, candidate)
            try {
                installTheorem(candidate, exported = false)
            } catch (failure: CoreKernelException) {
                throw ProgramPostconditionException(failure.message.orEmpty(), failure)
            }
        } else if (certificate != null) {
            throw ProgramPostconditionException("unexpected certificate for '${sir.name}' without a postcondition")
        }
        val program = ProgramBinding(sir, checked, certificate?.name, body, arrayBinding, nominalOwner,
            pureLoopRunner = bundledPrelude && sir.name == pureLoopRunner)
        decisionFor?.let { proposition ->
            decisions[sir.name] = checkDecisionBinding(kernel, program, proposition) { authority ->
                owns(authority) && fileScope?.allowsDecision(sir.name, authority) != false
            }
        }
        programs[sir.name] = program
    }

    private fun checkOrdinaryEntryFields(name: LName, signature: CallableSignature, domains: List<LymTerm>, visible: (LName) -> Boolean) {
        if (signature.observedFields.isEmpty()) return
        var scope = CoreContext.empty
        for (domain in domains.take(signature.authoredParameterCount)) scope = scope.extend(null, domain)
        for ((slot, path) in signature.observedFields.withIndex()) {
            val field = path.field
            val receiver = bound(scope.size - 1 - signature.genericParameterCount - path.parameter)
            val member = findNominalField(field, kernel.whnf(scope, kernel.infer(scope, receiver)), checkVisibility = false, context = scope)
            val domain = domains[signature.authoredParameterCount + slot]
            if (!visible(field.owner) || member == null || !kernel.isTypeDefEq(scope, domain, member.type)) {
                throw CoreKernelException("invalid entry field '${field.owner}.${field.spelling}' in callable '$name'")
            }
            scope = scope.extend(null, domain)
        }
    }

    private fun checkRuntimeBindings(
        name: LName, signature: CallableSignature, domains: List<LymTerm>, exported: Boolean, universeParameters: List<Int> = emptyList(),
        observationCount: Int = 0, prefix: CoreContext = CoreContext.empty,
    ) {
        fun checkRequirementReference(reference: LName) {
            if (exported) checkPublicReferences(name, LymTerm.Const(reference))
            checkReference(reference)
        }
        for (requirement in signature.requirements) {
            val runtime = requirement.runtime ?: continue
            val decisionLiterals = runtime.decisionArguments.filterIsInstance<RuntimeDecisionArgument.Literal>().map { it.term }
            val failureLiterals = runtime.failure.arguments.filterIsInstance<RuntimeRequirementArgument.Literal>().map { it.term }
            for (argument in runtime.decisionStaticArguments + decisionLiterals + failureLiterals) {
                if (exported) checkPublicReferences(name, argument)
                checkReferences(argument)
            }
        }
        checkRuntimeRequirements(name, signature, domains, kernel, ::findPureCallBinding, { owner ->
            checkRequirementReference(owner)
            if (hasNominalAncestor(owner, exceptionRoot)) findNominalAllocation(LymTerm.Const(owner)) else null
        }, universeParameters, { accessor ->
            checkRequirementReference(accessor)
            findRecordAccessor(accessor)
        }, { target, proposition, arguments ->
            if (exported) checkPublicReferences(name, LymTerm.Const(target))
            val decision = findDecision(target)?.takeIf(::decisionVisible)
            if (decision?.authorizes(proposition, arguments, ::decisionNameVisible) != true) checkReference(target)
        }, observationCount = observationCount, prefix = prefix)
    }

    /** Publish the named effect worker only after its installed Core and source operation graph agree. */
    fun effectProgram(
        sir: SirEffectFunction, definition: UncheckedDeclaration, exported: Boolean, noThrow: Boolean = false,
        access: SirDeclaredAccess? = null,
        postconditions: List<SirEffectPost> = emptyList(),
        normalExitSearch: ScopedProofSearch? = null,
        loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
        terminating: Boolean = false,
        literalWorkers: List<EffectLiteralWorkerCandidate> = emptyList(),
    ): EffectProofs {
        val literalProofs = installEffectLiterals(sir, literalWorkers, null)
        val proofs = installEffectProgram(sir, definition, exported, noThrow, access, postconditions, supplied = null,
            normalExitSearch = normalExitSearch, loopWorkers = loopWorkers, terminating = terminating)
        return if (literalProofs.isEmpty()) proofs else EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions,
            proofs.purity, proofs.publicObservation, proofs.termination, proofs.completionPoints, literalProofs)
    }

    fun replayEffectProgram(
        sir: SirEffectFunction, definition: UncheckedDeclaration, exported: Boolean, noThrow: Boolean,
        access: SirDeclaredAccess?, postconditions: List<SirEffectPost>, proofs: EffectProofs,
        loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
        terminating: Boolean = false,
        literalWorkers: List<EffectLiteralWorkerCandidate> = emptyList(),
    ) {
        installEffectLiterals(sir, literalWorkers, proofs.literalWorkers)
        installEffectProgram(sir, definition, exported, noThrow, access, postconditions, proofs,
            loopWorkers = loopWorkers, terminating = terminating)
    }

    private fun installEffectLiterals(
        owner: SirEffectFunction, workers: List<EffectLiteralWorkerCandidate>, supplied: List<EffectProofs>?,
    ): List<EffectProofs> {
        if (supplied != null && supplied.size != workers.size) {
            throw CoreKernelException("program '${owner.name}' has mismatched literal worker receipts")
        }
        if (workers.isEmpty()) return emptyList()
        // A literal may itself create closures. The flat replay list is in dependency
        // order. Each private worker must have exactly one binding in a later parent,
        // so every chain ends at the enclosing source declaration.
        val parents = workers.map { it.sir } + owner
        val sites = mutableMapOf<LName, MutableList<Int>>()
        for ((index, parent) in parents.withIndex()) {
            for (bind in effectTerminators(parent.blocks).filterIsInstance<SirEffectTerminator.BindFunction>()) {
                sites.getOrPut(bind.target) { mutableListOf() }.add(index)
            }
        }
        val nextOrdinal = IntArray(parents.size)
        return workers.mapIndexed { index, worker ->
            val signature = worker.sir
            val parent = sites[signature.name]?.singleOrNull()
            if (parent == null || parent <= index) {
                throw CoreKernelException("program '${owner.name}' changes the binding of private literal worker '${signature.name}'")
            }
            val name = EffectLiteralWorkerCandidate.name(parents[parent].name, nextOrdinal[parent]++)
            val proof = supplied?.get(index)
            if (signature.name != name || worker.definition.name != name ||
                signature.pure || signature.coreErrorType != null ||
                signature.arguments.requirements.any { it.runtime != null } || proof?.literalWorkers.orEmpty().isNotEmpty()) {
                throw CoreKernelException("program '${owner.name}' changes its checked private literal worker '$name'")
            }
            installEffectProgram(signature, worker.definition, exported = false, noThrow = true, access = worker.access,
                postconditions = worker.postconditions, supplied = proof, loopWorkers = worker.loopWorkers, terminating = worker.terminating)
        }
    }

    /** Check every worker in the same source-file fork before publishing any of them. */
    fun recursiveEffectPrograms(members: List<RecursiveEffectWorker>): List<EffectProofs> {
        ensureOpen()
        check(outer != null) { "a recursive group belongs to one source declaration" }
        try {
            val candidates = java.util.List.copyOf(members)
            val measured = candidates.any { it.sir.measure != null }
            if (measured && candidates.any { it.sir.measure == null || !it.terminating }) {
                throw CoreKernelException("a measured recursive group needs a measure and termination contract on every member")
            }
            val order = candidates.firstOrNull()?.sir?.measure
            if (order != null) for (member in candidates.drop(1)) {
                if (!order.sharesOrder(kernel, checkNotNull(member.sir.measure))) {
                    throw CoreKernelException("mutual effect member '${member.sir.name}' needs the same decrease relation and carrier")
                }
            }
            val bounded = candidates.filter { it.access?.reads != null || it.access?.modifies != null }.mapTo(hashSetOf()) { it.sir.name }
            val group = prepareEffectGroup(candidates.map { it.sir }, candidates.filter { it.noThrow }.map { it.sir.name }.toSet(),
                candidates.associate { it.sir.name to it.access?.noEscape.orEmpty() }, bounded)
            val proofs = candidates.map { member ->
                installEffectProgram(member.sir, member.definition, member.exported, member.noThrow, access = member.access,
                    postconditions = member.postconditions, supplied = member.supplied, loopWorkers = member.loopWorkers,
                    preparedGroup = group, terminating = member.terminating)
            }
            val pending = group.measuredPeers ?: return proofs
            return certifyMeasuredPeers(pending, candidates, proofs)
        } catch (failure: Throwable) {
            open = false
            throw failure
        }
    }

    private fun prepareEffectGroup(
        functions: List<SirEffectFunction>, normalClaims: Set<LName>, protections: Map<LName, List<Int>>,
        bounded: Set<LName> = emptySet(),
    ): PreparedEffectGroup {
        val workers = functions.associateBy { it.name }
        if (workers.isEmpty() || workers.size != functions.size) {
            throw CoreKernelException("a recursive effect group needs distinct worker identities")
        }
        if (functions.any { it.arguments.typeParameters.isNotEmpty() || it.universeParameters.isNotEmpty() }) {
            throw CoreKernelException("a recursive effect group requires worker signatures without erased or universe parameters")
        }
        val error = functions.first().coreErrorType
        if (functions.any { it.coreErrorType != error }) {
            throw CoreKernelException("recursive effect group at '${functions.first().name}' needs a common error carrier")
        }
        val callers = mutableMapOf<LName, MutableList<LName>>()
        val external = linkedMapOf<LName, EffectCallBinding>()
        val peerCalls = java.util.IdentityHashMap<SirEffectTerminator.Invocation, Boolean>()
        var usesError = false
        for (sir in functions) {
            val operations = effectTerminators(sir.blocks).toList()
            usesError = usesError || operations.any { it is SirEffectTerminator.Raise || it is SirEffectTerminator.Handling }
            val peerTargets = mutableSetOf<LName>()
            for (site in operations.filterIsInstance<SirEffectTerminator.Invocation>()) {
                if (site is SirEffectTerminator.InvokeVirtual) continue
                val target = site.target
                val peer = site is SirEffectTerminator.Invoke && target in workers
                if (peer) {
                    if (peerTargets.add(target)) callers.getOrPut(target, ::mutableListOf).add(sir.name)
                } else {
                    val binding = external[target] ?: findEffectProgram(target)
                        ?: throw CoreKernelException("no checked effectful declaration '$target'")
                    if (site is SirEffectTerminator.InvokeBound && binding.virtualMethod != null) continue
                    external.putIfAbsent(target, binding)
                }
                peerCalls[site] = peer
            }
        }
        val escapingExternal = external.filter { (name, program) ->
            if (findImportedEffectProgram(name) == null) program.mayEscape else program.sourceInterface.errorBound != null
        }.keys
        if (error != null && !usesError && escapingExternal.isEmpty() && external.values.none { (it as? CheckedEffectProgram)?.sir?.coreErrorType != null }) {
            throw CoreKernelException("recursive effect group at '${functions.first().name}' fixes an unused error carrier")
        }
        // A recursive edge can propagate an exception once a finite invocation of its target can raise it.
        val escaping = mutableSetOf<LName>()
        val pending = ArrayDeque(workers.keys)
        while (pending.isNotEmpty()) {
            val name = pending.removeFirst()
            if (name in escaping) continue
            val exits = effectRegionExitsAtCalls(workers.getValue(name).blocks) { site ->
                when (peerCalls[site]) {
                    true -> site.target in escaping
                    false -> site.target in escapingExternal
                    null -> false
                }
            }
            if (exits.mayEscape) {
                escaping.add(name)
                pending.addAll(callers[name].orEmpty())
            }
        }
        val joint = functions.first().measure != null && callers.any { (target, sources) -> sources.any { it != target } }
        val jointAccess = buildSet {
            for ((target, sources) in callers) for (source in sources) {
                if (source != target && source in bounded) {
                    add(source)
                    if (target in bounded) add(target)
                }
            }
        }
        return PreparedEffectGroup(CheckedEffectGroup(workers.keys.toList()), workers, escaping, normalClaims, protections,
            workers.mapValues { (_, worker) -> checkedCallbackArguments(kernel, worker.arguments) },
            if (joint) PendingMeasuredPeers(jointAccess) else null)
    }

    private fun certifyMeasuredPeers(
        pending: PendingMeasuredPeers, candidates: List<RecursiveEffectWorker>, proofs: List<EffectProofs>,
    ): List<EffectProofs> = submit {
        check(pending.workers.map { it.sir.name } == candidates.map { it.sir.name })
        val references = pending.references
        val admissions = NominalCompletionAdmissions(kernel, ::findNominalClass, false, references::add, ::findRecordAccessor)
        fun <T> establish(contract: String, action: () -> T): T = try {
            action()
        } catch (failure: CoreKernelException) {
            throw CoreKernelException("group at '${candidates.first().sir.name}' could not establish $contract: ${failure.message}")
                .also { it.initCause(failure) }
        }
        val workers = establish("#terminating") { MeasuredWorkerGroup(pending.workers, effectArgumentAccessor(references)) }
        fun install(name: LName, goal: MeasuredProofGoal, supplied: LymTerm? = null): LymTerm {
            val certificate = installEffectCertificate(name, goal.context, goal.proposition, references, supplied, prove = goal.prove)
            references.add(name)
            return certificate.proof
        }
        val steps = establish("#terminating") {
            val group = MeasuredGroupCompletion(kernel, workers, admissions) { name ->
                effectPrograms.getValue(name).sourceInterface.contract
            }
            val checked = group.members.mapIndexed { i, member ->
                install(member.stepName, group.step(member), candidates[i].supplied?.termination)
            }
            install(group.induction.name, group.induction.goal())
            for (member in group.members) install(member.name.child("\$termination"), group.completion(member))
            checked
        }
        check(pending.policies.keys == pending.jointAccess)
        val access = if (pending.policies.isEmpty()) emptyMap() else establish("#reads/#modifies") {
            references.addAll(measuredAccessReferences)
            references.addAll(effectConditionReferences)
            for (known in pending.policies.values) recordAccessReferences(references, known)
            val group = MeasuredGroupAccess(kernel, workers, pending.policies)
            val supplied = candidates.associate { it.sir.name to it.supplied?.dataAccess }
            val checked = group.members.associate { member ->
                member.name to install(member.law.stepName, member.goal(false), supplied.getValue(member.name))
            }
            install(group.induction.name, group.induction.goal())
            for (member in group.members) install(member.name.child("\$dataAccess"), member.goal(true))
            checked
        }
        workers.members.mapIndexed { i, member ->
            val saved = proofs[i]
            EffectProofs(saved.normalExits, access[member.name] ?: saved.dataAccess, saved.postconditions, saved.purity, saved.publicObservation,
                steps[i], saved.completionPoints, saved.literalWorkers)
        }
    }

    private fun installEffectProgram(
        sir: SirEffectFunction, definition: UncheckedDeclaration, exported: Boolean, noThrow: Boolean,
        access: SirDeclaredAccess?, postconditions: List<SirEffectPost>, supplied: EffectProofs?,
        memberOwner: CheckedNominalClass? = null,
        normalExitSearch: ScopedProofSearch? = null,
        loopWorkers: List<PartialLoopWorkerCandidate> = emptyList(),
        preparedGroup: PreparedEffectGroup? = null,
        virtualMember: Pair<LName, PublishedVirtualMethod>? = null,
        constructorOwner: LName? = null,
        terminating: Boolean = false,
        invariantReentry: InvariantReentry? = null,
        privatePostCount: Int = 0,
    ): EffectProofs = submit {
        if (definition.trusted || definition.value == null || definition.transparency != CoreTransparency.TRANSPARENT) {
            throw CoreKernelException("program '${sir.name}' requires a reducible checked body")
        }
        if (memberOwner != null) checkEffectMemberReceiver(memberOwner, sir.name, sir.arguments)
        if (virtualMember != null || sir.virtualEntryRequirements.isNotEmpty()) {
            checkVirtualWorkerEntry(sir, memberOwner, virtualMember?.second)
        }
        if (exported) for (observation in sir.arguments.entryObservations) {
            val field = (observation.projection as? SirHeapProjection.Field)?.field ?: continue
            checkPublicReferences(sir.name, LymTerm.Const(field.owner))
        }
        for (error in sir.declaredExceptions) {
            val type = LymTerm.Const(error)
            checkReferences(type)
            if (exported) checkPublicReferences(sir.name, type)
        }
        val (declaredErrors, publicErrorBound) = checkedExceptionBound(sir.name, noThrow, sir.declaredExceptions)
        for (claim in postconditions.filterIsInstance<SirHeapPost>()) for (observation in claim.observations) {
            observation.receiver.projections.forEach(::checkReference)
        }
        if (postconditions.any { it is SirHeapPost && it.exit == SirPostExit.RAISED } &&
            (publicErrorBound == null || sir.coreErrorType != LymTerm.Const(publicErrorBound) || virtualMember != null)) {
            throw CoreKernelException("program '${sir.name}' needs a nonvirtual worker with the public exception carrier for #ensures throws")
        }
        val inheritedArguments = virtualMember?.let { (name, slot) ->
            checkInheritedVirtualArguments(checkNotNull(memberOwner), name, slot, sir.arguments)
        }
        val inheritedDomains = inheritedArguments?.let { arguments ->
            arguments.entryObservations.map { it.type } + arguments.requirements.map { it.proposition }
        }.orEmpty()
        sir.measure?.let {
            if (!terminating) throw CoreKernelException("a recursive measure needs a #terminating declaration")
            when (it) {
                is EffectMeasure.Natural -> checkReferences(it.term)
                is EffectMeasure.Relational -> {
                    checkReferences(it.relation)
                    checkReferences(it.witness)
                }
            }
        }
        val boundedAccess = access?.takeIf { it.reads != null || it.modifies != null }
        for (path in boundedAccess?.reads.orEmpty() + boundedAccess?.modifies.orEmpty()) {
            path.recordProjections.forEach(::checkReference)
        }
        val reads = boundedAccess?.reads
        if (reads != null && sir.arguments.entryObservations.isNotEmpty()) {
            val observedSlots = sir.arguments.requirements.asSequence().flatMap { it.runtime?.decisionArguments.orEmpty().asSequence() }
                .filterIsInstance<RuntimeDecisionArgument.Observation>().map { it.position }.toSet()
            for (slot in observedSlots) {
                val observation = sir.arguments.entryObservations.getOrNull(slot)
                    ?: throw CoreKernelException("program '${sir.name}' uses an unavailable entry heap observation")
                val root = SirAccessPath(observation.parameter, emptyList())
                val covered = when (val projection = observation.projection) {
                    is SirHeapProjection.Field -> {
                        val field = SirAccessPath(observation.parameter, listOf(projection.field))
                        field in reads || root in reads && run {
                            val (scope, type) = authoredParameter(sir.arguments, observation.parameter)
                            findIndexedObject(scope, type) == null
                        }
                    }
                    SirHeapProjection.IndexedContents -> root in reads
                }
                if (!covered) {
                    throw CoreKernelException("program '${sir.name}' entry heap observation is outside #reads")
                }
            }
        }
        if (supplied != null) {
            if (noThrow && supplied.normalExits == null) {
                throw CoreKernelException("program '${sir.name}' has mismatched #nothrow evidence")
            }
            if ((supplied.dataAccess != null) != (boundedAccess != null)) {
                throw CoreKernelException("program '${sir.name}' has mismatched #reads/#modifies evidence")
            }
            if ((supplied.purity != null) != sir.pure) {
                throw CoreKernelException("program '${sir.name}' has mismatched #pure evidence")
            }
            if (supplied.postconditions.size != postconditions.size) {
                throw CoreKernelException("program '${sir.name}' has mismatched #ensures evidence")
            }
        }
        val terminators = effectTerminators(sir.blocks).toList()
        val loops = terminators.filterIsInstance<SirEffectTerminator.Loop>()
        val ownPartialLoops = loops.any { it.control is SirLoopControl.Partial }
        if (loops.isNotEmpty() && postconditions.any { it !is SirHeapPost }) {
            throw CoreKernelException("program '${sir.name}' needs checked loop composition for its postcondition contract")
        }
        val fields = terminators.filterIsInstance<SirEffectTerminator.FieldRequest>().distinctBy {
            it.field to ((it as? SirEffectTerminator.ReadField)?.observation != null)
        }
        fun checkedSlot(target: LName, slot: LName, receiverType: LymTerm): VirtualEffectCall {
            val call = findVirtualEffectCall(receiverType, target.value.substringAfterLast('.'))
            if (call == null || call.target != target || call.slot != slot || call.receiverType != receiverType) {
                throw CoreKernelException("virtual call changes the installed slot for '$target'")
            }
            return call
        }
        val virtualCalls = java.util.IdentityHashMap<SirEffectTerminator.InvokeVirtual, VirtualEffectCall>()
        for (site in terminators.filterIsInstance<SirEffectTerminator.InvokeVirtual>()) {
            virtualCalls[site] = checkedSlot(site.target, site.slot, site.receiverType)
        }
        val virtualBindings = java.util.IdentityHashMap<SirEffectTerminator.BindMethod, VirtualEffectCall>()
        for (site in terminators.filterIsInstance<SirEffectTerminator.BindMethod>()) {
            val selection = site.virtual ?: continue
            val call = checkedSlot(site.target, selection.slot, selection.receiverType)
            if (call.checksEntryRequirements && call.sourceArguments.requirements.isNotEmpty()) {
                throw CoreKernelException("binding virtual slot '${site.target}' needs a function type carrying its preconditions")
            }
            virtualBindings[site] = call
        }
        val callInstances = effectCallInstances(sir.blocks)
        val namedTargets = callInstances.map(EffectCallInstance::target).distinct()
        val group = preparedGroup ?: if (sir.name in namedTargets) {
            prepareEffectGroup(listOf(sir), if (noThrow) setOf(sir.name) else emptySet(), mapOf(sir.name to access?.noEscape.orEmpty()))
        } else null
        val peers = group?.workers.orEmpty()
        val (recursiveTargets, directTargets) = namedTargets.partition { it in peers }
        val boundTargets = terminators.filterIsInstance<SirEffectTerminator.BindMethod>()
            .filter { it.virtual == null }.map { it.target }.distinct()
        if (boundTargets.any { it in peers }) {
            throw CoreKernelException("recursive effect group at '${sir.name}' requires direct calls to its members")
        }
        val callees = (directTargets + boundTargets).distinct().associateWith {
            findEffectCall(it, forFactory = it in boundTargets, superFrom = memberOwner)
                ?: throw CoreKernelException("no checked effectful declaration '$it'")
        }
        val checkedCallees = callees.keys.associateWith { target -> checkNotNull(findEffectProgram(target)) }
        val superTargets = checkedCallees.filterValues { it.virtualMethod != null }.mapValues { checksSuperEntry(it.value) }
        for (binding in terminators.filterIsInstance<SirEffectTerminator.BindFunction>()) {
            if (binding.target in superTargets) throw CoreKernelException("super needs a direct call to '${binding.target}'")
        }
        val registeredTargets = effectCallInstances(sir.blocks, sir.staticCalls).mapTo(hashSetOf(), EffectCallInstance::target)
        val staticWorkers = sir.staticCalls.associateWith { target ->
            (checkedCallees[target] as? CheckedEffectProgram)?.staticLeaf?.takeIf {
                target !in peers && target !in registeredTargets && callees[target]?.staticLeaf == true
            } ?: throw CoreKernelException("program '${sir.name}' has no checked local leaf for static call to '$target'")
        }
        val admittedCallees = checkedCallees.mapValues { (_, callee) ->
            if (noThrow || callee.publicNominalAdmissions.isEmpty()) callee.nominalNormalAdmissions() else emptyList()
        }
            .filterValues { it.isNotEmpty() }
        val callerTypeParameters = sir.arguments.typeParameters
        val callerPrefix = callerTypeParameters.fold(CoreContext.empty) { scope, binding -> scope.extend(binding.nameHint, binding.type) }
        for (site in terminators.filterIsInstance<SirEffectTerminator.Invoke>()) {
            if (site.target in peers) continue
            val positions = callees.getValue(site.target).valueIndexPositions
            if (site.instance.packsValueIndices != positions.isNotEmpty() || site.valueIndices.size != positions.size) {
                throw CoreKernelException("call to '${site.target}' changes the signed logical value-index packet")
            }
        }
        val directCalls = callInstances.filter { it.target !in peers }.associateWith { instance ->
            val authored = callees.getValue(instance.target)
            if (instance.universeArguments.size != authored.universeParameters.size ||
                LymTerm.Const(instance.target, instance.universeArguments).firstUniverseParameterOutside(sir.universeParameters) != null) {
                throw CoreKernelException("call to '${instance.target}' has invalid universe arguments")
            }
            val signature = authored.specializeUniverses(instance.universeArguments)
            val staticParameters = signature.arguments.typeParameters.let { parameters ->
                if (instance.packsValueIndices) {
                    if (authored.valueIndexPositions.isEmpty()) throw CoreKernelException("call to '${instance.target}' has no value indices")
                    signature.arguments.registrationParameters(authored.valueIndexPositions)
                } else parameters
            }
            if (instance.typeArguments.size != staticParameters.size) {
                throw CoreKernelException("call to '${instance.target}' has an incorrect number of erased arguments")
            }
            for ((position, actual) in instance.typeArguments.withIndex()) {
                if (actual.firstUniverseParameterOutside(sir.universeParameters) != null || actual.maxLooseBVarIndex >= callerPrefix.size) {
                    throw CoreKernelException("call to '${instance.target}' has an erased argument outside the caller prefix")
                }
                checkScopedReferences(actual, null, publicOnly = false, check = ::checkReference)
                val domain = staticParameters[position].type
                // Composite static arguments may mention the same erased prefix as a
                // directly forwarded binder. Check their sort in that exact scope.
                if (authored.universeParameters.isEmpty() && domain == type(0) && sir.arguments.typeParameterOf(actual) == null) {
                    if (!kernel.isEffectStaticDataType(callerPrefix, actual)) {
                        throw CoreKernelException("call to '${instance.target}' needs type arguments in Type 0")
                    }
                } else {
                    kernel.checkTerm(callerPrefix, actual, domain.instantiateArguments(instance.typeArguments.take(position)))
                }
            }
            val selected = if (instance.packsValueIndices) authored.packetize(instance.universeArguments, instance.typeArguments)
                else signature.instantiate(instance.typeArguments)
            if (superTargets[instance.target] == true) selected.virtualWorkerSignature() else selected
        }
        // The exact pure application in the definition goes through the normal source and default-decision visibility checks.
        val pureCalls = terminators.mapNotNull {
            when (it) {
                is SirEffectTerminator.Evaluate -> (it.value as? SirValue.Call)?.name
                is SirEffectTerminator.Selection -> (it.subject as? SirValue.Call)?.name
                else -> null
            }
        }
        fun executablePureCall(target: LName): PureCallBinding? {
            val callable = findPureCallBinding(target)
            if (callable is ProgramBinding &&
                kernel.environment.lookup(target)?.transparency != CoreTransparency.TRANSPARENT) return null
            return callable
        }
        val purePrograms = pureCalls.distinct().associateWith { target ->
            executablePureCall(target) ?: throw CoreKernelException("no executable checked pure declaration '$target'")
        }
        val virtualBySlot = (virtualCalls.values.asSequence() + virtualBindings.values.asSequence()).groupBy(VirtualEffectCall::slot)
            .mapValues { (slot, sites) ->
                val first = sites.first()
                if (sites.any { it !== first && it.sourceArguments.requirements.any { premise -> premise.runtime != null } &&
                        (it.sourceArguments.requirements != first.sourceArguments.requirements ||
                            it.sourceArguments.parameterTypes != first.sourceArguments.parameterTypes) }) {
                    throw CoreKernelException("slot '$slot' needs individually keyed runtime guard signatures at distinct instances")
                }
                first
            }
        val guardedCalls = terminators.filterIsInstance<SirEffectTerminator.Decide>().filter { it.runtimeGuard != null }
        val runtimeGuardTargets = guardedCalls.mapNotNull { site ->
            val guard = checkNotNull(site.runtimeGuard)
            fun unavailable(): Nothing = throw CoreKernelException("runtime guard needs its checked call to '${guard.callee}'")
            fun target(signature: CallableSignature, universes: List<Int>, observationCount: Int = 0,
                       domainAt: (Int) -> LymTerm): RuntimeGuardTarget {
                val requirement = signature.requirementAt(guard.requirementIndex, observationCount, domainAt)
                    ?: throw CoreKernelException("runtime guard has no signed caller precondition")
                val runtime = requirement.declaration.runtime
                    ?: throw CoreKernelException("runtime guard has no signed caller precondition")
                return RuntimeGuardTarget(guard.target, requirement.precedingBinders, signature.genericParameterCount,
                    signature.explicitParameterCount + observationCount + signature.requirements.size, requirement.proposition, runtime, universes)
            }
            val target = when (val called = guard.target) {
                // A local handle is only available in the invocation's own
                // context. Correspondence opens its checked signature there.
                is RuntimeGuardCallee.Callback -> return@mapNotNull null
                is RuntimeGuardCallee.Pure -> {
                    checkReference(called.name)
                    val pure = purePrograms[called.name] ?: unavailable()
                    val universes = when (pure) {
                        is ProgramBinding -> pure.sir.universeParameters
                        is ImportedPureCall -> pure.universeParameters
                        is KernelQuotientCall -> unavailable()
                    }
                    target(pure.signature, universes, domainAt = pure.parameterTypes::get)
                }
                is RuntimeGuardCallee.Effect -> {
                    val ordinary = called.instance == EffectCallInstance(called.name)
                    val slot = virtualBySlot[called.name]?.takeIf { ordinary }
                    val peer = peers[called.name]?.takeIf { ordinary && called.name in recursiveTargets }
                    val telescope: EffectArgumentTelescope
                    val universes: List<Int>
                    when {
                        slot != null -> {
                            telescope = slot.sourceArguments
                            universes = emptyList()
                        }
                        peer != null -> {
                            telescope = peer.arguments
                            universes = peer.universeParameters
                        }
                        else -> {
                            val effect = callees[called.name]?.takeIf {
                                called.instance in directCalls || ordinary && called.name in boundTargets && it.arguments.typeParameters.isEmpty()
                            } ?: unavailable()
                            telescope = effect.arguments
                            universes = effect.universeParameters
                        }
                    }
                    target(telescope.callSignature, universes, telescope.entryObservations.size) {
                        telescope.requirements[guard.requirementIndex].proposition
                    }
                }
            }
            site to target
        }.toMap()
        val runtimeAllocations = java.util.IdentityHashMap<SirEffectTerminator.AllocateObject, NominalAllocationOperand>()
        for (site in guardedCalls) {
            val failure = site.whenFalse.blocks
            val allocation = failure.getOrNull(failure.size - 2)?.end as? SirEffectTerminator.AllocateObject
                ?: throw CoreKernelException("runtime guard needs its signed failure allocation")
            val owner = when (checkNotNull(site.runtimeGuard).target) {
                is RuntimeGuardCallee.Callback -> allocation.owner
                else -> LName(runtimeGuardTargets.getValue(site).runtime.failure.owner)
            }
            val layout = findRuntimeFailure(owner)
                ?: throw CoreKernelException("runtime guard needs its signed failure class")
            runtimeAllocations[allocation] = layout
        }
        val allocations = java.util.IdentityHashMap<SirEffectTerminator.AllocateObject, NominalAllocationOperand>()
        val openAllocationOwners = linkedSetOf<CheckedNominalClass>()
        for (site in terminators.filterIsInstance<SirEffectTerminator.AllocateObject>()) {
            if (site in runtimeAllocations && site in allocations) {
                throw CoreKernelException("signed failure allocation must belong to one runtime guard")
            }
            if (constructorOwner != site.owner && findNominalClass(site.owner)?.invariants?.isNotEmpty() == true) {
                throw CoreKernelException("construction of '${site.owner}' requires its checked invariant premises")
            }
            val failureLayout = runtimeAllocations[site]
            if (failureLayout == null && (site.nominalType.maxLooseBVarIndex >= 0 || site.nominalType.maxUniverseParameterId >= 0)) {
                checkReference(site.owner)
                val owner = findNominalClass(site.owner)?.takeUnless { it.referenceOnly || it.hasVirtualSlots }
                    ?: throw CoreKernelException("no checked scoped allocation for nominal type '${site.nominalType}'")
                openAllocationOwners.add(owner)
                continue
            }
            val layout = (failureLayout ?: findNominalAllocation(site.nominalType))
                ?.takeIf { it.nominalType == site.nominalType }
                ?: throw CoreKernelException("no checked effect allocation for nominal type '${site.nominalType}'")
            if (site.virtualFactories != layout.virtualSlots.map { it.factory.signature.name }) {
                throw CoreKernelException("allocation changes the installed virtual slots of '${site.owner}'")
            }
            allocations[site] = layout
        }
        val virtualMethods = buildMap {
            for (allocation in allocations.values) for (slot in allocation.virtualSlots) {
                val signature = slot.factory.signature
                val prior = putIfAbsent(signature.name, slot.factory)
                if (prior != null && prior.signature.instance != signature.instance) {
                    throw CoreKernelException("method '${signature.name}' needs separate registrations for distinct virtual instances")
                }
            }
        }
        val selectsVirtualSlot = virtualCalls.isNotEmpty() || virtualBindings.isNotEmpty()
        val unsupportedVirtualObservation = (selectsVirtualSlot || virtualMethods.isNotEmpty()) &&
            (sir.pure || postconditions.any { it !is SirValuePost })
        if (unsupportedVirtualObservation) {
            throw CoreKernelException("program '${sir.name}' needs checked contract composition for virtual slots")
        }
        val signedFailureClasses = runtimeAllocations.keys.mapTo(mutableSetOf()) { it.owner }
        if (signedFailureClasses.isNotEmpty()) {
            val authoredTypes = sir.parameterTypes + sir.returnType + sir.arguments.requirements.map { it.proposition }
            authoredTypes.forEach { checkReferences(it) }
        }
        val compilerReferences = mutableSetOf(EffectCore.computation, EffectCore.perform, EffectCore.done, EffectCore.readField, EffectCore.writeField)
        val subtype = EffectValueRefinement.family
        val controlProofReferences = mutableSetOf<LName>()
        fun allowControlProofReferences(names: List<LName>) {
            compilerReferences.addAll(names)
            controlProofReferences.addAll(names)
        }
        compilerReferences.addAll(signedFailureClasses)
        if (virtualCalls.isNotEmpty() || virtualBindings.isNotEmpty()) {
            val pair = EffectCallOperands.pair
            compilerReferences.addAll(listOf(VirtualEffectCall.operation, EffectCore.bind, pair, pair.child("intro"), CorePrelude.UNIT.child("unit")))
            virtualCalls.values.forEach { compilerReferences.addAll(termDependencies(it.receiverAddress, null)) }
            if (virtualBindings.isNotEmpty()) {
                compilerReferences.addAll(listOf(VirtualEffectCall.selection, EffectCore.invoke, EffectCore.function))
                virtualBindings.values.forEach { compilerReferences.addAll(termDependencies(it.receiverAddress, null)) }
            }
        }
        if (terminators.any { it is SirEffectTerminator.FunctionReturn ||
                (it is SirEffectTerminator.Handling && (it.state != null || it.caughtType != null)) ||
                (it is SirEffectTerminator.Cleanup &&
                    (it.transfers.failure != null || it.transfers.loopExit != null || it.transfers.loopBack != null)) }) {
            val step = EffectRegionResult.family
            compilerReferences.addAll(listOf(step, step.child("next"), step.child("exit"), step.child("rec"),
                EffectCore.raise, CorePrelude.UNIT, CorePrelude.UNIT.child("unit")))
        }
        if (loops.isNotEmpty()) {
            val step = EffectRegionResult.family
            compilerReferences.addAll(listOf(EffectCore.bind, EffectLoopOperands.measuredComputation, EffectLoopOperands.less,
                step, step.child("next"), step.child("exit"), step.child("rec"), subtype, subtype.child("intro")))
        }
        if (ownPartialLoops) compilerReferences.addAll(listOf(EffectCore.invoke, EffectCore.function))
        if (sir.partialLoopSignatures.values.any { signature -> signature.captureTypes.any { it.maxLooseBVarIndex >= 0 } } ||
            loops.any { loop ->
                loop.control is SirLoopControl.Partial && (!loop.control.refinement?.frozen.isNullOrEmpty() ||
                    loop.carriedTypes.any { it.maxLooseBVarIndex >= 0 })
            }) {
            val sigma = EffectLoopArguments.sigma
            compilerReferences.addAll(listOf(sigma, sigma.child("intro"), effectArgumentProjection(sigma.child("first")),
                effectArgumentProjection(sigma.child("second"))))
        }
        if (loops.any { it.conclusion != null || it.control.refinement != null }) {
            compilerReferences.addAll(listOf(effectArgumentProjection(subtype.child("value")),
                effectArgumentProjection(subtype.child("property")), CorePrelude.UNIT, CorePrelude.UNIT.child("unit")))
        }
        val iteration = LName("lym.program.iteration")
        val reach = iteration.child("Reach")
        val invariantDependencies = loops.flatMap { loop ->
            val refinement = loop.control.refinement ?: return@flatMap emptySet()
            val proposition = refinement.proposition
            if (proposition.maxLooseBVarIndex >= refinement.frozen.size + loop.carriedTypes.size) {
                throw CoreKernelException("loop invariant reads outside its frozen and carried slots")
            }
            termDependencies(proposition, null)
        }.toSet()
        val and = LName("lym.logic.And")
        val conjunctionRules = listOf(and, and.child("intro"), and.child("left"), and.child("right"))
        val eqTrans = preludeName("lym.core.eqTrans")
        val equalityTransport = listOf(LName("lym.core.subst"), preludeName("lym.core.eqSym"), eqTrans)
        if (sir.measure != null && recursiveTargets.isNotEmpty()) {
            allowControlProofReferences(listOf(EffectRecursionOrder.reflexive, EffectRecursionOrder.weakenStrict,
                EffectLoopOperands.less, preludeName("lym.math.nat.order.natLe"), CorePrelude.EQ_REC))
        }
        if (terminators.any { it is SirEffectTerminator.Match && it.observesSubject }) {
            allowControlProofReferences(listOf(eqTrans))
        }
        val combinesExitClauses = loops.any { loop -> loop.conclusion?.let { and in termDependencies(it, null) } == true }
        val combinesCleanupProofs = loops.any { it.conclusion != null } && terminators.any {
            it is SirEffectTerminator.Cleanup && it.transfers.loopExit != null && it.transfers.loopBack != null
        }
        val refinedMeasure = loops.any { it.control is SirLoopControl.Measured && it.control.refinement != null }
        val guardedFacts = terminators.filterIsInstance<SirEffectTerminator.Decide>()
            .filter { it.runtimeGuard?.target is RuntimeGuardCallee.Pure }
            .flatMapTo(mutableSetOf()) { termDependencies(it.joinedType, null) }
        if (subtype in guardedFacts) {
            allowControlProofReferences(listOf(subtype, subtype.child("intro"),
                effectArgumentProjection(subtype.child("value")), effectArgumentProjection(subtype.child("property"))))
        }
        if (and in invariantDependencies || combinesExitClauses || combinesCleanupProofs || refinedMeasure ||
            subtype in guardedFacts && and in guardedFacts) {
            allowControlProofReferences(conjunctionRules)
        }
        if (reach in invariantDependencies) {
            allowControlProofReferences(equalityTransport + listOf(reach, reach.child("initial"), reach.child("advance"),
                iteration.preludeMember("stepLeadsTo"), iteration.child("observedIteratorAdvance")))
            for (field in listOf("IteratorWithLaws.laws", "TraversalWithLaws.laws", "StepLaws.yielded", "StepLaws.completed")) {
                allowControlProofReferences(listOf(effectArgumentProjection(iteration.child(field))))
            }
        }
        val accessibleLoops = loops.mapNotNull { (it.control as? SirLoopControl.Partial)?.accessibility }
        if (accessibleLoops.isNotEmpty()) {
            val wellFounded = LName("lym.logic.wellfounded")
            allowControlProofReferences(conjunctionRules + listOf(iteration.preludeMember("Next"), iteration.child("observedIteratorAdvance"),
                preludeName("lym.core.transport"), eqTrans))
            compilerReferences.addAll(listOf(wellFounded.child("AccessibilityTree"), wellFounded.preludeMember("accessibilityPullback")))
            for (field in listOf("Traversal.finite", "TraversalWithLaws.finite", "Finite.access", "Iterator.initial", "Iterator.next")) {
                findRecordAccessor(iteration.child(field))?.accessor?.let(compilerReferences::add)
            }
            if (accessibleLoops.any { it.carriedSlot == null }) {
                val loop = LName("lym.program.loop")
                allowControlProofReferences(listOf("rankedBelow", "rankedBelowIntro", "rankedStep", "witnessedRankTree")
                    .map { loop.preludeMember(it) } + equalityTransport)
            }
            for (loop in accessibleLoops) checkReferences(loop.relation, loop.initial, compilerReferences)
            for (back in terminators.filterIsInstance<SirEffectTerminator.LoopBack>()) {
                back.progress?.let { checkReferences(it.term, compilerReferences = compilerReferences) }
            }
            for (cleanup in terminators.filterIsInstance<SirEffectTerminator.Cleanup>()) {
                cleanup.transfers.loopBackProgress?.let { checkReferences(it.term, compilerReferences = compilerReferences) }
            }
        }
        val stepModel = findRecordAccessor(iteration.child("StepLaws.model"))?.accessor
        if (stepModel != null && stepModel in invariantDependencies) {
            allowControlProofReferences(equalityTransport + listOf(
                preludeName("lym.core.congrArg"), effectArgumentProjection(iteration.child("StepLaws.initialModel")),
                effectArgumentProjection(iteration.child("TraversalSpec.initial")),
                effectArgumentProjection(iteration.child("IteratorWithLaws.laws")),
                effectArgumentProjection(iteration.child("TraversalWithLaws.laws"))))
        }
        val traversalPositions = iteration.child("TraversalPositions")
        if (terminators.filterIsInstance<SirEffectTerminator.Evaluate>().any {
                (it.value as? SirValue.Projection)?.field?.family == traversalPositions
            }) {
            allowControlProofReferences(equalityTransport + listOf(
                preludeName("lym.core.congrArg"), effectArgumentProjection(traversalPositions.child("initialModel")),
                effectArgumentProjection(iteration.child("TraversalSpec.initial")),
                effectArgumentProjection(iteration.child("TraversalSpec.yielded")),
                effectArgumentProjection(iteration.child("TraversalSpec.completed"))))
        }
        if (terminators.any { it is SirEffectTerminator.Return && it.cleanupProof != null }) {
            compilerReferences.add(effectArgumentProjection(subtype.child("value")))
            compilerReferences.add(effectArgumentProjection(subtype.child("property")))
        }
        if (terminators.any { it is SirEffectTerminator.Evaluate && it.observesResult }) {
            compilerReferences.addAll(listOf(subtype, subtype.child("intro"), LName("lym.core.subst"),
                effectArgumentProjection(subtype.child("value")), effectArgumentProjection(subtype.child("property"))))
        }
        if (ownPartialLoops || loops.any { loop ->
                loop.carriedTypes.size > 1
            } ||
            terminators.any { (it is SirEffectTerminator.Conditional && it.state != null) ||
                (it is SirEffectTerminator.Cleanup && it.state != null) || (it is SirEffectTerminator.Handling && it.state != null) }) {
            val pair = EffectCallOperands.pair
            compilerReferences.addAll(listOf(pair, pair.child("intro"), effectArgumentProjection(pair.child("first")),
                effectArgumentProjection(pair.child("second")), CorePrelude.UNIT, CorePrelude.UNIT.child("unit")))
        }
        val callbackSitesByInstance = terminators.filterIsInstance<SirEffectTerminator.BindFunction>().groupBy { it.instance }
        if (callbackSitesByInstance.keys.any { it.target in peers }) {
            throw CoreKernelException("recursive effect group at '${sir.name}' requires direct calls to its members")
        }
        val callbackBindings = callbackSitesByInstance.mapValues { (instance, sites) ->
            if (findEffectProgram(instance.target)?.constructorOwner != null) {
                throw CoreKernelException("nominal constructor '${instance.target}' needs a direct call")
            }
            val captureArity = sites.map { it.captures.size }.distinct().singleOrNull()
                ?: throw CoreKernelException("binding '${instance.target}' changes its capture telescope")
            directCalls[instance]?.let { RegisteredEffectCallback.resolve(it, kernel.typeQueries(), callerPrefix, captureArity) }
                ?: throw CoreKernelException("binding '${instance.target}' needs an installed #nothrow worker with a compatible capture telescope")
        }
        if (callbackBindings.values.any { it.captureCount == 0 }) {
            compilerReferences.add(RegisteredEffectCallback.registeredCallbackWorker)
        }
        val invokesCallback = terminators.any { it is SirEffectTerminator.InvokeCallback }
        val adaptsCallback = terminators.any { it is SirEffectTerminator.AdaptCallback }
        if (callbackBindings.values.any { it.captureCount != 0 }) {
            compilerReferences.add(AdaptedEffectCallback.bindNativeClosureFactory)
        }
        if (callbackBindings.isNotEmpty() || invokesCallback || adaptsCallback) {
            val observesInvocationResult = postconditions.all { it is SirValuePost || it is SirHeapPost } &&
                (terminating || !adaptsCallback)
            if (sir.pure || postconditions.isNotEmpty() && !observesInvocationResult) {
                throw CoreKernelException("program '${sir.name}' needs checked contract composition for callback bindings and calls")
            }
            compilerReferences.addAll(listOf(EffectCore.bind, EffectBoundMethod.factory,
                EffectBoundMethod.signatureType.child("intro"), RegisteredEffectCallback.bindRegisteredCallback,
                EffectCallbackType.callClosure, EffectCallbackType.handle, EffectCallbackType.packet,
                EffectCallbackType.packet.child("intro"), CorePrelude.UNIT, CorePrelude.UNIT.child("unit"), CorePrelude.NOTHING))
            if (invokesCallback || adaptsCallback) compilerReferences.add(EffectValueRefinement.intro.name)
            if (adaptsCallback) compilerReferences.add(lymc.sir.AdaptedEffectCallback.bindNativeClosureFactory)
        }
        val hasRecursiveDeployment = group != null || callees.keys.any { (findEffectProgram(it) as? CheckedEffectProgram)?.hasRecursiveDeployment == true }
        val measuredRecursion = sir.measure != null && recursiveTargets.isNotEmpty()
        // A measured member without outgoing group calls proves its own
        // footprint directly. It still has a registered invocation at entry.
        if (group != null && !measuredRecursion &&
            (sir.pure || postconditions.isNotEmpty() || boundedAccess != null && sir.measure == null)) {
            throw CoreKernelException("program '${sir.name}' needs checked contract composition for its recursive calls")
        }
        if (measuredRecursion && (sir.pure || postconditions.any { it !is SirHeapPost })) {
            throw CoreKernelException("program '${sir.name}' needs checked recursive composition for this contract")
        }
        val hasPartialDeployment = ownPartialLoops || callees.keys.any { (findEffectProgram(it) as? CheckedEffectProgram)?.hasPartialDeployment == true }
        // The heap exit proof can continue from an arbitrary reached state
        // of a loop worker. Purity and bounded access still need every step.
        if (hasPartialDeployment && (sir.pure || boundedAccess != null || postconditions.any { it !is SirHeapPost })) {
            throw CoreKernelException("program '${sir.name}' needs checked contract composition for its unmeasured loop deployment")
        }
        val boundMethods = virtualMethods + boundTargets.associateWith { target ->
            val method = EffectBoundMethod.resolve(callees.getValue(target))
                ?: throw CoreKernelException("binding '$target' needs an installed instance method")
            val program = findEffectProgram(target) as? CheckedEffectProgram
            if (program != null &&
                (program.executionTargets.isNotEmpty() || program.calls.boundSignatures.isNotEmpty() || program.partialLoops.isNotEmpty())) {
                throw CoreKernelException("binding '$target' needs a method with no linked calls, method bindings or recursive loops")
            }
            method
        }
        for (method in boundMethods.values) {
            compilerReferences.addAll(listOf(EffectCore.bind, EffectCore.invoke, EffectBoundMethod.factory,
                EffectBoundMethod.create, EffectCore.function))
            method.outcomeCarrier?.let { compilerReferences.add(it.name) }
            compilerReferences.addAll(termDependencies(method.owner, null))
            val unboundParameterCount = method.signature.parameterTypes.size - 1
            if (unboundParameterCount == 0) compilerReferences.add(CorePrelude.UNIT.child("unit"))
            if (unboundParameterCount > 1) compilerReferences.addAll(listOf(EffectCallOperands.pair,
                EffectCallOperands.pair.child("intro")))
        }
        if (virtualMethods.isNotEmpty()) {
            val list = LName("lym.core.List")
            compilerReferences.addAll(listOf(NominalAllocationTerms.virtualSlotView, LName("lym.program.heap.ObjectClassView"),
                list, list.child("nil"), list.child("cons"), EffectCallOperands.pair, CorePrelude.UNIT.child("unit")))
            for (method in virtualMethods.values) compilerReferences.addAll(termDependencies(method.captureType, null))
        }
        val exception = sir.errorType
        val coreException = sir.coreErrorType
        if (coreException != null && coreException != exception) {
            throw CoreKernelException("program '${sir.name}' changes its Core exception carrier")
        }
        val carrier = (exception as? LymTerm.Const)?.takeIf { it.levels.isEmpty() }?.name
        if (exception != null && (carrier == null || !hasNominalAncestor(carrier, exceptionRoot, carrier !in signedFailureClasses))) {
            throw CoreKernelException("program '${sir.name}' needs a checked exception class for its error carrier")
        }
        val lexicalCarriers = terminators.filterIsInstance<SirEffectTerminator.Handling>().mapNotNull { it.caughtType }.toSet()
        for (caught in lexicalCarriers) {
            val name = (caught as? LymTerm.Const)?.takeIf { it.levels.isEmpty() }?.name
            if (name == null || !hasNominalAncestor(name, exceptionRoot, name !in signedFailureClasses)) {
                throw CoreKernelException("program '${sir.name}' needs a checked exception class for its lexical handler")
            }
        }
        val exceptionViews = terminators.filterIsInstance<SirEffectTerminator.MatchException>().associateWith { site ->
            val view = findExceptionView(site.sourceType, site.targetType)
                ?: throw CoreKernelException("program '${sir.name}' needs a checked descendant exception view")
            compilerReferences.addAll(view.references())
            view
        }
        // A signed source requires the verified handler operand before selecting its ancestor view.
        val exceptionUpcasts = terminators.filterIsInstance<SirEffectTerminator.UpcastException>()
            .filter { nominalTypeHead(it.sourceType)?.name !in signedFailureClasses }
            .associateWith { site ->
                val upcast = findExceptionUpcast(site.sourceType, site.targetType)
                    ?: throw CoreKernelException("program '${sir.name}' needs a checked ancestor exception view")
                compilerReferences.addAll(upcast.references)
                upcast
            }
        val observesCallOutcome = directCalls.values.any { it.outcomeCarrier(coreException) != null } ||
            boundMethods.values.any { it.outcomeCarrier != null }
        if (observesCallOutcome || terminators.any {
                it is SirEffectTerminator.Cleanup || (it is SirEffectTerminator.Invocation && it.capturesFailure)
            }) {
            compilerReferences.addAll(listOf(EffectCore.exit, EffectCore.exit.child("rec"), EffectCore.exit.child("ok"), EffectCore.exit.child("failed"),
                preludeName("lym.program.computation.captureCall"), preludeName("lym.program.computation.returnedCallValue"),
                preludeName("lym.program.computation.raisedCallValue")))
        }
        if (observesCallOutcome) compilerReferences.add(EffectCore.raise)
        for (terminator in terminators) when (terminator) {
            is SirEffectTerminator.Raise -> compilerReferences.add(EffectCore.raise)
            is SirEffectTerminator.Handle -> compilerReferences.addAll(listOf(EffectCore.handle, EffectCore.bind))
            is SirEffectTerminator.TerminalHandle -> compilerReferences.addAll(listOf(EffectCore.handle, EffectCore.bind))
            is SirEffectTerminator.Cleanup -> compilerReferences.addAll(listOf(
                EffectCore.continueAfterCleanupWith, EffectCore.continueAfterCleanupIndexed, EffectCore.restoreCallValue,
                EffectCore.bind, EffectCore.handle, EffectCore.raise))
            is SirEffectTerminator.Evaluate -> compilerReferences.add(EffectCore.bind)
            else -> Unit
        }
        if (group == null && exception != null && callees.values.none { it.errorBound != null } &&
            postconditions.none { it is SirHeapPost && it.exit == SirPostExit.RAISED } &&
            terminators.none { it is SirEffectTerminator.Raise || it is SirEffectTerminator.Handling }) {
            throw CoreKernelException("program '${sir.name}' fixes an unused error carrier")
        }
        if (sir.staticCalls.isNotEmpty()) compilerReferences.add(EffectCore.bind)
        if (directTargets.any { it !in sir.staticCalls }) {
            compilerReferences.addAll(listOf(EffectCore.publishedCode, EffectCore.registeredName, EffectCore.callRegistered,
                EffectCore.bind, CorePrelude.EQ, LName("lym.core.String")))
            for (target in directTargets - sir.staticCalls) {
                val callee = callees.getValue(target)
                compilerReferences.add(callee.ownerAccessor.name)
                compilerReferences.addAll(termDependencies(callee.ownerText, null))
            }
        }
        if (recursiveTargets.isNotEmpty()) compilerReferences.addAll(listOf(EffectCore.invoke, EffectCore.function, EffectCore.bind))
        val ownPacket = listOf(sir.arguments).filter { it.typeParameters.isEmpty() && it.hasDependentPacket }
        val callTelescopes = ownPacket + directCalls.values.map { it.arguments } + recursiveTargets.map { peers.getValue(it).arguments } +
            virtualBySlot.values.map { it.arguments }
        val checkedCallPacketTypes = mutableSetOf<LymTerm>()
        val argumentAccessor = effectArgumentAccessor(compilerReferences)
        for (telescope in callTelescopes) {
            val valueCount = telescope.parameterTypes.size + telescope.entryObservations.size
            if (valueCount == 0) compilerReferences.add(CorePrelude.UNIT.child("unit"))
            if (valueCount > 1) compilerReferences.addAll(listOf(EffectCallOperands.pair,
                EffectCallOperands.pair.child("intro")))
            if (telescope.hasDependentPacket) {
                val sigma = EffectLoopArguments.sigma
                compilerReferences.addAll(listOf(sigma, sigma.child("intro"), argumentAccessor(sigma.child("first")),
                    argumentAccessor(sigma.child("second"))))
            }
            if (telescope.requirements.isNotEmpty()) {
                compilerReferences.addAll(listOf(subtype, subtype.child("intro")))
                checkedCallPacketTypes.addAll(telescope.closedPacketReferences(argumentAccessor))
            }
        }
        for (method in boundMethods.values) {
            if (method.signature.arguments.requirements.isNotEmpty()) {
                compilerReferences.addAll(listOf(subtype, subtype.child("intro")))
            }
            checkedCallPacketTypes.add(method.signatureFamily(argumentAccessor))
            checkedCallPacketTypes.addAll(method.packetTypes(argumentAccessor))
        }
        if (boundMethods.isNotEmpty() || callbackBindings.isNotEmpty()) {
            val signature = EffectBoundMethod.signatureType
            compilerReferences.addAll(listOf(effectArgumentProjection(signature.child("Arg")),
                effectArgumentProjection(signature.child("Ret"))))
        }
        val selectionFamilies = terminators.mapNotNull {
            when (it) {
                is SirEffectTerminator.Selection -> if (it.proposition != null) decisionFamily else CorePrelude.BOOL
                is SirEffectTerminator.Match -> {
                    val type = it.subjectType
                    if (type.maxUniverseParameterId >= 0) {
                        throw CoreKernelException("effectful match needs known subject universes")
                    }
                    val family = nominalTypeHead(kernel.whnf(CoreContext.empty, type))?.name
                        ?: throw CoreKernelException("effectful match needs a checked inductive subject")
                    checkReference(family)
                    val recursor = kernel.environment.lookupInductive(family)?.recursor
                        ?: throw CoreKernelException("effectful match needs the checked '$family' recursor")
                    checkReference(recursor.recursorName)
                    family
                }
                else -> null
            }
        }.toSet()
        for (family in selectionFamilies) {
            val recursor = kernel.environment.lookupInductive(family)?.recursor
                ?: throw CoreKernelException("effect control selection needs the checked '$family' recursor")
            compilerReferences.addAll(listOf(EffectCore.bind, recursor.recursorName))
        }
        for (request in fields) {
            val field = request.field
            val owner = findNominalClass(field.owner)
                ?: throw CoreKernelException("no checked nominal class '${field.owner}'")
            checkReference(field.owner)
            val member = owner.sourceField(field.spelling, memberOwner)
                ?: owner.projectionFields[field]?.takeIf {
                    request is SirEffectTerminator.ReadField && request.observation != null && field in owner.guardSlots
                }
                ?: throw CoreKernelException("no checked field '${field.owner}.${field.spelling}'")
            compilerReferences.add(owner.addressAccessor.name)
            compilerReferences.addAll(termDependencies(member.key, null))
        }
        for (request in terminators.filterIsInstance<SirEffectTerminator.ArraySlotRequest>()) {
            val owner = checkNotNull(findNominalClass(request.field.owner))
            compilerReferences.addAll(nominalArraySlotReferences)
            compilerReferences.add(owner.descriptor.name)
            owner.stable?.let { compilerReferences.add(it.metadataAccessor.name) }
        }
        if (terminators.any { it is SirEffectTerminator.IndexedRequest }) {
            val owner = findNominalClass(IndexedObjectOperand.preludeName)?.takeIf { it.indexed }
                ?: throw CoreKernelException("indexed request needs the installed Prelude indexed object")
            compilerReferences.addAll(indexedObjectReferences)
            compilerReferences.addAll(nominalArraySlotAddressReferences)
            compilerReferences.addAll(listOf(owner.descriptor.name, owner.addressAccessor.name))
        }
        if (allocations.isNotEmpty() || openAllocationOwners.isNotEmpty()) {
            compilerReferences.addAll(listOf(EffectCore.allocate, EffectCore.reference, EffectCore.objectValue,
                EffectCore.objectValue.child("intro"), EffectCore.nominalOrigin))
        }
        for (allocation in allocations.values) {
            compilerReferences.add(allocation.replyAddress.name)
            // Only generated constructor heads are privileged. Actual class arguments are ordinary source terms.
            for (term in listOfNotNull(allocation.descriptor, allocation.bodyConstructor, allocation.sourceReference,
                allocation.stableInitializer, allocation.virtualDescriptor)) {
                compilerReferences.add(checkNotNull(nominalTypeHead(term)).name)
            }
            for (slot in allocation.virtualSlots) for (projection in slot.ancestorMetadata) {
                compilerReferences.addAll(termDependencies(projection, null))
            }
        }
        if (openAllocationOwners.isNotEmpty()) {
            val replyAddress = checkNotNull(findRecordAccessor(EffectCore.reference.child("id")))
            compilerReferences.add(replyAddress.accessor)
            for (owner in openAllocationOwners) {
                compilerReferences.addAll(listOf(owner.descriptor.name, owner.bodyConstructor.name, owner.referenceConstructor.name))
                owner.bodyInitializer?.name?.let(compilerReferences::add)
                owner.stable?.initializer?.name?.let(compilerReferences::add)
            }
        }
        val escapingPeers = group?.let { it.escaping - it.normalClaims }.orEmpty()
        if (virtualMember != null && !access?.noEscape.isNullOrEmpty()) {
            throw CoreKernelException("#noescape is unavailable on a virtual slot")
        }
        fun checkBody(): CheckedEffectBody = checkEffectProgramCorrespondence(
            sir, checkNotNull(kernel.environment.lookup(definition.name)), kernel,
            { context, field, type -> findNominalField(field, type, memberOwner, context = context) }, allocations, callees,
            argumentAccessor, purePrograms,
            slotAt = { context, field, type -> findNominalArraySlot(context, field, type, memberOwner) },
            indexedSlotAt = { context, type -> findNominalArraySlot(context, null, type) }, indexedAt = ::findIndexedObject,
            guardProjectionAt = ::findGuardProjection,
            access = access, nominalAt = ::findNominalClass,
            invariantReentry = invariantReentry,
            peerProtection = group?.protections.orEmpty(),
            proofObservationFieldAt = { context, field, type -> findObservedField(context, field, type, memberOwner) },
            selectedIndexedAt = ::observedIndexedObject,
            entryObservationFieldAt = { context, field, type ->
                findObservedField(context, field, type, memberOwner.takeUnless { exported })
            },
            ghostParametersOf = ::findGhostParameters,
            loopWorkers = loopWorkers, peers = peers, peerArguments = group?.arguments.orEmpty(), escapingPeers = escapingPeers,
            runtimeGuardTargets = runtimeGuardTargets, exceptionViews = exceptionViews,
            exceptionUpcasts = exceptionUpcasts,
            failureUpcast = { source, target, signedOwner ->
                findExceptionUpcast(source, target, if (signedOwner == null) emptySet() else setOf(signedOwner))
            },
            stableFieldAt = { scope, type, field -> findStableField(scope, type, field, memberOwner) },
            nominalUpcast = { context, source, target -> findNominalUpcast(context, source, target) }, virtualCalls = virtualCalls,
            referenceIdentity = ::findReferenceIdentity,
            virtualBindings = virtualBindings, virtualBySlot = virtualBySlot, callbacks = callbackBindings, recordAccessor = ::findRecordAccessor,
            superTargets = superTargets,
            directCalls = directCalls, staticWorkers = staticWorkers,
            allocationAt = { scope, type -> findNominalAllocation(type, context = scope) },
            lambdaPureCall = ::executablePureCall, admittedCallees = admittedCallees,
            checkStaticFactReferences = { proposition, proof ->
                checkReferences(proposition, proof, compilerReferences = controlProofReferences)
            }, callbackFieldOwnerAt = { owner ->
                if (virtualMember == null && constructorOwner == null) findNominalClass(owner) else null
            }, calledFieldAdmissions = { target -> checkedCallees[target]?.fieldCallbackNormalAdmissions().orEmpty() },
            returnedCallbackDepths = checkedCallees.filterValues { it.returnsNormalClosure || it.returnedMeasuredField != null }
                .mapValues { (_, callee) -> if (callee.returnedMeasuredField == null) callee.returnedClosureDepth else 1 })
        val checksFailureViews = lexicalCarriers.isNotEmpty() ||
            coreException != null && terminators.any { it is SirEffectTerminator.Raise }
        val body = if (guardedCalls.isEmpty() && !checksFailureViews && inheritedDomains.isEmpty() && staticWorkers.isEmpty()) {
            installDefinition(definition, exported && virtualMember == null, exportEquation = false, checkedCompilerReferences = compilerReferences,
                checkedCallPacketTypes = checkedCallPacketTypes)
            checkBody()
        } else {
            lateinit var checkedBody: CheckedEffectBody
            installDefinition(definition, exported && virtualMember == null, exportEquation = false, checkedCompilerReferences = compilerReferences,
                checkedCallPacketTypes = checkedCallPacketTypes,
                checkGeneratedReferences = {
                    checkedBody = checkBody()
                    val inheritedBinders = if (inheritedDomains.isEmpty()) emptySet() else {
                        // Only the checked worker's inherited contract binders may use the root slot's scope.
                        val first = checkedBody.context.size - inheritedDomains.size
                        val positions = first until checkedBody.context.size
                        val checked = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<LymTerm, Boolean>())
                        generateSequence(definition.type) { (it as? LymTerm.Pi)?.codomain }
                            .forEachIndexed { index, binder -> if (index in positions) checked.add(binder) }
                        generateSequence(checkNotNull(definition.value)) { (it as? LymTerm.Lam)?.body }
                            .forEachIndexed { index, binder -> if (index in positions) checked.add(binder) }
                        checked
                    }
                    CheckedDefinitionReferences(checkedBody.failureViewReferences, checkedBody.runtimeGuardEliminations, inheritedBinders,
                        checkedBody.staticCallApplications)
                })
            checkedBody
        }
        val accessesVirtualSlots = boundedAccess != null && (body.calls.hasVirtualCalls ||
            checkedCallees.values.any { it.virtualAccessAdmissions.isNotEmpty() })
        val ordinaryNominalProof = group == null && body.workUniverse == level(0) && body.arguments.typeParameters.isEmpty() &&
            sir.universeParameters.isEmpty() && normalCallbackParameters(body.arguments).isEmpty() &&
            !sir.pure && (boundedAccess == null || accessesVirtualSlots) && postconditions.all { it is SirValuePost }
        val publicAdmissions = publicNominalAdmissions(body.arguments, sir.returnType, sir.universeParameters, noThrow, sir.pure,
            boundedAccess, postconditions, entry = exported && memberOwner == null && constructorOwner == null,
            accessesVirtualSlots = accessesVirtualSlots)
        publicAdmissions.forEach { compilerReferences.addAll(termDependencies(it.call.receiverAddress, null)) }
        for (admission in publicAdmissions) {
            val arguments = admission.call.arguments
            checkedCallPacketTypes.addAll(arguments.closedPacketReferences(argumentAccessor))
            if (arguments.parameterTypes.size > 1) compilerReferences.add(EffectCallOperands.pair)
        }
        val admitsNominalParameters = ordinaryNominalProof && !exported && memberOwner == null
        val parameterAdmissions = publicAdmissions.takeIf { ordinaryNominalProof }.orEmpty()
        val hasParameterVirtualCall = parameterAdmissions.isNotEmpty() || admitsNominalParameters &&
            body.calls.virtualCalls.any { it.nominalAdmission != null }
        val unsupportedVirtualNormal = noThrow && (virtualMethods.isEmpty() && !hasParameterVirtualCall || preparedGroup != null)
        if (body.calls.hasVirtualCalls && unsupportedVirtualNormal) {
            throw CoreKernelException("program '${sir.name}' needs checked contract composition for virtual slots")
        }
        if (accessesVirtualSlots && (memberOwner != null || !exported || parameterAdmissions.isEmpty())) {
            throw CoreKernelException("program '${sir.name}' needs a public parameter with checked virtual slot access")
        }
        val privateNominalTargets = admittedCallees.keys.filter { checkedCallees.getValue(it).publicNominalAdmissions.isEmpty() }
        if (privateNominalTargets.isNotEmpty() && (!ordinaryNominalProof || !noThrow || privateNominalTargets.any { it in boundTargets })) {
            throw CoreKernelException("program '${sir.name}' needs a #nothrow call with checked nominal arguments")
        }
        // An installed direct target has already justified its public alternatives.
        // A recursive peer has only the claims of the group being checked.
        val callbackCallees = callees.filterValues { normalCallbackParameters(it.arguments).isNotEmpty() }.keys +
            group?.arguments.orEmpty().filterValues { normalCallbackParameters(it).isNotEmpty() }.keys
        // A handler may consume every failure even though the body needs a failure carrier.
        // Control flow decides whether to *attempt* the local proof. Only certifyNormalExits
        // can discharge the callback premises, and the published upper bound is unchanged.
        val escapesWithoutProof by lazy(LazyThreadSafetyMode.NONE) {
            if (group != null) sir.name in group.escaping else
                effectRegionExitsAtCalls(sir.blocks) { invocation ->
                    body.calls.direct(invocation)?.escapingType != null
                }.mayEscape
        }
        val needsReceipts = body.calls.callbackInvocations.values.any { it.parameter != null } ||
            body.calls.directSites.any { it.target in callbackCallees }
        val localReceiptProof = !noThrow && needsReceipts && group == null && memberOwner == null &&
            constructorOwner == null && !escapesWithoutProof
        // The callback worker is registered as nonthrowing. Its exceptional replies
        // are unpacked by checked matches and raised at their actual payload type,
        // just like a guard's signed failure. Test these exits before admitting the
        // shared carrier, including the alternatives remaining after each catch.
        val escapes = !noThrow && escapesWithoutProof
        val admittedCarrier = carrier != null && installedExceptionLineage(carrier).any(declaredErrors::contains)
        if (escapes && !admittedCarrier) {
            val unadmitted = checkedExceptionExits(sir.blocks, body, { invocation ->
                val checked = body.calls.direct(invocation)
                if (invocation.target in peers) {
                    if (invocation.target !in checkNotNull(group).escaping) emptyList()
                    else peers.getValue(invocation.target).declaredExceptions + runtimeExceptionClass
                } else if (checked?.escapingType == null) {
                    emptyList()
                } else {
                    callees[invocation.target]?.contract?.exceptions ?: listOf(checked.escapingType.name)
                }
            }, ::installedExceptionLineage).firstOrNull { error -> installedExceptionLineage(error).none(declaredErrors::contains) }
            if (unadmitted != null) {
                val bound = if (sir.declaredExceptions.isEmpty()) "the implicit RuntimeException bound" else "its declared #throws bound"
                throw CoreKernelException("program '${sir.name}' may let '$unadmitted' escape outside $bound")
            }
        }
        // A lexical catch alone says nothing about a polymorphic worker's E.
        // Forwarding alternatives never supplies a normal-exit certificate.
        val acceptsCallbackExits = noThrow || localReceiptProof || group == null &&
            (declaredErrors.singleOrNull() == exceptionRoot || coreException != null && (admittedCarrier || escapes))
        if (!acceptsCallbackExits && body.calls.callbackInvocations.values.any { it.parameter != null }) {
            throw CoreKernelException("invoking an effect callback parameter needs a normal-exit proof to carry its receipt")
        }
        if (!noThrow && body.calls.callbackInvocations.values.any { it.fieldRead != null }) {
            throw CoreKernelException("invoking a callback read from a mutable field needs a checked #nothrow declaration")
        }
        if (!noThrow && body.calls.directSites.any { checkedCallees[it.target]?.fieldCallbackNormalAdmissions()?.isNotEmpty() == true }) {
            throw CoreKernelException("a call that admits callback fields needs a checked #nothrow declaration to carry their receipts")
        }
        if (callbackCallees.isNotEmpty()) for (call in body.calls.directSites) {
            if (call.target !in callbackCallees) continue
            val pending = call.target in peers && call.target !in checkNotNull(group).normalClaims
            if (!acceptsCallbackExits || pending || call !is SirEffectTerminator.Invoke) {
                throw CoreKernelException("call to '${call.target}' needs checked #nothrow argument receipts for the actual callbacks")
            }
        }
        compilerReferences.addAll(body.failureViewReferences)
        for (domain in inheritedDomains) compilerReferences.addAll(termDependencies(domain, null))
        val resultSort = kernel.whnf(body.context, kernel.infer(body.context, body.resultType)) as LymTerm.Sort
        val publicSort = sir.arguments.argumentSort.max(resultSort.level)
        val publicUniverse = effectPayloadUniverse(publicSort)
        val observationName = if (exported && !body.workUniverse.equivalentTo(publicUniverse)) {
            sir.name.child("\$publicObservation")
        } else null
        for ((_, iteration) in body.partialLoops) {
            val generated = if (body.runtimeGuardEliminations.isNotEmpty() || body.staticCallApplications.isNotEmpty()) {
                { CheckedDefinitionReferences(emptySet(), body.runtimeGuardEliminations, staticCallApplications = body.staticCallApplications) }
            } else null
            installDefinition(iteration, exported = false, exportEquation = false, checkedCompilerReferences = compilerReferences,
                checkedCallPacketTypes = checkedCallPacketTypes, checkGeneratedReferences = generated)
        }
        val linkedWorkers = CheckedLinkedWorkers(sir, body, checkedCallees)
        // Generated certificates specialize the checked packets and branches and can quote their types outside those sites.
        val allocationLayouts = if (postconditions.isEmpty() && observationName == null) emptySet() else buildSet {
            allocations.values.mapNotNullTo(this) { allocation ->
                allocation.separatedLayoutAt?.invoke(body.workUniverse)?.let { proof -> checkNotNull(nominalTypeHead(proof)).name }
            }
            openAllocationOwners.mapTo(this) { it.separatedFieldLayout.name }
        }
        val certificateReferences = if (body.runtimeGuardEliminations.isEmpty() && checkedCallPacketTypes.isEmpty() &&
            allocationLayouts.isEmpty() && staticWorkers.isEmpty()) {
            compilerReferences
        } else buildSet {
            addAll(compilerReferences)
            addAll(allocationLayouts)
            addAll(staticWorkers.keys)
            staticWorkers.values.forEach { addAll(it.proofReferences) }
            for (packet in checkedCallPacketTypes) termDependencies(packet, null).filterTo(this, ::publicName)
            for (references in body.runtimeGuardEliminations.values) {
                addAll(references.proposition)
                references.decisionStatic.forEach(::addAll)
                addAll(references.decisionProjections.values)
            }
            for (site in body.values.decisions.keys.filterIsInstance<SirEffectTerminator.Decide>()) {
                if (site.runtimeGuard != null) add((site.decision as SirValue.Call).name)
            }
        }
        // A private factory which only issues and returns a callback can prove its own completion
        // independently of what the callback will do when invoked.
        val localFactoryCompletion = !exported && group == null && linkedWorkers.directlyReturnedCallback() != null
        val provesTermination = terminating || localFactoryCompletion
        val source = CheckedEffectInterface(kernel, sir, body, noThrow, access, postconditions.dropLast(privatePostCount),
            terminating = provesTermination, exceptions = declaredErrors, errorBound = publicErrorBound)
        fun accessPolicyFor(parameters: List<LymTerm>, access: SirDeclaredAccess): CheckedAccessPolicy {
            val owner = memberOwner.takeUnless { exported }
            return checkedAccessPolicy(kernel, parameters, access, workUniverse = body.workUniverse,
                typeParameters = sir.arguments.typeParameters, indexedAt = ::observedIndexedObject, recordAccessor = ::findRecordAccessor,
                constructorResult = source.returnType.takeIf { constructorOwner != null },
                receiverAddressAt = { context, type -> findNominalAddress(context, type, checkVisibility = true) }) { context, identity, type ->
                findObservedField(context, identity, type, owner) ?: throw CoreKernelException(
                    "no checked field '${identity.owner}.${identity.spelling}' in field contract")
            }
        }
        val accessPolicy = boundedAccess?.let { accessPolicyFor(sir.parameterTypes, it) }
        if (virtualMember != null) checkVirtualInterface(checkNotNull(memberOwner), virtualMember.first, source, accessPolicy, virtualMember.second)
        val needsCompletion = provesTermination || body.proofPoints.hasHeapProof
        if (supplied != null && ((supplied.termination != null) != needsCompletion ||
                (!needsCompletion && supplied.completionPoints.isNotEmpty()))) {
            throw CoreKernelException("program '${sir.name}' has mismatched completion evidence")
        }
        // Check a plain assertion at every actual return from the prefix.
        // Its continuation need not promise termination.
        val checkReturns = !provesTermination && body.proofPoints.onlyValueAssertions
        // Check the heap directives and claims from the same completed run as the returned position.
        val jointHeapClaims = if (needsCompletion && !checkReturns) postconditions.mapIndexedNotNull { index, claim ->
            (claim as? SirHeapPost)?.let { IndexedValue(index, it) }
        } else emptyList()
        val jointValueClaims = if (terminating && observationName == null) postconditions.mapIndexedNotNull { index, claim ->
            (claim as? SirValuePost)?.let { IndexedValue(index, it) }
        } else emptyList()
        val pending = group?.measuredPeers
        if (pending != null) {
            if (body.proofPoints.hasHeapProof || jointHeapClaims.isNotEmpty() || parameterAdmissions.completionAdmissions().isNotEmpty() ||
                supplied?.completionPoints?.isNotEmpty() == true) {
                throw CoreKernelException("measured member '${sir.name}' needs a group proof for its heap or virtual obligations")
            }
            pending.workers.add(linkedWorkers)
            pending.references.addAll(certificateReferences)
            pending.references.add(sir.name)
        }
        // Validate the declared bounds even when this body only passes the callback through.
        for (path in source.callbackPaths()) path.recordProjections.forEach(::checkReference)
        val callbackPolicies = source.callbackAccessPolicies(::accessPolicyFor)
        fun proveAccess() = accessPolicy?.let {
            val invoked = body.calls.callbackInvocations.values.mapNotNullTo(sortedSetOf()) { site -> site.parameter }
            for (parameter in invoked) if (parameter !in callbackPolicies) {
                throw CoreKernelException("program '${sir.name}' needs a #reads/#modifies bound for callback argument ${parameter + 1}")
            }
            certifyDataAccess(kernel, linkedWorkers, it, certificateReferences, supplied?.dataAccess, callbackPolicies)
        }
        val completion = if (!needsCompletion || pending != null) null else try {
            certifyCompletion(kernel, linkedWorkers, certificateReferences, supplied, jointHeapClaims,
                parameterAdmissions.completionAdmissions(), provesTermination, source.contract, jointValueClaims, callbackPolicies,
                if (checkReturns) RunProof.Exit else RunProof.Completion)
        } catch (failure: CoreKernelException) {
            // A forbidden access may also hide a callee's entry observation.
            // Keep the original error and report an independent bound failure
            // alongside it. Replay stops at the first invalid certificate.
            if (supplied == null && accessPolicy != null) {
                try {
                    proveAccess()
                } catch (accessFailure: CoreKernelException) {
                    throw CoreKernelException("${failure.message}\n${accessFailure.message}", failure.missingDeclaration).also {
                        it.initCause(failure)
                        it.addSuppressed(accessFailure)
                    }
                }
            }
            throw failure
        }
        val termination = completion?.termination
        val jointAccess = pending?.takeIf { sir.name in it.jointAccess }
        val dataAccess = if (jointAccess == null) proveAccess() else null
        val accessLaw = if (jointAccess == null) dataAccess?.access else {
            jointAccess.policies[sir.name] = checkNotNull(accessPolicy)
            CheckedEffectAccess.Group(sir.name.child("\$dataAccess"), accessPolicy, group.identity)
        }
        // A straight-line implementation may need a local receipt even when its
        // public #throws admits more exits. Keep the public signature unchanged.
        val localCandidate = !exported && terminating ||
            sir.declaredExceptions.isNotEmpty() && virtualMember == null && constructorOwner == null
        val localNormal = localReceiptProof || localCandidate && group == null && sir.coreErrorType == null && sir.blocks.all { block ->
            when (block.end) {
                is SirEffectTerminator.Request, is SirEffectTerminator.Evaluate, is SirEffectTerminator.Return,
                SirEffectTerminator.ReturnUnit -> true
                else -> false
            }
        }
        if (!noThrow && !localNormal && supplied?.normalExits != null) {
            throw CoreKernelException("program '${sir.name}' has mismatched #nothrow evidence")
        }
        val normal = if (!noThrow && !localNormal) null else certifyNormalExits(kernel, linkedWorkers, certificateReferences,
            supplied?.normalExits, normalExitSearch, group, admitsNominalParameters, parameterAdmissions)
        val measuredField = certifyMeasuredFieldNormal(kernel, linkedWorkers,
            (normal?.normal as? CheckedEffectNormal.Linked)?.requirements, certificateReferences, supplied)
        val measuredCompletion = certifyMeasuredFieldCompletion(kernel, linkedWorkers, measuredField?.first?.field,
            certificateReferences, supplied)
        val mayIssue = noThrow && normal != null &&
            (body.calls.callbackSites.isNotEmpty() || linkedWorkers.callees.values.any { it.returnsNormalClosure })
        val returned = certifyClosureReceipt(kernel, linkedWorkers, certificateReferences, supplied, mayIssue, withValues = false)
        val depth = returned?.first?.takeIf { it.measuredField == null }?.depth
        val hasValues = depth != null && checkedCallbackShape(kernel, body.context, body.resultType, depth)?.hasTerminalValue(depth) == true
        val valueClosure = certifyClosureReceipt(kernel, linkedWorkers, certificateReferences, supplied, hasValues, withValues = true)
        val returnedCompletion = certifyReturnedClosureCompletion(kernel, linkedWorkers, source, returned?.first, certificateReferences, supplied)
        val purity = if (!sir.pure) null else certifyPurity(kernel, linkedWorkers, certificateReferences, supplied?.purity)
        val fieldPosts = mutableListOf<CheckedEffectFieldPost>()
        val valuePosts = mutableListOf<EffectValueCertificate>()
        val heapPosts = mutableListOf<LName>()
        val completedValues = completion?.goal?.valueProjections.orEmpty()
        val observesReturned = observationName == null && body.calls.callbackInvocations.values.any { it.origin is CheckedCallbackSource.Returned } &&
            linkedWorkers.callees.values.any { it.returnsContractedClosure || it.forwardsValueClosure }
        val valuePostLink = if (postconditions.indices.any { postconditions[it] is SirValuePost && it !in completedValues }) {
            prepareValuePostLink(linkedWorkers, certificateReferences)
        } else null
        val ensures = postconditions.mapIndexed { index, claim ->
            val saved = supplied?.postconditions?.get(index)
            try {
                when (claim) {
                    is SirFieldPost -> certifyFieldPost(kernel, linkedWorkers, fieldPosts.size, claim,
                        certificateReferences, saved).also { fieldPosts.add(it.post) }.certificate.proof
                    is SirValuePost -> {
                        val projected = completedValues[index]?.let { projection ->
                            projectCompletedValuePost(sir, index, checkNotNull(completion), projection, saved)
                        }
                        val observesHeapRead = observationName == null && valuePostLink == null && body.proofPoints.hasProjectedRead
                        val fromRun = if ((observesReturned || observesHeapRead) && projected == null) {
                            certifyRunValuePost(kernel, linkedWorkers, index, claim, certificateReferences, saved, source.contract, callbackPolicies)
                        } else null
                        (projected ?: fromRun ?: certifyValuePost(kernel, linkedWorkers, index, claim, certificateReferences, saved, valuePostLink))
                            .also(valuePosts::add).certificate.proof
                    }
                    is SirHeapPost -> {
                        val certificate = if (completion != null && !checkReturns) {
                            projectHeapPost(sir, index, checkNotNull(completion))
                        } else {
                            certifyHeapPost(kernel, linkedWorkers, index, claim, certificateReferences, saved, source.contract, callbackPolicies)
                        }
                        heapPosts.add(certificate.name)
                        certificate.proof
                    }
                }
            } catch (failure: CoreKernelException) {
                throw EffectPostconditionException(sir.name, index,
                    "program '${sir.name}' could not establish #ensures: ${failure.message}", failure)
            }
        }
        // These public observations follow from installed laws about the same worker and registry.
        val linkedPublicExit = normal?.linkedExit?.takeIf {
            observationName != null && !sir.pure && (boundedAccess == null || dataAccess?.linkedAccess != null) &&
                (postconditions.isEmpty() || (valuePostLink != null && valuePosts.size == postconditions.size)) &&
                // An issued handle is the public result. Its call payload can
                // have a higher rank than the handle, as can an input callback.
                // Project the linked invocation rather than hiding that reply.
                (body.calls.directSites.any { call -> call is SirEffectTerminator.Invoke && call.instance in body.registeredCalls } ||
                    it.judgment.nominalEntry == null && (returned != null || body.calls.callbackInvocations.isNotEmpty()))
        }
        val needsStoredProjection = observationName != null && linkedPublicExit == null
        if (supplied != null && (supplied.publicObservation != null) != needsStoredProjection) {
            throw CoreKernelException("program '${sir.name}' has mismatched public observation evidence")
        }
        val publicObservation = observationName?.let { name ->
            if (linkedPublicExit != null) {
                installPublicLinkedObservation(name, publicUniverse, linkedPublicExit, checkNotNull(normal).certificate.name,
                    dataAccess?.linkedAccess, valuePosts, valuePostLink, sir.universeParameters)
                null
            } else {
                installPublicFieldProjection(name, sir, body, publicUniverse, accessLaw?.policy, normal != null,
                    certificateReferences, supplied?.publicObservation)
            }
        }
        val sourceName = virtualMember?.first ?: sir.name
        if (exported) for (admission in (normal?.normal as? CheckedEffectNormal.Linked)?.requirements?.fieldAdmissions.orEmpty()) {
            checkPublicReferences(sourceName, LymTerm.Const(admission.field.owner))
            checkNotNull(findNominalClass(admission.field.owner)?.sourceField(admission.field.spelling))
        }
        val indexedCall = if (bundledPrelude && source.noThrow && source.terminating && virtualMember == null &&
            (memberOwner == null || memberOwner.indexed)) checkedIndexedCall(sir, direct = memberOwner != null) else null
        if (virtualMember?.second?.predecessor == null) {
            checkRuntimeBindings(sourceName, source.callSignature,
                source.arguments.typeParameters.map { it.type } + source.arguments.workerDomains, exported, sir.universeParameters,
                observationCount = source.arguments.entryObservations.size)
        }
        for ((position, shape) in source.arguments.callbackParameters) {
            val runtime = shape.requirements.any { it.runtime != null }
            if (!runtime && shape.entryObservations.isEmpty()) continue
            val prefix = (source.arguments.typeParameters.map { it.type } + source.arguments.parameterTypes.take(position))
                .fold(CoreContext.empty) { context, type -> context.extend(null, type) }
            if (shape.entryObservations.isNotEmpty()) {
                shape.checkEntryProjections(kernel, prefix, HeapObservationLayouts({ context, field, type ->
                    findObservedField(context, field, type, memberOwner.takeUnless { exported })
                }, ::findIndexedObject))
            }
            if (!runtime) continue
            val inputs = shape.callArguments()
            checkRuntimeBindings(sourceName, inputs.callSignature, inputs.workerDomains, exported, sir.universeParameters,
                observationCount = shape.entryObservations.size, prefix = prefix)
        }
        // The call can use checked proof points only while this worker's equation is in the caller's conversion scope.
        val staticLeaf = if (noThrow && memberOwner == null && constructorOwner == null && group == null &&
            sir.coreErrorType == null && sir.errorType == null && body.workUniverse == level(0) &&
            sir.universeParameters.isEmpty() && sir.arguments.typeParameters.isEmpty() &&
            normalCallbackParameters(sir.arguments).isEmpty() && publicAdmissions.isEmpty() &&
            terminators.none { end ->
                when (end) {
                    is SirEffectTerminator.Invocation, is SirEffectTerminator.InvokeCallback, is SirEffectTerminator.CallbackBinding,
                    is SirEffectTerminator.BindMethod, is SirEffectTerminator.Loop -> true
                    is SirEffectTerminator.AllocateObject -> end.virtualFactories.isNotEmpty()
                    else -> false
                }
            }) {
            val references = buildSet {
                addAll(certificateReferences)
                allocations.values.mapNotNullTo(this) { allocation ->
                    allocation.separatedLayoutAt?.invoke(body.workUniverse)?.let { proof -> checkNotNull(nominalTypeHead(proof)).name }
                }
                openAllocationOwners.mapTo(this) { it.separatedFieldLayout.name }
            }
            CheckedStaticEffectWorker(body.proofPoints.forStaticCall(), references)
        } else null
        effectPrograms[sourceName] = CheckedEffectProgram(
            sourceName, sir, source, body.registeredCalls.keys.mapTo(linkedSetOf(), EffectCallInstance::target), recursiveTargets,
            mayEscape = escapes, normalExits = normal?.normal, dataAccess = accessLaw, postconditions = fieldPosts.toList(),
            requests = body.requests, calls = body.calls, values = body.values, nominalOwner = memberOwner?.name, purity = purity?.purity,
            partialLoops = body.partialLoops.map { it.first }, hasPartialDeployment = hasPartialDeployment,
            recursiveGroup = group?.identity, hasRecursiveDeployment = hasRecursiveDeployment,
            virtualMethod = virtualMember?.second, publicObservation = observationName, typeSlots = body.typeSlots,
            constructorOwner = constructorOwner, termination = if (pending == null) termination?.name else sir.name.child("\$termination"),
            valuePostTheorems = valuePosts.map { it.certificate.name }, heapPostTheorems = heapPosts,
            indexedCall = indexedCall, staticLeaf = staticLeaf, publicNominalAdmissions = publicAdmissions,
            returnedClosure = returned?.first, measuredFieldNormal = measuredField?.first,
            measuredFieldCompletion = measuredCompletion?.first, returnedClosureCompletion = returnedCompletion?.first,
            returnedValueClosure = valueClosure?.first)
        if (virtualMember != null) {
            virtualWorkerNames.add(sir.name)
            localNames.remove(sir.name)
            recordName(sourceName, exported)
        }
        EffectProofs(normal?.let { EffectNormalProof(it.certificate.proof, it.usesUnprunedHandlers, returned?.second, measuredField?.second,
            measuredCompletion?.second, returnedCompletion?.second, valueClosure?.second) }, dataAccess?.certificate?.proof, ensures,
            purity?.certificate?.proof, publicObservation, termination?.proof, completion?.points.orEmpty())
    }

    /** The normal receipt and its value strengthening can have different
     * premises. Keep each root and its replay dependencies independent. */
    private fun certifyClosureReceipt(
        proofKernel: LymKernel, workers: CheckedLinkedWorkers, compilerReferences: Set<LName>, supplied: EffectProofs?,
        candidate: Boolean, withValues: Boolean,
    ): Pair<CheckedReturnedClosure, LymTerm>? {
        val name = workers.sir.name
        val references = if (candidate) (compilerReferences + returnedClosureReferences).toMutableSet() else mutableSetOf()
        val goal = if (candidate) returnedClosureGoal(proofKernel, workers, effectArgumentAccessor(references), withValues) else null
        val saved = if (withValues) supplied?.normalExits?.returnedValueClosure else supplied?.normalExits?.returnedClosure
        val kind = if (withValues) "returned callback value evidence" else "returned callback evidence"
        if (goal == null) {
            if (saved != null) throw CoreKernelException("program '$name' has mismatched $kind")
            return null
        }
        if (supplied != null && saved == null) throw CoreKernelException("program '$name' is missing its $kind")
        if (withValues) references.addAll(returnedValueReferences)
        if (goal.forwarded) {
            references.addAll(virtualNormalExitReferences)
            references.add(effectArgumentProjection(LName("lym.program.semantics.LiveState.table")))
        }
        addBoundNormalReferences(references, goal.requirements.factories, workers.body, workers.callees)
        goal.measuredField?.let { field ->
            references.addAll(measuredFieldCallbackReferences)
            references.addAll(field.layoutReferences)
        }
        val suffix = if (withValues) "\$returnedValueClosure" else "\$returnedClosure"
        val certificate = installEffectCertificate(name.child(suffix), goal.context, goal.proposition, references,
            saved, workers.sir.universeParameters, goal.prove)
        return CheckedReturnedClosure(certificate.name, goal.requirements, goal.measuredField, goal.depth) to certificate.proof
    }

    private fun certifyReturnedClosureCompletion(
        proofKernel: LymKernel, worker: CheckedLinkedWorkers, source: CheckedEffectInterface, returned: CheckedReturnedClosure?,
        compilerReferences: Set<LName>, supplied: EffectProofs?,
    ): Pair<ClosureCompletionCertificate, LymTerm>? {
        val saved = supplied?.normalExits?.returnedClosureCompletion
        val name = worker.sir.name.child("\$returnedClosureCompletion")
        if (returned?.depth == 1 && returned.measuredField == null &&
            EffectCallbackType.shape(source.returnType)?.hasRunContract == true && worker.directlyReturnedCallback() != null) {
            if (supplied != null && saved == null) throw CoreKernelException("program '${worker.sir.name}' is missing its returned contract proof")
            val references = (compilerReferences + returnedRunReferences + effectCompletionReferences +
                effectExitReferences + heapPostconditionReferences).toMutableSet()
            val admissions = NominalCompletionAdmissions(proofKernel, ::findNominalClass, true, references::add, ::findRecordAccessor)
            val layouts = HeapObservationLayouts({ context, identity, type ->
                findObservedField(context, identity, type)
            }, ::observedIndexedObject, references::add, ::findRecordAccessor, admissions)
            val goal = returnedRunGoal(proofKernel, worker, source, effectArgumentAccessor(references), admissions, layouts,
                heapPostReferenceRecorder(references))
            val certificate = installEffectCertificate(name, goal.context, goal.proposition, references, saved,
                worker.sir.universeParameters, goal.prove)
            return ReturnedContractCertificate(name, goal.requirements) to certificate.proof
        }
        if (supplied != null && saved == null) return null
        val references = (compilerReferences + returnedClosureCompletionReferences + effectCompletionReferences +
            returned?.measuredField?.layoutReferences.orEmpty()).toMutableSet()
        val goal = returned?.measuredField?.let {
            returnedClosureCompletionGoal(proofKernel, worker, effectArgumentAccessor(references))
        }
        if (goal == null) {
            if (saved != null) throw CoreKernelException("program '${worker.sir.name}' has mismatched returned callback completion evidence")
            return null
        }
        val certificate = installEffectCertificate(name, goal.context, goal.proposition, references, saved,
            worker.sir.universeParameters, goal.prove)
        return CheckedReturnedClosureCompletion(name, goal.field, goal.model, goal.requirements, worker.sir.universeParameters) to certificate.proof
    }

    private fun certifyMeasuredFieldNormal(
        proofKernel: LymKernel, worker: CheckedLinkedWorkers, requirements: LinkedWorkerRequirements?,
        compilerReferences: Set<LName>, supplied: EffectProofs?,
    ): Pair<CheckedMeasuredFieldNormal, LymTerm>? {
        val saved = supplied?.normalExits?.measuredFieldNormal
        if (supplied != null && saved == null) return null
        val closed = requirements?.let { it.calls.isEmpty() && it.factories.isEmpty() && it.loops.isEmpty() &&
            it.callbackParameters.isEmpty() && it.callbacks.isEmpty() && it.callbackAdapters.isEmpty() && it.nominalAdmissions.isEmpty() } == true
        val field = requirements?.fieldAdmissions?.singleOrNull()?.takeIf { closed }
        if (field == null && saved == null) return null
        val references = (compilerReferences + measuredFieldCallbackReferences + field?.layoutReferences.orEmpty()).toMutableSet()
        val goal = field?.let {
            references.add(effectArgumentProjection(LName("lym.program.semantics.LiveState.heap")))
            references.add(effectArgumentProjection(LName("lym.program.semantics.LiveState.table")))
            measuredFieldNormalGoal(proofKernel, worker, it, effectArgumentAccessor(references))
        }
        if (goal == null) {
            if (saved != null) throw CoreKernelException("program '${worker.sir.name}' has mismatched measured callback evidence")
            return null
        }
        val proof = if (saved != null) null else try {
            goal.prove()
        } catch (_: CoreKernelException) {
            // An ordinary field prerequisite can remain open when the worker does not make a measured reentry.
            return null
        }
        val name = worker.sir.name.child("\$measuredFieldNormal")
        val certificate = installEffectCertificate(name, goal.context, goal.proposition, references, saved,
            worker.sir.universeParameters) { checkNotNull(proof) }
        return CheckedMeasuredFieldNormal(certificate.name, field) to certificate.proof
    }

    private fun certifyMeasuredFieldCompletion(
        proofKernel: LymKernel, worker: CheckedLinkedWorkers, field: CheckedFieldCallbackAdmission?,
        compilerReferences: Set<LName>, supplied: EffectProofs?,
    ): Pair<CheckedMeasuredFieldCompletion, LymTerm>? {
        val saved = supplied?.normalExits?.measuredFieldCompletion
        if (supplied != null && saved == null) return null
        val model = field?.let { measuredFieldResultModel(proofKernel, worker, it) }?.takeIf { it.update != null }
        val publicModel = model?.authoredModel(worker.body)
        if (field == null || model == null || publicModel == null) {
            if (saved != null) throw CoreKernelException("program '${worker.sir.name}' has mismatched measured callback completion evidence")
            return null
        }
        val references = (compilerReferences + measuredCallbackCompletionReferences + measuredFieldPostReferences +
            effectCompletionReferences + field.layoutReferences).toMutableSet()
        val goal = measuredFieldCompletionGoal(proofKernel, worker, field, model, effectArgumentAccessor(references))
        val proof = if (saved != null) null else try {
            goal.prove()
        } catch (_: CoreKernelException) {
            return null
        }
        val name = worker.sir.name.child("\$measuredFieldCompletion")
        val certificate = installEffectCertificate(name, goal.context, goal.proposition, references, saved,
            worker.sir.universeParameters) { checkNotNull(proof) }
        val metadata = CheckedMeasuredFieldCompletion(name, field, publicModel, worker.body.typeSlots.size,
            worker.body.arguments.workerDomains.size, worker.sir.universeParameters)
        return metadata to certificate.proof
    }

    private fun certifyHeapPost(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, index: Int, claim: SirHeapPost,
        compilerReferences: Set<LName>, supplied: LymTerm?, contract: CallableContract, callbackPolicies: Map<Int, CheckedAccessPolicy>,
    ): EffectCertificate {
        val sir = linkedWorkers.sir
        checkReferences(claim.proposition)
        val references = (compilerReferences + effectCompletionReferences + heapPostconditionReferences + effectExitReferences +
            completionFrameReferences + returnedRunReferences + returnedValueReferences).toMutableSet()
        val admissions = NominalCompletionAdmissions(proofKernel, ::findNominalClass, true, references::add, ::findRecordAccessor)
        val layouts = HeapObservationLayouts({ context, identity, type ->
            findObservedField(context, identity, type)
        }, ::observedIndexedObject, references::add, ::findRecordAccessor, admissions)
        val name = sir.name.child("\$heapPost\$$index")
        val goal = effectCompletionGoal(proofKernel, linkedWorkers, effectArgumentAccessor(references), supplied, admissions,
            recordCalledPost = heapPostReferenceRecorder(references), recordFrame = { recordAccessReferences(references, it) },
            heapPosts = listOf(IndexedValue(index, claim)) to layouts, includeReturnedPosition = claim.observesResult,
            runProof = RunProof.Exit, ownContract = contract, callbackPolicies = callbackPolicies)
        return installEffectCertificate(name, goal.context, goal.proposition, references, supplied,
            sir.universeParameters, goal.prove)
    }

    private fun heapPostReferenceRecorder(references: MutableSet<LName>): (SirHeapPost) -> Unit = { postcondition ->
        termDependencies(postcondition.proposition, null).filterTo(references, ::publicName)
    }

    private fun certifyCompletion(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers,
        compilerReferences: Set<LName>, supplied: EffectProofs?, heapClaims: List<IndexedValue<SirHeapPost>>,
        virtualAdmissions: List<CheckedNominalAdmission>, publishesTermination: Boolean, contract: CallableContract,
        valueClaims: List<IndexedValue<SirValuePost>>, callbackPolicies: Map<Int, CheckedAccessPolicy>, runProof: RunProof,
    ): EffectCompletionCertificates = try {
        val sir = linkedWorkers.sir
        val body = linkedWorkers.body
        val observesHeap = body.proofPoints.hasHeapProof || heapClaims.isNotEmpty() || contract.entryReceivers().isNotEmpty() ||
            linkedWorkers.callees.values.any { it.returnsContractedClosure || it.forwardsValueClosure ||
                it.sourceInterface.contract.entryReceivers().isNotEmpty() } ||
            // The same completed run must carry the actual callee's postcondition
            // for a direct, bound or callback invocation, even for value-only goals.
            valueClaims.isNotEmpty() && (body.calls.directSites.any() || body.calls.callbackInvocations.isNotEmpty()) ||
            body.calls.callbackInvocations.values.any { site ->
                site.parameter?.let { body.arguments.callbackParameters[it]?.bounds?.terminating } == true
            }
        val references = (compilerReferences + effectCompletionReferences +
            if (observesHeap) heapPostconditionReferences + completionFrameReferences else emptySet()).toMutableSet()
        if (linkedWorkers.callees.values.any { it.forwardsValueClosure }) references.addAll(returnedValueReferences)
        if (linkedWorkers.callees.values.any { it.returnsContractedClosure }) {
            references.addAll(returnedRunReferences + effectExitReferences + readNominalFieldInEqualHeap)
        }
        if (runProof == RunProof.Exit) references.addAll(effectExitReferences)
        val returnedCompletions = body.registeredCalls.keys.mapNotNull { call ->
            (linkedWorkers.callee(call.target) as? CheckedEffectProgram)?.returnedClosureCompletion as? CheckedReturnedClosureCompletion
        }
        if (returnedCompletions.isNotEmpty()) {
            references.addAll(returnedClosureCompletionReferences + readNominalFieldInEqualHeap)
            returnedCompletions.forEach { references.addAll(it.field.layoutReferences) }
        }
        if (valueClaims.isNotEmpty()) {
            references.addAll(linkedNormalValuePostReferences + linkedCompletedNormalValuePost)
        }
        val accessor = effectArgumentAccessor(references)
        val calledVirtualAdmissions = body.registeredCalls.keys.asSequence().map { it.target }.distinct()
            .map(linkedWorkers::callee).filter { it.sourceInterface.terminating }
            .flatMap { it.publicNominalAdmissions.completionAdmissions() }.toList()
        if (body.calls.hasVirtualCalls || body.calls.hasVirtualBindings || virtualAdmissions.isNotEmpty() ||
            calledVirtualAdmissions.isNotEmpty()) {
            references.addAll(virtualCompletionReferences + virtualSlotCompletionReferences)
        }
        calledVirtualAdmissions.forEach { references.addAll(termDependencies(it.call.receiverAddress, null)) }
        for (admission in calledVirtualAdmissions.distinctBy { it.call.slot }) {
            references.addAll(termDependencies(admission.call.arguments.argumentType(accessor), null))
        }
        val admissions = NominalCompletionAdmissions(proofKernel, ::findNominalClass, observesHeap, references::add, ::findRecordAccessor)
        val layouts = if (observesHeap) HeapObservationLayouts({ context, identity, type ->
            findObservedField(context, identity, type)
        }, ::observedIndexedObject, references::add, ::findRecordAccessor, admissions) else null
        val name = sir.name.child(if (publishesTermination) "\$termination" else "\$heapProof")
        val hasHeapProof = body.proofPoints.hasHeapProof
        val saved = supplied?.termination
        val points = mutableListOf<LymTerm>()
        val savePoint = if (hasHeapProof) completionPointSaver(proofKernel, name, references, sir.universeParameters,
            points, supplied?.completionPoints) else null
        for ((_, claim) in heapClaims) checkReferences(claim.proposition)
        for ((_, claim) in valueClaims) checkReferences(claim.proposition)
        val goal = effectCompletionGoal(proofKernel, linkedWorkers, accessor, saved, admissions,
            recordCalledPost = heapPostReferenceRecorder(references), recordFrame = { recordAccessReferences(references, it) },
            heapPosts = heapClaims.takeIf { it.isNotEmpty() }?.let { it to checkNotNull(layouts) },
            heapLayouts = layouts, savePoint = savePoint, includeReturnedPosition = heapClaims.isNotEmpty(),
            runProof = runProof, virtualAdmissions = virtualAdmissions, ownContract = contract,
            valuePosts = valueClaims, callbackPolicies = callbackPolicies)
        if (saved != null && hasHeapProof) {
            val root = closeEffectCertificate(goal.context, goal.prove(), LymTerm::Lam)
            if (!kernel.typeQueries().hasSameStructure(root, saved)) {
                throw CoreKernelException("completion root does not match the checked worker")
            }
        }
        val certificate = installEffectCertificate(name, goal.context, goal.proposition, references, saved,
            sir.universeParameters, goal.prove)
        if (supplied != null && points.size != supplied.completionPoints.size) {
            throw CoreKernelException("unused completion point in the supplied worker proof")
        }
        EffectCompletionCertificates(certificate, goal, references, points)
    } catch (failure: EffectPostconditionException) {
        throw failure
    } catch (failure: CoreKernelException) {
        val obligation = when {
            publishesTermination -> "#terminating"
            runProof == RunProof.Exit -> "its checks after calls"
            else -> "its heap proof obligations"
        }
        throw CoreKernelException("program '${linkedWorkers.sir.name}' could not establish $obligation: ${failure.message}").also {
            it.initCause(failure)
        }
    }

    private fun projectHeapPost(sir: SirEffectFunction, index: Int, completion: EffectCompletionCertificates): EffectCertificate {
        val projection = completion.goal.heapProjections.getValue(index)
        val context = completion.goal.context
        val proof = applyConstant(completion.termination.name, sir.universeParameters.map(::universeParam),
            (context.size - 1 downTo 0).map(::bound))
        return installEffectCertificate(sir.name.child("\$heapPost\$$index"), context, projection.proposition,
            completion.references, null, sir.universeParameters) { projection.prove(proof) }
    }

    private fun projectCompletedValuePost(
        sir: SirEffectFunction, index: Int, completion: EffectCompletionCertificates,
        projected: CompletedValueProjection, supplied: LymTerm?,
    ): EffectValueCertificate {
        val scope = completion.goal.context
        val proof = applyConstant(completion.termination.name, sir.universeParameters.map(::universeParam),
            (scope.size - 1 downTo 0).map(::bound))
        val projection = projected.observation
        val certificate = installEffectCertificate(sir.name.child("\$valuePost\$$index"), projected.context, projection.proposition,
            completion.references + completion.termination.name, supplied, sir.universeParameters) { projection.prove(proof) }
        return EffectValueCertificate(certificate, projected.predicate)
    }

    private fun certifyPurity(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, compilerReferences: Set<LName>, supplied: LymTerm?,
    ): EffectPurityCertificate {
        val sir = linkedWorkers.sir
        val body = linkedWorkers.body
        val name = sir.name.child("\$purity")
        return try {
            val requirements = linkedPurityRequirements(body)
            val checked = if (requirements == null) {
                val context = body.context
                val system = linkedWorkers.systemAt(context)
                val error = linkedWorkers.errorAt(context)
                val worker = effectWorker(sir.name, context)
                installEffectCertificate(name, context, purityCondition(system, error, body.resultType, worker, body.workUniverse),
                    compilerReferences + purityReferences + portablePurityReferences, supplied, sir.universeParameters) {
                    provePortablePurity(proofKernel, linkedWorkers)
                }
            } else {
                val references = (compilerReferences + purityReferences + linkedPurityReferences).toMutableSet()
                val goal = linkedPurityGoal(proofKernel, linkedWorkers, requirements, effectArgumentAccessor(references))
                installEffectCertificate(name, goal.context, goal.proposition, references, supplied, sir.universeParameters, goal.prove)
            }
            EffectPurityCertificate(checked, CheckedEffectPurity(checked.name, requirements))
        } catch (failure: CoreKernelException) {
            throw CoreKernelException("program '${sir.name}' could not establish #pure: ${failure.message}").also {
                it.initCause(failure)
            }
        }
    }

    private fun certifyNormalExits(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers,
        compilerReferences: Set<LName>, supplied: EffectNormalProof?, normalExitSearch: ScopedProofSearch?, group: PreparedEffectGroup?,
        admitsNominalParameters: Boolean, entryAdmissions: List<CheckedNominalAdmission>,
    ): EffectNormalCertificate {
        val sir = linkedWorkers.sir
        val body = linkedWorkers.body
        val callees = linkedWorkers.callees
        val name = sir.name.child("\$normalExits")
        val callbackParameters = normalCallbackParameters(body.arguments)
        val peerCallbacks = group?.arguments.orEmpty().mapValues { (_, arguments) -> normalCallbackParameters(arguments) }
        fun namedCallbackParameters(name: LName): List<Int> =
            peerCallbacks[name] ?: if (name in callees) linkedWorkers.callbackParameters(name) else emptyList()
        fun install(prunedHandlers: Set<SirEffectTerminator.Handling>): EffectNormalCertificate {
            val calls = normalExitRequirements(sir.blocks, body, groupWorker = group != null,
                prunedHandlers = prunedHandlers, callbackParameters = callbackParameters,
                namedCallbackParameters = ::namedCallbackParameters, admitsNominalParameters = admitsNominalParameters,
                entryAdmissions = entryAdmissions,
                namedNominalAdmissions = { if (it in callees) linkedWorkers.nominalAdmissions(it) else emptyList() },
                namedFieldAdmissions = { if (it in callees) linkedWorkers.fieldAdmissions(it) else emptyList() })
            if (calls != null) {
                val conditionalNamed = calls.linked.calls.any { namedCallbackParameters(it.target).isNotEmpty() }
                if (group != null) {
                    val references = (compilerReferences + normalExitReferences + groupNormalExitReferences).toMutableSet()
                    val goals = groupNormalExitGoals(
                        proofKernel, linkedWorkers, group.workers, group.arguments, group.normalClaims, calls,
                        ::namedCallbackParameters, effectArgumentAccessor(references))
                    val workerPremises = goals.inOrder().mapNotNull { it.calls.workerPremises }
                    if (workerPremises.any { it.returnedCalls.isNotEmpty() }) references.addAll(returnedClosureReferences)
                    if (workerPremises.isNotEmpty()) {
                        references.addAll(linkedConditionReferences + linkedNormalExitReferences + boundNormalExitReferences)
                        addBoundNormalReferences(references, workerPremises.flatMap { it.factories }.distinct(), body, callees)
                    }
                    if (workerPremises.any { it.callbacks.isNotEmpty() || it.callbackAdapters.isNotEmpty() || it.calls.isNotEmpty() ||
                            it.callbackParameters.isNotEmpty() }) {
                        references.addAll(callbackNormalExitReferences)
                    }
                    return certifyGroupNormalExits(name, goals, references, supplied?.term)
                }
                val requirements = calls.linked
                val references = (compilerReferences + normalExitReferences + linkedNormalExitReferences).toMutableSet()
                if (requirements.returnedCalls.isNotEmpty()) {
                    references.addAll(returnedClosureReferences)
                    for (target in requirements.returnedCalls) {
                        val field = linkedWorkers.callee(target.target).returnedMeasuredField ?: continue
                        references.addAll(measuredFieldCallbackReferences)
                        references.addAll(field.layoutReferences)
                    }
                }
                if (body.proofPoints.hasPackedFailureReply || hasRestoredFailurePackets(sir) || hasDiscardedRawExits(sir)) {
                    references.addAll(linkedConditionReferences)
                }
                if (requirements.callbacks.isNotEmpty() || requirements.callbackAdapters.isNotEmpty() || callbackParameters.isNotEmpty() ||
                    requirements.fieldCallbacks || conditionalNamed) {
                    references.addAll(linkedConditionReferences)
                    references.addAll(callbackNormalExitReferences)
                    references.addAll(boundNormalExitReferences)
                }
                val virtualEvidence = body.calls.hasVirtualCalls || requirements.nominalCalls.isNotEmpty()
                val nominalEvidence = requirements.nominalAdmissions.isNotEmpty() || requirements.nominalCalls.isNotEmpty()
                val observesState = virtualEvidence || requirements.returnedCalls.isNotEmpty()
                if (observesState || nominalEvidence || requirements.fieldCallbacks) references.add(effectArgumentProjection(liveHeapProjection))
                if (observesState) {
                    references.addAll(virtualNormalExitReferences)
                    references.add(effectArgumentProjection(LName("lym.program.semantics.LiveState.table")))
                }
                if (requirements.fieldCallbacks) {
                    references.addAll(fieldCallbackNormalReferences)
                    references.add(effectArgumentProjection(LName("lym.program.semantics.LiveState.table")))
                    requirements.fieldAdmissions.flatMapTo(references, CheckedFieldCallbackAdmission::layoutReferences)
                    for (target in requirements.calls) {
                        linkedWorkers.fieldAdmissions(target.target).flatMapTo(references, CheckedFieldCallbackAdmission::layoutReferences)
                    }
                }
                if (nominalEvidence) {
                    references.addAll(nominalNormalReferences)
                    for (target in requirements.nominalCalls) {
                        linkedWorkers.nominalAdmissions(target.target).forEach { references.addAll(termDependencies(it.call.receiverAddress, null)) }
                    }
                }
                if (requirements.factories.isNotEmpty()) {
                    references.addAll(boundNormalExitReferences)
                    addBoundNormalReferences(references, requirements.factories, body, callees)
                }
                if (requirements.loops.isNotEmpty()) {
                    references.addAll(recursiveLoopNormalReferences)
                    for (ordinal in requirements.loops) references.add(body.partialLoops[ordinal].first.name)
                }
                val goal = linkedNormalExitGoal(proofKernel, linkedWorkers, requirements,
                    effectArgumentAccessor(references), prunedHandlers)
                val exit = goal.exit
                val checked = installEffectCertificate(name, exit.context, exit.proposition, references, supplied?.term,
                    sir.universeParameters, goal.prove)
                return EffectNormalCertificate(checked, CheckedEffectNormal.Linked(checked.name, requirements),
                    CertifiedLinkedExit(exit, references))
            } else {
                val control = needsPortableControlNormal(sir)
                val system = linkedWorkers.systemAt(body.context)
                val error = linkedWorkers.errorAt(body.context)
                val worker = effectWorker(sir.name, body.context)
                val operands = listOf(system, error, body.resultType, worker)
                val rank = listOf(body.workUniverse)
                val proposition = applyConstant(workerNormalExits, rank, operands)
                val references = compilerReferences + normalExitReferences + if (control) portableControlNormalReferences else emptySet()
                val checked = installEffectCertificate(name, body.context, proposition, references, supplied?.term, sir.universeParameters) {
                    if (control) provePortableControlNormal(proofKernel, linkedWorkers, normalExitSearch, prunedHandlers)
                    else {
                        val evidence = proveNormalExitCondition(proofKernel, body.context, system, error, body.resultType,
                            body.computation, normalExitSearch, body.workUniverse)
                        applyConstant(checkedWorkerNormalExits, rank, operands + evidence)
                    }
                }
                return EffectNormalCertificate(checked, CheckedEffectNormal.Portable(checked.name))
            }
        }
        return try {
            // Group and stateful virtual-dispatch proofs still quantify over authored handler continuations.
            val prunedHandlers = if (group == null && !body.calls.hasVirtualCalls) {
                body.proofPoints.unreachableHandlers
            } else emptySet()
            when {
                supplied?.usesUnprunedHandlers == true -> install(emptySet()).copy(usesUnprunedHandlers = true)
                supplied != null || prunedHandlers.isEmpty() -> install(prunedHandlers)
                else -> try {
                    install(prunedHandlers)
                } catch (unproved: HandlerExclusionUnproved) {
                    // The stronger reply observation may not have a proof rule for this prefix yet.
                    try {
                        install(emptySet()).copy(usesUnprunedHandlers = true)
                    } catch (_: CoreKernelException) {
                        throw unproved.failure
                    }
                }
            }
        } catch (failure: CoreKernelException) {
            throw CoreKernelException("program '${sir.name}' could not establish #nothrow: ${failure.message}").also {
                it.initCause(failure)
            }
        }
    }

    private fun addBoundNormalReferences(
        references: MutableSet<LName>, factories: List<LName>, body: CheckedEffectBody, callees: Map<LName, EffectCallBinding>,
    ) {
        for (target in factories) {
            if (body.calls.boundSignatures.getValue(target).allocationSlot != null) continue
            val callee = callees.getValue(target) as? CheckedEffectProgram ?: continue
            references.add(target)
            callee.normalExits?.let { references.add(it.theorem) }
        }
    }

    private fun certifyGroupNormalExits(
        name: LName, goals: GroupNormalExitGoals, references: Set<LName>, supplied: LymTerm?,
    ): EffectNormalCertificate {
        val (calls, member) = goals.member
        val normal = CheckedEffectNormal.Group(GroupNormalWorker(name, calls), goals.iterations.mapValues { (loop, goal) ->
            GroupNormalWorker(loop.child("\$normalExits"), goal.calls)
        })
        if (goals.iterations.isEmpty()) {
            val checked = installEffectCertificate(name, member.context, member.proposition, references, supplied, prove = member.prove)
            return EffectNormalCertificate(checked, normal)
        }

        // A single archive proof carries the independent worker telescopes of this declaration.
        val theorems = listOf(name) + normal.iterations.values.map { it.theorem }
        val goalsInOrder = goals.inOrder().map { it.goal }
        val statements = goalsInOrder.map { closeEffectCertificate(it.context, it.proposition, LymTerm::Pi) }
        val and = LName("lym.logic.And")
        val types = groupNormalStatementTails(goals, statements)
        val loopReferences = references + goals.iterations.keys + setOf(preludeName("lym.program.computation.resumeLoopIteration"),
            preludeName("lym.program.computation.continueLoopIteration"))
        val bundle = installEffectCertificate(name.child("\$workers"), CoreContext.empty, types.first(), loopReferences, supplied) {
            val proofs = goalsInOrder.map { closeEffectCertificate(it.context, it.prove(), LymTerm::Lam) }
            var proof = proofs.last()
            for (index in proofs.lastIndex - 1 downTo 0) {
                proof = applyConstant(and.child("intro"), emptyList(), listOf(statements[index], types[index + 1], proofs[index], proof))
            }
            proof
        }
        var remaining: LymTerm = LymTerm.Const(bundle.name)
        for ((index, theorem) in theorems.withIndex()) {
            val projection = if (index == theorems.lastIndex) remaining else {
                val operands = listOf(statements[index], types[index + 1], remaining)
                remaining = applyConstant(and.child("right"), emptyList(), operands)
                applyConstant(and.child("left"), emptyList(), operands)
            }
            installEffectCertificate(theorem, CoreContext.empty, statements[index],
                loopReferences + setOf(bundle.name, and.child("left"), and.child("right")), supplied = null) { projection }
        }
        return EffectNormalCertificate(bundle, normal)
    }

    private fun groupNormalStatementTails(
        goals: GroupNormalExitGoals,
        statements: List<LymTerm> = goals.inOrder().map { closeEffectCertificate(it.goal.context, it.goal.proposition, LymTerm::Pi) },
    ): List<LymTerm> {
        val and = LName("lym.logic.And")
        val tails = ArrayList<LymTerm>(statements.size)
        var remainder = statements.last()
        tails.add(remainder)
        for (index in statements.lastIndex - 1 downTo 0) {
            remainder = applyConstant(and, emptyList(), listOf(statements[index], remainder))
            tails.add(remainder)
        }
        return tails.asReversed()
    }

    private fun recordAccessReferences(references: MutableSet<LName>, known: CheckedAccessPolicy) {
        for (address in known.addressTerms) references.addAll(termDependencies(address, null))
        for (field in known.fields.values) {
            references.addAll(termDependencies(field.addressAccessor, field.key))
            references.addAll(termDependencies(field.type, null))
        }
        if ((known.contract.reads.orEmpty() + known.contract.modifies.orEmpty()).any { it.selector != null }) {
            references.addAll(nominalArraySlotAddressReferences)
        }
    }

    private fun certifyDataAccess(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, policy: CheckedAccessPolicy,
        compilerReferences: Set<LName>, supplied: LymTerm?, callbackPolicies: Map<Int, CheckedAccessPolicy>,
    ): EffectAccessCertificate {
        val sir = linkedWorkers.sir
        val name = sir.name.child("\$dataAccess")
        val references = (compilerReferences + effectConditionReferences + fieldAccessReferences).toMutableSet()
        return try {
            val forwarded = linkedWorkers.body.registeredCalls.keys.mapNotNull { instance ->
                val callee = linkedWorkers.callee(instance.target)
                if (callee.virtualAccessAdmissions.isEmpty()) null else instance to ForwardedVirtualAccess(callee)
            }.toMap()
            val forwardedNames = forwarded.keys.mapTo(hashSetOf(), EffectCallInstance::target)
            for ((target, callee) in linkedWorkers.callees) {
                if (callee.virtualAccessAdmissions.isNotEmpty() && target !in forwardedNames) {
                    throw CoreKernelException("call to '$target' needs a direct invocation with the actual virtual receiver receipts")
                }
            }
            val virtual = (linkedWorkers.body.calls.virtualCalls.map { it.call } +
                forwarded.values.flatMap { it.admissions }.map { it.call }).distinct()
                .associateWith(::checkedVirtualAccess)
            val policies = listOf(policy) + callbackPolicies.values +
                linkedWorkers.callees.values.flatMap { listOfNotNull(it.accessPolicy) + it.callbackPolicies.values } +
                virtual.values.map { it.policy }
            for (known in policies) recordAccessReferences(references, known)
            val accessor = effectArgumentAccessor(references)
            val forwardedCallbacks = linkedWorkers.body.registeredCalls.keys.any { linkedWorkers.callee(it.target).callbackPolicies.isNotEmpty() }
            val invoked = linkedWorkers.body.calls.callbackInvocations.values.mapNotNull { it.parameter }.toSet()
            val active = if (forwardedCallbacks) callbackPolicies else callbackPolicies.filterKeys { it in invoked }
            val goal = if (virtual.isEmpty()) fieldAccessGoal(proofKernel, linkedWorkers, policy, accessor, active) else {
                references.addAll(virtualFieldAccessReferences)
                if (forwarded.isNotEmpty()) references.addAll(linkedCallReferences)
                virtual.values.forEach { it.view?.references?.let(references::addAll) }
                virtualFieldAccessGoal(proofKernel, linkedWorkers, policy, accessor, forwarded, virtual::getValue)
            }
            val linked = goal.linked
            if (linked != null && (linked.requirements.callbacks.isNotEmpty() || linked.requirements.callbackAdapters.isNotEmpty() ||
                    linked.requirements.callbackAccess.isNotEmpty() || linked.requirements.calls.any {
                        linkedWorkers.callee(it.target).callbackPolicies.isNotEmpty()
                    })) {
                references.addAll(callbackFieldAccessReferences)
            }
            if (linked != null && linked.requirements.factories.isNotEmpty()) {
                references.addAll(boundFieldAccessReferences)
                for (target in linked.requirements.factories) {
                    (linked.calls.factory(target).callee as? CheckedEffectProgram)?.dataAccess?.let {
                        references.add(target)
                        references.add(it.theorem)
                    }
                }
            }
            val range = goal.rangeValidity
            val certificate = if (range == null) {
                installEffectCertificate(name, goal.context, goal.proposition, references, supplied, sir.universeParameters, goal.prove)
            } else {
                val and = LName("lym.logic.And")
                val pair = listOf(range.proposition, goal.proposition)
                val ranged = installEffectCertificate(sir.name.child("\$accessRange"), goal.context,
                    applyConstant(and, emptyList(), pair), references, supplied, sir.universeParameters) {
                    applyConstant(and.child("intro"), emptyList(), pair + listOf(range.prove(), goal.prove()))
                }
                installEffectCertificate(name, goal.context, goal.proposition, references + ranged.name, supplied = null,
                    universeParameters = sir.universeParameters) {
                    applyConstant(and.child("right"), emptyList(), pair + effectWorker(ranged.name, goal.context))
                }
                ranged
            }
            val linkedAccess = linked?.let { CertifiedLinkedAccess(name, it.calls, goal.context, goal.proposition, references) }
            EffectAccessCertificate(certificate, CheckedEffectAccess.Worker(name, policy, linked?.requirements, goal.virtualAdmissions,
                callbackPolicies, ConstructorAllocation.from(linkedWorkers, policy)), linkedAccess)
        } catch (failure: CoreKernelException) {
            throw CoreKernelException("program '${sir.name}' could not establish #reads/#modifies: ${failure.message}").also {
                it.initCause(failure)
            }
        }
    }

    private fun effectArgumentProjection(projection: LName): LName =
        findRecordAccessor(projection)?.accessor
            ?: throw CoreKernelException("direct invocation needs the checked '$projection' projection")

    private fun effectArgumentAccessor(references: MutableSet<LName>): (LName) -> LName = { projection ->
        effectArgumentProjection(projection).also { references.add(it) }
    }

    private fun checkedFieldPostcondition(
        arguments: EffectArgumentTelescope, result: LymTerm, claim: SirFieldPost,
        resolve: (CoreContext, NominalFieldName, LymTerm) -> NominalFieldOperand,
    ): CheckedFieldPostcondition {
        val place = claim.field
        val paths = CheckedFieldPaths(kernel, arguments.parameterTypes, arguments.typeParameters, resolve)
        val path = paths.resolve(SirHeapReceiver.Parameter(place.parameter), listOf(place.field))
        if (claim.kind == SirFieldPostKind.RESULT && !kernel.isTypeDefEq(paths.scope, path.field.type, result)) {
            throw CoreKernelException("postcondition field type differs from the checked return type")
        }
        return CheckedFieldPostcondition(claim, path)
    }

    private fun certifyFieldPost(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, index: Int, claim: SirFieldPost,
        compilerReferences: Set<LName>, supplied: LymTerm?,
    ): EffectFieldCertificate {
        val sir = linkedWorkers.sir
        val body = linkedWorkers.body
        val callees = linkedWorkers.callees
        val condition = checkedFieldPostcondition(sir.arguments, sir.returnType, claim,
            resolve = { context, identity, type ->
                findNominalField(identity, type, context = context) ?: throw CoreKernelException(
                    "no checked field '${identity.owner}.${identity.spelling}' in field contract")
            })
        val values = body.arguments.decodeOperands(body.arguments.workerDomains.indices.map { index ->
            bound(body.arguments.workerDomains.lastIndex - index)
        }, body.typeSlots.map(body.context::termAt))
        val observation = condition.at(values.values, values.generics)
        val old = claim.kind == SirFieldPostKind.OLD
        val initial = if (old) body.context.extend("old", observation.type) else body.context
        fun matchingField(post: CheckedFieldPostcondition): Boolean =
            kernel.isDefEq(CoreContext.empty, LymTerm.Const(LName("lym.program.heap.ObjectFieldKey")),
                post.field.key, condition.field.key)
        val clausesByDeclaration = mutableMapOf<LName, List<Int>>()
        fun matchingClauses(target: LName): List<Int> = clausesByDeclaration.getOrPut(target) {
            val posts = callees.getValue(target).fieldPostconditions
            posts.indices.filter { matchingField(posts[it]) }
        }
        val direct = body.registeredCalls.keys.associateWith { matchingClauses(it.target) }
        val bound = body.calls.directSites.filterIsInstance<SirEffectTerminator.InvokeBound>().map { it.target }
            .distinct().associateWith(::matchingClauses)
        val directTargets = direct.keys.mapTo(linkedSetOf(), EffectCallInstance::target)
        val normalTargets = (directTargets + bound.filterValues { it.isNotEmpty() }.keys)
            .filterTo(linkedSetOf()) { callees.getValue(it).sourceInterface.noThrow }
        val normal = direct.keys.filterTo(linkedSetOf()) {
            it.target in normalTargets || body.registeredCalls.getValue(it).outcomeCarrier != null
        }
        val factoryNormals = normalTargets.intersect(bound.keys) + bound.keys.filter {
            body.calls.boundSignatures[it]?.outcomeCarrier != null
        }
        val linked = if (body.factorySlots.isEmpty() && direct.isEmpty()) null else
            LinkedFieldPostRequirements(direct, body.factorySlots.keys.toList(), normal, factoryNormals, bound)
        val references = (compilerReferences + fieldPostReferences).toMutableSet()
        fun includeField(operand: NominalFieldOperand) {
            references.addAll(termDependencies(operand.addressAccessor, operand.key))
            references.addAll(termDependencies(operand.type, null))
        }
        includeField(condition.field)
        if (EffectCore.continueAfterCleanupIndexed in compilerReferences) references.addAll(cleanupFieldPostReferences)
        val accessor = effectArgumentAccessor(references)
        val calls = linked?.let { requirements ->
            references.addAll(linkedFieldPostReferences)
            for (target in requirements.worker.factories) {
                val callee = callees.getValue(target)
                if (callee is CheckedEffectProgram) references.add(target)
                for (ordinal in bound[target].orEmpty()) {
                    includeField(callee.fieldPostconditions[ordinal].field)
                    (callee as? CheckedEffectProgram)?.postconditions?.getOrNull(ordinal)?.let { references.add(it.theorem) }
                }
            }
            LinkedWorkerCalls.prepare(initial, linkedWorkers, requirements.worker, accessor) { _, reference, callee ->
                for (ordinal in requirements.direct.getValue(reference.instance)) {
                    includeField(callee.fieldPostconditions[ordinal].field)
                }
                registeredFieldPostBundle(reference, callee, requirements, accessor).type
            }
        }
        val context = calls?.context ?: initial
        val added = context.size - body.context.size
        val entryOld = if (old) bound(added - 1) else null
        val system = linkedWorkers.systemAt(context)
        val error = linkedWorkers.errorAt(context)
        val result = body.resultAt(context)
        val reached = observation.map { it.weaken(added) }
        val worker = effectWorker(sir.name, body.context).weaken(added)
        val name = sir.name.child("\$ensures\$$index")
        val registry = calls?.registry()
        val proposition = nominalFieldPostType(context, system, error, result, worker, reached, entryOld, registry, body.workUniverse)
        val certificate = installEffectCertificate(name, context, proposition, references, supplied, sir.universeParameters) {
            val code = linkedWorkers.entry(added)
            proveNominalFieldPost(proofKernel, context, system, error, result, code, reached, entryOld, registry,
                linked, accessor, body.workUniverse)
        }
        return EffectFieldCertificate(certificate, CheckedEffectFieldPost(condition, name, linked))
    }

    private fun effectWorker(name: LName, context: CoreContext): LymTerm {
        val declared = checkNotNull(kernel.environment.lookup(name))
        return applyConstant(name, declared.universeParameters.map(::universeParam), (context.size - 1 downTo 0).map { bound(it) })
    }

    private fun prepareValuePostLink(
        linkedWorkers: CheckedLinkedWorkers, compilerReferences: Set<LName>,
    ): PreparedValuePostLink? {
        val body = linkedWorkers.body
        val callees = linkedWorkers.callees
        fun hasValuePost(target: LName): Boolean =
            callees.getValue(target).sourceInterface.postconditions.any { it is SirValuePost }
        val targets = body.registeredCalls.keys.filter { hasValuePost(it.target) }
        val bound = body.calls.directSites.filterIsInstance<SirEffectTerminator.InvokeBound>().map { it.target }.toSet()
        val boundPosts = bound.filterTo(linkedSetOf(), ::hasValuePost)
        val invoked = body.calls.callbackInvocations.values.mapNotNullTo(mutableSetOf()) { it.parameter }
        val parameters = body.arguments.callbackParameters.filter { (index, shape) ->
            index in invoked && shape.valuePosts().isNotEmpty()
        }.keys.toList()
        val callbacks = body.calls.callbackBindings.keys.toList()
        if (targets.isEmpty() && boundPosts.isEmpty() && parameters.isEmpty() && callbacks.isEmpty()) return null
        val references = (compilerReferences + normalExitReferences + normalValuePostReferences +
            linkedNormalValuePostReferences + linkedCallReferences + registeredValuePostReferences).toMutableSet()
        val factories = body.factorySlots.keys.toList()
        if (factories.isNotEmpty()) references.addAll(boundValuePostReferences)
        for (target in factories) if (callees[target] is CheckedEffectProgram) references.add(target)
        for (target in targets.mapTo(linkedSetOf(), EffectCallInstance::target) + boundPosts) {
            for (postcondition in callees.getValue(target).sourceInterface.postconditions.filterIsInstance<SirValuePost>()) {
                termDependencies(postcondition.proposition, null).filterTo(references, ::publicName)
            }
        }
        if (parameters.isNotEmpty() || callbacks.isNotEmpty()) references.addAll(callbackNormalExitReferences)
        if (callbacks.isNotEmpty()) references.add(selectedClosureObservedExit)
        val requirements = LinkedWorkerRequirements(targets, factories, callbacks = callbacks,
            callbackParameters = parameters, factoryValuePosts = boundPosts)
        val calls = LinkedWorkerCalls.prepareValuePosts(body.context, linkedWorkers, requirements, effectArgumentAccessor(references))
        return PreparedValuePostLink(calls, references)
    }

    /** Receipts of returned handles and reads of updated storage both
     * need the actual run. Keep the public conclusion a value law. */
    private fun certifyRunValuePost(
        proofKernel: LymKernel, workers: CheckedLinkedWorkers, index: Int, claim: SirValuePost, compilerReferences: Set<LName>,
        supplied: LymTerm?, contract: CallableContract, callbackPolicies: Map<Int, CheckedAccessPolicy>,
    ): EffectValueCertificate? {
        checkReferences(claim.proposition)
        val references = (compilerReferences + effectCompletionReferences + effectExitReferences + completionFrameReferences +
            returnedRunReferences + heapPostconditionReferences + returnedValueReferences).toMutableSet()
        val admissions = NominalCompletionAdmissions(proofKernel, ::findNominalClass, true, references::add, ::findRecordAccessor)
        val layouts = HeapObservationLayouts({ context, identity, type ->
            findObservedField(context, identity, type)
        }, ::observedIndexedObject, references::add, ::findRecordAccessor, admissions)
        val goal = effectCompletionGoal(proofKernel, workers, effectArgumentAccessor(references), supplied, admissions,
            recordCalledPost = heapPostReferenceRecorder(references), recordFrame = { recordAccessReferences(references, it) },
            heapLayouts = layouts, runProof = RunProof.Exit, ownContract = contract, valuePosts = listOf(IndexedValue(index, claim)),
            callbackPolicies = callbackPolicies)
        val value = goal.valueProjections[index] ?: return null
        val name = workers.sir.name.child("\$valuePost\$$index")
        val certificate = installEffectCertificate(name, value.context, value.observation.proposition, references, supplied,
            workers.sir.universeParameters) { value.observation.prove(goal.prove()) }
        return EffectValueCertificate(certificate, value.predicate)
    }

    private fun certifyValuePost(
        proofKernel: LymKernel, linkedWorkers: CheckedLinkedWorkers, index: Int, claim: SirValuePost,
        compilerReferences: Set<LName>, supplied: LymTerm?, link: PreparedValuePostLink?,
    ): EffectValueCertificate {
        val sir = linkedWorkers.sir
        val body = linkedWorkers.body
        checkReferences(claim.proposition)
        val context = link?.calls?.context ?: body.context
        val added = context.size - body.context.size
        val authoredSlots = body.typeSlots + (body.context.size - sir.arguments.workerDomains.size until body.context.size)
        if (claim.proposition.maxLooseBVarIndex > authoredSlots.size) {
            throw CoreKernelException("normal postcondition uses a binding outside the authored signature")
        }
        val actualArguments = authoredSlots.map { bound(context.size - it) } + bound(0)
        val result = body.resultAt(context)
        val predicate = LymTerm.Lam("result", result, claim.proposition.instantiateArguments(actualArguments))
        val system = linkedWorkers.systemAt(context)
        val error = linkedWorkers.errorAt(context)
        val worker = effectWorker(sir.name, body.context).weaken(added)
        val registry = link?.calls?.registry()
        val universe = body.workUniverse
        val statement = if (link == null) normalValuePostType(system, error, result, worker, predicate, universe) else
            linkedNormalValuePostType(system, error, result, link.calls.tableAt(context), link.calls.baseAt(context), worker,
                predicate, universe)
        val references = link?.references ?: (compilerReferences + normalExitReferences + normalValuePostReferences)
        val name = sir.name.child("\$valuePost\$$index")
        val certificate = installEffectCertificate(name, context, statement, references, supplied, sir.universeParameters) {
            proveNormalValuePost(proofKernel, context, system, error, result, linkedWorkers.entry(added), predicate, universe, registry)
        }
        return EffectValueCertificate(certificate, predicate)
    }

    private fun installPublicLinkedObservation(
        name: LName, publicUniverse: CoreLevel, checked: CertifiedLinkedExit, normal: LName,
        access: CertifiedLinkedAccess?, posts: List<EffectValueCertificate>,
        valueLink: PreparedValuePostLink?, universes: List<Int>,
    ) {
        val exit = checked.judgment
        val accessCalls = access?.calls
        // The access telescope already binds values frozen at entry. Specialize the other laws to
        // its worker arguments and registry and retain those frozen inputs in the prefix proposition.
        val normalAt = accessCalls?.let {
            val context = checkNotNull(access).context
            exit.calls.withSharedRegistry(context, it.tableAt(context), it.baseAt(context))
        }
        val normalContext = normalAt?.first ?: exit.context
        val table = accessCalls?.tableAt(normalContext) ?: exit.table
        val base = accessCalls?.baseAt(normalContext) ?: exit.base
        val (context, valueArguments) = valueLink?.calls?.withSharedRegistry(normalContext, table, base)
            ?: (normalContext to emptyList())
        val added = context.size - normalContext.size
        fun atObservation(term: LymTerm): LymTerm = (normalAt?.let { term.instantiateArguments(it.second) } ?: term).weaken(added)
        val operands = exit.operands.map(::atObservation)
        val normalProof = atObservation(effectWorker(normal, exit.context))
        val workerPosts = posts.map { post ->
            val predicate = post.predicate.instantiateArguments(valueArguments) as LymTerm.Lam
            LinkedValuePost(predicate, applyConstant(post.certificate.name, universes.map(::universeParam), valueArguments))
        }
        val value = conjoinLinkedValuePosts(workerPosts, exit.universe, operands)
        val callable = LName("lym.program.semantics.callable")
        val (law, rule) = if (value == null) {
            callable.child("UnrestrictedLinkedWorkerPublicExitPost") to callable.child("unrestrictedLinkedWorkerPublicExitPost")
        } else {
            callable.child("LinkedWorkerPublicValueExitPost") to callable.child("linkedWorkerPublicValueExitPost")
        }
        val levels = listOf(publicUniverse, exit.universe)
        val exitType = applyConstant(law, levels, operands + listOfNotNull(value?.predicate))
        val prefix = access?.let {
            val scope = it.context
            val depth = context.size - scope.size
            it.proposition.weaken(depth) to effectWorker(it.theorem, scope).weaken(depth)
        }
        val and = LName("lym.logic.And")
        val expected = if (prefix == null) exitType else applyConstant(and, emptyList(), listOf(prefix.first, exitType))
        val references = buildSet {
            addAll(checked.references)
            addAll(valueLink?.references.orEmpty())
            addAll(posts.map { it.certificate.name })
            addAll(listOf(law, rule, normal))
            if (access != null) {
                addAll(access.references)
                addAll(listOf(and, and.child("intro"), access.theorem))
            }
        }
        installEffectCertificate(name, context, expected, references, null, universes) {
            val exitProof = applyConstant(rule, levels, operands + listOfNotNull(value?.predicate, normalProof, value?.law))
            if (prefix == null) exitProof else {
                applyConstant(and.child("intro"), emptyList(), listOf(prefix.first, exitType, prefix.second, exitProof))
            }
        }
    }

    private fun installPublicFieldProjection(
        name: LName, sir: SirEffectFunction, body: CheckedEffectBody, publicUniverse: CoreLevel, policy: CheckedAccessPolicy?, normal: Boolean,
        references: Set<LName>, supplied: EffectObservationProof?,
    ): EffectObservationProof {
        val access = policy?.contract
        val places = (access?.reads.orEmpty() + access?.modifies.orEmpty()).distinct()
        val parameter = places.firstOrNull()?.parameter
        if (!normal || places.any { it.parameter != parameter || it.root.projections.isNotEmpty() || it.selection != null || it.selector != null || it.fields.size != 1 }) {
            throw CoreKernelException("public higher-universe worker '${sir.name}' needs a checked nonthrowing observation with no requests or direct fields on one receiver")
        }
        val operands = places.map { place ->
            checkNotNull(policy).fields.getValue(place.fields.single() to sir.parameterTypes[place.parameter])
        }.distinctBy { it.key }
        val (context, receiver) = if (parameter == null) {
            // With no fields, the correspondence holds at any address and cannot witness a field request.
            body.context.extend("receiver", LymTerm.Const(CorePrelude.NAT)) to bound(0)
        } else {
            body.context to LymTerm.App(operands.first().addressAccessor, bound(sir.arguments.workerDomains.lastIndex - parameter))
        }
        val added = context.size - body.context.size
        val system = bound(context.size - 1)
        val error = sir.coreErrorType?.weaken(added) ?: bound(context.size - 2)
        val result = body.resultAt(context)
        val footprint = SharedFieldFootprint(operands, publicUniverse)
        val projection = if (supplied == null) {
            projectSharedFields(kernel, context, system, error, result, body.proofPoints.entry(added), receiver, footprint,
                body.workUniverse, publicUniverse)
        } else null
        val computation = supplied?.computation ?: checkNotNull(projection).publicComputation
        val statement = applyConstant(sharedFieldComputation, listOf(publicUniverse, body.workUniverse),
            listOf(system, LymTerm.Const(CorePrelude.NOTHING), error, result, receiver, footprint.term,
                computation, effectWorker(sir.name, body.context).weaken(added)))
        val allowed = references + sharedFieldProjectionReferences + operands.flatMap { termDependencies(it.addressAccessor, it.key) }
        val certificate = installEffectCertificate(name, context, statement, allowed, supplied?.proof, sir.universeParameters) {
            checkNotNull(projection).proof
        }
        return EffectObservationProof(computation, certificate.proof)
    }

    private fun installEffectCertificate(
        name: LName, context: CoreContext, proposition: LymTerm, compilerReferences: Set<LName>, supplied: LymTerm?,
        universeParameters: List<Int> = emptyList(),
        prove: () -> LymTerm,
    ): EffectCertificate {
        val statement = closeEffectCertificate(context, proposition, LymTerm::Pi)
        val (type, value) = if (supplied == null) {
            shareSubterms(listOf(statement, closeEffectCertificate(context, prove(), LymTerm::Lam)))
        } else listOf(statement, supplied)
        val references = compilerReferences.toMutableSet()
        kernel.environment.lookupInductive(CorePrelude.BOOL)?.let { bool ->
            references.add(CorePrelude.BOOL)
            references.add(bool.recursor.recursorName)
            references.addAll(bool.constructors.map { it.name })
        }
        installTheorem(UncheckedDeclaration(name, type, value, universeParameters = universeParameters),
            exported = false, checkedCompilerReferences = references)
        return EffectCertificate(name, value)
    }

    private fun completionPointSaver(
        proofKernel: LymKernel, owner: LName, references: Set<LName>, universes: List<Int>,
        points: MutableList<LymTerm>, supplied: List<LymTerm>?,
    ): SaveCompletionPoint {
        val checked = mutableSetOf<LName>()
        val levels = universes.map(::universeParam)
        return object : SaveCompletionPoint {
            override fun candidate(offset: Int): LymTerm? = supplied?.getOrNull(points.size + offset)
            override fun save(context: CoreContext, proposition: LymTerm, reconstructed: Boolean, prove: () -> LymTerm): LymTerm {
                checkpoint()
                val index = points.size
                val name = owner.child("\$completionPoint\$$index")
                val proof = if (supplied == null) prove() else {
                    val candidate = supplied.getOrNull(index) ?: throw CoreKernelException("missing completion point $index")
                    if (reconstructed && !kernel.typeQueries().hasSameStructure(prove(), candidate)) {
                        throw CoreKernelException("completion point $index does not match the checked worker")
                    }
                    if (!reconstructed && termDependencies(candidate, null).any {
                        ".\$completionPoint\$" in it.value && it !in checked
                    }) throw CoreKernelException("completion point $index uses evidence outside its worker")
                    candidate
                }
                val closed = closeCompletionPoint(context, proposition, proof)
                installEffectCertificate(name, CoreContext.empty, closed.proposition, references, null, universes) { closed.proof }
                if (proofKernel !== kernel) proofKernel.importFrom(kernel)
                points += proof
                checked += name
                return applyConstant(name, levels, closed.arguments)
            }
        }
    }

    private fun closeEffectCertificate(
        context: CoreContext, term: LymTerm, bind: (String?, LymTerm, LymTerm) -> LymTerm,
    ): LymTerm = (0 until context.size).fold(term) { inner, index ->
        val entry = checkNotNull(context.lookup(index))
        bind(entry.nameHint, entry.type, inner)
    }

    /** The checked rule owns its generated operations; only the quotient family is exported. */
    fun quotient(signature: UncheckedDeclaration, exported: Boolean = true): Unit = submit {
        if (!bundledPrelude) throw CoreKernelException("the quotient rule requires bundled Prelude installation")
        checkReferences(signature.type)
        for (binding in kernel.checkPreludeQuotient(signature)) {
            recordName(binding, exported && binding == signature.name)
        }
    }

    /** Retain the source boundary between an indexed constructor's static parameters and its value fields. */
    fun registerConstructorParameters(name: LName, authored: Map<LName, Int>) {
        ensureOpen()
        checkConstructorParameters(name, authored)
    }

    private fun checkConstructorParameters(name: LName, authored: Map<LName, Int>) {
        val family = kernel.environment.lookupInductive(name)?.takeIf { it.indexCount > 0 } ?: return
        for (case in family.recursor.constructorCases) {
            if (case.inductiveName != family.name) continue
            val count = authored[case.constructorName] ?: continue
            if (count !in family.parameterCount..family.parameterCount + case.fieldCount ||
                findGhostParameters(case.constructorName).any { it < count }) {
                throw CoreKernelException("invalid static parameter prefix for constructor '${case.constructorName}'")
            }
            if (count > family.parameterCount) constructorParameters[case.constructorName] = count
        }
    }

    private fun installGhostParameters(families: Sequence<LInductiveClass>, declared: Map<LName, Set<Int>>) {
        if (declared.isEmpty()) return
        val pending = declared.toMutableMap()
        for (family in families) for (case in family.recursor.constructorCases) {
            val constructor = case.constructorName
            val positions = java.util.Set.copyOf(pending.remove(constructor) ?: continue)
            if (positions.any { it !in family.parameterCount until family.parameterCount + case.fieldCount }) {
                throw CoreKernelException("ghost field position outside the checked constructor '$constructor'")
            }
            if (positions.isNotEmpty()) ghostParameters[constructor] = positions
            if (pending.isEmpty()) return
        }
        throw CoreKernelException("ghost fields of unknown constructor '${pending.keys.first()}'")
    }

    fun inductive(
        inductive: UncheckedInductive,
        exported: Boolean = true,
        hiddenMembers: Set<LName> = emptySet(),
        ghostParameters: Map<LName, Set<Int>> = emptyMap(),
    ): Unit = inductives(UncheckedInductiveBlock(listOf(inductive)),
        if (exported) setOf(inductive.name) else emptySet(), hiddenMembers, ghostParameters)

    private fun checkInductiveFamilies(block: UncheckedInductiveBlock): List<LInductiveClass> {
        for (inductive in block.inductives) {
            checkReferences(inductive.type)
            for (constructor in inductive.constructors) checkReferences(constructor.type)
        }
        kernel.checkInductiveBlock(block, checkpoint)
        return block.inductives.map { checkNotNull(kernel.environment.lookupInductive(it.name)) }
    }

    fun inductives(
        block: UncheckedInductiveBlock,
        exportedFamilies: Set<LName>,
        hiddenMembers: Set<LName>,
        ghostParameters: Map<LName, Set<Int>>,
    ): Unit = submit {
        val families = checkInductiveFamilies(block)
        installGhostParameters(families.asSequence(), ghostParameters)
        val exportRecursors = hiddenMembers.isEmpty() && families.all { it.name in exportedFamilies }
        for (family in families) registerInductive(family, family.name in exportedFamilies, exportRecursors, hiddenMembers)
    }

    private fun registerInductive(family: LInductiveClass, exported: Boolean, exportRecursor: Boolean, hiddenMembers: Set<LName>) {
        recordName(family.name, exported)
        for (constructor in family.constructors) recordName(constructor.name, exported && constructor.name !in hiddenMembers)
        if (family is LRecordClass) {
            for (projection in family.projectionNames) recordName(projection, exported && projection !in hiddenMembers)
            for (accessor in installRecordAccessors(family, kernel, findGhostParameters(family.constructors.single().name))) {
                recordAccessors[accessor.projection] = accessor
                recordAccessors[accessor.accessor] = accessor
                equations.add(accessor.accessor)
            }
        }
        recordName(family.recursor.recursorName, exportRecursor)
        family.nestedRecursor?.let { nested ->
            recordName(nested.recursorName, exportRecursor && nested.traversalRecursors.all(::publicName))
        }
    }

    /** A class owns a single source binding. The generated Core layout is part of that installation. */
    fun nominalClass(name: LName, fields: List<Pair<String, LymTerm>>, exported: Boolean = true): Unit =
        nominalClass(name, NominalClassRecipe.mutableFields(fields), exported)

    fun nominalClass(name: LName, recipe: NominalClassRecipe, exported: Boolean = true) {
        installNominalDeclaration(name, recipe, exported, declaresVirtualSlots = false)
        checkReferenceProtocolImplementation(nominalClasses.getValue(name))
    }

    private fun installNominalDeclaration(
        name: LName, recipe: NominalClassRecipe, exported: Boolean, declaresVirtualSlots: Boolean,
    ) {
        val indexed = bundledPrelude && name == IndexedObjectOperand.preludeName
        val constructorCandidate = name.child("\$construct").takeIf {
            indexed || (exported || recipe.observations.any { it.invariant }) && !declaresVirtualSlots &&
                recipe.mutableOnly && recipe.parameters.isNotEmpty() && recipe.parameters.all { it.privateToOwner } &&
                kernel.isEffectStaticParameterTelescope(recipe.typeParameters)
        }
        val owner = installNominalClassLayout(name, recipe, exported, declaresVirtualSlots, constructorCandidate, indexed)
        val constructor = owner.opaqueConstructor
        if (constructor != null) {
            val parameters = owner.typeParameters
            val context = parameters.fold(CoreContext.empty) { scope, binding -> scope.extend(binding.nameHint, binding.type) }
            val type = parameters.indices.reversed().fold(LymTerm.Const(name, owner.referenceConstructor.levels) as LymTerm) { head, index ->
                LymTerm.App(head, bound(index))
            }
            val allocation = checkNotNull(findNominalAllocation(type, context = context))
            val parameterSorts = allocation.argumentTypes.map {
                (kernel.whnf(context, kernel.infer(context, it)) as LymTerm.Sort).level.normalize()
            }
            val (sir, definition) = nominalConstructorWorker(
                constructor, allocation, parameters, recipe.universeParameters, parameterSorts, owner.initializationRequirements(),
            )
            // Allocation initializes a fresh cell. Its checked worker does not read or
            // write any existing place, even when an argument is itself a reference.
            installEffectProgram(sir, definition, exported = false, noThrow = true,
                access = SirDeclaredAccess(emptyList(), emptyList()),
                postconditions = owner.initializationPosts(sir.arguments), supplied = null, constructorOwner = owner.name,
                terminating = true)
            val source = effectPrograms.getValue(constructor).sourceInterface
            checkNominalConstructorSignature(owner, source)
            if (exported) checkPublicEffectInterface(constructor, source)
        }
    }

    private fun installNominalClassLayout(
        name: LName, recipe: NominalClassRecipe, exported: Boolean, declaresVirtualSlots: Boolean, constructor: LName?, indexed: Boolean,
    ): CheckedNominalClass = submit {
        for (binding in recipe.typeParameters) {
            checkReferences(binding.type)
            if (exported) checkPublicReferences(name, binding.type)
        }
        for ((_, type) in recipe.parameters) {
            checkReferences(type)
            if (exported) checkPublicReferences(name, type, declaringType = name.takeIf { recipe.mutableOnly })
        }
        for (property in recipe.observations) {
            checkReferences(property.type)
            checkReferences(property.body)
            for (snapshot in property.snapshots) for (step in snapshot.projections) {
                checkReference(step)
                if (exported && !property.privateToOwner) checkPublicReferences(name, LymTerm.Const(step), component = "logical property")
            }
            if (exported && !property.privateToOwner) {
                checkPublicReferences(name, property.type, component = "logical property")
                checkPublicReferences(name, property.body, component = "logical property")
            }
        }
        for (member in recipe.referenceProtocol?.members.orEmpty()) {
            checkReferences(member.type)
            if (exported) checkPublicReferences(name, member.type)
        }
        val parent = recipe.parent?.let { inheritance ->
            checkReferences(inheritance.type)
            if (exported) checkPublicReferences(name, inheritance.type)
            val context = recipe.typeParameters.fold(CoreContext.empty) { scope, binder -> scope.extend(binder.nameHint, binder.type) }
            val parentType = kernel.whnf(context, inheritance.type)
            val head = nominalTypeHead(parentType) ?: throw CoreKernelException("class '$name' needs a checked nominal parent type")
            if (parentType != inheritance.type) {
                checkReference(head.name)
                if (exported) checkPublicReferences(name, parentType)
            }
            val layout = findNominalClass(head.name)
                ?: throw CoreKernelException("class '$name' has no checked parent '${head.name}'")
            for (argument in inheritance.arguments) checkReferences(argument)
            layout to parentType
        }
        val installed = installNominalClass(name, recipe, parent?.first, parent?.second, kernel,
            checkLayoutTheorem = { admitTheorem(it) },
            snapshots = NominalSnapshotLayouts(kernel, ::findNominalClass, ::findRecordAccessor),
            declaresVirtualSlots = declaresVirtualSlots, opaqueConstructor = constructor, indexed = indexed,
            bundledPrelude = bundledPrelude)
        registerNominalLayout(installed)
        recordName(name, exported)
        opaque.addAll(installed.parentInitializers)
        equations.addAll(installed.layoutEquations)
        installed
    }

    /** Install a class and its exact member declarations in the same source-file fork. */
    fun <T> nominalClassWithMembers(
        name: LName, recipe: NominalClassRecipe, exported: Boolean, members: List<NominalMemberDeclaration>,
        build: (NominalMemberScope) -> T,
    ): List<T> {
        ensureOpen()
        check(outer != null) { "a nominal member group belongs to one source declaration" }
        try {
            val names = members.map { it.spelling }
            if (members.isEmpty() || names.distinct().size != names.size || recipe.observations.any { it.spelling in names } ||
                names.any { it.isBlank() || it.any { char -> char in ".$/\\" || char.isWhitespace() || char.isISOControl() } } ||
                !exported && members.any { it.exported }) {
                throw CoreKernelException("invalid member declarations for class '$name'")
            }
            if (exported && members.any { it.kind.virtual && !it.exported }) {
                throw CoreKernelException("virtual members of public class '$name' need public slot signatures")
            }
            installNominalDeclaration(name, recipe, exported, declaresVirtualSlots = members.any { it.kind.virtual })
            val owner = nominalClasses.getValue(name)
            if (owner.referenceProtocol != null) {
                throw CoreKernelException("reference protocol '$name' only declares pure signatures")
            }
            if (hasNominalAncestor(name, exceptionRoot, checkVisibility = false)) {
                throw CoreKernelException("class '$name' needs an ordinary nominal layout for these member declarations")
            }
            return members.map { member ->
                val memberName = name.child(member.spelling)
                val slot = resolveVirtualMethod(owner, memberName, member.kind, member.exported)
                if (slot != null && (kernel.environment.lookup(memberName) != null || findEffectProgram(memberName) != null)) {
                    throw CoreKernelException("virtual member '$memberName' conflicts with an installed declaration")
                }
                val workerName = nominalMemberWorker(memberName, member.kind)
                val scope = NominalMemberScope(memberName, workerName, inheritedVirtualArguments(owner, slot), checksInheritedVirtualEntry(owner, slot),
                    { context, receiver, spelling -> superMethod(owner, context, receiver, spelling) },
                    { context, field, type ->
                        ensureOpen()
                        findNominalField(field, type, owner, context = context)
                    },
                    { context, type, spelling ->
                        ensureOpen()
                        findObservation(context, type, spelling, owner)
                    },
                    { context, type, spelling ->
                        ensureOpen()
                        findStableField(context, type, spelling, owner)
                    },
                    { context, field, type ->
                        ensureOpen()
                        findNominalArraySlot(context, field, type, owner)
                    },
                    { sir, definition, certificate, exportEquation ->
                        if (slot != null) throw CoreKernelException("virtual member '$memberName' needs a checked effect worker")
                        if (sir.name != memberName || definition.name != memberName) {
                            throw CoreKernelException("member '$memberName' differs from its class declaration")
                        }
                        checkNominalMemberReceiver(owner, sir.name, sir.callSignature, sir.parameterTypes)
                        installPureProgram(sir, definition, certificate, member.exported, exportEquation,
                            intrinsic = null, decisionFor = null, nominalOwner = name)
                    },
                ) { sir, definition, noThrow, access, postconditions, supplied, normalExitSearch, loopWorkers, terminating ->
                    if (sir.name != workerName || definition.name != workerName) {
                        throw CoreKernelException("member '$memberName' differs from its class declaration")
                    }
                    val reentry = InvariantReentry.plan(owner, sir)
                    val conditions = reentry?.posts(noThrow).orEmpty()
                    try {
                        installEffectProgram(sir, definition, member.exported, noThrow, access,
                            postconditions + conditions.map { it.claim }, supplied, owner, normalExitSearch, loopWorkers,
                            virtualMember = slot?.let { memberName to it }, terminating = terminating,
                            invariantReentry = reentry, privatePostCount = conditions.count { it.privateToOwner })
                    } catch (failure: EffectPostconditionException) {
                        val post = conditions.getOrNull(failure.index - postconditions.size) ?: throw failure
                        val exit = if (post.claim.exit == SirPostExit.RETURNED) "normal" else "exceptional"
                        throw CoreKernelException("member '$memberName' cannot restore class invariant '${post.condition.property.spelling}' " +
                            "for ${post.condition.subject} on $exit exit: ${failure.message}")
                    }
                }
                try {
                    build(scope).also {
                        if (!scope.installed) throw CoreKernelException("missing checked member '$memberName'")
                    }
                } finally {
                    scope.close()
                }
            }.also { checkReferenceProtocolImplementation(owner) }
        } catch (failure: Throwable) {
            open = false
            throw failure
        }
    }

    private fun checkReferenceProtocolImplementation(owner: CheckedNominalClass) {
        val base = owner.parent ?: return
        for (member in base.referenceProtocol?.members.orEmpty()) {
            val name = owner.name.child(member.spelling)
            val actual = findPureCallBinding(name)
            val declaration = kernel.environment.lookup(name)
            val signature = actual?.signature
            val type = declaration?.type as? LymTerm.Pi
            if (actual?.nominalOwner != owner.name || signature == null || signature.genericParameterCount != 0 ||
                signature.contextParameters.isNotEmpty() || signature.ghostParameters.isNotEmpty() || signature.requirements.isNotEmpty() ||
                type == null || declaration == null || declaration.universeParameters.isNotEmpty() ||
                !kernel.isTypeDefEq(CoreContext.empty.extend("this", type.domain), type.codomain, member.type.weaken(1))) {
                throw CoreKernelException("class '${owner.name}' needs a checked pure implementation of '${base.name}.${member.spelling}'")
            }
        }
    }

    private fun checkNominalMemberReceiver(
        owner: CheckedNominalClass, name: LName, signature: CallableSignature, parameters: List<LymTerm>,
    ) {
        fun reject(): Nothing =
            throw CoreKernelException("member '$name' requires the declared owner '${owner.name}' as its receiver")
        val parameterCount = owner.typeParameters.size
        val generics = signature.genericParameterCount
        if (generics < parameterCount || generics >= signature.explicitParameterCount || generics in signature.contextParameters ||
            parameters.take(parameterCount) != owner.typeParameters.map { it.type }) reject()
        val (head, arguments) = parameters.getOrNull(generics)?.constantApplication() ?: reject()
        if (head.name != owner.name || head.levels != owner.referenceConstructor.levels ||
            arguments != List(parameterCount) { bound(generics - 1 - it) }) reject()
    }

    /** Prior declarations need a lexical binding. Declarations checked in this file are locally visible. */
    fun sourceFile(
        visibleNames: Set<LName> = emptySet(),
        packageDeclarations: Set<LName>? = null,
        decisionReexports: Map<LName, Set<LName>> = emptyMap(),
        sharedNames: Set<LName> = emptySet(),
    ): InstallationFileScope {
        ensureOpen()
        check(outer == null) { "a source file belongs to its module transaction" }
        return InstallationFileScope(this, visibleNames, packageDeclarations, decisionReexports, sharedNames)
    }

    fun <T> file(visibleNames: Set<LName> = emptySet(), build: InstallationTransaction.() -> T): T =
        sourceFile(visibleNames).declaration(build)

    internal fun <T> checkInFile(
        fileScope: InstallationFileScope,
        visibleNames: MutableSet<LName>,
        fileOpaque: MutableSet<LName>,
        onEquationRead: ((LName) -> Unit)?,
        includeLocalEquations: Boolean,
        build: InstallationTransaction.() -> T,
    ): T {
        ensureOpen()
        checkpoint()
        val fork = kernel.copy()
        fork.finishModule(opaque, equations, fileTheorems.asSequence())
        fork.resumeFileDefinitions(fileOpaque)
        val child = InstallationTransaction(fork, importedExports, explicitAxioms, checkpoint, this, fileScope)
        checking = true
        try {
            val result = fork.observeSourceEquations(onEquationRead, includeLocalEquations) { child.build() }
            child.submit {
                fork.finishModule(fileOpaque + child.opaque, child.equations, child.fileTheorems.asSequence())
            }
            kernel = child.kernel
            exports.addAll(child.exports)
            certificates.putAll(child.certificates)
            programs.putAll(child.programs)
            effectPrograms.putAll(child.effectPrograms)
            logicalSignatures.putAll(child.logicalSignatures)
            tacticImplementations.putAll(child.tacticImplementations)
            ruleGroups.putAll(child.ruleGroups)
            recordAccessors.putAll(child.recordAccessors)
            nominalClasses.putAll(child.nominalClasses)
            nominalProjections.putAll(child.nominalProjections)
            decisions.putAll(child.decisions)
            ghostParameters.putAll(child.ghostParameters)
            localNames.addAll(child.localNames)
            deploymentSupport.addAll(child.deploymentSupport)
            virtualWorkerNames.addAll(child.virtualWorkerNames)
            visibleNames.addAll(child.localNames)
            fileOpaque.addAll(child.opaque)
            clearFileScope()
            return result
        } finally {
            child.close()
            checking = false
        }
    }

    /** End the current file's definitional-equality scope without publishing any module member. */
    fun finishFile() = submit {
        check(outer == null) { "the file session closes its own conversion scope" }
        closeFileScope()
    }

    private fun closeFileScope() {
        kernel.finishModule(opaque, equations, fileTheorems.asSequence())
        clearFileScope()
    }

    private fun clearFileScope() {
        opaque.clear()
        equations.clear()
        fileTheorems.clear()
    }

    internal fun seal() = submit {
        for (name in exports) {
            if (name in ruleGroups) continue
            val source = effectPrograms[name]?.sourceInterface
            val accessor = recordAccessors[name]?.accessor
            if (source != null) checkPublicEffectInterface(name, source)
            if (source == null || accessor != null) {
                val declaration = checkNotNull(kernel.environment.lookup(accessor ?: name))
                checkPublicReferences(name, declaration.type)
            }
            programs[name]?.postcondition?.let { proof ->
                val certificate = checkNotNull(kernel.environment.lookup(proof))
                checkPublicReferences(certificate.name, certificate.type)
            }
        }
        closeFileScope()
        kernel
    }

    internal fun close() { open = false }
}
