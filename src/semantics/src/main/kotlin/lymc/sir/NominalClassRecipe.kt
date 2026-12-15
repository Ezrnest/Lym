package lymc.sir

import lymc.core.CoreBinding
import lymc.core.LName
import lymc.core.LymTerm
import lymc.signature.NominalFieldName

enum class NominalStorage { ARGUMENT, STABLE, MUTABLE }

enum class NominalMemberKind {
    FINAL, OPEN, OVERRIDE, OPEN_OVERRIDE;

    val virtual: Boolean get() = this != FINAL
    val overrides: Boolean get() = this == OVERRIDE || this == OPEN_OVERRIDE
    val canBeOverridden: Boolean get() = this == OPEN || this == OPEN_OVERRIDE
}

fun nominalMemberWorker(name: LName, kind: NominalMemberKind): LName =
    if (kind.virtual) name.child("\$virtualImplementation") else name

data class PureNominalMember(val name: LName, val ownerParameterCount: Int)

/** A super call starts at the lexical parent. The receiver has the instantiated declaring class type. */
sealed class NominalSuperMethod(val receiverType: LymTerm) {
    class Pure internal constructor(receiverType: LymTerm, val method: PureNominalMember) : NominalSuperMethod(receiverType)
    class Effect internal constructor(
        receiverType: LymTerm, val signature: EffectCallSignature, val checksEntryRequirements: Boolean,
    ) : NominalSuperMethod(receiverType)
}

/** Call convention supplied by the owning class for construction across its public boundary. */
class NominalConstructorCall(val signature: EffectCallSignature, argumentNames: List<String>) {
    val argumentNames: List<String> = java.util.List.copyOf(argumentNames)
}

/** The installed field and its getter specialized to the receiver type. */
class NominalStableFieldOperand internal constructor(
    val field: NominalFieldName, val accessor: LymTerm, val type: LymTerm, internal val slot: Int,
)

data class NominalParameter(
    val spelling: String,
    val type: LymTerm,
    val storage: NominalStorage,
    val privateToOwner: Boolean = false,
)

/** Logical property over the values of selected constructor fields at one
 * heap. Both terms live under the owner parameters. The body additionally
 * binds the selected fields in input order. It has no executable slot. */
class NominalObservation(
    val spelling: String, val privateToOwner: Boolean, inputs: List<Int>,
    val type: LymTerm, val body: LymTerm, val invariant: Boolean = false,
    snapshots: List<SirHeapReceiver.Parameter> = emptyList(),
) {
    val inputs: List<Int> = java.util.List.copyOf(inputs)
    /** Additional dependent argument slots in the body. The root is a
     * position within inputs; projections select the actual array. */
    val snapshots: List<SirHeapReceiver.Parameter> = java.util.List.copyOf(snapshots)
}

/** A stable input is selected from the receiver. A mutable one needs an
 * observation from the heap at which the property was requested. */
class NominalObservationInput internal constructor(
    val field: NominalFieldName, val type: LymTerm, val getter: LymTerm?, val arrayIndexType: LymTerm?,
)

/** Type of the immutable image, under one binder for its root field. */
class NominalSnapshotOperand internal constructor(val path: SirHeapReceiver.Parameter, val type: LymTerm)

class NominalObservationOperand internal constructor(
    inputs: List<NominalObservationInput>, val body: LymTerm, snapshots: List<NominalSnapshotOperand>,
) {
    val inputs: List<NominalObservationInput> = java.util.List.copyOf(inputs)
    val snapshots: List<NominalSnapshotOperand> = java.util.List.copyOf(snapshots)
    val direct: NominalObservationInput? get() =
        inputs.singleOrNull()?.takeIf { snapshots.isEmpty() && body == lymc.core.bound(0) && it.getter == null }
}

/** Preserve the authored type so installation can check its public dependencies before reduction. */
class NominalParent(val type: LymTerm, arguments: List<LymTerm>) {
    val arguments: List<LymTerm> = java.util.List.copyOf(arguments)
}

/** A pure member promised by a reference protocol, before adding the implementing receiver. */
data class ReferenceProtocolMember(val spelling: String, val type: LymTerm)

class ReferenceProtocol(members: List<ReferenceProtocolMember>) {
    val members: List<ReferenceProtocolMember> = java.util.List.copyOf(members)
}

/** Elaborated constructor inputs. Installation checks them before issuing a nominal layout. */
class NominalClassRecipe(
    parameters: List<NominalParameter>,
    val open: Boolean = false,
    val parent: NominalParent? = null,
    typeParameters: List<CoreBinding> = emptyList(),
    universeParameters: List<Int> = emptyList(),
    val referenceProtocol: ReferenceProtocol? = null,
    observations: List<NominalObservation> = emptyList(),
) {
    val observations: List<NominalObservation> = java.util.List.copyOf(observations)
    val parameters: List<NominalParameter> = java.util.List.copyOf(parameters)
    val typeParameters: List<CoreBinding> = java.util.List.copyOf(typeParameters)
    val universeParameters: List<Int> = java.util.List.copyOf(universeParameters)
    val mutableOnly: Boolean get() = !open && parent == null && parameters.all { it.storage == NominalStorage.MUTABLE }

    companion object {
        fun mutableFields(fields: List<Pair<String, LymTerm>>): NominalClassRecipe =
            NominalClassRecipe(fields.map { (spelling, type) -> NominalParameter(spelling, type, NominalStorage.MUTABLE) })
    }
}

/** Read-only constructor information needed to elaborate an inheritance clause. */
class NominalParentShape internal constructor(
    val open: Boolean, parameters: List<NominalParameter>, val referenceProtocol: Boolean = false,
) {
    internal val parameters: List<NominalParameter> = java.util.List.copyOf(parameters)
    val argumentTypes: List<LymTerm> = java.util.List.copyOf(this.parameters.map { it.type })
}

/** The nearest standard exception ancestor, distinguishing the default runtime subtree. */
enum class ExceptionAncestry { EXCEPTION, RUNTIME_EXCEPTION }

/** An installed runtime failure can transport its newly allocated object to a checked ancestor. */
class RuntimeFailureOperand internal constructor(
    val allocation: NominalAllocationOperand,
    lineage: List<LName>,
    private val ancestorView: (LymTerm) -> NominalUpcast?,
) {
    val lineage: List<LName> = java.util.List.copyOf(lineage)

    fun parentView(target: LymTerm): NominalUpcast? = ancestorView(target)
}
