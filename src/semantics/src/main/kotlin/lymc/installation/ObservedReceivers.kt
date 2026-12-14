package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.core.succ
import lymc.core.weaken
import lymc.signature.preludeName
import lymc.sir.CallableContract
import lymc.sir.SirDeclaredAccess
import lymc.sir.SirHeapObservation
import lymc.sir.SirHeapPhase
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapProjection
import lymc.sir.SirHeapReceiver

/** The slot number within an individual clause is not an address. Collapse
 * it to a lexical receiver, its entry field and the record projections. */
internal data class ObservedReceiver(
    val root: SirHeapReceiver.Parameter, val projection: SirHeapProjection.Field, val projections: List<LName>,
) {
    companion object {
        fun from(claim: SirHeapPost, item: SirHeapObservation): ObservedReceiver? {
            val path = (item.receiver as? SirHeapReceiver.Observed)?.path ?: return null
            val parent = claim.observations.getOrNull(path.index) ?: return null
            if (parent.phase != SirHeapPhase.ENTRY) return null
            val root = parent.receiver as? SirHeapReceiver.Parameter ?: return null
            val field = parent.projection as? SirHeapProjection.Field ?: return null
            return ObservedReceiver(root, field, path.projections)
        }
    }
}

/** Resolve every selected receiver against the same entry heap and packet. */
internal class EntrySelections(
    private val kernel: LymKernel, private val scope: CoreContext, private val world: LymTerm, private val rank: CoreLevel,
    private val heap: LymTerm, private val values: List<LymTerm>,
    private val objects: Map<SirHeapReceiver.Parameter, CompletionObject>, private val layouts: HeapObservationLayouts,
) {
    fun read(input: ObservedReceiver): Selection {
        val root = input.root
        val owner = objects[root] ?: throw CoreKernelException("a selected receiver needs the entry position of its owner")
        val subject = layouts.select(kernel, scope, root, values[root.index])
        val reader = heapObservationReader(kernel, scope, world, rank, subject, owner.place, input.projection, layouts)
        val actual = reader.observe(rank, heap, owner.position)
        val inner = scope.extend("entryField", reader.type)
        val path = SirHeapReceiver.Parameter(0, input.projections)
        val selected = layouts.select(kernel, inner, path, bound(0))
        val family = layouts.place(kernel, inner, rank, selected)
        return Selection(path, owner, reader, actual, family)
    }

    inner class Selection(
        private val path: SirHeapReceiver.Parameter,
        private val owner: CompletionObject, private val reader: HeapObservationReader,
        private val actual: LymTerm, private val family: CompletionObjectPlace,
    ) {
        private fun at(value: LymTerm) = family.map { it.instantiateArguments(listOf(value)) }
        val place = at(actual)

        /** Rewrite the dependent tail, including its position binders and
         * saved observations. Moving only a position would strand the old
         * contents behind a transport at the previous address. */
        fun apply(
            available: List<CompletionObject>, changes: List<CompletedProjectionChange>, facts: () -> ExitObservationProofs,
            law: LymTerm, fields: List<SirHeapProjection>,
        ): LymTerm {
            fun rewrite(proof: LymTerm, update: ObservedHeapEquality): LymTerm {
                val statement = kernel.infer(scope, proof)
                val body = statement.abstractOccurrences(update.actual) ?: return proof
                val moved = applyConstant(preludeName("lym.core.transport"), listOf(rank.succ(), level(0)),
                    listOf(update.type, LymTerm.Lam(update.type, body), update.actual, update.value, update.proof, proof))
                return LymTerm.Let(body.instantiateArguments(listOf(update.value)), moved, bound(0))
            }
            val direct = findCompletionObject(kernel, scope, place, available)
            val update = if (direct == null) reader.afterWrites(kernel, scope, rank, heap, owner, changes, facts) else null
            val known = direct ?: update?.let { findCompletionObject(kernel, scope, at(it.value), available) }
                ?: throw CoreKernelException("selected call needs the current heap position of the reference in its entry field")
            val established = if (update == null) law else rewrite(law, update)
            var applied: LymTerm = LymTerm.App(LymTerm.App(established, known.position), known.declaration)
            if (changes.isEmpty() || fields.isEmpty()) return applied
            val selected = layouts.select(kernel, scope, path, update?.value ?: actual)
            for (field in fields) {
                val input = heapObservationReader(kernel, scope, world, rank, selected, known.place, field, layouts)
                val read = input.afterWrites(kernel, scope, rank, heap, known, changes, facts) ?: continue
                applied = rewrite(applied, read)
            }
            return applied
        }
    }
}

internal fun List<SirHeapPost>.entryReceivers(): List<ObservedReceiver> =
    flatMap { claim -> claim.observations.mapNotNull { ObservedReceiver.from(claim, it) } }.distinct()

/** A qualified range names an entry receiver even without an old-value
 * postcondition. Its position is a premise of the run law, discharged on
 * the actual heap by each caller. Never treat a qualification as a read. */
internal fun SirDeclaredAccess?.entryReceivers(): List<ObservedReceiver> =
    (this?.reads.orEmpty() + this?.modifies.orEmpty()).mapNotNull { path ->
        when {
            path.fields.size == 1 && path.selection.isNotEmpty() ->
                ObservedReceiver(path.root, SirHeapProjection.Field(path.fields.single()), path.selection)
            path.fields.size > 1 ->
                ObservedReceiver(path.root, SirHeapProjection.Field(path.fields.first()), emptyList())
            else -> null
        }
    }.distinct()

internal fun CallableContract.entryReceivers(): List<ObservedReceiver> =
    (postconditions.filterIsInstance<SirHeapPost>().entryReceivers() + access.entryReceivers()).distinct()
