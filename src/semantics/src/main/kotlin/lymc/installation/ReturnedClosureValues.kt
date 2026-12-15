package lymc.installation

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.weaken
import lymc.sir.EffectCallbackType
import lymc.sir.EffectCore

internal val returnedValueReferences = returnedClosureReferences + linkedNormalValuePostReferences +
    registeredValuePostReferences + LName("lym.program.semantics.EntryState")

/** A terminal value law needs no private position from the creating scope.
 * Heap and completion obligations remain in the separate worker receipt. */
internal fun EffectCallbackType.Shape.hasTerminalValue(depth: Int): Boolean {
    var leaf = this
    repeat(depth - 1) { leaf = EffectCallbackType.shape(leaf.resultFamily.body) ?: return false }
    return leaf.entryObservations.isEmpty() && !leaf.certifiedResult && !leaf.observesHeap && leaf.valuePosts().isNotEmpty()
}

internal fun LinkedCallbackReceiptSignature.returnedValuePost(accessor: (LName) -> LName): LymTerm.Lam {
    val (system, error, index, domain, family) = indices
    val shape = checkNotNull(EffectCallbackType.shape(applyConstant(EffectCallbackType.handle,
        levels.drop(1), listOf(domain, family, index))))
    val predicate = shape.weaken(1).valuePredicate(bound(0), accessor)
    val stateType = linkedNormalStateType(system, error, indices.last(), levels.first())
    val reply = applyConstant(EffectCore.exit, listOf(levels.first()), listOf(error.weaken(1), predicate.domain))
    val post = ExitObservation(predicate, anyValue(error.weaken(1))).predicate(error.weaken(1), predicate.domain, levels.first())
    return LymTerm.Lam("packet", domain, LymTerm.Lam("exit", reply, LymTerm.Lam("after", stateType.weaken(2),
        LymTerm.App(post.weaken(2), bound(1)))))
}

/** The installed worker's signed predicates and its packet are obtained
 * independently of the result type being justified. The kernel checks the
 * adapter at the actual capture, including any unused or repeated arguments. */
internal class ReturnedWorkerValues(
    scope: CoreContext, site: EffectProofCallbackCreation, private val calls: LinkedWorkerCalls,
    private val callee: EffectCallBinding,
) {
    private val target = calls.registeredLaw(scope, site.origin.instance).first
    private val posts = RegisteredValuePostLaws(target, callee, calls.accessor)
    val context = scope.extend("workerValues", posts.type)

    fun prove(scope: CoreContext, site: EffectProofCallbackCreation): LymTerm {
        val depth = scope.size - context.size
        val packet = LymTerm.App(site.adapter.unpack.weaken(1), bound(0))
        val reference = target.weaken(depth + 2)
        val actual = RegisteredProofCall(callee, packet, bound(depth + 1), reference, null)
        val post = posts.at(actual, depth + 2)
            ?: throw CoreKernelException("a returned value contract needs the selected worker's result proof")
        val state = linkedNormalStateType(reference.system, reference.error, reference.table, reference.universe)
        val at = linkedNormalStateRegistry(reference.system.weaken(1), reference.error.weaken(1), reference.table.weaken(1),
            bound(0), reference.universe, calls.accessor)
        val growth = linkedNormalRegistryGrowth(reference.system.weaken(1), reference.error.weaken(1), reference.table.weaken(1),
            reference.base.weaken(1), at, reference.universe)
        val law = listOf(bound(1), bound(0), LymTerm.Const(LName("lym.core.True.intro"))).fold(post.law.weaken(2), LymTerm::App)
        return LymTerm.Lam(site.adapter.signature.first(), LymTerm.Lam(state, LymTerm.Lam(growth, law)))
    }
}

/** A receipt at one layer contains a proof for each actual application.
 * Keep growth from its issuance, including calls to unrelated factories. */
internal data class IssuedValueClosure(
    val handle: LymTerm, val depth: Int, val issued: LymTerm, val growth: LymTerm,
    val predicate: LymTerm, val proof: LymTerm,
) {
    fun map(transform: (LymTerm) -> LymTerm) = IssuedValueClosure(transform(handle), depth, transform(issued),
        transform(growth), transform(predicate), transform(proof))

    fun carry(indices: List<LymTerm>, rank: CoreLevel, previous: LymTerm, later: LymTerm, delta: LymTerm): IssuedValueClosure =
        copy(growth = applyConstant(concatenateNormalRegistryGrowth, listOf(rank),
            indices + listOf(issued, previous, later, growth, delta)))
}
