package lymc.sir

import lymc.core.CoreLevel
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.succ
import lymc.core.weaken
import lymc.signature.preludeName

/** Core encodings for the two exits and for the local state supplied to a cleanup. */
object EffectCleanupOperands {
    val captureCall = preludeName("lym.program.computation.captureCall")

    fun exitType(error: LymTerm, data: LymTerm, universe: CoreLevel): LymTerm =
        apply(LymTerm.Const(EffectCore.exit, listOf(universe)), error, data)

    fun exitRecursor(universe: CoreLevel, motiveRank: CoreLevel = universe.succ().succ()): LymTerm.Const =
        LymTerm.Const(EffectCore.exit.child("rec"), listOf(universe, motiveRank))

    fun selectExit(error: LymTerm, data: LymTerm, computation: LymTerm, ok: LymTerm.Lam, failed: LymTerm.Lam,
                   pending: LymTerm, universe: CoreLevel, motiveRank: CoreLevel = universe.succ().succ()): LymTerm =
        eliminateExit(error, data, LymTerm.Lam(exitType(error, data, universe), computation.weaken(1)), ok, failed, pending,
            universe, motiveRank)

    fun eliminateExit(error: LymTerm, data: LymTerm, motive: LymTerm.Lam, ok: LymTerm.Lam, failed: LymTerm.Lam,
                      pending: LymTerm, universe: CoreLevel, motiveRank: CoreLevel = universe.succ().succ()): LymTerm =
        apply(exitRecursor(universe, motiveRank), error, data, motive, ok, failed, pending)

    fun isBreak(error: LymTerm, flow: EffectRegionResult, pending: LymTerm): LymTerm {
        val bool = CorePrelude.boolType()
        val saved = selectExit(error, flow.type, bool, LymTerm.Lam(flow.type, savedBreak(flow.weaken(1), bound(0))),
            LymTerm.Lam(error, LymTerm.Const(CorePrelude.BOOL.child("false"))), pending, flow.workUniverse, motiveRank = level(1))
        return CorePrelude.eqType(bool, saved, LymTerm.Const(CorePrelude.BOOL.child("true")))
    }

    private fun savedBreak(flow: EffectRegionResult, saved: LymTerm): LymTerm {
        val bool = CorePrelude.boolType()
        val yes = LymTerm.Const(CorePrelude.BOOL.child("true"))
        val no = LymTerm.Const(CorePrelude.BOOL.child("false"))
        val back = flow.loopBack
        if (back != null) {
            val rest = flow.withoutLoopBack
            return flow.selectLoopBack(bool, LymTerm.Lam(rest.type, savedBreak(rest.weaken(1), bound(0))),
                LymTerm.Lam(back, no), saved, motiveRank = level(1))
        }
        val leaves = checkNotNull(flow.loopExit)
        return flow.selectLoopExit(bool, LymTerm.Lam(flow.withoutLoop.type, no), LymTerm.Lam(leaves, yes), saved, motiveRank = level(1))
    }

    fun savedState(
        flow: EffectRegionResult, ordinary: EffectValuePacket, returned: EffectValuePacket, state: EffectValuePacket,
        saved: LymTerm, accessor: (LName) -> LName, error: EffectValuePacket? = null, addedBinders: Int = 0,
    ): LymTerm {
        fun project(packet: EffectValuePacket, operand: LymTerm, depth: Int): LymTerm =
            state.pack(packet.unpack(operand, accessor, depth).drop(1), depth)
        val stateType = state.type.weaken(addedBinders)
        val loopBack = flow.loopBack
        if (loopBack != null) {
            val rest = flow.withoutLoopBack
            return flow.selectLoopBack(stateType, LymTerm.Lam(rest.type,
                savedState(rest.weaken(1), ordinary, returned, state, bound(0), accessor, error, addedBinders + 1)),
                LymTerm.Lam(loopBack, bound(0)), saved, motiveRank = level(1))
        }
        val loopExit = flow.loopExit
        if (loopExit != null) {
            return flow.selectLoopExit(stateType, LymTerm.Lam(flow.withoutLoop.type,
                savedState(flow.withoutLoop.weaken(1), ordinary, returned, state, bound(0), accessor, error, addedBinders + 1)),
                LymTerm.Lam(loopExit, bound(0)), saved, motiveRank = level(1))
        }
        val exceptional = flow.exceptional
        if (exceptional != null) {
            return flow.selectFailure(stateType, LymTerm.Lam(flow.successful.type,
                savedState(flow.successful.weaken(1), ordinary, returned, state, bound(0), accessor, addedBinders = addedBinders + 1)),
                LymTerm.Lam(exceptional, project(checkNotNull(error), bound(0), addedBinders + 1)), saved, motiveRank = level(1))
        }
        val outward = flow.outward ?: return project(ordinary, saved, addedBinders)
        return EffectRegionResult.elimination(flow, stateType,
            LymTerm.Lam(flow.normal, project(ordinary, bound(0), addedBinders + 1)),
            LymTerm.Lam(outward, project(returned, bound(0), addedBinders + 1)), saved, motiveRank = level(1))
    }

    private fun apply(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)
}

/** Conditional exit evidence carried by the actual normal completion of a finalizer. */
class EffectCleanupExit(
    private val cleanupResult: LymTerm,
    private val cleanupState: List<LymTerm>,
    private val exit: EffectValueRefinement,
    private val projection: List<Int>,
    private val backCertificate: EffectCleanupBack? = null,
    private val preserved: Map<Int, LymTerm> = emptyMap(),
) {
    private val completedTypes = listOf(cleanupResult) + cleanupState
    private val data = EffectCallOperands.argumentType(completedTypes)
    private val and = LName("lym.logic.And")
    val hasBackProof: Boolean get() = backCertificate != null

    fun weaken(count: Int): EffectCleanupExit = EffectCleanupExit(cleanupResult.weaken(count),
        cleanupState.map { it.weaken(count) }, exit.weaken(count), projection, backCertificate?.weaken(count),
        preserved.mapValues { (_, value) -> value.weaken(count) })

    fun goal(raw: LymTerm, accessor: (LName) -> LName): LymTerm = exit.goal(projected(raw, accessor))

    fun witnessGoal(raw: LymTerm, accessor: (LName) -> LName): LymTerm {
        val leaves = goal(raw, accessor)
        return backCertificate?.let { conjunction(and, it.goal(raw, accessor), leaves) } ?: leaves
    }

    fun combine(raw: LymTerm, backProof: LymTerm?, exitProof: LymTerm, accessor: (LName) -> LName): LymTerm {
        val back = backCertificate ?: return exitProof
        return conjunction(and.child("intro"), back.goal(raw, accessor), goal(raw, accessor),
            checkNotNull(backProof), exitProof)
    }

    fun refinement(guard: LymTerm, accessor: (LName) -> LName): EffectValueRefinement {
        val inner = backCertificate?.type(accessor) ?: data
        val underPacket = weaken(1)
        val raw = underPacket.backCertificate?.completed(bound(0), accessor) ?: bound(0)
        return EffectValueRefinement(inner, LymTerm.Lam(inner,
            LymTerm.Pi(guard.weaken(1), underPacket.goal(raw, accessor).weaken(1))))
    }

    fun intro(guard: LymTerm, raw: LymTerm, witness: LymTerm, accessor: (LName) -> LName): LymTerm {
        val back = backCertificate
        val (inner, breaks) = if (back == null) raw to witness else {
            val backGoal = back.goal(raw, accessor)
            val exitGoal = goal(raw, accessor)
            val continues = conjunction(and.child("left"), backGoal, exitGoal, witness)
            back.intro(raw, continues, accessor) to conjunction(and.child("right"), backGoal, exitGoal, witness)
        }
        return refinement(guard, accessor).pack(inner, LymTerm.Lam(guard, breaks.weaken(1)))
    }

    fun completed(guard: LymTerm, certified: LymTerm, accessor: (LName) -> LName): LymTerm =
        refinement(guard, accessor).value(certified, accessor)

    fun raw(guard: LymTerm, certified: LymTerm, accessor: (LName) -> LName): LymTerm {
        val inner = completed(guard, certified, accessor)
        return backCertificate?.completed(inner, accessor) ?: inner
    }

    fun resumeBreak(guard: LymTerm, certified: LymTerm, accessor: (LName) -> LName): LymTerm {
        val proof = refinement(guard, accessor).property(certified, accessor)
        val reachedBreak = CorePrelude.eqRefl(CorePrelude.boolType(), LymTerm.Const(CorePrelude.BOOL.child("true")))
        return exit.pack(projected(raw(guard, certified, accessor), accessor), LymTerm.App(proof, reachedBreak))
    }

    fun projected(raw: LymTerm, accessor: (LName) -> LName): LymTerm {
        val values = EffectCallOperands.unpack(completedTypes, raw, accessor)
        return EffectCallOperands.pack(projection.map(cleanupState::get), projection.map { preserved[it] ?: values[it + 1] })
    }

    private fun conjunction(name: LName, vararg arguments: LymTerm): LymTerm =
        arguments.fold(LymTerm.Const(name) as LymTerm, LymTerm::App)
}

/** Evidence for the actual completion packet when a saved edge reaches the loop header. */
class EffectCleanupBack(
    private val cleanupResult: LymTerm,
    private val cleanupState: List<LymTerm>,
    private val loopTypes: List<LymTerm>,
    private val projection: List<Int>,
    val back: EffectLoopBack,
    private val preserved: Map<Int, LymTerm> = emptyMap(),
) {
    private val completedTypes = listOf(cleanupResult) + cleanupState
    private val packetType: LymTerm = EffectCallOperands.argumentType(completedTypes)

    fun weaken(count: Int): EffectCleanupBack = EffectCleanupBack(cleanupResult.weaken(count),
        cleanupState.map { it.weaken(count) }, loopTypes.map { it.weaken(count) }, projection, back.weaken(count),
        preserved.mapValues { it.value.weaken(count) })

    fun refinement(accessor: (LName) -> LName): EffectValueRefinement =
        EffectValueRefinement(packetType, LymTerm.Lam(packetType, weaken(1).goal(bound(0), accessor)))

    fun type(accessor: (LName) -> LName): LymTerm = refinement(accessor).type

    fun goal(completedPacket: LymTerm, accessor: (LName) -> LName): LymTerm =
        back.goal(projected(completedPacket, accessor))

    fun intro(completedPacket: LymTerm, proof: LymTerm, accessor: (LName) -> LName): LymTerm =
        refinement(accessor).pack(completedPacket, proof)

    fun completed(certified: LymTerm, accessor: (LName) -> LName): LymTerm =
        refinement(accessor).value(certified, accessor)

    fun resume(certified: LymTerm, accessor: (LName) -> LName, universe: CoreLevel): LymTerm {
        val actual = refinement(accessor)
        val completed = actual.value(certified, accessor)
        val proof = actual.property(certified, accessor)
        return back.atUniverse(universe).pack(projected(completed, accessor), proof)
    }

    fun projected(completedPacket: LymTerm, accessor: (LName) -> LName): LymTerm {
        val values = EffectCallOperands.unpack(completedTypes, completedPacket, accessor)
        return EffectCallOperands.pack(loopTypes, projection.map { preserved[it] ?: values[it + 1] })
    }
}
