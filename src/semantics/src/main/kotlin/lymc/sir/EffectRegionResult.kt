package lymc.sir

import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.level
import lymc.core.succ
import lymc.core.weaken

/** Encoding at the boundary of a checked region, including its lexical function destination. */
sealed interface EffectRegionOutput {
    val type: LymTerm
    val normal: LymTerm
    val outward: LymTerm?
    val exceptional: LymTerm?
    val loopExit: LymTerm?
    val loopBack: LymTerm?
    fun normal(value: LymTerm): LymTerm
    fun transfer(value: LymTerm): LymTerm
    fun failure(value: LymTerm): LymTerm
    fun leaveLoop(value: LymTerm): LymTerm
    fun continueLoop(value: LymTerm): LymTerm
    fun weaken(count: Int): EffectRegionOutput
}

/** An effect region may have a local result and a separate outward lexical result. */
data class EffectRegionResult(
    override val normal: LymTerm, override val outward: LymTerm? = null, override val exceptional: LymTerm? = null,
    override val loopExit: LymTerm? = null, override val loopBack: LymTerm? = null,
    val workUniverse: CoreLevel = level(0),
) : EffectRegionOutput {
    val withoutLoopBack: EffectRegionResult = if (loopBack == null) this else copy(loopBack = null)
    val withoutLoop: EffectRegionResult = if (loopExit == null) withoutLoopBack else withoutLoopBack.copy(loopExit = null)
    val successful: EffectRegionResult = if (exceptional == null) withoutLoop else withoutLoop.copy(exceptional = null)
    private val failureFlow: EffectRegionResult? = exceptional?.let { split(successful.type, it) }
    private val exitFlow: EffectRegionResult? = loopExit?.let { split(withoutLoop.type, it) }
    private val backFlow: EffectRegionResult? = loopBack?.let { split(withoutLoopBack.type, it) }
    private val payloadLevels = payloadLevels(workUniverse)

    fun split(normal: LymTerm, outward: LymTerm): EffectRegionResult =
        EffectRegionResult(normal, outward, workUniverse = workUniverse)

    fun constructor(transfer: Boolean): LymTerm.Const =
        LymTerm.Const(family.child(if (transfer) "exit" else "next"), payloadLevels)

    override val type: LymTerm = backFlow?.type ?: exitFlow?.type ?: failureFlow?.type ?:
        outward?.let { apply(LymTerm.Const(family, payloadLevels), normal, it) } ?: normal

    override fun normal(value: LymTerm): LymTerm =
        backFlow?.normal(withoutLoopBack.normal(value)) ?: exitFlow?.normal(withoutLoop.normal(value)) ?:
            failureFlow?.normal(successful.normal(value)) ?:
            outward?.let { apply(constructor(transfer = false), normal, it, value) } ?: value

    override fun transfer(value: LymTerm): LymTerm =
        backFlow?.normal(withoutLoopBack.transfer(value)) ?: exitFlow?.normal(withoutLoop.transfer(value)) ?:
            failureFlow?.normal(successful.transfer(value)) ?:
            outward?.let { apply(constructor(transfer = true), normal, it, value) } ?: value

    override fun failure(value: LymTerm): LymTerm =
        backFlow?.normal(withoutLoopBack.failure(value)) ?: exitFlow?.normal(withoutLoop.failure(value)) ?:
            checkNotNull(failureFlow).transfer(value)

    override fun leaveLoop(value: LymTerm): LymTerm =
        backFlow?.normal(withoutLoopBack.leaveLoop(value)) ?: checkNotNull(exitFlow).transfer(value)

    override fun continueLoop(value: LymTerm): LymTerm = checkNotNull(backFlow).transfer(value)

    override fun weaken(count: Int): EffectRegionResult =
        EffectRegionResult(normal.weaken(count), outward?.weaken(count), exceptional?.weaken(count), loopExit?.weaken(count),
            loopBack?.weaken(count), workUniverse)

    fun selectFailure(computation: LymTerm, success: LymTerm.Lam, failed: LymTerm.Lam,
                      value: LymTerm, motiveRank: CoreLevel = workUniverse.succ().succ()): LymTerm =
        elimination(checkNotNull(failureFlow), computation, success, failed, value, motiveRank)

    fun selectLoopExit(computation: LymTerm, continues: LymTerm.Lam, leaves: LymTerm.Lam,
                       value: LymTerm, motiveRank: CoreLevel = workUniverse.succ().succ()): LymTerm =
        elimination(checkNotNull(exitFlow), computation, continues, leaves, value, motiveRank)

    fun selectLoopBack(computation: LymTerm, rest: LymTerm.Lam, back: LymTerm.Lam,
                       value: LymTerm, motiveRank: CoreLevel = workUniverse.succ().succ()): LymTerm =
        elimination(checkNotNull(backFlow), computation, rest, back, value, motiveRank)

    companion object {
        val family = LName("lym.program.control.LoopStep")

        private fun payloadLevels(universe: CoreLevel): List<CoreLevel> =
            listOf(universe.succ(), universe.succ())

        fun recursor(universe: CoreLevel, motiveRank: CoreLevel = universe.succ().succ()): LymTerm.Const =
            LymTerm.Const(family.child("rec"), payloadLevels(universe) + motiveRank)

        fun elimination(result: EffectRegionResult, computation: LymTerm, normal: LymTerm.Lam, transfer: LymTerm.Lam,
                        value: LymTerm, motiveRank: CoreLevel = result.workUniverse.succ().succ()): LymTerm =
            eliminate(result, LymTerm.Lam(result.type, computation.weaken(1)), normal, transfer, value, motiveRank)

        fun eliminate(result: EffectRegionResult, motive: LymTerm.Lam, normal: LymTerm.Lam, transfer: LymTerm.Lam,
                      value: LymTerm, motiveRank: CoreLevel = result.workUniverse.succ().succ()): LymTerm =
            apply(recursor(result.workUniverse, motiveRank),
                result.normal, checkNotNull(result.outward), motive, normal, transfer, value)

        private fun apply(head: LymTerm, vararg arguments: LymTerm): LymTerm = arguments.fold(head, LymTerm::App)
    }
}

/** An iteration transfers out of the measured recursion before it can return from the function. */
data class EffectIterationResult(val decreasingState: LymTerm, val exit: EffectRegionResult) : EffectRegionOutput {
    private val action = exit.split(decreasingState, exit.type)
    override val type: LymTerm get() = action.type
    override val normal: LymTerm get() = type
    override val outward: LymTerm? get() = exit.outward
    override val exceptional: LymTerm? get() = exit.exceptional
    override val loopExit: LymTerm get() = exit.normal
    override val loopBack: LymTerm get() = decreasingState

    override fun normal(value: LymTerm): LymTerm = value
    override fun transfer(value: LymTerm): LymTerm = action.transfer(exit.transfer(value))
    override fun failure(value: LymTerm): LymTerm = action.transfer(exit.failure(value))
    override fun leaveLoop(value: LymTerm): LymTerm = stop(value)
    override fun continueLoop(value: LymTerm): LymTerm = back(value)
    fun back(state: LymTerm): LymTerm = action.normal(state)
    fun stop(state: LymTerm): LymTerm = action.transfer(exit.normal(state))

    override fun weaken(count: Int): EffectIterationResult = EffectIterationResult(decreasingState.weaken(count), exit.weaken(count))
}
