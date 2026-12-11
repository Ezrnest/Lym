package lymc.sir

import java.math.BigInteger
import kotlin.test.Test
import kotlin.test.assertEquals
import lymc.core.CorePrelude
import lymc.core.LName

class EffectRegionExitsTest {
    @Test fun cleanupCanResumeEmptyLoopTransfersOrReplaceThemWithAFunctionReturn() {
        val unit = CorePrelude.unitType()
        val guard = SirValue.Local(EffectCore.ambientBinders)
        val returning = SirEffectTerminator.FunctionReturn(guard)
        val protected = region(SirEffectTerminator.TerminalBranch(guard,
            region(SirEffectTerminator.LoopExit(emptyList())), region(SirEffectTerminator.PendingLoopBack(emptyList()))))
        val transfers = SirCleanupTransfers(loopExit = SirStateProjection(emptyList()), loopBack = SirStateProjection(emptyList()))
        val preserving = SirEffectTerminator.Cleanup(protected, region(SirEffectTerminator.ReturnUnit),
            protectedResult = null, cleanupResult = unit, next = null, transfers = transfers)
        val replacing = SirEffectTerminator.Cleanup(protected, region(returning),
            protectedResult = null, cleanupResult = null, next = null, transfers = transfers)

        assertEquals(SirRegionExits(breaks = true, continues = true), effectRegionExits(preserving))
        assertEquals(SirRegionExits(returns = true), effectRegionExits(replacing))

        val loop = SirEffectTerminator.Loop(emptyList(), emptyList(), SirLoopControl.Measured(CorePrelude.natLiteral(BigInteger.ZERO)),
            region(SirEffectTerminator.TerminalBranch(guard, region(preserving), region(replacing))), SirNormalEdge(1))
        assertEquals(SirRegionExits(returns = true), effectRegionExits(loop))
    }

    @Test fun handlerUsesTheSuppliedCallFailureInformation() {
        val target = LName("test.worker")
        val protected = SirEffectRegion(listOf(
            SirEffectBlock(null, SirEffectTerminator.Invoke(target, emptyList(), SirNormalEdge(1))),
            SirEffectBlock(CorePrelude.unitType(), SirEffectTerminator.ReturnUnit),
        ))
        val rethrows = SirEffectTerminator.TerminalHandle(protected,
            region(SirEffectTerminator.Raise(SirValue.Local(EffectCore.ambientBinders))))
        val recovers = SirEffectTerminator.TerminalHandle(protected, region(SirEffectTerminator.ReturnUnit))

        assertEquals(SirRegionExits(), effectRegionExits(rethrows) { false })
        assertEquals(SirRegionExits(mayEscape = true), effectRegionExits(rethrows) { it == target })
        assertEquals(SirRegionExits(), effectRegionExits(recovers) { it == target })
    }

    private fun region(end: SirEffectTerminator) = SirEffectRegion(listOf(SirEffectBlock(null, end)))
}
