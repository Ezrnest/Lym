package lymc.installation

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.type
import lymc.sir.SirEffectTerminator
import lymc.sir.SirNormalEdge
import lymc.sir.SirValue

class CheckedEffectSitesTest {
    @Test fun sharingARequestChecksTheIndexAndBackingInTheirActualScopes() {
        val scope = CoreContext.empty.extend("A", type(0))
        val other = CoreContext.empty.extend("B", type(1))
        val array = LymTerm.Const(LName("example.Array"))
        val receiver = CheckedEffectValueType(scope, array)
        val index = CheckedEffectValueType(scope, bound(0))
        val otherIndex = CheckedEffectValueType(other, bound(0))
        val slot = CheckedHeapRequest.IndexedSlot(receiver, index)
        val storage = CheckedHeapRequest.IndexedStorage(receiver, index)
        assertTrue(slot.sameLayout(CheckedHeapRequest.IndexedSlot(CheckedEffectValueType(other, array), index)))
        assertFalse(slot.sameLayout(CheckedHeapRequest.IndexedSlot(receiver, otherIndex)))
        assertFalse(storage.sameLayout(CheckedHeapRequest.IndexedStorage(receiver, otherIndex)))
        assertFalse(slot.sameLayout(storage))
        assertFalse(CheckedHeapRequest.ArraySlot(receiver, index).sameLayout(CheckedHeapRequest.ArraySlot(receiver, otherIndex)))
        assertFalse(storage.sameLayout(CheckedHeapRequest.Allocation(receiver)))
    }

    @Test fun aSharedCallRetainsOnlyCommonOriginsAndRejectsChangedBindingsOrExceptionEdges() {
        val builder = CheckedEffectCalls.Builder { throw CoreKernelException(it) }
        val method = SirEffectTerminator.BindMethod(LName("example.method"), SirValue.Local(0), SirNormalEdge(1))
        val site = SirEffectTerminator.InvokeBound(method.target, SirValue.Local(1), emptyList(), SirNormalEdge(2))
        builder.bind(method, null)
        val first = CheckedEffectInvocationSite(method, null, nominalParameterOrigins = mapOf(0 to 1, 1 to 3))
        builder.record(site, first)
        builder.record(site, first.copy(nominalParameterOrigins = mapOf(0 to 1, 1 to 4)))
        assertFailsWith<CoreKernelException> { builder.record(site, first.copy(binding = method.copy())) }
        assertFailsWith<CoreKernelException> {
            builder.record(site, first.copy(escapingType = LymTerm.Const(LName("example.Error"))))
        }
        val calls = builder.finish(methods = emptyMap(), callbacks = emptyMap(), adapters = emptyMap())
        assertEquals(mapOf(0 to 1), calls.direct(site)?.nominalParameterOrigins)
        assertSame(CheckedMethodBinding.Direct, calls.bindings[method])
        assertNull(calls.bindings[method.copy()])
        assertNull(calls.virtual(site))
    }
}
