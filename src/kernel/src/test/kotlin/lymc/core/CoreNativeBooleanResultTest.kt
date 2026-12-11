package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CoreNativeBooleanResultTest {
    @Test fun resultUsesConstructorsFromTheAuthorizedBooleanFamily() {
        val bool = CorePrelude.boolType()
        for (prefix in listOf("lym.core", "lym.core.Bool")) {
            val onTrue = LName("$prefix.true")
            val onFalse = LName("$prefix.false")
            val kernel = LymKernel.create()
            kernel.checkInductive(lccInductive(CorePrelude.BOOL.value, type(0)) {
                constructor(onFalse.value, bool)
                constructor(onTrue.value, bool)
            })
            val declarations = kernel.environment.declarationsByName
            val result = assertNotNull(CoreNativeBooleanResult.checked(kernel.environment, declarations))
            assertEquals(LymTerm.Const(onTrue), result.select(true))
            assertEquals(LymTerm.Const(onFalse), result.select(false))
            assertNull(CoreNativeBooleanResult.checked(kernel.environment, declarations - onFalse))
        }
    }

    @Test fun integerComparisonsPreserveSignedAndUnsignedEndpoints() {
        val samples = listOf(
            Triple(CoreScalarType.UINT16, CoreLiteral.UInt16Value(0.toChar()), CoreLiteral.UInt16Value(Char.MAX_VALUE)),
            Triple(CoreScalarType.INT32, CoreLiteral.Int32Value(Int.MIN_VALUE), CoreLiteral.Int32Value(Int.MAX_VALUE)),
            Triple(CoreScalarType.INT64, CoreLiteral.Int64Value(Long.MIN_VALUE), CoreLiteral.Int64Value(Long.MAX_VALUE)),
        )
        for ((kind, low, high) in samples) {
            val less = CoreScalarOperation(kind, ScalarOpcode.LESS)
            val lessEqual = CoreScalarOperation(kind, ScalarOpcode.LESS_EQUAL)
            val equal = CoreScalarOperation(kind, ScalarOpcode.EQUAL)
            assertTrue(less.compare(listOf(low, high)))
            assertFalse(less.compare(listOf(high, low)))
            assertTrue(lessEqual.compare(listOf(high, high)))
            assertFalse(equal.compare(listOf(low, high)))
            assertTrue(equal.compare(listOf(high, high)))
        }
    }
}
