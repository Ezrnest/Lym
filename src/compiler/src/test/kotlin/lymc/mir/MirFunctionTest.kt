package lymc.mir

import java.math.BigInteger
import lymc.core.CorePrelude
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class MirFunctionTest {
    private val point = MirDataType("example.Point")
    private val direction = MirDataType("example.Direction")

    @Test fun returnMustReferenceAnEntryParameterOfTheResultType() {
        val parameters = listOf(point, direction)
        fun program(slot: Int) = MirProgram(listOf(MirFunction("example.select", parameters, point, MirValue.Parameter(slot))))
        assertFailsWith<IllegalArgumentException> { program(2) }
        assertFailsWith<IllegalArgumentException> { program(1) }
        assertEquals(MirValue.Parameter(0), program(0).functions.single().returnExpression)
    }

    @Test fun theEntrySignatureRetainsItsCheckedTypes() {
        val parameters = mutableListOf(point, direction)
        val function = MirFunction("example.select", parameters, direction, MirValue.Parameter(1))
        parameters[1] = point
        assertEquals(listOf(point, direction), function.ordinaryParameterTypes)
    }

    @Test fun callOperandsMustMatchTheSelectedFunction() {
        val callee = MirFunction("example.direction", listOf(direction), direction, MirValue.Parameter(0))
        val caller = MirFunction("example.caller", listOf(point), direction, MirValue.Call(1, listOf(MirValue.Parameter(0))))
        assertFailsWith<IllegalArgumentException> { MirProgram(listOf(caller, callee)) }
    }

    @Test fun aGenericCallChecksTypeBindersInsideFunctionValues() {
        val abstract = MirCallable(MirTypeParameter(0), MirTypeParameter(1))
        val keep = MirFunction("example.keep", listOf(abstract), abstract, MirValue.Parameter(0))
        val first = MirNominalType("example.Box", 0)
        val second = MirNominalType("example.Box", 1)
        val layouts = listOf(first, second).map { MirNominalLayout(it, emptyList()) }
        val actual = MirCallable(first, second)
        fun program(types: Map<Int, MirResultType>, classes: List<MirNominalLayout> = layouts) = MirProgram(listOf(
            MirFunction("example.use", listOf(actual), actual, MirValue.Call(1, listOf(MirValue.Parameter(0)), types)), keep,
        ), classes)
        assertEquals(actual, program(mapOf(0 to first, 1 to second)).functions.first().returnType)
        assertFailsWith<IllegalArgumentException> { program(mapOf(0 to second, 1 to first)) }
        assertFailsWith<IllegalArgumentException> { program(mapOf(0 to first, 1 to second), layouts.take(1)) }
    }

    @Test fun erasedSignatureStillScopesTheWorkersOwnTypeBinders() {
        val outer = MirTypeParameter(3)
        val inner = MirTypeParameter(0)
        val bool = MirBuiltinScalars.booleanType
        val consume = MirFunction("example.consume", listOf(MirCallable(inner, inner), bool), bool, MirValue.Parameter(1))
        val local = MirValue.Lambda(MirCallable(outer, outer), MirValue.Local(0))
        val forward = MirValue.Call(2, listOf(local, MirValue.Parameter(0)), mapOf(0 to outer))
        fun program(binders: Set<Int>, callerTypes: Map<Int, MirResultType> = emptyMap()) = MirProgram(listOf(
            MirFunction("example.entry", listOf(bool), bool, MirValue.Call(1, listOf(MirValue.Parameter(0)), callerTypes)),
            MirFunction("example.forward", listOf(bool), bool, forward, typeBinders = binders), consume,
        ))

        assertEquals(setOf(3), program(setOf(3)).functions[1].typeBinders)
        assertFailsWith<IllegalArgumentException> { program(emptySet()) }
        assertFailsWith<IllegalArgumentException> { program(setOf(3), mapOf(3 to point)) }
    }

    @Test fun arrayOperationsRetainTheElementTypeAndCheckTheDeclaredIndexType() {
        val array = MirDataType("example.Slots", MirArray(point))
        val index = MirValue.Natural(MirDataType(CorePrelude.NAT.value), BigInteger.ZERO)
        val receiver = MirValue.PrependArray(array, MirValue.Parameter(0), MirValue.EmptyArray(array))
        val read = MirValue.ReadArray(array, receiver, index.type, index)
        fun program(returned: MirValue, result: MirDataType = point) =
            MirProgram(listOf(MirFunction("example.select", listOf(point, direction), result, returned)))
        assertEquals(read, program(read).functions.single().returnExpression)
        assertFailsWith<IllegalArgumentException> { program(read, direction) }
        assertFailsWith<IllegalArgumentException> { program(read.copy(index = MirValue.Parameter(1))) }
        assertFailsWith<IllegalArgumentException> { program(read.copy(receiver = receiver.copy(head = MirValue.Parameter(1)))) }
        val update = MirValue.UpdateArray(array, receiver, index.type, index, MirValue.Parameter(0))
        assertEquals(update, program(update, array).functions.single().returnExpression)
        assertFailsWith<IllegalArgumentException> { program(update, point) }
        assertFailsWith<IllegalArgumentException> { program(update.copy(replacement = MirValue.Parameter(1)), array) }
    }

    @Test fun recursiveConstructorAndMatchUseTheExactVariantInstance() {
        fun chain(element: MirDataType) = MirDataType("example.Chain", MirVariant(listOf(
            MirVariantConstructor("example.Chain.end", emptyList()),
            MirVariantConstructor("example.Chain.link", listOf(MirVariantField.Stored(element), MirVariantField.Self)),
        )))
        val type = chain(point)
        val (end, link) = checkNotNull(type.variantConstructors())
        assertEquals(listOf(point, type), link.fields)
        val foreign = checkNotNull(chain(direction).variantConstructors()).last()
        val tail = MirValue.Constructor(type, end)
        val subject = MirValue.Constructor(type, link, listOf(MirValue.Parameter(0), tail))
        val cases = listOf(MirCase(end, MirValue.Parameter(0)), MirCase(link, MirValue.Local(1)))
        fun program(construction: MirValue, branches: List<MirCase>) = MirProgram(listOf(MirFunction(
            "example.first", listOf(point), point, MirValue.Match(type, construction, point, branches),
        )))
        assertEquals(type, (program(subject, cases).functions.single().returnExpression as MirValue.Match).subjectType)
        assertFailsWith<IllegalArgumentException> {
            program(MirValue.Constructor(type, foreign, subject.fields), cases)
        }
        assertFailsWith<IllegalArgumentException> { program(subject, cases.reversed()) }
        assertFailsWith<IllegalArgumentException> {
            program(subject, listOf(cases.first(), MirCase(link, MirValue.BlockLocal(1))))
        }
    }
}
