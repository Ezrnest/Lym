package lymc.installation

import lymc.core.CoreBinding
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CoreLevel
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedInductive
import lymc.core.bound
import lymc.core.level
import lymc.core.type
import lymc.core.universeParam
import lymc.sir.NominalParameter
import lymc.sir.NominalParentShape
import lymc.sir.NominalStorage
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull

class NominalInstanceTest {
    @Test fun specializationChecksNominalStorageInTheCallerTelescope() {
        val kernel = LymKernel.create()
        val sizeName = LName("fixture.Size")
        val size = LymTerm.Const(sizeName)
        val zero = LymTerm.Const(sizeName.child("zero"))
        kernel.checkInductive(UncheckedInductive(sizeName, type(0), listOf(UncheckedConstructor(zero.name, size))))

        val templateUniverse = universeParam(4)
        val callerUniverse = universeParam(7)
        val parameters = listOf(CoreBinding("A", type(templateUniverse)), CoreBinding("n", size))
        fun telescope(result: LymTerm): LymTerm =
            parameters.foldRight(result) { parameter, body -> LymTerm.Pi(parameter.nameHint, parameter.type, body) }
        fun applied(name: LName, universe: CoreLevel, element: LymTerm, count: LymTerm): LymTerm =
            LymTerm.App(LymTerm.App(LymTerm.Const(name, listOf(universe)), element), count)
        val owner = LName("fixture.Container")
        val payload = LName("fixture.IndexedValue")
        for ((name, sort) in listOf(owner to type(0), payload to type(templateUniverse))) {
            kernel.checkInductive(UncheckedInductive(name, telescope(sort), emptyList(),
                universeParameters = listOf(4), parameterCount = 2))
        }
        val templateHead = LymTerm.Const(owner, listOf(templateUniverse))
        val fieldType = applied(payload, templateUniverse, bound(1), bound(0))
        val constructor = NominalParentShape(false, listOf(NominalParameter("value", fieldType, NominalStorage.MUTABLE)))
        // Only the checked family and its storage signature are needed for application.
        val storage = CheckedNominalStorage(templateHead, templateHead, templateHead, templateHead)
        val layout = CheckedNominalClass(owner, templateHead, templateHead, storage,
            null, constructor, null, parameters, templateUniverse, listOf(0), emptyList(), setOf(owner))
        val scope = CoreContext.empty.extend("A", type(callerUniverse)).extend("left", size).extend("right", size)
        val receiver = applied(owner, callerUniverse, bound(2), bound(1))
        val instance = assertNotNull(CheckedNominalInstance.instantiate(kernel, scope, layout, receiver))
        assertEquals(callerUniverse, instance.storageUniverse)
        val specializedField = instance.specialize(constructor.argumentTypes.single())
        assertEquals(applied(payload, callerUniverse, bound(2), bound(1)), specializedField)
        kernel.checkTerm(scope, specializedField, type(callerUniverse))
        assertEquals(receiver, instance.apply(templateHead))

        val wrongBinder = applied(owner, callerUniverse, bound(2), bound(2))
        assertFailsWith<CoreKernelException> { CheckedNominalInstance.instantiate(kernel, scope, layout, wrongBinder) }
        val wrongUniverse = applied(owner, level(0), bound(2), bound(1))
        assertFailsWith<CoreKernelException> { CheckedNominalInstance.instantiate(kernel, scope, layout, wrongUniverse) }
        assertFailsWith<CoreKernelException> { CheckedNominalInstance.instantiate(kernel, CoreContext.empty, layout, receiver) }
        val closed = applied(owner, level(0), size, zero)
        val closedInstance = assertNotNull(CheckedNominalInstance.instantiate(kernel, CoreContext.empty, layout, closed))
        assertEquals(level(0), closedInstance.storageUniverse)
        val higher = applied(owner, level(1), type(0), zero)
        val higherInstance = assertNotNull(CheckedNominalInstance.instantiate(kernel, CoreContext.empty, layout, higher))
        assertEquals(level(1), higherInstance.storageUniverse)
    }
}
