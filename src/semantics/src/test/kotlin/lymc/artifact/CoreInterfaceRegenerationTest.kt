package lymc.artifact

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import lymc.core.CoreInterfaceRegeneration
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.UncheckedDeclaration
import lymc.core.bound
import lymc.core.projectCoreInterface
import lymc.core.prop
import lymc.core.type

class CoreInterfaceRegenerationTest {
    @Test fun installsARegeneratedDeclarationBetweenOrdinaryInterfaceDependencies() {
        val source = LymKernel.create()
        val fieldType = LName("test.ZFieldType")
        val generated = LName("test.Cell")
        val consumer = LName("test.aUseCell")
        val cellType = LymTerm.Const(generated)
        val definition = UncheckedDeclaration(generated, type(0), LymTerm.Const(fieldType))
        val signature = LymTerm.Pi(cellType, cellType)
        source.checkDeclaration(UncheckedDeclaration(fieldType, type(0), prop()))
        source.checkDeclaration(definition)
        source.checkDeclaration(UncheckedDeclaration(consumer, signature, LymTerm.Lam(cellType, bound(0))))
        source.finishModule(listOf(consumer), listOf(fieldType, generated), emptySequence())

        val codec = CoreInterfaceCodec()
        val names = setOf(fieldType, generated, consumer)
        val projection = source.projectCoreInterface(names, setOf(generated, consumer), setOf(fieldType, generated),
            listOf(CoreInterfaceRegeneration(generated, setOf(generated), setOf(fieldType))))
        val entries = codec.decode(codec.encode(projection.entries))

        val target = LymKernel.create()
        assertFailsWith<CoreKernelException> { target.installPinnedCoreInterface(entries) }
        assertNull(target.environment.lookup(fieldType))
        assertEquals(names, target.installPinnedCoreInterface(entries) { name, staged ->
            assertEquals(generated, name)
            assertEquals(prop(), staged.environment.lookup(fieldType)?.value)
            assertNull(staged.environment.lookup(generated))
            staged.checkDeclaration(definition)
            setOf(generated)
        })
        assertEquals(signature, target.environment.lookup(consumer)?.type)
        assertNull(target.environment.lookup(consumer)?.value)
        assertEquals(LymTerm.Const(fieldType), target.exportedEquation(generated))
    }
}
