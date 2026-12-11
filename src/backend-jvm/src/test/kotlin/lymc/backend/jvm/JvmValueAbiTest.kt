package lymc.backend.jvm

import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmMethodSignature
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.ClassVisitor
import org.jetbrains.org.objectweb.asm.MethodVisitor
import org.jetbrains.org.objectweb.asm.Opcodes
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertNull

class JvmValueAbiTest {
    @Test fun physicalSignaturesNameSharedInterfacesIndependentlyOfTheirOwners() {
        val bool = JvmValueType.Scalar.BOOLEAN
        val int = JvmValueType.Scalar.INT
        val inner = JvmValueType.Callable(bool, int)
        val nested = JvmValueType.Callable(null, JvmValueType.Array(inner))
        val local = JvmValueType.Callable(int, bool)
        fun program(owner: String): JvmProgram = JvmProgram(listOf(
            JvmFunction("entry", JvmStaticMethod(owner, "entry"), listOf(nested), nested, JvmValue.Parameter(0)),
            JvmFunction("helper", JvmStaticMethod(owner, "helper"), listOf(local), local, JvmValue.Parameter(0)),
        ))

        val input = program("example.Provider")
        val provider = JvmValueAbi.forProgram(input)
        val client = JvmValueAbi.forProgram(program("example.Client"))
        fun internalName(type: JvmValueType.Callable): String = checkNotNull(provider.className(type)).replace('.', '/')
        val innerName = internalName(inner)
        val nestedName = internalName(nested)
        assertNotEquals(innerName, nestedName)
        assertNull(provider.className(local))
        assertEquals(setOf("$innerName.class", "$nestedName.class"), provider.classes.keys)
        assertEquals(provider.classes.keys, client.classes.keys)
        for ((path, bytes) in provider.classes) assertContentEquals(bytes, client.classes.getValue(path))

        val entry = input.functions.first()
        assertEquals("(L$nestedName;)L$nestedName;", provider.descriptor(checkNotNull(entry.valueSignature())))
        assertEquals(listOf("invoke(Z)I"), methods(provider.classes.getValue("$innerName.class")))
        assertEquals(listOf("invoke()[L$innerName;"), methods(provider.classes.getValue("$nestedName.class")))
    }

    @Test fun aUnitReturningCallableUsesTheSharedVoidDescriptor() {
        val callback = JvmValueType.Callable(JvmValueType.Scalar.INT, JvmValueType.Unit)
        val signature = JvmMethodSignature(JvmStaticMethod("example.Owner", "run"), listOf(callback), JvmValueType.Unit)
        val abi = JvmValueAbi.forSignatures(listOf(signature))
        val name = checkNotNull(abi.className(callback)).replace('.', '/')
        assertEquals("(L$name;)V", abi.descriptor(signature))
        assertEquals(listOf("invoke(I)V"), methods(abi.classes.getValue("$name.class")))
    }

    private fun methods(bytes: ByteArray): List<String> = buildList {
        ClassReader(bytes).accept(object : ClassVisitor(Opcodes.ASM9) {
            override fun visitMethod(
                access: Int, name: String, descriptor: String, signature: String?, exceptions: Array<out String>?,
            ): MethodVisitor? {
                assertEquals(Opcodes.ACC_PUBLIC or Opcodes.ACC_ABSTRACT, access)
                add(name + descriptor)
                return null
            }
        }, ClassReader.SKIP_CODE or ClassReader.SKIP_DEBUG or ClassReader.SKIP_FRAMES)
    }
}
