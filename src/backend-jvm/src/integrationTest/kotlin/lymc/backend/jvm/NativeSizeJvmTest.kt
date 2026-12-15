package lymc.backend.jvm

import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import lymc.erasure.lowerToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.runtime.LymExecutionError
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.jetbrains.org.objectweb.asm.tree.MethodInsnNode
import org.junit.jupiter.api.io.TempDir

class NativeSizeJvmTest {
    @TempDir lateinit var root: Path

    @Test fun sizeWorkersUseIntegersAndPreserveCapacityErrors() {
        val jar = compile("""
            public fun entry(a: Size, b: Size, subtract: Bool, increment: Bool): Size #total =
                if (increment) Size(Nat.Succ(a.toNat)) else if (subtract) a - b else a + b
        """)
        val opcodes = nativeOpcodes(jar)
        assertContains(opcodes, Opcodes.IADD)
        assertContains(opcodes, Opcodes.ISUB)
        withJvmFixture(jar) { runtime ->
            val max = Int.MAX_VALUE
            assertEquals(max, runtime.call(max - 1, 1, false, false))
            assertEquals(max, runtime.call(max - 1, 0, false, true))
            assertEquals(0, runtime.call(0, max, true, false))
            assertEquals(max, runtime.call(max, 0, true, false))
            fun overflow(right: Int, increment: Boolean, expected: Long) {
                val error = assertFailsWith<LymExecutionError> { runtime.call(max, right, false, increment) }
                assertContains(error.message.orEmpty(), "Size $expected exceeds native capacity")
            }
            overflow(1, false, max + 1L)
            overflow(max, false, max * 2L)
            overflow(0, true, max + 1L)
        }
    }

    @Test fun comparisonsNeverMaterializeTheSuccessor() {
        val jar = compile("""
            public fun entry(a: Size, b: Size, strict: Bool, equal: Bool): Bool #total =
                if (strict) a < b else if (equal) sizeEqual(a, b) else a <= b
        """)
        nativeOpcodes(jar)
        withJvmFixture(jar) { runtime ->
            val max = Int.MAX_VALUE
            for ((a, b) in listOf(0 to 0, max to max, 0 to max, max to 0, max - 1 to max)) {
                assertEquals(a < b, runtime.call(a, b, true, false))
                assertEquals(a == b, runtime.call(a, b, false, true))
                assertEquals(a <= b, runtime.call(a, b, false, false))
            }
        }
    }

    @Test fun sizeProjectionKeepsTheOriginalCapacityCheck() {
        val jar = compile("""
            public fun entry(n: Nat, fromLiteral: Bool): Size #total =
                if (fromLiteral) Size(2147483648) else Size(Size(n).toNat)
        """)
        withJvmFixture(jar) { runtime ->
            assertEquals(0, runtime.call(0, false))
            assertEquals(Int.MAX_VALUE, runtime.call(Int.MAX_VALUE, false))
            val literal = assertFailsWith<LymExecutionError> { runtime.call(0, true) }
            assertContains(literal.message.orEmpty(), "Size 2147483648 exceeds native capacity")
            val projected = assertFailsWith<LymExecutionError> { runtime.call(2147483649L, false) }
            assertContains(projected.message.orEmpty(), "Size 2147483649 exceeds native capacity")
        }
    }

    @Test fun materializationChecksBothOperandsInOrderAndKeepsUnboundedArithmeticExact() {
        val jar = compile("""
            import lym.math.nat.minus
            public fun entry(a: Nat, b: Nat, exact: Bool): Size #total =
                if (exact) Size(minus(a, b)) else Size(a) + Size(b)
        """)
        withJvmFixture(jar) { runtime ->
            val big = Long.MAX_VALUE.toBigInteger().pow(2)
            assertEquals(3, runtime.call(big + 3.toBigInteger(), big, true))
            val first = assertFailsWith<LymExecutionError> { runtime.call(big, big.shiftLeft(1), false) }
            assertContains(first.message.orEmpty(), "Size $big exceeds native capacity")
            val second = assertFailsWith<LymExecutionError> { runtime.call(1, big, false) }
            assertContains(second.message.orEmpty(), "Size $big exceeds native capacity")
        }
    }

    private fun compile(body: String): Path {
        val source = root.resolve("sizes").createDirectories().resolve("Sizes.lym")
        source.writeText("package sizes\nimport lym.core.*\n" + body.trimIndent())
        val program = CompilationSession().use { it.check(listOf(source), listOf(root)).program("sizes.entry").prepare() }
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val jar = root.resolve("sizes.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        return jar
    }

    private fun nativeOpcodes(jar: Path): Set<Int> = JarFile(jar.toFile()).use { archive ->
        val owner = ClassNode()
        val entry = archive.getJarEntry(JVM_ENTRY_CLASS.replace('.', '/') + ".class")
        archive.getInputStream(entry).use { ClassReader(it.readBytes()).accept(owner, ClassReader.SKIP_DEBUG) }
        buildSet {
            for (method in owner.methods) {
                // The general Nat conversion helper can still be emitted alongside these workers.
                if (method.name == "size" && method.desc == "(Ljava/math/BigInteger;)I") continue
                for (instruction in method.instructions) {
                    if (instruction is MethodInsnNode) {
                        assertFalse(instruction.owner == "java/math/BigInteger" || "Ljava/math/BigInteger;" in instruction.desc,
                            "${method.name} uses ${instruction.owner}.${instruction.name}")
                    }
                    add(instruction.opcode)
                }
            }
        }
    }
}
