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
import kotlin.test.assertNotNull
import lymc.erasure.lowerToMir
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.runtime.LymExecutionError
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.jetbrains.org.objectweb.asm.tree.InvokeDynamicInsnNode
import org.jetbrains.org.objectweb.asm.tree.MethodInsnNode
import org.jetbrains.org.objectweb.asm.tree.MethodNode
import org.jetbrains.org.objectweb.asm.tree.TypeInsnNode
import org.junit.jupiter.api.io.TempDir

class SaturatedPureJvmTest {
    @TempDir lateinit var root: Path

    @Test fun directGroupsRunWithoutClosuresAndEvaluateArgumentsBeforeTheBody() {
        val jar = compile("""
            public fun entry(a: Nat, b: Nat, c: Nat, d: Nat): List<Nat> #total =
                collect(a)(checked(b), checked(c))(checked(d))
        """)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[2, 3, 5, 7]", runtime.display(2, 3, 5, 7))
            val bad = Int.MAX_VALUE.toLong() + 1
            // The body checks a. Every argument of both later groups must be checked first.
            fun failsAt(expected: Long, b: Long, c: Long, d: Long) {
                val error = assertFailsWith<LymExecutionError> { runtime.call(bad, b, c, d) }
                assertContains(error.message.orEmpty(), "Size $expected exceeds native capacity")
            }
            failsAt(bad + 1, bad + 1, bad + 2, bad + 3)
            failsAt(bad + 2, 3, bad + 2, bad + 3)
            failsAt(bad + 3, 3, 5, bad + 3)
            failsAt(bad, 3, 5, 7)
        }
    }

    @Test fun aReusablePrefixEvaluatesItsArgumentsButDefersTheBody() {
        val jar = compile("""
            public fun entry(a: Nat, b: Nat, use: Bool): List<List<Nat>> #total {
                val prefix = collect(a)(checked(b), 5)
                if (use) { return [prefix(7), prefix(11)] }
                return []
            }
        """)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[[2, 3, 5, 7], [2, 3, 5, 11]]", runtime.display(2, 3, true))
            val bad = Int.MAX_VALUE.toLong() + 1
            assertEquals("[]", runtime.display(bad, 3, false))
            val error = assertFailsWith<LymExecutionError> { runtime.call(bad, bad + 1, false) }
            assertContains(error.message.orEmpty(), "Size ${bad + 1} exceeds native capacity")
        }
    }

    @Test fun anEscapingAliasAndDirectUsesShareTheSameArguments() {
        val jar = compile("""
            private fun apply(f: Nat -> List<Nat>, n: Nat): List<Nat> #total = f(n)
            public fun entry(a: Nat, b: Nat): List<List<Nat>> #total {
                val first = collect(a)
                val prefix = first(b, 5)
                val alias = prefix
                return [prefix(7), apply(alias, 11), first(b, 6)(13)]
            }
        """)
        withJvmFixture(jar) { assertEquals("[[2, 3, 5, 7], [2, 3, 5, 11], [2, 3, 6, 13]]", it.display(2, 3)) }
    }

    private fun compile(entry: String): Path {
        val source = root.resolve("saturated").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package saturated
            import lym.core.*

            private fun checked(n: Nat): Nat #total {
                val size: Size = Size(n)
                return size.toNat
            }
            private fun collect(a: Nat)(b: Nat, c: Nat)(d: Nat): List<Nat> #total {
                val first = checked(a)
                return [first, b, c, d]
            }
        """.trimIndent() + "\n" + entry.trimIndent())
        val program = CompilationSession().use { it.check(listOf(source), listOf(root)).program("saturated.entry").prepare() }
        val checked = CheckedMir.verifyErasure(program, lowerToMir(program))
        val jar = root.resolve("saturated.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        return jar
    }

    @Test fun aGenericCallAdaptsValuesWithoutWrappingTheFunction() {
        val jar = compile("""
            private fun select<A>(a: A)(b: A, c: A)(d: A): A #total = c
            public fun entry(a: Nat, b: Nat): Nat #total = select<Nat>(a)(a, b)(a)
        """)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("42", it.display(2, 42)) }
    }

    @Test fun erasedPreconditionsAreNotRuntimeArguments() {
        val jar = compile("""
            private fun choose(a: Nat)(b: Nat)(c: Nat): Nat #total
                #requires static { same: a == b } = c
            public fun entry(a: Nat, c: Nat): Nat #total = choose(a)(a)(c)
        """)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("42", it.display(2, 42)) }
    }
}

// A public or reusable factory may remain in the class. Only follow calls made from this entry.
internal fun assertNoReachableClosures(
    jar: Path, ownerClass: String = JVM_ENTRY_CLASS, rootMethod: String = "lymEntry",
    rootDescriptor: String? = null,
) = JarFile(jar.toFile()).use { archive ->
    fun readClass(name: String): ClassNode {
        val file = assertNotNull(archive.getJarEntry("$name.class"))
        val node = ClassNode()
        archive.getInputStream(file).use { ClassReader(it.readBytes()).accept(node, ClassReader.SKIP_DEBUG) }
        return node
    }
    val owner = readClass(ownerClass.replace('.', '/'))
    val visited = mutableSetOf<MethodNode>()
    fun inspect(method: MethodNode) {
        if (!visited.add(method)) return
        for (instruction in method.instructions.toArray()) when (instruction) {
            is MethodInsnNode -> {
                assertFalse(instruction.name == "invoke", "closure invocation in ${method.name}")
                if (instruction.owner == owner.name) inspect(owner.methods.single {
                    it.name == instruction.name && it.desc == instruction.desc
                })
            }
            is TypeInsnNode -> if (instruction.opcode == Opcodes.NEW && instruction.desc.startsWith(owner.name + "$")) {
                assertFalse(readClass(instruction.desc).methods.any { it.name == "invoke" },
                    "closure allocation in ${method.name}")
            }
            is InvokeDynamicInsnNode -> assertFalse(instruction.bsm.owner == "java/lang/invoke/LambdaMetafactory",
                "lambda factory in ${method.name}")
        }
    }
    inspect(owner.methods.single { it.name == rootMethod && (rootDescriptor == null || it.desc == rootDescriptor) })
}
