package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class JvmPrivateFileTest {
    @TempDir lateinit var root: Path

    @Test fun sameNamedFilesAndPrivateClassesAcrossSourceRootsKeepTheirOwnStorage() {
        val first = root.resolve("left/model").createDirectories().resolve("Box.lym")
        val second = root.resolve("right/model").createDirectories().resolve("Box.lym")
        first.writeText("""
            package model
            import lym.core.*
            private class Cell(var value: Nat)
            private fun read(cell: Cell): Nat #nothrow = cell.value
            public fun number(n: Nat): Nat #nothrow {
                val cell = Cell(n)
                cell.value = Nat.Succ(read(cell))
                return read(cell)
            }
        """.trimIndent())
        second.writeText("""
            package model
            import lym.core.*
            private class Cell(var value: Bool)
            private fun read(cell: Cell): Bool #nothrow = cell.value
            public fun entry(n: Nat): Pair<Nat, Bool> #nothrow {
                val cell = Cell(false)
                cell.value = !read(cell)
                return (number(n), read(cell))
            }
        """.trimIndent())
        val entry = CompilationSession().use { session ->
            val compilation = session.check(listOf(second), listOf(second.parent.parent, first.parent.parent))
            assertNotNull(compilation.effectExecutionEntry("model.entry"))
        }
        val mir = lowerEffectToMir(entry)
        val reversed = CompilationSession().use { session ->
            val compilation = session.check(listOf(first), listOf(first.parent.parent, second.parent.parent))
            lowerEffectToMir(assertNotNull(compilation.effectExecutionEntry("model.entry")))
        }
        // Each private declaration must keep its own payload type across discovery orders.
        assertEquals(mir.layouts.associate { it.nominal.owner to it.constructorParameters },
            reversed.layouts.associate { it.nominal.owner to it.constructorParameters })
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val jar = root.resolve("private.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(1, true)", runtime.display(0))
            assertEquals("(8, true)", runtime.display(7))
        }
    }
}
