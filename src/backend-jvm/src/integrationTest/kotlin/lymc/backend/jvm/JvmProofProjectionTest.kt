package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.core.CoreKernelException
import lymc.erasure.lowerToMir
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class JvmProofProjectionTest {
    @TempDir lateinit var root: Path

    @Test fun publishedTransportForwardsAnIndexedValueWithoutItsEndpoints() {
        val provider = root.resolve("vectors").createDirectories().resolve("Reindex.lymx")
        provider.writeText("""
            package vectors
            import lym.core.*
            universe u
            public inductive class Vec<A: Type u, n: Nat>: Type u {
                case nil: Vec<A, 0>
                case cons<k: Nat>(x: A, xs: Vec<A, k>): Vec<A, Nat.Succ(k)>
            }
            public fun move<A: Type u, n: Nat, m: Nat>(path: n == m, xs: Vec<A, n>): Vec<A, m> #transparent =
                transport({ i: Nat -> Vec<A, i> }, n, m, path, xs)
            public fun keep<n: Nat>(x: Int32): Int32 #transparent =
                transport({ i: Nat -> Int32 }, n, n, eqRefl(n), x)
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, root, root.resolve("vectors.jar"),
            listOf("vectors.move", "vectors.keep"))
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Main.lymx")
        client.writeText("""
            package client
            import lym.core.*
            import vectors.*
            private fun head(xs: Vec<Int32, 1>): Int32 = when (xs) { case Vec.cons(k, x, tail) => x }
            public fun main(x: Int32): Int32 =
                head(move<Int32, 1, 1>(eqRefl<Nat>(1), Vec.cons<Int32, 0>(keep<7>(x), Vec.nil<Int32>)))
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(root)) }
        val entry = compilation.program("client.main").prepare()
        val checked = CheckedMir.verifyErasure(entry, lowerToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("-23", it.display(-23)) }
    }

    @Test fun customProofProjectionRetainsItsCheckedOperand() {
        val source = root.resolve("Choose.lymx")
        source.writeText("""
            import lym.core.*
            private fun pick(i: Nat, j: Nat, path: i == j, a: Nat, b: Nat): Nat = when (path) {
                case Eq.refl(at) => b
            }
            public fun choose(a: Nat, b: Nat): Nat = pick(7, 7, eqRefl<Nat>(7), a, b)
        """.trimIndent())
        val entry = CompilationSession().use { it.check(listOf(source)).program("choose").prepare() }
        val mir = lowerToMir(entry)
        CheckedMir.verifyErasure(entry, mir)
        val function = mir.functions.single()
        assertEquals(MirValue.Parameter(1), function.returnExpression)
        val wrong = MirFunction(function.name, function.ordinaryParameterTypes, function.ordinaryReturnType,
            MirValue.Parameter(0), function.typeBinders)
        val error = assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(entry, MirProgram(listOf(wrong))) }
        assertContains(error.message.orEmpty(), "changes the returned operand")
    }

    @Test fun proofEliminationCannotInventValuesOrConvertUnrelatedLayouts() {
        val source = root.resolve("reject").createDirectories().resolve("Bad.lymx")
        source.writeText("""
            package reject
            import lym.core.*
            public fun data<n: Nat>(same: n == n): Nat = transport({ i: Nat -> Nat }, n, n, same, n)
            public fun known(): Nat = data<7>(eqRefl<Nat>(7))
            private fun read(i: Nat, j: Nat, path: i == j): Nat = when (path) { case Eq.refl(at) => at }
            public fun field<n: Nat>(same: n == n): Nat = read(n, n, same)
            private fun select(path: true == true, a: Nat, b: Nat): Nat = when (path) { case Eq.refl(at) => b }
            public fun computed<n: Nat>(x: Nat): Nat = select(eqRefl(true), Nat.Succ(n), x)
            public fun convert<A: Type, B: Type>(same: A == B, x: A): B = transport({ t: Type -> t }, A, B, same, x)
        """.trimIndent())
        val known = CompilationSession().use { it.check(listOf(source), listOf(root)).program("reject.known").prepare() }
        val jar = root.resolve("known.jar")
        generateJvmFixture(CheckedMir.verifyErasure(known, lowerToMir(known))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("7", it.display()) }
        for (name in listOf("data", "field", "computed", "convert")) {
            val failure = assertFailsWith<CoreKernelException> {
                publishJvmFixtureLibrary(source, root, root.resolve("$name.jar"), listOf("reject.$name"))
            }
            val diagnostic = if (name == "convert") "changes the runtime layout" else "type index 'n' has no runtime value source"
            assertContains(failure.message.orEmpty(), diagnostic)
        }
    }
}
