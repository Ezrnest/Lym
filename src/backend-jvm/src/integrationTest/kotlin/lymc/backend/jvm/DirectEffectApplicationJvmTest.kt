package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmValue
import lymc.erasure.lowerEffectToMir
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class DirectEffectApplicationJvmTest {
    @TempDir lateinit var root: Path

    private fun compile(body: String, parameters: String = ""): JvmFixture {
        val file = root.resolve("groups").createDirectories().resolve("Calls.lym")
        file.writeText("""
            package groups
            import lym.core.*
            private class Counter(var n: Nat)
            private class Stop(): RuntimeException("stop")
            private fun tick(c: Counter): Nat #nothrow {
                c.n = Nat.Succ(c.n)
                return c.n
            }
            private fun two(c: Counter, a: Nat)(b: Nat, d: Nat): List<Nat> {
                val last = tick(c)
                return [d, a, b, last]
            }
            private fun three(c: Counter, a: Nat)(b: Nat)(d: Nat): List<Nat> {
                val last = tick(c)
                return [b, a, d, last]
            }
            private fun select<A>(a: A)(b: A, d: A)(e: A): A #total = d
            private fun collect(a: Nat)(b: Nat, d: Nat)(e: Nat): List<Nat> #total = [e, d, b, a]
            public fun entry($parameters): List<List<Nat>> {
                val c = Counter(0)
                $body
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("groups.entry"))
        return generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry)))
    }

    private fun JvmFixture.entryBody(): String {
        val header = "fun `${checked.target.entry.method.methodName}`("
        assertContains(source, header)
        return source.substringAfter(header).substringBefore("\n    }")
    }

    @Test fun consecutiveApplicationsCallTheFinalWorkerAfterAllArguments() {
        val application = compile("""
            val x = two(c, tick(c))(tick(c), tick(c))
            val y = three(c, tick(c))(tick(c))(tick(c))
            return [x, y]
        """)
        val body = application.entryBody()
        val factories = application.checked.target.functions.filter { function ->
            val binding = function.blocks.singleOrNull()?.instructions?.singleOrNull() as? JvmEffectInstruction.Bind
            binding?.value is JvmValue.CapturedClosure
        }
        // The verified JVM program and the public worker signatures are still intact.
        assertEquals(3, factories.size)
        for (factory in factories) assertFalse("`${factory.method.methodName}`(" in body, body)
        assertFalse(".invoke(" in body, body)
        val jar = root.resolve("direct.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("[[3, 1, 2, 4], [6, 5, 7, 8]]", it.display()) }
    }

    @Test fun totalFunctionsConsumeEffectfulArgumentsWithoutInterveningClosures() {
        val application = compile("""
            val x = collect(tick(c))(tick(c), tick(c))(tick(c))
            return [x]
        """)
        val jar = root.resolve("total.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("[[4, 3, 2, 1]]", it.display()) }
    }

    @Test fun consecutiveApplicationsSurviveBranchJoinsInLaterGroups() {
        val application = compile("""
            val x = two(c, tick(c))(if (flag) tick(c) else 42, tick(c))
            val y = three(c, tick(c))(if (flag) tick(c) else 43)(if (flag) 44 else tick(c))
            val z = collect(tick(c))(if (flag) tick(c) else 45, tick(c))(if (flag) 46 else tick(c))
            return [x, y, z]
        """, "flag: Bool")
        val jar = root.resolve("branches.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) {
            assertEquals("[[3, 1, 2, 4], [6, 5, 44, 7], [46, 10, 9, 8]]", it.display(true))
            assertEquals("[[2, 1, 42, 3], [43, 4, 5, 6], [9, 8, 45, 7]]", it.display(false))
        }
    }

    @Test fun throwingArgumentSkipsRemainingArgumentsAndBody() {
        val application = compile("""
            val stop = Stop()
            val x = try {
                two(c, tick(c))(if (abort) { throw stop } else { tick(c) }, tick(c))
            } catch { case caught: Stop => [c.n] }
            return [x, [c.n]]
        """, "abort: Bool")
        val jar = root.resolve("abort.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) {
            assertEquals("[[1], [1]]", it.display(true))
            assertEquals("[[3, 1, 2, 4], [4]]", it.display(false))
        }
    }

    @Test fun genericCallsRetainTheOrderOfEffectfulArguments() {
        val application = compile("""
            val x = select<Nat>(tick(c))(tick(c), tick(c))(tick(c))
            return [[x, c.n]]
        """)
        val jar = root.resolve("generic.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("[[3, 4]]", it.display()) }
    }

    @Test fun importedGroupsAreDirectWhenTheImplementationIsLinked() {
        val library = root.resolve("library").createDirectories().resolve("Operations.lym")
        library.writeText("""
            package library
            public fun left(a: Nat)(b: Nat): Nat = a
            public fun right<A>(a: A)(b: A): A #total = b
        """.trimIndent())
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        client.writeText("""
            package client
            import library.left as first
            import library.right as last
            public fun entry(a: Nat, b: Nat): List<Nat> = [first(a)(b), last<Nat>(a)(b)]
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(client, library), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("client.entry"))
        val application = generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry)))
        val jar = root.resolve("imported.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("[5, 7]", it.display(5, 7)) }
    }

    @Test fun aReusedPartialApplicationStillRetainsItsOriginalCapture() {
        val application = compile("""
            val saved = two(c, tick(c))
            val x = saved(tick(c), tick(c))
            val y = saved(tick(c), tick(c))
            return [x, y]
        """)
        val body = application.entryBody()
        assertFalse(".invoke(" in body, body)
        val jar = root.resolve("saved.jar")
        application.compile().writeJar(jar)
        assertNoReachableClosures(jar)
        withJvmFixture(jar) { assertEquals("[[3, 1, 2, 4], [6, 1, 5, 7]]", it.display()) }
    }
}
