package lymc.backend.jvm

import java.nio.file.Files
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

class CallbackExceptionBoundJvmTest {
    @TempDir lateinit var root: Path

    @Test fun forwardedGuardsEscapeAtTheirCheckedRuntimeTypeAcrossAThinInterface() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Apply.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Cell(var n: Nat, var other: Nat)
            public class Failed(var code: Nat): RuntimeException("guard")
            public type Start = fun(c: Cell): Nat #nothrow #requires { active: c.n == 0 } else throw Failed(41)
            public fun apply(c: Cell, op: Start): Nat = op(c)
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"),
            listOf("cells.apply"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        client.writeText("""
            package use
            import lym.core.*
            import cells.*
            public fun relay(c: Cell, op: Start): Nat = apply(c, op)
            public fun entry(): List<Nat> #nothrow {
                val c = Cell(0,0)
                val f: Start = { x -> { x.n = Nat.Succ(x.n); x.n } }
                val a = try { relay(c,f) } catch { case e: RuntimeException => 99 }
                val b = try { relay(c,f) } catch {
                    case e: Failed => e.code
                    case other: RuntimeException => 99
                }
                return [a,b,c.n]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("use.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[1, 41, 1]", it.display()) }
    }

    @Test fun anIsolatedClientForwardsTheFirstFailingGuardOrTheActualCallbackException() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("checks").createDirectories().resolve("Apply.lym")
        provider.writeText("""
            package checks
            import lym.core.*
            public class First(var code: Nat): Exception("first")
            public class Second(var code: Nat): Exception("second")
            public class Missing(var count: Nat): Exception("missing")
            public type Action = fun(x: Nat, y: Nat): Nat #throws Missing
                #requires { first: x == 0 } else throw First(41)
                #requires { second: y == 0 } else throw Second(y)
            public fun apply(f: Action, x: Nat, y: Nat): Nat #throws { First, Second, Missing } = f(x,y)
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("checks.jar"),
            listOf("checks.apply"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Use.lym")
        client.writeText("""
            package use
            import lym.core.*
            import checks.*
            public fun relay(f: Action, x: Nat, y: Nat): Nat #throws { First, Missing } =
                try { apply(f,x,y) } catch { case caught: Second => caught.code }
            public fun run(f: Action, x: Nat, y: Nat): Nat #nothrow =
                try { relay(f,x,y) } catch {
                    case e: First => e.code
                    case e: Missing => { e.count = Nat.Succ(e.count); e.count }
                    case e: Exception => 99
                }
            public fun entry(): List<Nat> #nothrow {
                val issue = Missing(0)
                val f: Action = { x,y -> { issue.count = Nat.Succ(issue.count); throw issue } }
                val a = run(f,4,17)
                val b = run(f,0,17)
                val before = issue.count
                val c = run(f,0,0)
                return [a,b,before,c,issue.count]
            }
        """.trimIndent())
        val compiled = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compiled.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compiled.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[41, 17, 0, 2, 2]", it.display()) }
    }

    @Test fun anExceptionalFinalGroupPreservesItsCapturedReceiverAndFailure() {
        val source = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package callbacks
            public class Missing(var count: Nat): Exception("missing")
            private fun read(cell: Missing)(fail: Bool): Nat #throws Missing {
                if (fail) { cell.count = 29; throw cell }
                return cell.count
            }
            private fun apply(f: fun(Bool): Nat #throws Missing, fail: Bool): Nat #nothrow =
                try { f(fail) } catch {
                    case caught: Missing => caught.count
                    case other: Exception => 99
                }
            public fun entry(): List<Nat> {
                val cell = Missing(7)
                val saved = read(cell)
                val before = apply(saved, false)
                val direct = try { read(cell)(true) } catch {
                    case caught: Missing => caught.count
                    case other: Exception => 98
                }
                cell.count = 11
                val again = apply(saved, false)
                val viaCallback = apply(saved, true)
                return [before, direct, again, viaCallback, cell.count]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("callbacks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("exceptional-callback.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[7, 29, 11, 29, 29]", it.display()) }
    }

    @Test fun widerSignaturesExecuteTheCheckedWorkers() {
        val source = root.resolve("callbacks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package callbacks
            public class Missing(): Exception("missing")
            private fun apply(f: fun(Nat): Nat, n: Nat): Nat = f(n)
            private fun identity(x: Nat): Nat #nothrow = x
            private fun first(x: Nat)(y: Nat): Nat #throws Missing = x
            public fun entry(): Nat {
                val f: fun(Nat): Nat = identity
                val widened: fun(Nat): Nat #throws Missing = identity
                val start = apply(f, 42)
                return try {
                    val g: fun(Nat): Nat #throws Missing = first(widened(start))
                    g(17)
                } catch {
                    case caught: Missing => 83
                    case other: Exception => 93
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("callbacks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("callbacks.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("42", it.display()) }
    }
}
