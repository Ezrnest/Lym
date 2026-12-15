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

class JvmCallEvidenceTest {
    @TempDir lateinit var root: Path

    @Test fun onlySuccessfulCallsSupplyTheirResultCertificateAcrossRuntimeDecisions() {
        val sources = root.resolve("provider")
        val provider = sources.resolve("api").createDirectories().resolve("Verify.lym")
        provider.writeText("""
            package api
            import lym.core.*
            public fun choose(a: Bool, b: Bool, x: Nat): Nat #total
                #requires { one: a }
                #requires { two: b }
                #ensures { result == x } = x
            public fun first(x: Nat)(later: Nat): Nat #total #ensures { result == x } = x
            public fun use(x: Nat, y: Nat): Nat #total #requires static { p: x == y } = x
        """.trimIndent())
        val published = publishJvmFixtureLibrary(provider, sources, root.resolve("checked.jar"),
            listOf("api.choose", "api.first", "api.use"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val source = clientRoot.resolve("client").createDirectories().resolve("Call.lym")
        source.writeText("""
            package client
            import lym.core.*
            import api.*
            private class Counter(var n: Nat)
            private fun tick(c: Counter, answer: Bool): Bool #nothrow {
                c.n = Nat.Succ(c.n)
                return answer
            }
            public fun entry(a: Bool, b: Bool, n: Nat): Pair<Nat, Nat> #nothrow {
                val c = Counter(0)
                val r = try {
                    val y = choose(tick(c, a), tick(c, b), n) gives (same: y == n)
                    val checked = use(y, n) using (p = same)
                    val saved = first(checked)
                    val z = saved(0) gives (kept: z == checked)
                    use(z, checked) using (p = kept)
                } catch { case err: RuntimeException => 99 }
                return (r, c.n)
            }
        """.trimIndent())
        val client = CompilationSession(listOf(published.logic)).use { it.check(listOf(source), listOf(clientRoot)) }
        val entry = assertNotNull(client.effectExecutionEntry("client.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("call.jar")
        generateJvmFixture(checked, listOf(published.jvm), client.libraryOrigins, client.callableGroups).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(17, 2)", runtime.display(true, true, 17))
            assertEquals("(99, 2)", runtime.display(false, true, 18))
            assertEquals("(99, 2)", runtime.display(true, false, 19))
        }
    }
}
