package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class CallEvidenceTest {
    @TempDir lateinit var root: Path

    @Test fun resultAliasesIdentifyOnlyTheActualCallsCertificate() {
        val source = root.resolve("calls").createDirectories().resolve("Result.lym")
        val program = """
            package calls
            import lym.core.*
            private fun same(n: Nat): Nat #total #requires static (p: n == n)
                #ensures { result == n } = n
            private fun plain(n: Nat): Nat #total = n
            private fun use(a: Nat, b: Nat): Nat #total #requires static (p: a == b) = a
            public fun total(n: Nat): Nat #total {
                val x = same(n) using (p = eqRefl(n)) gives (received: x == n)
                return use(x, n) using (received)
            }
            public fun checked(n: Nat): Nat #nothrow {
                val x = same(n) gives (received: result == n)
                return use(x, n) using (p = received)
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(text: String) {
                source.writeText(text)
                compiler.check(listOf(source), listOf(root))
            }
            check(program)
            check(program.replace("received: x == n", "received"))
            for ((before, after, diagnostic) in listOf(
                Triple("received: x == n", "received: true", "does not match"),
                Triple("received: result == n", "received: true", "does not match"),
                Triple("same(n) gives", "plain(n) gives", "checked value postcondition"),
                Triple("received: result == n", "x: result == n", "different name"),
                Triple("return use(x, n) using (received)", "return use(plain(x) gives (h), n)", "gives"),
            )) {
                val error = assertFailsWith<LogicDiagnostic>(after) { check(program.replace(before, after)) }
                assertContains(error.message.orEmpty(), diagnostic)
            }
        }
    }

    @Test fun namedAndImplicitEvidenceBothStopAtTheFailureEdge() {
        val source = root.resolve("calls").createDirectories().resolve("Guard.lym")
        val program = """
            package calls
            import lym.core.*
            private fun verify(flag: Bool): Unit #total #requires (accepted: flag)
                #ensures { flag == true } = unit
            private fun keep(flag: Bool): Bool #total #requires static (accepted: flag) = flag
            public fun example(flag: Bool): Bool #nothrow = try {
                verify(flag) gives (checked: flag)
                keep(flag) using (accepted = checked)
            } catch { case err: RuntimeException => false }
        """.trimIndent()
        CompilationSession().use { compiler ->
            fun check(text: String): Unit {
                source.writeText(text)
                val entry = compiler.check(listOf(source), listOf(root)).selectExport("calls.example")
                val sir = assertNotNull(entry.owner.effectProgramOf(entry.name))
                val guards = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Decide>()
                assertEquals(1, guards.count { it.runtimeGuard != null })
            }
            check(program)
            val implicit = program.replace(" gives (checked: flag)", "").replace(" using (accepted = checked)", "")
            check(implicit)
            val message = assertFailsWith<LogicDiagnostic> {
                check(program.replace("=> false", "=> keep(flag) using (accepted = checked)"))
            }.message.orEmpty()
            assertContains(message, "checked")
            assertFailsWith<LogicDiagnostic> { check(implicit.replace("=> false", "=> keep(flag)")) }
        }
    }
}
