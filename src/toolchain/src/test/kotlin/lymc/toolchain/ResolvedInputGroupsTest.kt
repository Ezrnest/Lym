package lymc.toolchain

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class ResolvedInputGroupsTest {
    @TempDir lateinit var root: Path

    @Test fun omittedContextAndNamedReceiverArgumentsUseTheSelectedSlots() {
        CompilationSession().use { compiler ->
            for (mode in listOf(" #total", "")) {
                val source = """
                    package client
                    public fun fromContext(context n: Nat, k: Nat -> Nat -> Nat): Nat$mode = k(n)(n)
                    public fun fromReceiver(this: Nat, flag: Bool, k: Nat -> Nat -> Nat): Nat$mode =
                        if (flag) k(this)(this) else this
                    public fun use(context n: Nat, steps: Nat -> Nat -> Nat, flat: (Nat, Nat) -> Nat): Nat$mode {
                        val x = fromContext(steps)
                        val y = fromContext(k = steps)
                        return n.fromReceiver(k = steps, flag = true)
                    }
                """.trimIndent()
                checkVariants(compiler, source, "fromContext(steps)", "fromContext(k = steps)",
                    "n.fromReceiver(k = steps, flag = true)")
            }
        }
    }

    @Test fun aSelectedFunctionContextMustMeetItsDeclaredGrouping() {
        CompilationSession().use { compiler ->
            val source = """
                package client
                public fun run(context k: Nat -> Nat -> Nat, n: Nat): Nat #total = k(n)(n)
                public fun use(steps: Nat -> Nat -> Nat, flat: (Nat, Nat) -> Nat): Nat #total =
                    withContext(steps) { run(0) }
            """.trimIndent()
            checkVariants(compiler, source, "withContext(steps)")
        }
    }

    @Test fun logicalCallsAlsoCheckAnExplicitReceiverAndOmittedContext() {
        CompilationSession().use { compiler ->
            val source = """
                package client
                public fun fromContext(context n: Nat, k: Nat -> Nat -> Nat): Nat #total = k(n)(n)
                public fun fromReceiver(this: Nat, k: Nat -> Nat -> Nat): Nat #total = k(this)(this)
                public ghost fun first(context n: Nat, steps: Nat -> Nat -> Nat, flat: (Nat, Nat) -> Nat): Nat =
                    fromContext(steps)
                public ghost fun second(n: Nat, steps: Nat -> Nat -> Nat, flat: (Nat, Nat) -> Nat): Nat =
                    n.fromReceiver(steps)
            """.trimIndent()
            checkVariants(compiler, source, "fromContext(steps)", "n.fromReceiver(steps)")
        }
    }

    private fun checkVariants(compiler: CompilationSession, source: String, vararg calls: String) {
        val file = root.resolve("client").createDirectories().resolve("Slots.lym")
        file.writeText(source)
        compiler.check(listOf(file), listOf(root))
        for (call in calls) {
            check(call in source)
            file.writeText(source.replace(call, call.replace("steps", "flat")))
            val failure = assertFailsWith<LogicDiagnostic>(call) { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "parameter group", message = call)
        }
    }
}
