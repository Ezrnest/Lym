package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import lymc.elab.LogicDiagnostic
import org.junit.jupiter.api.io.TempDir

class TotalCallbackContractTest {
    @TempDir lateinit var root: Path

    @Test fun genericAndGroupedContractsUseTheDeclaredTelescope() {
        val source = root.resolve("generic").createDirectories().resolve("Use.lym")
        val program = """
            package generic
            public type Keep<A> = fun(x: A): A #total #ensures { result == x }
            public fun preserve<A>(f: Keep<A>, x: A): A #total #ensures { result == x } = f(x)
            public fun invoke(f: fun(a: Nat)(b: Nat): Nat #total
                #requires static { same: a == b } #ensures { result == a }, n: Nat): Nat #total
                #ensures { result == n } = f(n)(n)
            public type Indexed(g: fun(a: Nat)(b: Nat): Nat #total
                #requires static { same: a == b } #ensures { result == a }, n: Nat) = g(n)(n) == n
            public fun guarded(f: fun(a: Nat): Nat #total #requires static { ok: a == 1 }): Nat #total = f(1)
            public fun test(n: Nat): Nat #total = preserve<Nat>({ x -> x }, n)
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(program)
            session.check(listOf(source), listOf(root)).selectExport("generic.test")
            for (bad in listOf(program.replace("f(n)(n)", "f(n)(0)"), program.replace("= f(1)", "= f(0)"),
                program.replace("g(n)(n)", "g(n)(0)"), program.replace("{ x -> x }", "{ x -> 0 }"))) {
                source.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(source), listOf(root)) }
            }
        }
    }

    @Test fun positiveResultsAdmitTheNextCallButDoNotAdmitAStrongerEntry() {
        val file = root.resolve("positive").createDirectories().resolve("Calls.lym")
        val source = """
            package positive
            import lym.core.*
            import lym.math.nat.order.*
            public type Positive = fun(x: Nat): Nat #total
                #requires static { valid: Lt<0,x> } #ensures { Lt<0,result> }
            public fun twice(f: Positive, x: Nat): Nat #total
                #requires static { start: Lt<0,x> } #ensures { Lt<0,result> } = f(f(x) using (valid = start))
            private fun step(n: Nat): Nat #total #requires static { Lt<0,n> }
                #ensures { Lt<0,result> } by proof { @exact(True.intro) } = Nat.Succ(n)
            public fun run(): Nat #total = twice(step, 1)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("positive.run")
            file.writeText(source.replace("Lt<0,n>", "Lt<10,n>"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertEquals(source.lines().size, failure.span.start.line, failure.message)
        }
    }

    @Test fun eachCallNeedsEvidenceAboutItsOwnArgumentAndProvidesItsOwnResultFact() {
        val source = root.resolve("steps").createDirectories().resolve("Twice.lym")
        val program = """
            package steps
            public type Step = fun(x: Nat): Nat #total #requires static { valid: x == 1 } #ensures { result == 1 }
            public fun twice(f: Step, x: Nat): Nat #total #requires static { start: x == 1 } #ensures { result == 1 } = f(f(x))
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(program)
            session.check(listOf(source), listOf(root)).selectExport("steps.twice")
            // Check the two calls independently of any proof required at the function exit.
            val calls = program.replace(" #ensures { result == 1 } = f", " = f")
            source.writeText(calls)
            session.check(listOf(source), listOf(root)).selectExport("steps.twice")
            for (invalid in listOf(
                calls.replace(" #requires static { start: x == 1 }", ""),
                calls.replace("result == 1", "result == result"),
                calls.replace("= f(f(x))", "= f(f(0))"),
                program.replace("result == 1 } = f", "result == 0 } = f"),
            )) {
                source.writeText(invalid)
                val failure = assertFailsWith<LogicDiagnostic>(invalid) { session.check(listOf(source), listOf(root)) }
                assertEquals(invalid.lines().size, failure.span.start.line, failure.message)
            }
        }
    }

    @Test fun aPublishedStepRetainsItsContractThroughImportsLocalBindingsAndCallbackArguments() {
        val provider = root.resolve("api").createDirectories().resolve("Steps.lym")
        provider.writeText("""
            package api
            public type Step = fun(x: Nat): Nat #total
                #requires static { valid: x == 1 } #ensures { result == 1 }
            public fun twice(f: Step, x: Nat): Nat #total
                #requires static { start: x == 1 } #ensures { result == 1 } = f(f(x))
            public fun keep(n: Nat): Nat #total
                #requires static { same: n == 1 } #ensures { result == 1 } by proof { @exact(same) } = n
        """.trimIndent())
        val archive = root.resolve("steps.lymi")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput(archive, publisher.publishInterface(listOf(provider), listOf(root), archive).sha256)
        }
        Files.delete(provider)
        val client = root.resolve("client").createDirectories().resolve("Use.lym")
        val declarations = """
            package client
            import api.Step as Action
            import api.twice as repeatStep
            import api.keep as preserve
            private fun zero(n: Nat): Nat #total #ensures { result == 0 } = 0
        """.trimIndent()
        CompilationSession(listOf(input)).use { session ->
            val saved = """
                public fun saved(f: Action, x: Nat): Nat #total
                    #requires static { ready: x == 1 } #ensures { result == 1 } {
                    val next = f
                    return next(next(x) using (valid = ready))
                }
            """.trimIndent()
            client.writeText(declarations + "\n" + saved)
            session.check(listOf(client), listOf(root)).selectExport("client.saved")
            val badArgument = declarations + "\n" + saved.replace("next(x) using (valid = ready)", "next(0)")
            client.writeText(badArgument)
            val missing = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertEquals("return next(next(0))", badArgument.lines()[missing.span.start.line - 1].trim(), missing.message)

            fun entry(call: String) = declarations + "\npublic fun entry(): Nat #total #ensures { result == 1 } = " + call
            for (target in listOf("preserve", "{ n -> n }")) {
                client.writeText(entry("repeatStep($target, 1)"))
                val checked = session.check(listOf(client), listOf(root)).selectExport("client.entry")
                assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            }
            for (invalid in listOf("repeatStep(zero, 1)", "repeatStep({ n -> 0 }, 1)", "repeatStep(preserve, 0)")) {
                val program = entry(invalid)
                client.writeText(program)
                val failure = assertFailsWith<LogicDiagnostic>(invalid) { session.check(listOf(client), listOf(root)) }
                assertEquals(program.lines().size, failure.span.start.line, failure.message)
            }
        }
    }
}
