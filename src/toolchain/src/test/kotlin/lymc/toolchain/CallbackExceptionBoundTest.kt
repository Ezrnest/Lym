package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.LogicDiagnostic
import lymc.sir.EffectCallbackType
import org.junit.jupiter.api.io.TempDir

class CallbackExceptionBoundTest {
    @TempDir lateinit var root: Path

    @Test fun anEscapingGuardMustFitOneAlternativeOfThePublicBound() {
        val file = root.resolve("cells").createDirectories().resolve("Apply.lym")
        val source = """
            package cells
            import lym.core.*
            public class Cell(var n: Nat, var other: Nat)
            public class Failed(var code: Nat): Exception("guard")
            public type Start = fun(c: Cell): Nat #nothrow #requires { active: c.n == 0 } else throw Failed(41)
            public fun apply(c: Cell, op: Start): Nat #throws Failed = op(c)
            public class Other(): Exception("other")
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val compiled = session.check(listOf(file), listOf(root))
            val signature = assertNotNull(compiled.effectExecutionEntry("cells.apply")).sourceInterface
            assertEquals(false, signature.noThrow)
            assertEquals(setOf(LName("lym.core.RuntimeException"), LName("cells.Failed")), signature.contract.exceptions.toSet())
            for (bound in listOf("#throws Other", "", "#nothrow")) {
                file.writeText(source.replace("#throws Failed", bound))
                assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun onlyTheLastApplicationCarriesTheBodyBoundAcrossAStoredModule() {
        val file = root.resolve("api").createDirectories().resolve("Factory.lym")
        file.writeText("""
            package api
            public class Missing(): Exception("missing")
            public fun plain(x: Nat)(y: Nat): Nat = x
            public fun safe(x: Nat)(y: Nat): Nat #nothrow = x
            public fun checked(x: Nat)(y: Nat): Nat #throws Missing = x
            public fun nested(x: Nat)(y: Nat)(z: Nat): Nat = z
        """.trimIndent())
        fun verify(module: CheckedCompilation) {
            fun shape(name: String) = assertNotNull(EffectCallbackType.shape(
                assertNotNull(module.effectExecutionEntry("api.$name")).sourceInterface.returnType))
            val plain = shape("plain")
            val safe = shape("safe")
            val checked = shape("checked")
            assertEquals(LymTerm.Const(LName("lym.core.RuntimeException")), plain.errorType)
            assertEquals(LymTerm.Const(CorePrelude.NOTHING), safe.errorType)
            assertNotEquals(plain.errorType, checked.errorType)
            assertNotEquals(safe.errorType, checked.errorType)
            val nested = shape("nested")
            assertEquals(safe.errorType, nested.errorType)
            assertEquals(plain.errorType, assertNotNull(EffectCallbackType.shape(
                assertNotNull(nested.independentResult))).errorType)
        }
        val snapshot = root.resolve("api.snapshot")
        val input = CompilationSession().use { session ->
            verify(session.check(listOf(file), listOf(root)))
            LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot))
        }
        Files.delete(file)
        val client = root.resolve("client").createDirectories().resolve("Use.lym")
        client.writeText("""
            package client
            import api.*
            public fun use(n: Nat): Nat #throws Missing = checked(n)(n)
        """.trimIndent())
        CompilationSession(listOf(input)).use { session ->
            verify(session.checkLibraryFor("api.plain"))
            assertNotNull(session.check(listOf(client), listOf(root)).effectExecutionEntry("client.use"))
            client.writeText(Files.readString(client).replace(" #throws Missing", ""))
            val wrong = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root)) }
            assertContains(wrong.message.orEmpty(), "api.Missing")
            assertContains(wrong.message.orEmpty(), "outside the implicit RuntimeException bound")
        }
    }

    @Test fun aWiderBoundStillNeedsTheReceiptOfTheActualWorker() {
        val file = root.resolve("callbacks").createDirectories().resolve("Use.lym")
        file.writeText("""
            package callbacks
            public type Action = fun(Nat): Nat
            public fun identity(x: Nat): Nat #nothrow = x
            public fun apply(f: Action, x: Nat): Nat #nothrow = f(x)
            public fun entry(x: Nat): Nat #nothrow {
                val f: Action = identity
                return apply(f, x)
            }
        """.trimIndent())
        CompilationSession().use { session ->
            val compiled = session.check(listOf(file), listOf(root))
            val entry = compiled.selectExport("callbacks.entry")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
            file.writeText(Files.readString(file).replace("Nat #nothrow = x", "Nat = x"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "checked #nothrow signature")
        }
    }

    @Test fun conditionalReceiptDoesNotStrengthenThePublishedFunction() {
        val file = root.resolve("plain").createDirectories().resolve("Apply.lym")
        file.writeText("""
            package plain
            public fun apply(f: fun(Nat): Nat, n: Nat): Nat = f(n)
            private fun identity(x: Nat): Nat #nothrow = x
            public fun entry(x: Nat): Nat = apply(identity, x)
        """.trimIndent())
        CompilationSession().use { session ->
            val compiled = session.check(listOf(file), listOf(root))
            for (name in listOf("plain.apply", "plain.entry")) {
                val entry = assertNotNull(compiled.effectExecutionEntry(name))
                assertEquals(false, entry.sourceInterface.noThrow)
            }
            val entry = compiled.selectExport("plain.entry")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
        }
    }

    @Test fun aLocalHandlerCanCloseTheReceiptWithoutStrengtheningThePublicSignature() {
        val file = root.resolve("guarded").createDirectories().resolve("Apply.lym")
        val source = """
            package guarded
            public class Missing(): Exception("missing")
            public fun apply(f: fun(Nat): Nat #throws Missing, n: Nat): Nat =
                try { f(n) } catch { case caught: Exception => 0 }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val compiled = session.check(listOf(file), listOf(root))
            val entry = assertNotNull(compiled.effectExecutionEntry("guarded.apply"))
            assertEquals(false, entry.sourceInterface.noThrow)
            val partial = source.replace("case caught: Exception => 0", "case caught: Missing => 0")
            file.writeText(partial)
            val remaining = session.check(listOf(file), listOf(root)).selectExport("guarded.apply")
            assertEquals(listOf(LName("lym.core.RuntimeException")),
                assertNotNull(remaining.owner.effectInterfaceOf(remaining.name)).contract.exceptions)
            file.writeText(partial.replace("n: Nat): Nat =", "n: Nat): Nat #nothrow ="))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            file.writeText(source.replace("case caught: Exception", "case caught: RuntimeException"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "'guarded.Missing' escape outside the implicit RuntimeException bound")
        }
    }

    @Test fun anOpenExceptionBoundPropagatesWithoutPromisingNormalReturn() {
        val file = root.resolve("forward").createDirectories().resolve("Apply.lym")
        val source = """
            package forward
            public class Missing(): Exception("missing")
            public fun apply(f: fun(Nat): Nat #throws Exception, n: Nat): Nat #throws Exception = f(n)
            public fun relay(f: fun(Nat): Nat #throws Exception, n: Nat): Nat #throws Exception = apply(f, n)
            public fun recover(n: Nat): Nat #nothrow =
                try { relay({ x -> throw Missing() }, n) } catch { case caught: Exception => n }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val compiled = session.check(listOf(file), listOf(root))
            for (name in listOf("forward.apply", "forward.relay")) {
                assertEquals(false, assertNotNull(compiled.effectExecutionEntry(name)).sourceInterface.noThrow)
            }
            val entry = compiled.selectExport("forward.recover")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
            file.writeText(source.replace("case caught: Exception", "case caught: Missing"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            file.writeText(source.replace("#throws Exception", "#throws Missing"))
            val precise = session.check(listOf(file), listOf(root)).selectExport("forward.recover")
            assertEquals(emptySet(), precise.owner.linkedEffectNormalExitsOf(precise.name).axioms)
            file.writeText(source.replace("n: Nat): Nat #throws Exception", "n: Nat): Nat #throws Missing"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "'lym.core.Exception' escape outside its declared #throws bound")
        }
    }

    @Test fun eachCallbackGuardAndBodyAlternativeMustBeCoveredAtEveryBoundary() {
        val file = root.resolve("guarded").createDirectories().resolve("Apply.lym")
        val source = """
            package guarded
            import lym.core.*
            public class First(var code: Nat): Exception("first")
            public class Second(var code: Nat): Exception("second")
            public class Missing(var code: Nat): Exception("missing")
            public type Action = fun(x: Nat, y: Nat): Nat #throws Missing
                #requires { first: x == 0 } else throw First(41)
                #requires { second: y == 0 } else throw Second(y)
            public fun apply(f: Action, x: Nat, y: Nat): Nat #throws { First, Second, Missing } = f(x,y)
            public fun relay(f: Action, x: Nat, y: Nat): Nat #throws { First, Missing } =
                try { apply(f,x,y) } catch { case caught: Second => caught.code }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val module = session.check(listOf(file), listOf(root))
            for ((function, roots) in listOf("apply" to listOf("First", "Second", "Missing"), "relay" to listOf("First", "Missing"))) {
                val entry = module.selectExport("guarded.$function")
                val signature = assertNotNull(entry.owner.effectInterfaceOf(entry.name))
                assertEquals(false, signature.noThrow)
                assertEquals(LName("lym.core.Exception"), signature.errorBound)
                assertEquals(roots.map { LName("guarded.$it") }.toSet() + LName("lym.core.RuntimeException"),
                    signature.contract.exceptions.toSet())
            }
            for (missing in listOf("First", "Second", "Missing")) {
                val rest = listOf("First", "Second", "Missing").filterNot { it == missing }
                file.writeText(source.replace("{ First, Second, Missing }", rest.joinToString(", ", "{ ", " }")))
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "'guarded.$missing' escape outside its declared #throws bound")
            }
            file.writeText(source.replace("case caught: Second", "case caught: First"))
            val missed = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(missed.message.orEmpty(), "'guarded.Second' escape outside its declared #throws bound")
        }
    }

    @Test fun aRethrownParentViewKeepsTheCallbackAlternativesButCannotAdmitAnUnrelatedFailure() {
        val file = root.resolve("forward").createDirectories().resolve("Relay.lym")
        val source = """
            package forward
            public class Left(): Exception("left")
            public class Right(): Exception("right")
            public class Other(): Exception("other")
            public type Action = fun(n: Nat): Nat #throws { Left, Right }
            public fun relay(f: Action, n: Nat): Nat #throws { Left, Right } =
                try { f(n) } catch { case caught: Exception => { val saved = caught; throw saved } }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root)).selectExport("forward.relay")
            assertEquals(LName("lym.core.Exception"), assertNotNull(checked.owner.effectInterfaceOf(checked.name)).errorBound)
            for ((variant, missing) in listOf(
                source.replace("throw saved", "throw Other()") to "Other",
                source.replace("): Nat #throws { Left, Right } =", "): Nat #throws Left =") to "Right",
            )) {
                file.writeText(variant)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "'forward.$missing' escape outside its declared #throws bound")
            }
        }
    }

    @Test fun rejectsNonExceptionRootsInAGroupedSignature() {
        val file = root.resolve("bad").createDirectories().resolve("Use.lym")
        file.writeText("package bad\npublic type Action = fun(Nat)(Nat): Nat #throws Bool")
        CompilationSession().use { session ->
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "#throws expects a checked nominal Exception type")
        }
    }
}
