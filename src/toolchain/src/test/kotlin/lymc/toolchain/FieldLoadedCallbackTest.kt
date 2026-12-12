package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.elab.LogicDiagnostic
import lymc.sir.SirEffectTerminator
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class FieldLoadedCallbackTest {
    @TempDir lateinit var root: Path

    @Test fun theReturnedCallbackReentersOnlyItsActualCapturedField() {
        val source = root.resolve("reentry/Programs.lym")
        source.parent.createDirectories()
        val programs = """
            package reentry
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            class Box(var action: fun(n: Nat): Nat #nothrow,var writes: Nat)
            private fun identity(n: Nat): Nat #nothrow = n
            private fun follow(g: Box): (fun(n: Nat): Nat #nothrow) #nothrow = { n: Nat -> {
                g.writes = Succ(g.writes)
                when (n) {
                    case Zero => 0
                    case Succ(k) => {
                        val selected = g.action
                        selected(k)
                    }
                }
            } }
            public fun run(n: Nat): Nat #nothrow {
                val initial: fun(n: Nat): Nat #nothrow = identity
                val here = Box(initial,0)
                val other = Box(initial,0)
                here.action = follow(here)
                return here.action(n)
            }
        """.trimIndent()
        source.writeText(programs)
        val follow = source.functionName("reentry.follow")
        val snapshot = root.resolve("reentry.snapshot")
        val digest = CompilationSession().use { session ->
            session.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot)
        }
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
            val checked = session.checkLibraryFor("reentry.run").selectExport("reentry.run")
            val proof = checked.owner.replayDependencies(checked.name)
            assertTrue(follow.child("\$returnedClosure") in proof.certificates)
            assertTrue(follow.child("\$returnedClosureCompletion") in proof.certificates)
            assertTrue(follow.child("\$literal\$0").child("\$measuredFieldNormal") in proof.certificates)
            assertEquals(emptySet(), proof.axioms)
        }
        val replaced = programs.replace("here.action = follow(here)\n    return here.action(n)",
            "val saved = follow(here)\n    here.action = saved\n    here.action = follow(here)\n    return saved(n)")
        for ((text, expected) in listOf(
            programs.replace("follow(here)", "follow(other)") to "needs its actual captured field to hold this issued handle",
            replaced to "needs its actual captured field to hold this issued handle",
            programs.replace("selected(k)", "selected(Succ(k))") to "callback needs a checked receipt for its actual handle",
        )) {
            source.writeText(text)
            val failure = assertFailsWith<LogicDiagnostic> {
                CompilationSession().use { it.check(listOf(source), listOf(root)) }
            }
            assertContains(failure.message.orEmpty(), expected)
        }
    }

    @Test fun anOpenFieldWorkerProvesOnlyItsActuallySmallerReentry() {
        val source = root.resolve("measured/Worker.lym")
        source.parent.createDirectories()
        val worker = """
            package measured
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            public class Box(var action: fun(n: Nat): Nat #nothrow,var calls: Nat)
            public fun descend(g: Box,n: Nat): Nat #nothrow {
                g.calls = Succ(g.calls)
                return when (n) {
                    case Zero => 0
                    case Succ(k) => {
                        val selected = g.action
                        selected(k)
                    }
                }
            }
        """.trimIndent()
        val declared = source.functionNames(worker)
        val proofName = declared("measured.descend").child("\$measuredFieldNormal")
        val completionName = declared("measured.descend").child("\$measuredFieldCompletion")
        source.writeText(worker)
        val snapshot = root.resolve("descend.snapshot")
        val digest = CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root)).selectExport("measured.descend")
            val evidence = assertNotNull(checked.owner.localDeclarationEvidence(proofName))
            assertEquals(emptySet(), evidence.trustedAxioms)
            assertEquals(emptySet(), assertNotNull(checked.owner.localDeclarationEvidence(completionName)).trustedAxioms)
            session.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot)
        }
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
            val checked = session.checkLibraryFor("measured.descend").selectExport("measured.descend")
            val replay = checked.owner.replayDependencies(checked.name)
            assertContains(replay.certificates.keys, proofName)
            assertContains(replay.certificates.keys, completionName)
        }
        source.writeText(worker.replace("selected(k)", "selected(Succ(k))"))
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root)).selectExport("measured.descend")
            assertNull(checked.owner.localDeclarationEvidence(proofName))
        }
    }

    @Test fun anImportedFieldCallFramesTheReceiptAcrossAWriteToItsSibling() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("storage/Workers.lym")
        provider.parent.createDirectories()
        provider.writeText("""
            package storage
            public class Box<A: Type>(var action: fun(n: Nat): A #nothrow,var calls: Nat)
            public fun <A: Type> invoke(g: Box<A>,n: Nat): A #nothrow {
                g.calls = Nat.Succ(g.calls)
                return g.action(n)
            }
        """.trimIndent())
        val archive = root.resolve("storage.lymi")
        val digest = CompilationSession().use { it.publish(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("customer/Main.lym")
        client.parent.createDirectories()
        val source = """
            package customer
            import storage.*
            public fun relay(f: fun(n: Nat): Nat #nothrow,foreign: Box<Nat>,n: Nat): Nat #nothrow {
                val local = Box<Nat>(f,0)
                return invoke<Nat>(local,n)
            }
            private fun identity(n: Nat): Nat #nothrow = n
            public fun locallyIssued(n: Nat): Nat #nothrow {
                val f: fun(k: Nat): Nat #nothrow = identity
                val created = Box<Nat>(f,0)
                return invoke<Nat>(created,n)
            }
        """.trimIndent()
        client.writeText(source)
        val input = LogicLibraryInput(archive, digest)
        fun check() = CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(clientRoot)) }
        val checked = check()
        for (name in listOf("customer.relay", "customer.locallyIssued")) {
            val proof = checked.selectExport(name)
            assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
        }
        client.writeText(source.replace("invoke<Nat>(local,n)", "invoke<Nat>(foreign,n)"))
        val rejected = assertFailsWith<LogicDiagnostic> { check() }
        assertContains(rejected.message.orEmpty(), "needs a checked callback receipt for its actual field")
    }

    @Test fun anActualFieldReadKeepsTheWrittenHandleEvenAfterAnOverwrite() {
        val source = root.resolve("stored/Workers.lym")
        source.parent.createDirectories()
        val text = """
            package stored
            public class Box(var action: fun(n: Nat): Nat #nothrow, var other: fun(n: Nat): Nat #nothrow)
            public fun saved(g: Box,b: Box,checked: fun(n: Nat): Nat #nothrow,n: Nat): Nat #nothrow {
                g.action = checked
                val selected = g.action
                g.action = b.action
                return selected(n)
            }
            public fun direct(g: Box,checked: fun(n: Nat): Nat #nothrow,n: Nat): Nat #nothrow {
                g.action = checked
                return g.action(n)
            }
            public fun identity(n: Nat): Nat #nothrow = n
            public fun locallyIssued(n: Nat): Nat #nothrow {
                val f: fun(k: Nat): Nat #nothrow = identity
                val g = Box(f,f)
                g.action = f
                return g.action(n)
            }
            public fun initialized(b: Box,n: Nat): Nat #nothrow {
                val f: fun(k: Nat): Nat #nothrow = identity
                val g = Box(f,b.other)
                return g.action(n)
            }
        """.trimIndent()
        source.writeText(text)
        val snapshot = root.resolve("stored.snapshot")
        val digest = CompilationSession().use { session ->
            val program = session.check(listOf(source), listOf(root)).selectExport("stored.direct")
            val sir = assertNotNull(program.owner.effectProgramOf(program.name))
            val heapAndCalls = effectTerminators(sir.blocks).filter {
                it is SirEffectTerminator.FieldRequest || it is SirEffectTerminator.InvokeCallback
            }.toList()
            assertEquals(listOf(SirEffectTerminator.WriteField::class, SirEffectTerminator.ReadField::class,
                SirEffectTerminator.InvokeCallback::class), heapAndCalls.map { it::class })
            session.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot)
        }
        for ((original, replacement) in listOf(
            "val selected = g.action" to "val selected = b.action",
            "val selected = g.action" to "val selected = g.other",
            "return selected(n)" to "return g.action(n)",
            "val g = Box(f,b.other)" to "val g = Box(b.other,f)",
        )) {
            source.writeText(text.replace(original, replacement))
            val failure = assertFailsWith<LogicDiagnostic> {
                CompilationSession().use { it.check(listOf(source), listOf(root)) }
            }
            assertContains(failure.message.orEmpty(), "callback needs a checked receipt for its actual handle")
        }
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
            for (name in listOf("stored.saved", "stored.direct", "stored.locallyIssued", "stored.initialized")) {
                val proof = session.checkLibraryFor(name).selectExport(name)
                assertEquals(emptySet(), proof.owner.replayDependencies(proof.name).axioms)
            }
        }
    }
}
