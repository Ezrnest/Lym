package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerToMir
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.junit.jupiter.api.io.TempDir

class GhostAssignmentJvmTest {
    @TempDir lateinit var root: Path

    private fun fixture(pkg: String, name: String): Path {
        val file = "Ghost$name.lym"
        return Files.copy(testResource("fixtures/program-contracts/surface/$file"), root.resolve(pkg).createDirectories().resolve(file))
    }

    private fun reject(file: Path, source: String, reason: String) {
        file.writeText(source)
        val failure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(file), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), reason)
    }

    @Test fun bothArmsUseTheSameIncomingVersionsAndInnerBindingsStayLocal() {
        val file = fixture("ghosts", "Branches")
        val source = file.readText()
        val entry = CompilationSession().use { it.check(listOf(file), listOf(root)).program("ghosts.run").prepare() }
        val jar = root.resolve("branches.jar")
        generateJvmFixture(CheckedMir.verifyErasure(entry, lowerToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(7, 9)", it.display()) }
        reject(file, source.replace("old = 2", "old = 1"), "check failed")
        reject(file, source.replace("return seed", "return next"), "next")
        reject(file, source.replace("tally = Nat.Succ(x)", "tally = false"), "type mismatch")
        reject(file, source.replace("return x", "return tally"), "ghost binding")
    }

    @Test fun aLogicalModelIsFrozenInAClosureWithoutAnExtraCapture() {
        val file = fixture("ghostrank", "Closure")
        val source = file.readText()
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("ghostrank.main"))
        val jar = root.resolve("captured.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("7", it.display()) }
        JarFile(jar.toFile()).use { archive ->
            val classes = archive.entries().asSequence().filter { it.name.endsWith(".class") }.map {
                val node = ClassNode()
                archive.getInputStream(it).use { input -> ClassReader(input.readBytes()).accept(node, ClassReader.SKIP_CODE) }
                node
            }.toList()
            val closure = classes.single { it.interfaces.any { type -> type.contains("\$Closure") } }
            val field = closure.fields.single { it.access and Opcodes.ACC_STATIC == 0 }
            assertContains(field.desc, "\$Nominal")
        }
        reject(file, source.replace("version = Model(2)", "version = saved"), "check failed")
        reject(file, source.replace("c.value = n", "c.value = version.value"), "ghost binding")
    }

    @Test fun measuredHeapLoopErasesTheModelAndPerformsTheWrites() {
        val file = fixture("gcombined", "LoopHeap")
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("gcombined.run"))
        val jar = root.resolve("measured.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("0", it.display()) }
    }

    @Test fun nonuniqueLoopBudgetsAreCheckedButAbsentFromJvmParameters() {
        val file = fixture("gproofrank", "LoopWitness")
        val source = file.readText()
        file.writeText(source + "\npublic fun both(): Pair<Nat,Nat> #nothrow = (run(),other())\n")
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("gproofrank.both"))
        val jar = root.resolve("budget.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(0, 0)", it.display()) }
        JarFile(jar.toFile()).use { archive ->
            val owner = ClassNode()
            archive.getInputStream(archive.getJarEntry("lym/generated/LymEntry.class")).use {
                ClassReader(it.readBytes()).accept(owner, ClassReader.SKIP_CODE)
            }
            val worker = owner.methods.single { it.desc.startsWith("(Llym/generated/LymEntry\$Nominal") }
            assertEquals("(Llym/generated/LymEntry\$Nominal0;Ljava/math/BigInteger;Z)Ljava/math/BigInteger;", worker.desc)
        }
        reject(file, source.replace("true,4", "true,3"), "missing static evidence")
        reject(file, source.replace("cell.value = rest", "cell.value = first"), "ghost binding")
        reject(file, source.replace("true,4", "true,other()"), "effectful function")
    }

    @Test fun publishedWorkerErasesMiddleAndLeadingGhostArgumentsAndKeepsLaterEffects() {
        val folder = root.resolve("provider")
        val file = folder.resolve("models").createDirectories().resolve("Library.lym")
        file.writeText("""
            package models
            import lym.core.*
            public inductive class Model<A:Type>(v:A):Type 3
            public ghost fun record<A:Type>(x:A): Model<A> #transparent = Model<A>(x)
            public class Cell(var value: Nat)
            public fun set(ghost model:Model<Nat>, c: Cell, v:Nat): Nat #nothrow #terminating
                #requires static { model.v == v }
                #ensures { c.value == v } {
                c.value = v
                return v
            }
            public fun pick<A:Type>(x:A, ghost model:Model<A>, y:A): A #nothrow #terminating
                #requires static { model.v == x } = y
        """.trimIndent())
        val (logic, jvm) = publishJvmFixtureLibrary(file, folder, root.resolve("models.jar"),
            listOf("models.set", "models.pick"))
        Files.delete(file)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        val source = """
            package use
            import lym.core.*
            import models.*
            private fun bump(c: Cell): Nat #nothrow #terminating {
                c.value = Nat.Succ(c.value)
                return c.value
            }
            public fun apply(c: Cell, v: Nat): Pair<Nat,Nat> #nothrow #terminating {
                ghost val saved = record(v)
                val first = set(saved,c,v)
                val second = pick(first,record(first),bump(c))
                return (second,c.value)
            }
            public fun run(): Pair<Nat,Nat> #nothrow = apply(Cell(1),5)
        """.trimIndent()
        val compiled = CompilationSession(listOf(logic)).use { session ->
            client.writeText(source)
            val checked = session.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("set(saved,c,v)", "set(record(0),c,v)"),
                source.replace("record(first)", "saved"),
                source.replace("record(first)", "record(bump(c))"),
                source.replace("bump(c))", "saved.v)"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compiled.effectExecutionEntry("use.run"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(jvm), compiled.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(6, 6)", it.display()) }
    }

    @Test fun aHighUniverseRankFollowsActualHeapWritesAndIsErased() {
        val file = fixture("gmeasure", "LoopMeasure")
        val source = file.readText()
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("gmeasure.run"))
        val jar = root.resolve("rank.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("0", it.display()) }
        JarFile(jar.toFile()).use { archive ->
            assertEquals(0, archive.entries().asSequence().count { it.name.contains("\$Record") })
        }
        reject(file, source.replace("#decreases { budget.left }", "#decreases { seed }"), "strictly smaller")
        reject(file, source.replace("budget = Budget(rest)", "budget = Budget(before)"), "actual invariant")
        reject(file, source.replace("cell.value = rest", "cell.value = budget.left"), "ghost binding")
    }

    @Test fun loopHistoryIsReestablishedOnEachExitAndBackEdgeWithoutRuntimeLists() {
        val file = fixture("ghistory", "LoopHistory")
        val source = file.readText()
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("ghistory.both"))
        val jar = root.resolve("history.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(3, 1)", it.display()) }
        JarFile(jar.toFile()).use { archive ->
            val records = archive.entries().asSequence().filter { it.name.contains("\$Record") }.toList()
            // The one executable record is the returned pair.
            assertEquals(1, records.size)
        }
        reject(file, source.replace("history: List<Nat> = []", "history: List<Nat> = [size]"), "loop entry")
        reject(file, source.replaceFirst("history = extended", "history = oldHistory"), "actual #exits")
        reject(file, source.replace("history = extended\n                    continue",
            "history = oldHistory\n                    continue"), "loop back edge")
        reject(file, source.replace("return count", "return history"), "ghost binding")
        reject(file, source.replace("check { history == recorded(count) }", "check { history == recorded(size) }"), "no local evidence")
    }

    @Test fun mixedUniverseWitnessesStayInOnePropositionAcrossSeveralAssignments() {
        val file = root.resolve("state").createDirectories().resolve("Mixed.lym")
        val source = """
            package state
            import lym.core.*

            public inductive class Model(left: Nat): Type 3

            public fun repeat(n: Nat): Nat #nothrow {
                var rest = n
                ghost var m = Model(n)
                ghost var saved: Nat = n
                while (true)
                    #invariant { m.left == rest }
                    #invariant { saved == m.left }
                    #exits { m.left == rest }
                    #exits { saved == m.left } {
                    when (rest) {
                        case Nat.Zero => {
                            check { saved == rest } by proof {
                                @have(h,saved == m.left) { @assumption() }
                                @have(k,m.left == rest) { @assumption() }
                                @exact(eqTrans(saved,m.left,rest,h,k))
                            }
                            check { m.left == saved } by proof {
                                @have(h,saved == m.left) { @assumption() }
                                @exact(eqSym(saved,m.left,h))
                            }
                            break
                        }
                        case Nat.Succ(t) => {
                            if (true) { saved = t } else { saved = t }
                            rest = t
                            m = Model(saved)
                            continue
                        }
                    }
                }
                check { m.left == rest } by proof { @assumption() }
                check { saved == m.left } by proof { @assumption() }
                return rest
            }
        """.trimIndent()
        file.writeText(source)
        CompilationSession().use { it.check(listOf(file), listOf(root)) }
        reject(file, source.replace("m = Model(saved)", "m = Model(n)"), "loop back edge")
        reject(file, source.replace("rest = t", "val saved = n\n                rest = t"), "hidden by a local")
    }

    @Test fun joiningTwoProofLocalsEvaluatesTheRuntimeGuardExactlyOnce() {
        val file = root.resolve("calls").createDirectories().resolve("Calls.lym")
        val source = """
            package calls
            import lym.core.*

            public class Counter(var calls: Nat)
            private fun test(c: Counter,flag: Bool): Bool #nothrow {
                c.calls = Nat.Succ(c.calls)
                return flag
            }
            private fun change(flag: Bool): Nat #nothrow {
                val c = Counter(0)
                ghost var x: Nat = 1
                ghost var y: Nat = 2
                ghost val before = x
                x = Nat.Succ(x)
                check { before == 1 } by proof { @exact(refl) }
                if (test(c,flag)) {
                    x = Nat.Succ(x)
                    y = x
                } else {
                    x = Nat.Succ(y)
                    y = x
                }
                check { x == y } by proof { @exact(refl) }
                return c.calls
            }
            public fun main(): List<Nat> #nothrow = [change(false),change(true)]
        """.trimIndent()
        file.writeText(source)
        val checked = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("calls.main"))
        val jar = root.resolve("guard.jar")
        generateJvmFixture(CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[1, 1]", it.display()) }
        reject(file, source.replace("x = Nat.Succ(x)\n    check", "x = Nat.Succ(x)\n    ghost { c.calls = 2 }\n    check"),
            "ghost block")
        reject(file, source.replace("before == 1", "before == 2"), "check failed")
        reject(file, source.replace("ghost var x: Nat", "ghost var flag: Nat"), "shadows")
        reject(file, source.replace("ghost val before = x", "val nested = { x = 7\n        1 }\n    ghost val before = x"),
            "control-flow transition")
        reject(file, source.replace("if (test(c,flag))", "ghost val hidden = flag\n    if (hidden)"), "ghost binding")
    }
}
