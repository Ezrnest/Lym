package lymc.backend.jvm

import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectInstruction
import lymc.mir.MirEffectTerminator
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.junit.jupiter.api.io.TempDir

class PartialIndexedStateJvmTest {
    @TempDir lateinit var root: Path

    @Test fun storedCallbacksUseTheSameCarrierThroughGenericAndConcreteAliases() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("strategies").createDirectories().resolve("Strategy.lym")
        provider.writeText("""
            package strategies
            public class Strategy<A: Type>(val pick: (A,A) -> A, var step: A -> A)
            public fun apply<A: Type>(s: Strategy<A>, x: A, y: A): A #nothrow {
                val select = s.pick
                val advance = s.step
                return advance(select(x,y))
            }
            public fun replace<A: Type>(s: Strategy<A>, f: A -> A): Unit #nothrow { s.step = f }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("strategy.jar"),
            listOf("strategies.apply","strategies.replace"))
        java.nio.file.Files.delete(provider)
        val clientRoot = root.resolve("consumer")
        val file = clientRoot.resolve("client").createDirectories().resolve("Use.lym")
        file.writeText("""
            package client
            import strategies.*
            import lym.core.*
            public fun run(n: Nat): List<Nat> #nothrow {
                val s = Strategy<Nat>({ x,y -> y }, { x -> Nat.Succ(x) })
                val a = apply<Nat>(s,0,n)
                val alias = s
                replace<Nat>(alias,{ x -> Nat.Succ(Nat.Succ(x)) })
                val current = s.step
                val b = current(n)
                s.step = { x -> x }
                val c = apply<Nat>(alias,1,n)
                return [a,b,c,current(0)]
            }
        """.trimIndent())
        val compiled = CompilationSession(listOf(logic)).use { it.check(listOf(file), listOf(clientRoot)) }
        val entry = assertNotNull(compiled.effectExecutionEntry("client.run"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("use.jar")
        generateJvmFixture(checked, listOf(library), compiled.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("[18, 19, 17, 2]", runtime.display(17)) }
    }

    @Test fun nestedNominalInstancesAreCheckedOnBothSidesOfAnEffectCall() {
        val file = root.resolve("nested").createDirectories().resolve("Calls.lym")
        file.writeText("""
            package nested
            import lym.core.*
            private class Cell<A: Type>(var value: A)
            private fun box<A: Type>(x: Cell<A>): Option<Cell<A>> #nothrow = Option.some<Cell<A>>(x)
            private fun put<A: Type>(xs: Option<Cell<A>>, value: A): Unit #nothrow {
                when (xs) {
                    case Option.some(x) => { x.value = value }
                    case Option.none => {}
                }
            }
            public fun entry(n: Nat): Pair<Nat,Bool> #nothrow {
                val nums = Cell<Nat>(0)
                val flags = Cell<Bool>(true)
                put<Nat>(box<Nat>(nums),n)
                put<Bool>(box<Bool>(flags),false)
                return (nums.value,flags.value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("nested.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val main = mir.functions.first()
        val calls = main.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.Call>()
            .filter { it.nominalInstantiations.isNotEmpty() }
        assertEquals(4, calls.size)
        val first = calls.first()
        val other = calls.last { it.function == first.function }
        val altered = main.blocks.map { block ->
            MirEffectBlock(block.id, block.parameters, block.instructions.map { op ->
                if (op !== first) op else MirEffectInstruction.Call(first.target, first.function, first.arguments,
                    first.exceptional, first.publicException, first.typeArguments, other.nominalInstantiations)
            }, block.terminator)
        }
        val bad = MirFunction(main.name, main.parameterTypes, main.returnType, altered,
            main.exceptionType, main.convention, main.mayEscape, main.publicExceptionType)
        val failure = assertFailsWith<IllegalArgumentException> {
            MirProgram(listOf(bad) + mir.functions.drop(1), mir.layouts, mir.roots, mir.nominalTemplates)
        }
        assertContains(failure.message.orEmpty(), "invalid nominal instantiation")
        val jar = root.resolve("nested.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(17, false)", runtime.display(17)) }
    }

    @Test fun aPublishedListOfGenericProductsUsesTheSameFieldLayoutInTheConsumer() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("entries").createDirectories().resolve("Rows.lym")
        provider.writeText("""
            package entries
            import lym.core.*
            public inductive class Row<K: Type,V: Type>(key: K, value: V): Type
            public fun rows<K: Type,V: Type>(key: K, item: V): List<Row<K,V>> #nothrow =
                [Row<K,V>(key,item)]
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("rows.jar"), listOf("entries.rows"))
        java.nio.file.Files.delete(provider)
        val clientRoot = root.resolve("consumer")
        val file = clientRoot.resolve("client").createDirectories().resolve("Read.lym")
        file.writeText("""
            package client
            import entries.*
            import lym.core.*
            private class Cell(var n: Nat)
            public fun read(n: Nat): Pair<Nat,Bool> #nothrow {
                val cell = Cell(0)
                val items = rows<Bool,Cell>(true,cell)
                cell.n = n
                return when (items) {
                    case List.cons(row,tail) => (row.value.n,row.key)
                    case List.nil => (0,false)
                }
            }
        """.trimIndent())
        val compiled = CompilationSession(listOf(logic)).use { it.check(listOf(file), listOf(clientRoot)) }
        val entry = assertNotNull(compiled.effectExecutionEntry("client.read"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("read.jar")
        generateJvmFixture(checked, listOf(library), compiled.libraryOrigins).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(17, true)", runtime.display(17)) }
    }

    @Test fun aGenericRecordKeepsTheExactTypeAndIdentityOfANestedReference() {
        val file = root.resolve("nested").createDirectories().resolve("Entry.lym")
        val source = """
            package nested
            import lym.core.*
            private class Cell<A: Type>(var value: A)
            private inductive class Box<A: Type>(cell: Cell<A>): Type
            private class Owner<A: Type>(private var data: Box<A>) {
                public fun put(next: A): Unit #nothrow {
                    val cell = this.data.cell
                    cell.value = next
                }
            }
            public fun entry(n: Nat): Pair<Nat,Bool> #nothrow {
                val nums = Cell<Nat>(0)
                val flags = Cell<Bool>(true)
                val a = Owner<Nat>(Box<Nat>(nums))
                val b = Owner<Bool>(Box<Bool>(flags))
                a.put(n)
                b.put(false)
                return (nums.value,flags.value)
            }
        """.trimIndent()
        file.writeText(source)
        val compilation = CompilationSession().use { compiler ->
            val checked = compiler.check(listOf(file), listOf(root))
            file.writeText(source.replace("Box<Nat>(nums)", "Box<Nat>(flags)"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("nested.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("nested.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(17, false)", runtime.display(17)) }
    }

    @Test fun typeArgumentsOfAFinalMethodFollowTheReceiversParameters() {
        val file = root.resolve("methods").createDirectories().resolve("Entry.lym")
        val source = """
            package methods
            import lym.core.*
            public class Box<A: Type>(var item: A) {
                public fun choose<B: Type>(fallback: B, f: fun(A): B #throws Exception, take: Bool): B #throws Exception {
                    if (take) { return f(this.item) }
                    return fallback
                }
            }
            public fun entry(n: Nat): Pair<Nat,Bool> #nothrow = try {
                val nums = Box<Nat>(n)
                val flags = Box<Bool>(true)
                val a = flags.choose<Nat>(0,{ b -> if (b) n else 1 },true)
                val b = nums.choose(false,{ x -> true },false);
                (a,b)
            } catch { case err: Exception => (0,true) }
        """.trimIndent()
        file.writeText(source)
        val compilation = CompilationSession().use { compiler ->
            val checked = compiler.check(listOf(file), listOf(root))
            for (bad in listOf("choose<Bool>", "choose<Bool,Nat>")) {
                file.writeText(source.replace("choose<Nat>", bad))
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("methods.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("methods.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(7, false)", runtime.display(7)) }
    }

    @Test fun aGenericAccumulatorCarriesOnlyValuesBetweenIterations() {
        val source = root.resolve("acc").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package acc
            import lym.core.*

            public fun iterate<A: Type>(initial: A, f: A -> A, count: Size): A #nothrow {
                var value: A = initial
                var i: Size = 0
                while (i < count) {
                    value = f(value)
                    i = i + 1
                }
                return value
            }
            public fun entry(n: Nat): Pair<Nat,Bool> #nothrow =
                (iterate<Nat>(n,{ x -> Nat.Succ(x) },3),iterate<Bool>(false,{ b -> !b },0))
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("acc.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.single { f -> f.blocks.any { it.terminator is MirEffectTerminator.Loop } }
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        assertEquals(2, worker.blocks.single { it.id == loop.enter.target }.parameters.size)
        val jar = root.resolve("acc.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(10, false)", runtime.display(7)) }
    }

    @Test fun anOutlinedLoopKeepsDistinctIndicesWithTheSameErasedLayout() {
        val source = root.resolve("indexed").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package indexed
            import lym.core.*
            private inductive class Box<k: Nat>(value: Nat): Type
            public fun entry(k: Nat, other: Nat, enabled: Bool): Pair<Nat, Nat> #nothrow {
                var active = enabled
                var left = Box<k>(k)
                var right = Box<other>(other)
                while (active) {
                    val prior = left.value
                    left = Box<k>(right.value)
                    right = Box<other>(Nat.Succ(prior))
                    active = false
                }
                return (left.value, right.value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("indexed.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)

        val worker = mir.functions.first()
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        val header = worker.blocks.single { it.id == loop.enter.target }
        assertEquals(3, header.parameters.size)
        assertEquals(header.parameters[1].type, header.parameters[2].type)
        val blocks = worker.blocks.map { block ->
            val jump = block.terminator as? MirEffectTerminator.Jump
            if (jump?.target != header.id) block else {
                val (active, left, right) = jump.edge.arguments
                MirEffectBlock(block.id, block.parameters, block.instructions,
                    MirEffectTerminator.Jump(MirEffectEdge(header.id, listOf(active, right, left))))
            }
        }
        val swapped = MirFunction(worker.name, worker.parameterTypes, worker.returnType, blocks,
            worker.exceptionType, worker.convention, worker.mayEscape, worker.publicExceptionType)
        val changed = MirProgram(listOf(swapped) + mir.functions.drop(1), mir.layouts)
        val failure = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, changed) }
        assertContains(failure.message.orEmpty(), "changed loop back edge operands")

        val jar = root.resolve("indexed.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(9, 17)", runtime.display(9, 17, false))
            assertEquals("(17, 10)", runtime.display(9, 17, true))
        }
    }
}
