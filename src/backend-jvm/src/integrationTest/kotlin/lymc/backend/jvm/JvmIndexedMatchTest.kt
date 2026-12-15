package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.compiler.backend.KotlinBackendException
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymTerm
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerToMir
import lymc.mir.MirCase
import lymc.mir.MirDataType
import lymc.mir.MirFunction
import lymc.mir.MirProgram
import lymc.mir.MirValue
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class JvmIndexedMatchTest {
    @TempDir lateinit var root: Path

    private fun frameProject(vararg files: String): LogicLibraryInput {
        val indexed = generateSequence(Path.of("").toAbsolutePath()) { it.parent }
            .map { it.resolve("tests/installed-toolchain/indexed") }.first { Files.isDirectory(it) }
        val library = root.resolve("induction.lymlib")
        val publication = CompilationSession().use {
            it.publishInterface(listOf(indexed.resolve("induction/Fixed.lymx")), listOf(indexed), library, "induction")
        }
        for (name in listOf("frame/Frame.lymx") + files) {
            val destination = root.resolve(name)
            destination.parent.createDirectories()
            Files.copy(indexed.resolve(name), destination)
        }
        return LogicLibraryInput(library, publication.sha256)
    }

    @Test fun transportedHeadersSelectTheSecondPieceAfterOneEffectfulEvaluation() {
        val induction = frameProject("client/Frame.lymx")
        val source = root.resolve("stream").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package stream
            import lym.core.*
            import frame.*
            import client.second
            private class Counter(var n: Nat)
            private fun produce(c: Counter): Frame<Nat, Stage.active, Header.pair(2, 7)> #nothrow {
                val old = c.n
                c.n = Nat.Succ(old)
                return Frame.data<Nat, 2, 7>(Piece.at<Nat>(2, old), Piece.at<Nat>(7, c.n))
            }
            private fun read<A: Type>(p: Piece<A, 7>): A #total = when (p) { case Piece.at(i, x) => x }
            public fun entry(n: Nat, flag: Bool): Pair<Pair<Nat, Nat>, Pair<Bool, Nat>> #nothrow {
                val c = Counter(n)
                val p = second<Nat, 2, 7>(produce(c))
                val bits = Frame.data<Bool, 3, 7>(Piece.at<Bool>(3, false), Piece.at<Bool>(7, flag))
                val q = second<Bool, 3, 7>(bits)
                return Pair<Pair<Nat, Nat>, Pair<Bool, Nat>>(
                    Pair<Nat, Nat>(indexOf<Nat, 7>(p), read<Nat>(p)), Pair<Bool, Nat>(read<Bool>(q), c.n))
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(induction)).use {
            it.check(listOf(source), listOf(root))
        }
        val entry = assertNotNull(checked.effectExecutionEntry("stream.entry"))
        val mir = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("pieces.jar")
        generateJvmFixture(mir).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("((7, 1), (true, 1))", runtime.display(0, true))
            assertEquals("((7, 12), (false, 12))", runtime.display(11, false))
        }
    }

    @Test fun directionAndHeaderShareTwoPositionsWithoutRetainingAnyProofInTheValue() {
        val induction = frameProject("frame/Transfer.lymx", "client/Transfer.lymx")
        val source = root.resolve("stream").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package stream
            import lym.core.*
            import frame.*
            import client.received

            private class Counter(var n: Nat)
            private fun next(c: Counter):
                Transfer<Nat, Stage.active, Header.pair(4, 9), Direction.receive(4, 9)> #nothrow {
                val old = c.n
                c.n = Nat.Succ(old)
                return Transfer.incoming<Nat, 4, 9>(Piece.at<Nat>(4, old), Piece.at<Nat>(9, c.n))
            }
            private fun read<n: Nat>(p: Piece<Nat, n>): Nat #total = when (p) { case Piece.at(i, x) => x }
            public fun entry(n: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val c = Counter(n)
                val p = received<Nat, 4, 9>(next(c))
                return Pair<Nat, Pair<Nat, Nat>>(indexOf<Nat, 9>(p), Pair<Nat, Nat>(read<9>(p), c.n))
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(induction)).use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(checked.effectExecutionEntry("stream.entry"))
        val mir = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("transfer.jar")
        generateJvmFixture(mir).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(9, (1, 1))", runtime.display(0))
            assertEquals("(9, (103, 103))", runtime.display(102))
        }
    }

    private fun historySource(file: String): Path {
        val path = root.resolve(file)
        path.parent.createDirectories()
        return Files.copy(Path.of("../../tests/installed-toolchain/indexed").resolve(file), path)
    }

    private fun historyLibrary() = listOf("Frame", "Transfer", "History").map { historySource("frame/$it.lymx") }

    @Test fun eachRecursiveCallChangesStageHeaderAndDirectionTogether() {
        val sources = historyLibrary() + listOf(historySource("client/History.lymx"))
        val compilation = CompilationSession().use { it.check(sources, listOf(root)) }
        sources.forEach(Files::delete)
        val collect = compilation.program("client.collect")
        fun at(stage: String, header: String, direction: String) = collect.specialize(emptyList(),
            listOf("Stage.$stage", "Header.$header", "Direction.$direction").map { LymTerm.Const(LName("frame.$it")) })
        assertEquals(1, at("active", "done", "closed").function.runtimeParameters.size)
        assertEquals(1, at("waiting", "idle", "waiting").function.runtimeParameters.size)
        assertFailsWith<CoreKernelException> { at("active", "idle", "waiting") }
        assertFailsWith<CoreKernelException> { at("active", "done", "waiting") }
        val entry = compilation.program("client.replay").prepare()
        val mir = lowerToMir(entry)
        val checked = CheckedMir.verifyErasure(entry, mir)
        val counter = mir.functions.single { it.name.contains("client.count") }
        val layout = assertIs<MirDataType>(counter.ordinaryParameterTypes.single())
        assertEquals("frame.History", layout.classifier)
        val selection = assertIs<MirValue.Match>(counter.returnExpression)
        assertEquals(2, selection.cases.size)
        val (start, record) = selection.cases
        val fields = record.constructor.fields
        assertEquals(2, fields.size)
        assertEquals("frame.Transfer", assertIs<MirDataType>(fields.first()).classifier)
        assertEquals(layout, fields.last())
        val succ = assertIs<MirValue.Constructor>(record.body)
        val recursive = assertIs<MirValue.Call>(succ.fields.single())
        val wrong = MirValue.Call(recursive.target, listOf(MirValue.Parameter(0)), recursive.typeArguments)
        val changed = MirCase(record.constructor, MirValue.Constructor(succ.type, succ.constructor, listOf(wrong)))
        val body = MirValue.Match(layout, selection.subject, selection.result, listOf(start, changed))
        val invalid = mir.functions.map {
            if (it !== counter) it else MirFunction(it.name, it.ordinaryParameterTypes, it.ordinaryReturnType, body, it.typeBinders)
        }
        val failure = assertFailsWith<IllegalArgumentException> { CheckedMir.verifyErasure(entry, MirProgram(invalid)) }
        assertContains(failure.message.orEmpty(), "changes the returned operand")
        val jar = root.resolve("history.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            for (n in listOf(0, 7, 42, 127)) {
                assertEquals("(4, [1, ${n + 2}, 0, ${n + 1}])", runtime.display(n))
            }
        }
    }

    @Test fun publishedHistoryMapKeepsTheTwoPayloadTypesAndErasesAllThreeIndices() {
        val providers = historyLibrary()
        val published = publishJvmFixtureLibrary(providers, root, root.resolve("frame.jar"), listOf("frame.relabel"))
        val builders = publishJvmFixtureLibrary(providers, root, root.resolve("builder.jar"), listOf("frame.tagPiece"))
        val complete = publishJvmFixtureLibrary(providers, root, root.resolve("both.jar"), listOf("frame.relabel", "frame.tagPiece"))
        assertEquals(published.logic.sha256, builders.logic.sha256)
        assertEquals(published.logic.sha256, complete.logic.sha256)
        providers.forEach(Files::delete)
        val client = historySource("client/History.lymx")
        val source = root.resolve("use").createDirectories().resolve("Replay.lymx")
        source.writeText("""
            package use
            import lym.core.*
            import frame.*
            import client.*
            public fun run(n: Nat, flag: Bool): Pair<Pair<Nat, List<Nat>>, List<Nat>> #transparent {
                val event = Transfer.incoming<Bool, 1, 2>(Piece.at<Bool>(1, false), Piece.at<Bool>(2, flag))
                val log = History.record(event, History.start<Bool>)
                val numbers = relabel<Bool, Nat>({ b: Bool -> if (b) n else 0 }, log)
                return Pair(replay(n), collect(numbers))
            }
            public theorem result(): run(7, true) == Pair(Pair(4, [1, 9, 0, 8]), [7]) by proof { @exact(refl) }
        """.trimIndent())
        val compilation = CompilationSession(listOf(published.logic)).use { it.check(listOf(source, client), listOf(root)) }
        val entry = compilation.program("use.run").prepare()
        val mir = lowerToMir(entry)
        val imported = mir.functions.single { it.name == published.functions["frame.relabel"] }
        assertTrue(imported.importedInterface)
        assertEquals(2, imported.ordinaryParameterTypes.size)
        assertEquals(setOf(0, 1), imported.typeBinders)
        val checked = CheckedMir.verifyErasure(entry, mir)
        val input = compileJvmFixtureLinkInput(checked, compilation.libraryOrigins, jvmNames = compilation.jvmNames)
        listOf(client, source, published.logic.file, builders.logic.file, complete.logic.file).forEach(Files::delete)
        assertContains(assertFailsWith<KotlinBackendException> { input.link(listOf(builders.jvm)) }.message.orEmpty(), "frame.relabel")
        assertContains(assertFailsWith<KotlinBackendException> { input.link(listOf(published.jvm)) }.message.orEmpty(), "frame.tagPiece")
        assertContains(assertFailsWith<KotlinBackendException> { input.link(listOf(published.jvm, builders.jvm)) }
            .message.orEmpty(), "select one JVM implementation archive")
        val jar = root.resolve("replay.jar")
        input.link(listOf(complete.jvm)).writeJar(jar)
        Files.delete(complete.jvm.file)
        Files.delete(published.jvm.file)
        Files.delete(builders.jvm.file)
        withJvmFixture(jar) { runtime ->
            assertEquals("((4, [1, 9, 0, 8]), [7])", runtime.display(7, true))
            assertEquals("((4, [1, 44, 0, 43]), [0])", runtime.display(42, false))
        }
    }

    @Test fun orderedCallsUseConstructorReferencesAtTheirOriginalTypeAndIndex() {
        val source = root.resolve("marks").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package marks
            import lym.core.*

            public inductive class Mark<A: Type, n: Nat>: Type {
                case at<i: Nat>(value: A): Mark<A, i>
            }
            private fun payload<A: Type, n: Nat>(x: Mark<A, n>): A #total = when (x) {
                case Mark.at(i, value) => value
            }
            private class Counter(var next: Nat)
            private fun tick(c: Counter): Nat #nothrow {
                c.next = Nat.Succ(c.next)
                return c.next
            }
            public fun entry(n: Nat): Pair<List<Nat>, Nat> #nothrow {
                val c = Counter(n)
                val stamp: Nat -> Mark<Nat, 3> = Mark.at<Nat, 3>
                val prepend: (Nat, List<Nat>) -> List<Nat> = List.cons
                val bump: Nat -> Nat = Nat.Succ
                val xs = prepend(payload(stamp(tick(c))), [bump(tick(c))])
                return (xs, c.next)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("marks.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("constructor-references.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("([1, 3], 2)", runtime.display(0))
            assertEquals("([8, 10], 9)", runtime.display(7))
        }
    }

    @Test fun dependentDataAfterBothProofsRetainTheirOwnArgumentOrder() {
        val source = root.resolve("labels").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package labels
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            public inductive class Point<row: Nat, column: Nat>: Type {
                case top<c: Nat>(x: Nat): Point<Zero, c>
                case left<r: Nat>(x: Nat): Point<Succ(r), Zero>
                case interior<r: Nat, c: Nat>(x: Nat): Point<Succ(r), Succ(c)>
            }
            public inductive class Label<r: Nat, c: Nat, p: Point<r, c>>: Type {
                case marked(value: Nat): Label<r, c, p>
            }
            private fun get<r: Nat, c: Nat>(p: Point<r, c>, label: Label<r, c, p>): Nat #total =
                when (label) { case Label.marked(x) => x }
            private fun read<r: Nat, c: Nat>(p: Point<Succ(r), Succ(c)>,
                first: Label<Succ(r), Succ(c), p>, second: Label<Succ(r), Succ(c), p>): Pair<Nat, Nat> #total =
                when (p) {
                    case Point.interior(i, j, x) =>
                        Pair<Nat, Nat>(get<Succ(i), Succ(j)>(p, second), get<Succ(i), Succ(j)>(p, first))
                }
            public fun entry(n: Nat): Pair<Nat, Nat> #nothrow {
                val p = Point.interior<1, 0>(42)
                return read<1, 0>(p, Label.marked<2, 1, p>(n), Label.marked<2, 1, p>(Succ(n)))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("labels.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("labels.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(8, 7)", runtime.display(7))
            assertEquals("(1, 0)", runtime.display(0))
        }
    }

    @Test fun twoErasedIndexEquationsLeaveOnlyTheSelectedPayloadAndOneEvaluation() {
        val source = root.resolve("points").createDirectories().resolve("Entry.lym")
        source.writeText("""
            package points
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            public inductive class Point<row: Nat, column: Nat>: Type {
                case top<c: Nat>(x: Nat): Point<Zero, c>
                case left<r: Nat>(x: Nat): Point<Succ(r), Zero>
                case interior<r: Nat, c: Nat>(x: Nat, y: Nat): Point<Succ(r), Succ(c)>
            }
            private fun payload<r: Nat, c: Nat>(p: Point<Succ(r), Succ(c)>): Pair<Nat, Nat> #total = when (p) {
                case Point.interior(i, j, x, y) => Pair<Nat, Nat>(y, x)
            }
            private class Counter(var n: Nat)
            private fun next(counter: Counter): Point<2, 1> #nothrow {
                val x = counter.n
                counter.n = Succ(x)
                return Point.interior<1, 0>(x, counter.n)
            }
            public fun entry(n: Nat): Pair<Pair<Nat, Nat>, Nat> #nothrow {
                val counter = Counter(n)
                val point = payload<1, 0>(next(counter))
                return Pair<Pair<Nat, Nat>, Nat>(point, counter.n)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("points.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("points.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("((8, 7), 8)", runtime.display(7))
            assertEquals("((1, 0), 1)", runtime.display(0))
        }
    }
}
