package lymc.backend.jvm

import java.math.BigInteger
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.backend.jvm.abi.JvmValueAbi
import lymc.backend.jvm.application.GeneratedJvmApplication
import lymc.backend.jvm.application.JvmLibraryInput
import lymc.backend.jvm.application.LibrarySnapshot
import lymc.backend.jvm.application.defaultJvmTarget
import lymc.backend.jvm.ir.JvmCleanupCapture
import lymc.backend.jvm.ir.JvmCleanupFailureMode
import lymc.backend.jvm.ir.JvmCleanupResume
import lymc.backend.jvm.ir.JvmCleanupSuccessLayout
import lymc.backend.jvm.ir.JvmCommandResult
import lymc.backend.jvm.ir.JvmCommandScalar
import lymc.backend.jvm.ir.JvmDataLayout
import lymc.backend.jvm.ir.JvmEffectBlock
import lymc.backend.jvm.ir.JvmEffectCase
import lymc.backend.jvm.ir.JvmEffectInstruction
import lymc.backend.jvm.ir.JvmEffectTerminator
import lymc.backend.jvm.ir.JvmEffectType
import lymc.backend.jvm.ir.JvmFieldSlot
import lymc.backend.jvm.ir.JvmFunction
import lymc.backend.jvm.ir.JvmNominalLayout
import lymc.backend.jvm.ir.JvmProgram
import lymc.backend.jvm.ir.JvmStaticMethod
import lymc.backend.jvm.ir.JvmTargetConfig
import lymc.backend.jvm.ir.JvmValue
import lymc.backend.jvm.ir.JvmValueType
import lymc.backend.jvm.kotlin.renderKotlin
import lymc.backend.jvm.lowering.lowerJvmCommandResult
import lymc.backend.jvm.lowering.lowerJvmEffect
import lymc.backend.jvm.validation.CheckedJvmEffect
import lymc.backend.jvm.validation.checkJvmResultEncoding
import lymc.compiler.backend.KotlinBackendException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.erasure.lowerEffectLibraryToMir
import lymc.erasure.lowerEffectToMir
import lymc.erasure.lowerToMir
import lymc.installation.CheckedExecutable
import lymc.launcher.JVM_ENTRY_CLASS
import lymc.launcher.JVM_LINKED_LIBRARY_COUNT
import lymc.runtime.LymExecutionError
import lymc.mir.CleanupLoopTransfer
import lymc.mir.MirBuiltinScalars
import lymc.mir.MirCallConvention
import lymc.mir.MirCase
import lymc.mir.MirCleanupResume
import lymc.mir.MirConstructor
import lymc.mir.MirDataType
import lymc.mir.MirEffectBlock
import lymc.mir.MirEffectEdge
import lymc.mir.MirEffectInstruction
import lymc.mir.MirProgram
import lymc.mir.MirEffectTerminator
import lymc.mir.MirEffectType
import lymc.mir.MirFunction
import lymc.mir.MirValue
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import lymc.toolchain.CompilationSession
import lymc.toolchain.LogicLibraryInput
import lymc.translation.validation.CheckedEffectMir
import lymc.translation.validation.CheckedMir
import org.junit.jupiter.api.io.TempDir

class JvmEffectValidationTest {
    @TempDir lateinit var root: Path

    @Test fun liftsTheActualQuotientRepresentativesWithTheirSelectedFunctions() {
        val source = Files.createDirectories(root.resolve("quotient")).resolve("Entry.lym")
        source.writeText("""
            package quotient
            import lym.core.*

            public ghost fun same(left: Nat, right: Nat): Prop #transparent = left == right
            public fun pack(value: Nat): Quot<Nat, same> #total = quotMk<Nat, same>(value)
            private fun observe(transform: Nat -> Nat, value: Quot<Nat, same>): Nat #total =
                quotLift<Nat, same, Nat>(transform,
                    { (a: Nat, b: Nat, equal: same(a, b)) -> congrArg<Nat, Nat>(transform, a, b, equal) }, value)

            private fun increased(value: Quot<Nat, same>): Nat #total = observe({ item -> Nat.Succ(item) }, value)
            private fun unchanged(value: Quot<Nat, same>): Nat #total = observe({ item -> item }, value)
            private ghost fun relatesProofs(left: True, right: True): Prop #transparent = True
            private fun observeProof(): Nat #total = quotLift<True, relatesProofs, Nat>(
                { evidence -> 17 }, { a, b, related -> eqRefl<Nat>(17) }, quotMk<True, relatesProofs>(True.intro))

            private class Cell(var value: Nat)
            private ghost fun sameCell(left: Cell, right: Cell): Prop #transparent = left == right
            private fun aliasOf(cell: Cell): Cell #total = quotLift<Cell, sameCell, Cell>(
                { representative -> representative }, { a, b, equality -> equality }, quotMk<Cell, sameCell>(cell))

            public fun entry(left: Nat, right: Nat): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val cell = Cell(left)
                val first = pack(cell.value)
                val second = quotMk<Nat, same>(right)
                val alias = aliasOf(cell)
                alias.value = increased(first)
                return (cell.value, (unchanged(second), observeProof()))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("quotient.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val lifts = mir.functions.filter { it.name == "lym.core.Quot.lift" }
        assertEquals(listOf(1, 2, 2), lifts.map { it.ordinaryParameterTypes.size }.sorted())
        val erasedLift = lifts.single { it.ordinaryParameterTypes.size == 1 }
        assertTrue(assertIs<MirValue.Invoke>(erasedLift.returnExpression).arguments.isEmpty())
        val lift = lifts.single { it.ordinaryParameterTypes.size == 2 && it.returnType == MirBuiltinScalars.naturalType }
        val call = assertIs<MirValue.Invoke>(lift.returnExpression)
        val representative = assertIs<MirValue.Match>(call.arguments.single())
        val changedRepresentative = MirValue.Match(representative.subjectType, representative.subject, representative.result,
            listOf(MirCase(representative.cases.single().constructor, MirValue.Natural(MirBuiltinScalars.naturalType, BigInteger.ZERO))))
        val changedLift = MirFunction(lift.name, lift.ordinaryParameterTypes, lift.ordinaryReturnType,
            MirValue.Invoke(call.type, call.steps, call.function, listOf(changedRepresentative)), lift.typeBinders)
        val wrong = MirProgram(mir.functions.map { if (it === lift) changedLift else it }, mir.layouts, mir.roots)
        val rejected = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrong) }
        assertContains(rejected.message.orEmpty(), "changes the checked quotient representative")
        val jar = root.resolve("quotient.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(11, (20, 17))", runtime.display(10, 20))
            assertEquals("(21, (10, 17))", runtime.display(20, 10))
        }
        val pack = compilation.program("quotient.pack").prepare()
        val packMir = CheckedMir.verifyErasure(pack, lowerToMir(pack))
        val exposed = assertFailsWith<IllegalArgumentException> { GeneratedJvmApplication.generate(packMir) }
        assertContains(exposed.message.orEmpty(), "no host result adapter for opaque 'lym.core.Quot'")
    }

    @Test fun passesTheActualCapturedValueFromAnEffectBlockToAPureClosure() {
        val source = Files.createDirectories(root.resolve("captureprobe")).resolve("Entry.lym")
        source.writeText("""
            package captureprobe
            import lym.core.*
            import lym.math.nat.plus

            private fun apply(transform: Nat -> Nat, value: Nat): Nat #total = transform(value)
            private class Counter(var value: Nat)

            public fun entry(value: Nat): Pair<Nat, Nat> #nothrow {
                val cell = Counter(Nat.Succ(value))
                val saved = cell.value
                cell.value = Nat.Succ(saved)
                val answer = apply({ item: Nat -> plus(item, saved) }, 5)
                return (answer, cell.value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("captureprobe.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions[mir.roots.single()]
        val (block, creation) = worker.blocks.flatMap { block ->
            block.instructions.filterIsInstance<MirEffectInstruction.Bind>()
                .filter { it.target.type is MirEffectType.Callable }.map { block to it }
        }.single()
        val factory = assertIs<MirValue.Call>(creation.value)
        val substituted = MirValue.BlockLocal(worker.blocks.first().parameters.single().slot)
        assertNotEquals(substituted, factory.arguments.single())
        val wrongCreation = creation.copy(value = MirValue.Call(factory.target, listOf(substituted), factory.typeArguments))
        val wrongBlock = MirEffectBlock(block.id, block.parameters,
            block.instructions.map { if (it === creation) wrongCreation else it }, block.terminator)
        val wrongWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === block) wrongBlock else it }, worker.exceptionType,
            mayEscape = worker.mayEscape, publicExceptionType = worker.publicExceptionType)
        val wrong = MirProgram(mir.functions.map { if (it === worker) wrongWorker else it }, mir.layouts, mir.roots)
        val rejected = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrong) }
        assertContains(rejected.message.orEmpty(), "changed pure call argument 1")
        val jar = root.resolve("captured-pure-closure.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(13, 9)", runtime.display(7)) }
    }

    @Test fun genericEffectWorkersForwardCapturedFunctionsToPureLambdas() {
        val source = Files.createDirectories(root.resolve("genericcapture")).resolve("Entry.lym")
        source.writeText("""
            package genericcapture
            import lym.core.*

            private fun apply<X: Type,Y: Type>(item: X,f: X -> Option<Y>): Option<Y> #nothrow = f(item)

            private fun wrap<A: Type,B: Type>(item: A,f: A -> B): Option<B> #nothrow =
                apply<A,B>(item,{ x: A -> Option.some<B>(f(x)) })

            public fun entry(n: Nat): Pair<Nat,Bool> #nothrow {
                val flag = wrap<Nat,Bool>(n,{ x: Nat -> true })
                val next = wrap<Bool,Nat>(false,{ b: Bool -> if (b) n else Nat.Succ(n) })
                return (when (next) { case Option.some(x) => x case Option.none => Nat.Zero },
                    when (flag) { case Option.some(b) => b case Option.none => false })
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("genericcapture.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val (worker, block, creation) = mir.functions.filter { it.typeBinders.size == 2 }.flatMap { function ->
            function.blocks.flatMap { block ->
                block.instructions.filterIsInstance<MirEffectInstruction.Bind>()
                    .filter { it.target.type is MirEffectType.Callable && it.value is MirValue.Call }
                    .map { Triple(function, block, it) }
            }
        }.single()
        val factory = assertIs<MirValue.Call>(creation.value)
        assertEquals(setOf(0, 1), factory.typeArguments.keys)
        val reversed = factory.typeArguments.mapValues { (i, _) -> factory.typeArguments.getValue(1 - i) }
        val swapped = creation.copy(value = MirValue.Call(factory.target, factory.arguments, reversed))
        val badBlock = MirEffectBlock(block.id, block.parameters,
            block.instructions.map { if (it === creation) swapped else it }, block.terminator)
        val badWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === block) badBlock else it }, worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType, typeBinders = worker.typeBinders)
        val rejected = assertFailsWith<IllegalArgumentException> {
            MirProgram(mir.functions.map { if (it === worker) badWorker else it }, mir.layouts, mir.roots)
        }
        assertContains(rejected.message.orEmpty(), "has an ill-typed argument at slot 1")
        val jar = root.resolve("generic-capture.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("(8, true)", runtime.display(7)) }
    }

    @Test fun effectfulPullUsesTheActualViewModelForItsNamedPositions() {
        val source = Files.createDirectories(root.resolve("certifiedpull")).resolve("Entry.lym")
        val program = """
            package certifiedpull
            import lym.core.*
            import lym.logic.And
            import lym.math.nat.plus
            import lym.math.nat.order.*
            import lym.program.iteration.*

            private inductive class Cursor: Type {
                case start: Cursor
                case middle: Cursor
                case exhausted: Cursor
            }

            private fun spec(): TraversalSpec.{0, 0}<Nat> #transparent #total = TraversalSpec.{0, 0}<Nat>(Nat, 0,
                { before, item, after -> And<item == after, natLe(0, before)> }, { at -> natLe(0, at) })
            private fun position(at: Cursor): Nat #total = when (at) {
                case Cursor.start => 0
                case Cursor.middle => 4
                case Cursor.exhausted => 7
            }
            private fun otherPosition(at: Cursor): Nat #total = when (at) {
                case Cursor.start => 0
                case Cursor.middle => 5
                case Cursor.exhausted => 7
            }
            private fun isSecond(at: Cursor): Bool #total = when (at) {
                case Cursor.start => false
                case Cursor.middle => true
                case Cursor.exhausted => false
            }
            private fun advances(next: Cursor, at: Cursor): Prop #transparent #total = True

            private fun positions(): TraversalPositions.{0, 0, 0}<Nat, spec(), Cursor, advances> #total =
                TraversalPositions.{0, 0, 0}<Nat, spec(), Cursor, advances>(Cursor.start, position, eqRefl<Nat>(0))

            private fun reply(model: Cursor -> Nat, at: Cursor): SpecifiedPull.{0, 0, 0}<Nat, spec(), Cursor, model, advances, at> #total =
                when (at) {
                    case Cursor.start => SpecifiedPull.item.{0, 0, 0}<Nat, spec(), Cursor, model, advances, Cursor.start>(
                        model(Cursor.middle), Cursor.middle, True.intro, And(eqRefl(model(Cursor.middle)), leZero(model(Cursor.start))))
                    case Cursor.middle => SpecifiedPull.item.{0, 0, 0}<Nat, spec(), Cursor, model, advances, Cursor.middle>(
                        model(Cursor.exhausted), Cursor.exhausted, True.intro,
                        And(eqRefl(model(Cursor.exhausted)), leZero(model(Cursor.middle))))
                    case Cursor.exhausted => SpecifiedPull.end.{0, 0, 0}<Nat, spec(), Cursor, model, advances, Cursor.exhausted>(
                        leZero(model(Cursor.exhausted)))
                }

            private fun otherReply(at: Cursor): SpecifiedPull.{0, 0, 0}<Nat, spec(), Cursor, otherPosition, advances, at> #total =
                reply(otherPosition, at)

            private theorem afterCompletion(finalPosition: Nat, finished: natLe(0, finalPosition), delivered: Nat):
                natLe(0, delivered) by proof { @exact(leZero(delivered)) }

            private class ReadFailure(var marker: Nat): RuntimeException("read failed")

            private class Pulling(var visits: Nat, val fail: Bool) {
                public fun traversal(): EffectTraversalView.{0, 0, 0, 0}<Pulling, Nat, spec(), Cursor, advances> #nothrow =
                    EffectTraversalView.{0, 0, 0, 0}<Pulling, Nat, spec(), Cursor, advances>(this, positions())
                public fun recordPull(): Unit #nothrow {
                    this.visits = Nat.Succ(this.visits)
                }
            }

            private fun next(this: EffectTraversalView.{0, 0, 0, 0}<Pulling, Nat, spec(), Cursor, advances>, at: Cursor):
                SpecifiedPull.{0, 0, 0}<Nat, spec(), Cursor, this.positions.model, advances, at> {
                this.receiver.recordPull()
                if (isSecond(at)) {
                    if (this.receiver.fail) { throw ReadFailure(41) }
                }
                return reply(this.positions.model, at)
            }

            public fun entry(stop: Bool, fail: Bool): Pair<Nat, Nat> {
                val source = Pulling(0, fail)
                return try {
                    var delivered: Nat = 0
                    check { natLe(0, 0) } by proof { @exact(leZero(0)) }
                    for (item in source) progress (count, before) yield (following, valid) done (finished)
                        #invariant { natLe(0, before) } #exits { natLe(0, delivered) } by proof {
                            @exact(afterCompletion(before, finished, delivered))
                        } {
                        check { item == following } by proof { @exact(valid.left) }
                        check { natLe(0, before) } by proof { @exact(valid.right) }
                        check { natLe(0, following) } by proof { @exact(leZero(following)) }
                        delivered = plus(plus(before, following), count)
                        if (stop) {
                            check { natLe(0, delivered) } by proof { @exact(leZero(delivered)) }
                            break
                        }
                    }
                    (delivered, source.visits)
                } catch { case caught: ReadFailure => (caught.marker, source.visits) }
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("certifiedpull.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("certified-pull.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(12, 3)", runtime.display(false, false))
            assertEquals("(4, 1)", runtime.display(true, true))
            assertEquals("(41, 2)", runtime.display(false, true))
        }
        source.writeText(program
            .replace("Cursor, this.positions.model, advances, at>", "Cursor, otherPosition, advances, at>")
            .replace("reply(this.positions.model, at)", "otherReply(at)"))
        val rejected = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(rejected.message.orEmpty(), "must certify the executable model of the selected traversal view")

        source.writeText(program
            .replace("Cursor, this.positions.model, advances, at>", "Cursor, this.positions.model, advances, Cursor.start>")
            .replace("return reply(this.positions.model, at)", "return reply(this.positions.model, Cursor.start)"))
        val wrongCursor = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(wrongCursor.message.orEmpty(), "must certify its actual current cursor")
    }

    @Test fun forContinueUsesTheActualCertifiedSuccessorAfterNestedCleanup() {
        val source = Files.createDirectories(root.resolve("restored")).resolve("Entry.lym")
        val program = """
            package restored
            import lym.collections.NatRange
            import lym.math.nat.plus
            import lym.math.nat.order.*
            import lym.program.iteration.*

            public fun entry(start: Nat, end: Nat, stop: Bool): Pair<Nat, Nat> #terminating #nothrow {
                val range = NatRange(start, end)
                var cleanups: Nat = 0
                var answer: Nat = 9
                check { natLe(answer, plus(answer, range.start)) } by proof { @exact(natLePlusPrefix(answer)(range.start)) }
                check { natLe(answer, plus(answer, 0)) } by proof { @exact(natLePlusPrefix(answer)(0)) }
                for (_ in range) progress (delivered, position) yield (following, _)
                    #invariant { natLe(answer, plus(answer, position)) }
                    #invariant { natLe(answer, plus(answer, delivered)) } {
                    check { natLe(answer, plus(answer, position)) }
                    check { natLe(answer, plus(answer, delivered)) }
                    try {
                        try {
                            if (stop) { break }
                            continue
                        } finally {
                            cleanups = Nat.Succ(cleanups)
                        }
                    } finally {
                        answer = delivered
                        check { natLe(answer, plus(answer, following)) } by proof { @exact(natLePlusPrefix(answer)(following)) }
                        check { natLe(answer, plus(answer, Nat.Succ(delivered))) } by proof { @exact(natLePlusPrefix(answer)(Nat.Succ(delivered))) }
                    }
                }
                return (cleanups, answer)
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("restored.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val applications = checked.entry.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Bind>().filter { it.value is MirValue.Invoke }
        assertEquals(1, applications.size, "proof-only positions leave only the actual cursor pull")
        val jar = root.resolve("restored.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(3, 2)", runtime.display(3, 6, false))
            assertEquals("(1, 0)", runtime.display(3, 6, true))
            assertEquals("(0, 9)", runtime.display(7, 7, false))
        }
        source.writeText(program.replace("Nat.Succ(delivered)", "delivered"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "continue after cleanup needs an invariant proof")
    }

    @Test fun prunesProofOnlyStateAcrossLoopAndCleanupTransfers() {
        fun worker(name: String, extra: String) = """
            public fun $name(start: Nat, end: Nat, stop: Bool): Pair<Nat, Nat> #nothrow {
                val range = NatRange(start, end)
                var cleanups: Nat = 17
                var answer: Nat = 9
                check { natLe(0, 0) } by proof { @exact(natLeReflexive(0)) }
                for (item in range) progress (delivered, _) #invariant { natLe(delivered, delivered) } {
                    check { natLe(delivered, delivered) }
                    try {
                        try {
                            if (stop) { break }
                            continue
                        } finally { cleanups = Nat.Succ(cleanups) }
                    } finally {
                        answer = plus(item, $extra)
                        check { natLe(Nat.Succ(delivered), Nat.Succ(delivered)) } by proof {
                            @exact(natLeReflexive(Nat.Succ(delivered)))
                        }
                    }
                }
                return (cleanups, answer)
            }
        """.trimIndent()
        val source = Files.createDirectories(root.resolve("prunedfor")).resolve("Entry.lym")
        source.writeText("""
            package prunedfor
            import lym.collections.NatRange
            import lym.math.nat.plus
            import lym.math.nat.order.*
            import lym.program.iteration.*
        """.trimIndent() + "\n" + worker("proofOnly", "0") + "\n" + worker("observed", "delivered") + "\n" + """
            public fun main(): List<Pair<Nat, Nat>> #nothrow =
                [proofOnly(3, 6, false), proofOnly(3, 6, true), proofOnly(7, 7, false),
                 observed(3, 6, false), observed(3, 6, true), observed(7, 7, false)]
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("prunedfor.main"))
        val raw = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, raw)
        val names = FixtureFunctions(source)
        val original = raw.functions.single { it.name == names["prunedfor.proofOnly"] }
        val proofOnly = checked.program.functions.single { it.name == original.name }
        val observed = checked.program.functions.single { it.name == names["prunedfor.observed"] }
        fun loop(function: MirFunction) = function.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        fun successors(function: MirFunction) = function.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Bind>().count {
                (it.value as? MirValue.Constructor)?.constructor?.name == MirBuiltinScalars.successorConstructor
            }
        val before = loop(original)
        val after = loop(proofOnly)
        assertTrue(after.enter.arguments.size < before.enter.arguments.size)
        assertEquals(after.enter.arguments.size + 1, loop(observed).enter.arguments.size)
        val rawBlocks = original.blocks.associateBy { it.id }
        val prunedBlocks = proofOnly.blocks.associateBy { it.id }
        assertTrue(prunedBlocks.getValue(after.exit).parameters.size < rawBlocks.getValue(before.exit).parameters.size)
        val cleanups = original.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Cleanup>()
        assertTrue(cleanups.any { prunedBlocks.getValue(it.cleanup).parameters.size < rawBlocks.getValue(it.cleanup).parameters.size })
        assertEquals(successors(original) - 1, successors(proofOnly))
        assertEquals(successors(proofOnly) + 1, successors(observed))
        val jar = root.resolve("pruned-for.jar")
        GeneratedJvmApplication.generate(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("[(20, 5), (18, 3), (17, 9), (20, 7), (18, 3), (17, 9)]", runtime.display())
        }
    }

    @Test fun dependentEffectReplyKeepsTheProofOfItsActualArgument() {
        val source = Files.createDirectories(root.resolve("dependentreply")).resolve("Entry.lym")
        source.writeText("""
            package dependentreply
            import lym.core.*

            private fun pack(n: Nat): Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}> #total =
                Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}>(Nat.Succ(n), eqRefl(Nat.Succ(n)))

            private fun step(n: Nat): Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}>
                #nothrow #requires static { same: n == n } = pack(n)

            private fun observe(n: Nat): Subtype<Nat, {value: Nat -> value == Nat.Succ(n)}> #nothrow =
                step(n) using (same = eqRefl(n))

            public fun entry(n: Nat): Nat #nothrow {
                val observed = observe(n)
                check { observed.value == Nat.Succ(n) } by proof { @exact(observed.property) }
                return observed.value
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("dependentreply.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("dependent-reply.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime -> assertEquals("10", runtime.display(9)) }
    }

    @Test fun forExportsOnlyTheExitPropertyProvedOnExhaustionAndBreak() {
        val source = Files.createDirectories(root.resolve("completion")).resolve("Entry.lym")
        val program = """
            package completion
            import lym.collections.NatRange
            import lym.math.nat.order.*
            import lym.program.iteration.*

            private theorem afterCompletion(end: Nat, position: Nat, completed: natLe(end, position), value: Nat, delivered: Nat):
                natLe(1, Nat.Succ(value)) by proof { @exact(leZero(value)) }

            public fun entry(start: Nat, end: Nat, stop: Bool): Nat #nothrow {
                val range = NatRange(start, end)
                var answer: Nat = 0
                for (_ in range) progress (delivered, position) done (finished) #exits { natLe(1, Nat.Succ(answer)) } by proof {
                    @exact(afterCompletion(range.end, position, finished, answer, delivered))
                } {
                    answer = position
                    if (stop) {
                        check { natLe(1, Nat.Succ(answer)) } by proof { @exact(leZero(answer)) }
                        break
                    }
                }
                check { natLe(1, Nat.Succ(answer)) }
                return answer
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("completion.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("completion.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("5", runtime.display(3, 6, false))
            assertEquals("3", runtime.display(3, 6, true))
            assertEquals("0", runtime.display(7, 7, false))
        }

        source.writeText(program.replace("check { natLe(1, Nat.Succ(answer)) } by proof { @exact(leZero(answer)) }", ""))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "break needs evidence for the actual #exits state")
    }

    @Test fun forResumedBreakProvesTheExitAfterTheLastCleanup() {
        val source = Files.createDirectories(root.resolve("resumedbreak")).resolve("Entry.lym")
        val secondExitProof = "check { natLe(answer, plus(answer, 2)) } by proof { @exact(natLePlusPrefix(answer)(2)) }"
        val program = """
            package resumedbreak
            import lym.collections.NatRange
            import lym.math.nat.plus
            import lym.math.nat.order.*
            import lym.program.iteration.*

            public fun entry(start: Nat, end: Nat, stop: Bool, replace: Bool): Nat #terminating #nothrow {
                var answer: Nat = 0
                for (item in NatRange(start, end))
                    #exits { natLe(answer, plus(answer, 1)) } by proof { @exact(natLePlusPrefix(answer)(1)) }
                    #exits { natLe(answer, plus(answer, 2)) } by proof { @exact(natLePlusPrefix(answer)(2)) } {
                    answer = item
                    check { natLe(item, plus(item, 2)) } by proof { @exact(natLePlusPrefix(item)(2)) }
                    try {
                        try {
                            if (stop) { break }
                        } finally {
                            answer = Nat.Succ(answer)
                        }
                    } finally {
                        answer = Nat.Succ(answer)
                        if (replace) { return 73 }
                        check { natLe(answer, plus(answer, 1)) } by proof { @exact(natLePlusPrefix(answer)(1)) }
                        $secondExitProof
                    }
                }
                check { natLe(answer, plus(answer, 1)) }
                check { natLe(answer, plus(answer, 2)) }
                return answer
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("resumedbreak.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("resumed-break.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("7", runtime.display(3, 6, false, false))
            assertEquals("5", runtime.display(3, 6, true, false))
            assertEquals("73", runtime.display(3, 6, true, true))
        }

        source.writeText(program.replace(secondExitProof, ""))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "break after cleanup needs evidence for the actual #exits state")
    }

    @Test fun forBindsTheActualRangeYieldEvidence() {
        val source = Files.createDirectories(root.resolve("yields")).resolve("Entry.lym")
        source.writeText("""
            package yields
            import lym.collections.NatRange
            import lym.logic.And
            import lym.math.nat.order.natLe
            import lym.program.iteration.*

            public fun entry(start: Nat, end: Nat, stop: Bool): Nat #terminating #nothrow {
                val range = NatRange(start, end)
                var answer: Nat = 0
                for (item in range) progress (_, position) yield (following, edge) {
                    check { natLe(range.start, item) } by proof { @exact(edge.right.right.left) }
                    check { item == position } by proof { @exact(edge.right.left) }
                    check { following == Nat.Succ(position) } by proof { @exact(edge.left) }
                    answer = following
                    if (stop) { break }
                }
                return answer
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("yields.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val applications = checked.entry.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Bind>().filter { it.value is MirValue.Invoke }
        assertEquals(2, applications.size, "the loop needs the cursor pull and the actual successor position")
        val jar = root.resolve("yields.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("6", runtime.display(3, 6, false))
            assertEquals("4", runtime.display(3, 6, true))
            assertEquals("0", runtime.display(7, 7, false))
        }
    }

    @Test fun whileUsesTheActualBooleanOnBothBranches() {
        val source = Files.createDirectories(root.resolve("loopguard")).resolve("Entry.lym")
        source.writeText("""
            package loopguard

            public fun entry(initial: Bool): Nat #nothrow {
                var active = initial
                var entered: Nat = 0
                while (active) #exits { active == false } {
                    check { active == true }
                    entered = Nat.Succ(entered)
                    active = false
                }
                check { active == false }
                return entered
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("loopguard.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("loop-guard.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("0", runtime.display(false))
            assertEquals("1", runtime.display(true))
        }
    }

    @Test fun anInvariantIsAssumedOnlyAfterCheckingTheActualEntryAndBackEdge() {
        val source = Files.createDirectories(root.resolve("invariant")).resolve("Entry.lym")
        val program = """
            package invariant
            import lym.core.eqRefl

            public fun entry(value: Nat, stop: Bool): Nat #nothrow {
                var left: Nat = value
                var live: Bool = true
                check { left == value } by proof { @exact(eqRefl(value)) }
                while (live) #invariant { left == value } {
                    check { left == value }
                    if (stop) { break }
                    try { continue } finally {
                        left = value
                        live = false
                    }
                }
                return left
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("invariant.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("invariant.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("7", runtime.display(7, false))
            assertEquals("7", runtime.display(7, true))
        }

        source.writeText(program.replace("left = value", "left = 0"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "invariant proof for the completed locals")
    }

    @Test fun projectsTheLawsOfTheSelectedRangeAndRunsTheirModel() {
        val source = Files.createDirectories(root.resolve("laws")).resolve("Entry.lym")
        source.writeText("""
            package laws
            import lym.collections.NatRange
            import lym.program.iteration.*

            public fun entry(start: Nat, end: Nat): Nat #nothrow {
                val range = NatRange(start, end)
                val view = range.traversal()
                var answer: Nat = 0
                for (_ in view) {
                    var once: Bool = true
                    check { view.laws.model(view.iterator.initial) == range.start } by proof { @exact(view.laws.initialModel) }
                    while (once) #invariant { view.laws.model(view.iterator.initial) == range.start } {
                        val rules = view.laws
                        check { view.laws.model(view.iterator.initial) == range.start }
                        val model = rules.model
                        val iterator = view.iterator
                        answer = model(iterator.initial)
                        once = false
                    }
                    break
                }
                return answer
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("laws.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("laws.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("3", runtime.display(3, 8))
            assertEquals("0", runtime.display(7, 7))
        }
    }

    @Test fun nestedTypedForPreservesPullEffectsOnExhaustionAndBreak() {
        val source = Files.createDirectories(root.resolve("typedfor")).resolve("Entry.lym")
        source.writeText("""
            package typedfor
            import lym.math.nat.plus
            import lym.math.nat.times
            import lym.math.nat.compare.natEqual
            import lym.program.iteration.*

            private fun pullOuter(cursor: Nat): PullResult<Nat, Nat> #total =
                if (natEqual(cursor, 2)) PullResult.end<Nat, Nat>
                else PullResult.item<Nat, Nat>(Nat.Succ(cursor), Nat.Succ(cursor))

            private fun outerPuller(): Nat -> PullResult<Nat, Nat> #total =
                { cursor: Nat -> pullOuter(cursor) }

            private fun mark(trace: Nat, event: Nat): Nat #total = plus(times(trace, 10), event)

            public class Pulling(var trace: Nat, val initial: Bool) {
                public fun next(cursor: Bool): PullResult<Nat, Bool> #nothrow {
                    if (cursor) {
                        this.trace = mark(this.trace, 2)
                        return PullResult.end<Nat, Bool>
                    }
                    this.trace = mark(this.trace, 1)
                    return PullResult.item<Nat, Bool>(7, true)
                }
            }

            public class PullSource(val view: Pulling) {
                public fun traversal(): Pulling #nothrow {
                    val view = this.view
                    view.trace = mark(view.trace, 5)
                    return view
                }
            }

            private fun sameSource(source: PullSource): PullSource #total = source

            public fun entry(stop: Bool): Pair<Nat, Nat> {
                val pull = outerPuller()
                val iterator = Iterator<Nat, Nat>(0, pull)
                val pulling = Pulling(0, false)
                val source = PullSource(pulling)
                var total: Nat = 0
                for (outer in iterator) {
                    for (inner in sameSource(source)) {
                        total = plus(total, plus(outer, inner))
                        pulling.trace = mark(pulling.trace, 3)
                        if (stop) { break }
                    }
                    pulling.trace = mark(pulling.trace, 4)
                }
                return (total, pulling.trace)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("typedfor.entry"))
        val loops = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().toList()
        assertEquals(2, loops.size)
        val (outer, inner) = loops
        assertEquals(listOf(LymTerm.Const(CorePrelude.NAT), LymTerm.Const(CorePrelude.NAT)), outer.carriedTypes)
        assertTrue(CorePrelude.boolType() in inner.carriedTypes)

        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("typed-for.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { runtime ->
            assertEquals("(17, 5132451324)", runtime.display(false))
            assertEquals("(17, 51345134)", runtime.display(true))
        }
    }

    @Test fun caseProjectionPreservesTheOrderOfSameTypedFields() {
        val source = root.resolve("projections/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package projections
            public inductive class Choice: Type {
                case pair(left: Nat, right: Nat): Choice
                case absent: Choice
            }
            public fun entry(value: Nat): Nat #nothrow {
                val subject = Choice.pair(value, 73)
                return when (subject) {
                    case Choice.pair(left, right) => left
                    case Choice.absent => 0
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("projections.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val worker = target.entry
        val block = worker.blocks.single { it.terminator is JvmEffectTerminator.Match }
        val match = assertIs<JvmEffectTerminator.Match>(block.terminator)
        val pair = match.cases.single { it.bindings.size == 2 }
        val swapped = pair.bindings.zip(pair.bindings.reversed()) { binding, other ->
            binding.copy(projection = other.projection)
        }
        val cases = match.cases.map {
            if (it === pair) JvmEffectCase(it.constructor, it.target, it.selector, swapped) else it
        }
        val altered = JvmEffectBlock(block.id, block.parameters, block.instructions,
            JvmEffectTerminator.Match(match.layout, match.subject, cases, match.join))
        val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === block) altered else it }, worker.exceptionLayout)
        val wrongTarget = target.withBodies(listOf(wrongWorker) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, wrongTarget, config)
        }.message.orEmpty(), "changes the retained constructor fields")

        val jar = root.resolve("projections.jar")
        val application = generateJvmFixture(checked)
        assertContains(application.source, "val v${pair.bindings[0].slot} = matchSubject${block.id}.f0")
        assertFalse(application.source.contains("val v${pair.bindings[1].slot} = matchSubject${block.id}.f1"))
        application.compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("19", it.display(19)) }
    }

    @Test fun directEffectCallReturnsTheSameNominalReference() {
        val source = Files.createDirectories(root.resolve("nominalreturns")).resolve("Entry.lym")
        source.writeText("""
            package nominalreturns
            public class Cell(var value: Nat)
            public class Other(var value: Nat)
            private fun keep(original: Cell, other: Other): Cell #nothrow {
                val replacement = Cell(0)
                return original
            }
            public fun entry(value: Nat): Nat #nothrow {
                val original = Cell(1)
                val other = Other(2)
                val kept = keep(original, other)
                kept.value = value
                return original.value
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("nominalreturns.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val keep = FixtureFunctions(source)["nominalreturns.keep"]
        val worker = mir.functions.single { it.name == keep }
        val block = worker.blocks.single()
        val allocation = block.instructions.filterIsInstance<MirEffectInstruction.Allocate>().single()
        assertEquals(allocation.nominal, worker.returnType)

        val changedBlock = MirEffectBlock(block.id, block.parameters, block.instructions,
            MirEffectTerminator.Return(MirValue.BlockLocal(allocation.target.slot)))
        val changedWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType, listOf(changedBlock),
            worker.exceptionType, mayEscape = worker.mayEscape, publicExceptionType = worker.publicExceptionType)
        val changedMir = MirProgram(mir.functions.map { if (it === worker) changedWorker else it }, mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(entry, changedMir)
        }.message.orEmpty(), "changed return operand")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.functions.single { it.sourceName == worker.name }
        val other = target.layouts.indexOfFirst { it.owner == "nominalreturns.Other" }
        assertTrue(other >= 0)
        val wrongCarrier = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters,
            JvmEffectType.Nominal(other), emitted.blocks, emitted.exceptionLayout)
        val changedTarget = target.withBodies(target.functions.map { if (it === emitted) wrongCarrier else it })
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, changedTarget, config)
        }.message.orEmpty(), "changes the effect signature")

        val archive = root.resolve("nominal-returns.jar")
        generateJvmFixture(checked).compile().writeJar(archive)
        withJvmFixture(archive) { assertEquals("37", it.display(37)) }
    }

    @Test fun pureAndEffectEntriesUseTheSameNativeSizeArgumentAdapter() {
        val source = Files.createDirectories(root.resolve("sizes")).resolve("Entry.lym")
        source.writeText("""
            package sizes
            public class Cell(var value: Size)
            public fun pureEntry(value: Size): Size #total = value
            public fun effectEntry(value: Size): Size {
                val cell = Cell(0)
                cell.value = value
                return cell.value
            }
            public fun nominalEntry(cell: Cell): Size = cell.value
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val pure = compilation.program("sizes.pureEntry").prepare()
        val pureMir = CheckedMir.verifyErasure(pure, lowerToMir(pure))
        assertEquals(listOf(MirBuiltinScalars.sizeType), pureMir.program.functions.first().ordinaryParameterTypes)
        val effect = assertNotNull(compilation.effectExecutionEntry("sizes.effectEntry"))
        val effectMir = CheckedEffectMir.verifyErasure(effect, lowerEffectToMir(effect))
        assertEquals(listOf(MirEffectType.Data(MirBuiltinScalars.sizeType)), effectMir.entry.parameterTypes)
        assertEquals(1, effectMir.entry.blocks.sumOf { block ->
            block.instructions.count { it is MirEffectInstruction.Write }
        })

        val nominal = assertNotNull(compilation.effectExecutionEntry("sizes.nominalEntry"))
        val nominalMir = CheckedEffectMir.verifyErasure(nominal, lowerEffectToMir(nominal))
        assertContains(assertFailsWith<IllegalArgumentException> {
            GeneratedJvmApplication.generate(nominalMir)
        }.message.orEmpty(), "must take no arguments or a single List<String>")

        val pureApplication = generateJvmFixture(pureMir)
        val effectApplication = generateJvmFixture(effectMir)
        val wrongResult = JvmCommandResult.Scalar(JvmCommandScalar.NAT)
        for (application in listOf(pureApplication, effectApplication)) {
            assertContains(assertFailsWith<IllegalArgumentException> {
                checkJvmResultEncoding(application.checked, wrongResult)
            }.message.orEmpty(), "JVM result encoding changes the checked scalar")
        }

        val library = CheckedEffectMir.verifyLibraryErasure(effect, effectMir.program)
        val config = defaultJvmTarget(JvmStaticMethod("sizes.Library", "effectEntry"))
        val libraryTarget = CheckedJvmEffect.verifyLibrary(library, lowerJvmEffect(library, config), config)
        val result = JvmCommandResult.Scalar(JvmCommandScalar.SIZE)
        assertContains(assertFailsWith<IllegalArgumentException> {
            checkJvmResultEncoding(libraryTarget, result)
        }.message.orEmpty(), "has no checked application entry")

        val applications = listOf("pure" to pureApplication, "effect" to effectApplication)
        for ((name, application) in applications) {
            val jar = root.resolve("$name.jar")
            application.compile().writeJar(jar)
            withJvmFixture(jar) { executable ->
                for (value in listOf(17, Int.MAX_VALUE)) {
                    assertEquals(value, executable.call(value))
                }
            }
        }
    }

    @Test fun evaluatesBindingsInOrderAndKeepsAnUnusedCapacityCheck() {
        val source = Files.createDirectories(root.resolve("bindings")).resolve("Entry.lym")
        source.writeText("""
            package bindings
            import lym.core.*
            public class Cell(var value: Nat)

            public fun entry(large: Bool): Pair<Nat, Nat> #nothrow {
                var count: Nat = 17
                val before = count
                count = Nat.Succ(before)
                val cell = Cell(before)
                val saved = {
                    val snapshot = cell.value
                    val requested: Nat = if (large) 2147483648 else 31
                    cell.value = requested
                    val observed = cell.value
                    val capacity: Size = Size(observed)
                    cell.value = count
                    snapshot
                }
                return (saved, cell.value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("bindings.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val block = worker.blocks.first()
        val initializer = assertIs<MirEffectInstruction.Bind>(block.instructions.first())
        assertEquals(MirValue.Natural(MirBuiltinScalars.naturalType, 17.toBigInteger()), initializer.value)
        val replaced = initializer.copy(value = MirValue.Natural(MirBuiltinScalars.naturalType, 18.toBigInteger()))
        val wrongBlock = MirEffectBlock(block.id, block.parameters, listOf(replaced) + block.instructions.drop(1), block.terminator)
        val wrong = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            listOf(wrongBlock) + worker.blocks.drop(1), worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedEffectMir.verifyErasure(entry, MirProgram(listOf(wrong) + mir.functions.drop(1), mir.layouts))
        }.message.orEmpty(), "changed checked value binding")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        val first = emitted.blocks.first()
        val bound = assertIs<JvmEffectInstruction.Bind>(first.instructions.first())
        val changedBlock = JvmEffectBlock(first.id, first.parameters,
            listOf(bound.copy(value = JvmValue.Natural(18.toBigInteger()))) + first.instructions.drop(1), first.terminator)
        val changed = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            listOf(changedBlock) + emitted.blocks.drop(1), emitted.exceptionLayout)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target.withBodies(listOf(changed) + target.functions.drop(1)),
                config)
        }.message.orEmpty(), "changes the operand of value binding")

        fun isCapacityCheck(instruction: JvmEffectInstruction): Boolean =
            (instruction as? JvmEffectInstruction.Bind)?.value is JvmValue.SizeFromNatural

        val capacityBlock = emitted.blocks.single { it.instructions.any(::isCapacityCheck) }
        val operations = capacityBlock.instructions.filter {
            it is JvmEffectInstruction.Write || it is JvmEffectInstruction.Read || isCapacityCheck(it)
        }
        val store = assertIs<JvmEffectInstruction.Write>(operations[0])
        val read = assertIs<JvmEffectInstruction.Read>(operations[1])
        val check = assertIs<JvmValue.SizeFromNatural>(assertIs<JvmEffectInstruction.Bind>(operations[2]).value)
        val restore = assertIs<JvmEffectInstruction.Write>(operations[3])
        assertEquals(store.receiver to store.field, read.receiver to read.field)
        assertEquals(store.receiver to store.field, restore.receiver to restore.field)
        assertEquals(JvmValue.Local(read.target), check.operand)

        val jar = root.resolve("bindings.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(17, 18)", executable.display(false))
            val failure = assertFailsWith<LymExecutionError> { executable.display(true) }
            assertContains(failure.message.orEmpty(), "Size 2147483648 exceeds native capacity")
        }
    }

    @Test fun anExceptionalArgumentSkipsTheLaterArgumentsAndTheCall() {
        val source = Files.createDirectories(root.resolve("orderedarguments")).resolve("Entry.lym")
        source.writeText("""
            package orderedarguments

            public class Cell(var state: Nat)
            public class Stop(var marker: Nat): RuntimeException("stop")

            private fun first(cell: Cell, issue: Stop, fail: Bool): Nat {
                if (fail) {
                    val unavailable: Nat = {
                        cell.state = 11
                        throw issue
                    }
                    cell.state = 99
                }
                cell.state = 11
                return 7
            }

            private fun second(cell: Cell): Nat {
                val before = cell.state
                cell.state = 22
                return before
            }

            private fun gather(cell: Cell, first: Nat, second: Nat): Nat {
                cell.state = 33
                return second
            }

            public fun entry(fail: Bool): Pair<Nat, Nat> {
                val cell = Cell(0)
                val issue = Stop(73)
                return try {
                    val result = gather(cell, {
                        val reply = first(cell, issue, fail)
                        cell.state = 12
                        reply
                    }, second(cell));
                    (result, cell.state)
                } catch {
                    case caught: Stop => {
                        val atThrow = cell.state
                        caught.marker = atThrow
                        val marker = issue.marker;
                        (atThrow, marker)
                    }
                }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("orderedarguments.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("ordered-arguments.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(12, 33)", executable.display(false))
            assertEquals("(11, 11)", executable.display(true))
        }
    }

    @Test fun bracketReadUsesTheOrdinaryReceiverAndItsCallEvidence() {
        val source = Files.createDirectories(root.resolve("bracketread")).resolve("Entry.lym")
        val program = """
            package bracketread
            import lym.collections.*
            import lym.core.*
            import lym.math.nat.plus

            private fun fromList(xs: List<Nat>, i: Size): Nat #transparent #total
                #requires static { valid: listInBounds(xs, i.toNat) } =
                xs[i] using (valid = valid)

            private theorem sameRead(xs: List<Nat>, i: Size, valid: listInBounds(xs, i.toNat)):
                xs[i] == (fromList(xs, i) using (valid = valid)) by proof { @exact(refl) }

            private class Probe(var order: Nat) {
                public fun get(i: Size): Nat #nothrow #requires static { valid: True } = i.toNat
            }
            private fun receiver(probe: Probe): Probe #nothrow {
                probe.order = Nat.Succ(probe.order)
                return probe
            }
            private fun offset(probe: Probe, i: Size): Size #nothrow {
                probe.order = plus(probe.order, probe.order)
                return i
            }
            public fun entry(i: Size): Pair<Nat, Nat> #nothrow {
                val probe = Probe(0)
                ghost val valid = True.intro
                val value = receiver(probe)[offset(probe, i)]
                return (value, probe.order)
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("bracketread.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("bracket-read.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(5, 2)", executable.display(5))
        }
        source.writeText(program.replace("xs[i] using (valid = valid)", "xs[0] using (valid = valid)"))
        val rejected = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(rejected.message.orEmpty(), "type mismatch")
    }

    @Test fun terminalConditionsRaiseIntoTheEnclosingHandlerWithoutNormalJoins() {
        val source = Files.createDirectories(root.resolve("terminalconditions")).resolve("Entry.lym")
        source.writeText("""
            package terminalconditions
            import lym.core.Eq

            public class Cell(var state: Nat)
            public class Stop(var marker: Nat): RuntimeException("stop")

            public fun entry(first: Bool, left: Bool, right: Bool): Pair<Nat, Nat> {
                val cell = Cell(0)
                val firstIssue = Stop(73)
                val secondIssue = Stop(19)
                return try {
                    if (first) {
                        cell.state = 17
                        throw firstIssue
                    } else {
                        if (Eq<Bool>(left, right)) {
                            cell.state = 31
                            throw secondIssue
                        } else {
                            cell.state = 47
                            throw firstIssue
                        }
                    }
                } catch { case caught: Stop => (caught.marker, cell.state) }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("terminalconditions.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val mir = checked.entry.blocks.map { it.terminator }
        val mirBranches = mir.filterIsInstance<MirEffectTerminator.Branch>()
        assertEquals(2, mirBranches.size)
        assertEquals(1, mirBranches.count { it.guard is MirValue.IsVariant })
        mirBranches.forEach { assertNull(it.join) }
        val mirHandler = mir.filterIsInstance<MirEffectTerminator.Handle>().single()
        assertEquals(List(3) { mirHandler.handler }, mir.filterIsInstance<MirEffectTerminator.Raise>().map { it.exceptional?.target })

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        CheckedJvmEffect.verify(checked, target, config)
        val jvm = target.entry.blocks.map { it.terminator }
        val jvmBranches = jvm.filterIsInstance<JvmEffectTerminator.Branch>()
        assertEquals(2, jvmBranches.size)
        assertTrue(jvmBranches.none { it.guard is JvmValue.VariantMatch })
        jvmBranches.forEach { assertNull(it.join) }
        val jvmHandler = jvm.filterIsInstance<JvmEffectTerminator.Handle>().single()
        assertEquals(List(3) { jvmHandler.handler }, jvm.filterIsInstance<JvmEffectTerminator.Raise>().map { it.exceptional?.target })

        val jar = root.resolve("terminal-conditions.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(73, 17)", executable.display(true, false, false))
            assertEquals("(19, 31)", executable.display(false, true, true))
            assertEquals("(73, 47)", executable.display(false, true, false))
        }
    }

    @Test fun composesPublishedNoThrowCallsWithDifferentPrivateErrorsOnOneCell() {
        fun file(path: String, text: String): Path = root.resolve(path).also {
            it.parent.createDirectories()
            it.writeText(text)
        }

        val providerRoot = root.resolve("provider")
        val first = file("provider/first/Cell.lym", """
            package first
            public class Cell(var value: Nat)
            private class FirstIssue(): Exception("first")
            public fun write(cell: Cell): Nat #nothrow {
                val issue = FirstIssue()
                val result: Nat = try {
                    cell.value = 37
                    throw issue
                } catch { case caught: FirstIssue => cell.value }
                return result
            }
        """.trimIndent())
        val write = LName(FixtureFunctions(first)["first.write"])
        val firstArchive = root.resolve("first.lymlib")
        val firstDigest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(first), listOf(providerRoot), firstArchive) }
        Files.delete(first)

        val second = file("provider/second/Bump.lym", """
            package second
            import first.Cell
            private class SecondIssue(): Exception("second")
            public fun bump(cell: Cell): Nat #nothrow {
                val issue = SecondIssue()
                val result: Nat = try {
                    val before = cell.value
                    cell.value = Nat.Succ(before)
                    throw issue
                } catch { case caught: SecondIssue => cell.value }
                return result
            }
        """.trimIndent())
        val bump = LName(FixtureFunctions(second)["second.bump"])
        val secondArchive = root.resolve("second.lymlib")
        val secondDigest = CompilationSession(listOf(LogicLibraryInput.localSnapshot(firstArchive, firstDigest))).use {
            it.writeLocalBuildSnapshot(listOf(second), listOf(providerRoot), secondArchive)
        }
        Files.delete(second)

        val client = file("consumer/use/Entry.lym", """
            package use
            import first.Cell
            import first.write
            import second.bump
            public fun combined(): Pair<Nat,Pair<Nat,Nat>> #nothrow {
                val cell = Cell(9)
                val written = write(cell)
                val bumped = bump(cell)
                return (written,(bumped,cell.value))
            }
        """.trimIndent())
        val checked = CompilationSession(listOf(LogicLibraryInput.localSnapshot(secondArchive, secondDigest))).use {
            it.check(listOf(client), listOf(root.resolve("consumer")))
        }
        val entry = assertNotNull(checked.effectExecutionEntry("use.combined"))
        val calls = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Invoke>().toList()
        assertEquals(listOf(write, bump), calls.map { it.target })
        assertEquals(calls[0].arguments.single(), calls[1].arguments.single())
        val observed = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.ReadField>().single()
        assertEquals(calls[0].arguments.single(), observed.receiver)
        val writer = assertNotNull(entry.calleeOf(write))
        val bumper = assertNotNull(entry.calleeOf(bump))
        assertTrue(assertNotNull(writer.sir.errorType) != assertNotNull(bumper.sir.errorType))

        val replay = checked.modules.single().replayDependencies(entry.sir.name)
        assertContains(replay.certificates.keys, write.child("\$normalExits"))
        assertContains(replay.certificates.keys, bump.child("\$normalExits"))
        assertFalse(entry.mayEscape)
        assertTrue(entry.sir.coreErrorType == null || entry.sir.coreErrorType == LymTerm.Const(CorePrelude.NOTHING))
        val owner = checked.modules.single()
        assertTrue(assertNotNull(owner.effectInterfaceOf(entry.sir.name)).noThrow)
        assertEquals(emptySet(), owner.linkedEffectNormalExitsOf(entry.sir.name).axioms)
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("combined.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(37, (38, 38))", it.display()) }
    }

    @Test fun terminalHandlerRaisesItsReplacementIntoTheEnclosingCatch() {
        val source = Files.createDirectories(root.resolve("terminalhandlers")).resolve("Entry.lym")
        source.writeText("""
            package terminalhandlers

            public class Cell(var state: Nat, var observed: Nat)
            public class Stop(var marker: Nat): RuntimeException("stop")

            public fun entry(): Pair<Nat, Pair<Nat, Nat>> {
                val cell = Cell(0, 0)
                val original = Stop(17)
                val replacement = Stop(73)
                return try {
                    try {
                        cell.state = 11
                        throw original
                    } catch {
                        case caught: Stop => {
                            cell.observed = caught.marker
                            throw replacement
                        }
                    }
                    cell.state = 99;
                    (0, (cell.state, cell.observed))
                } catch { case caught: Stop => (caught.marker, (cell.state, cell.observed)) }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("terminalhandlers.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val mir = checked.entry.blocks.associateBy { it.id }
        val outerMir = mir.values.map { it.terminator }.filterIsInstance<MirEffectTerminator.Handle>().single { it.join != null }
        val innerMir = assertIs<MirEffectTerminator.Handle>(mir.getValue(outerMir.protected).terminator)
        assertNull(innerMir.join)
        assertEquals(innerMir.handler, assertIs<MirEffectTerminator.Raise>(mir.getValue(innerMir.protected).terminator).exceptional?.target)
        assertEquals(outerMir.handler, assertIs<MirEffectTerminator.Raise>(mir.getValue(innerMir.handler).terminator).exceptional?.target)

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        CheckedJvmEffect.verify(checked, target, config)
        val emitted = target.entry
        val jvm = emitted.blocks.associateBy { it.id }
        val outerJvm = jvm.values.map { it.terminator }.filterIsInstance<JvmEffectTerminator.Handle>().single { it.join != null }
        val innerBlock = jvm.getValue(outerJvm.protected)
        val innerJvm = assertIs<JvmEffectTerminator.Handle>(innerBlock.terminator)
        assertNull(innerJvm.join)
        assertEquals(innerJvm.handler, assertIs<JvmEffectTerminator.Raise>(jvm.getValue(innerJvm.protected).terminator).exceptional?.target)
        assertEquals(outerJvm.handler, assertIs<JvmEffectTerminator.Raise>(jvm.getValue(innerJvm.handler).terminator).exceptional?.target)

        val wrongBlock = JvmEffectBlock(innerBlock.id, innerBlock.parameters, innerBlock.instructions,
            innerJvm.copy(join = outerJvm.join))
        val wrongWorker = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            emitted.blocks.map { if (it === innerBlock) wrongBlock else it }, emitted.exceptionLayout)
        val wrongTarget = target.withBodies(listOf(wrongWorker) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, wrongTarget, config)
        }.message.orEmpty(), "changes the protected region, handler, normal join or carrier")

        val jar = root.resolve("terminal-handlers.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(73, (11, 17))", executable.display())
        }
    }

    @Test fun cleanupUsesTheActualStateAndResumesTheExactLanguageExit() {
        val source = Files.createDirectories(root.resolve("cleanup")).resolve("Entry.lym")
        source.writeText("""
            package cleanup

            public class Cell(var state: Nat)
            public class Stop(var marker: Nat): RuntimeException("stop")

            public fun entry(abort: Bool, replace: Bool): Pair<Nat,Pair<Nat,Pair<Nat,Nat>>> {
                val cell = Cell(9)
                val original = Stop(19)
                val replacement = Stop(73)
                val result = try {
                    try {
                        cell.state = 37
                        if (abort) { try { throw original } finally {} } else { cell.state }
                    } catch { case caught: Stop => throw caught } finally {
                        val reached = cell.state
                        cell.state = Nat.Succ(reached)
                        if (replace) { throw replacement } else { Unit.unit }
                    }
                } catch { case caught: Stop => {
                    val marker = caught.marker
                    caught.marker = 99
                    marker
                } }
                return (result, (cell.state, (original.marker, replacement.marker)))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("cleanup.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        val owner = emitted.blocks.single { block ->
            (block.terminator as? JvmEffectTerminator.Cleanup)?.captures.orEmpty().any { it.resume is JvmCleanupResume.Next }
        }
        val cleanup = assertIs<JvmEffectTerminator.Cleanup>(owner.terminator)
        val normal = cleanup.captures.single { it.resume is JvmCleanupResume.Next }
        val failure = cleanup.captures.single { it.resume is JvmCleanupResume.Raise }
        fun rejectCapture(replacement: JvmCleanupCapture) {
            val captures = cleanup.captures.map { if (it.port == replacement.port) replacement else it }
            val changed = JvmEffectBlock(owner.id, owner.parameters, owner.instructions,
                JvmEffectTerminator.Cleanup(cleanup.protected, cleanup.cleanup, captures, cleanup.completed,
                    cleanup.successLayout, cleanup.failureMode, cleanup.stateful))
            val wrongWorker = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
                emitted.blocks.map { if (it === owner) changed else it }, emitted.exceptionLayout)
            assertContains(assertFailsWith<IllegalArgumentException> {
                CheckedJvmEffect.verify(checked, target.withBodies(listOf(wrongWorker) + target.functions.drop(1)), config)
            }.message.orEmpty(), "changes a cleanup capture or resume destination")
        }
        rejectCapture(failure.copy(resume = JvmCleanupResume.Raise(failure.port)))
        val resume = assertIs<JvmCleanupResume.Next>(normal.resume)
        rejectCapture(normal.copy(resume = JvmCleanupResume.Next(normal.port, resume.takesSavedValue, resume.stateSlots)))

        val jar = root.resolve("cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(37, (38, (19, 73)))", executable.display(false, false))
            assertEquals("(19, (38, (99, 73)))", executable.display(true, false))
            for (abort in listOf(false, true)) {
                assertEquals("(73, (38, (19, 99)))", executable.display(abort, true))
            }
        }
    }

    @Test fun functionReturnPassesThroughTheExactNestedCleanupPorts() {
        val source = Files.createDirectories(root.resolve("returncleanup")).resolve("Entry.lym")
        source.writeText("""
            package returncleanup

            public class Cell(var state: Nat)

            public fun run(cell: Cell, early: Bool, replace: Bool): Nat {
                try {
                    try {
                        if (early) { return cell.state }
                        cell.state = 23
                    } finally {
                        cell.state = Nat.Succ(cell.state)
                        if (replace) { return 73 }
                    }
                } finally {
                    cell.state = Nat.Succ(cell.state)
                }
                return cell.state
            }

            public fun entry(early: Bool, replace: Bool): Pair<Nat,Nat> {
                val cell = Cell(9)
                val saved = run(cell, early, replace)
                return (saved, cell.state)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("returncleanup.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val runName = compilation.declarationName("returncleanup.run").value
        val worker = target.functions.single { it.sourceName == runName }
        val inner = worker.blocks.single { block ->
            val cleanup = block.terminator as? JvmEffectTerminator.Cleanup
            cleanup?.captures?.any { (it.resume as? JvmCleanupResume.Return)?.target != null } == true
        }
        val cleanup = assertIs<JvmEffectTerminator.Cleanup>(inner.terminator)
        val captures = cleanup.captures.map { capture ->
            if (capture.resume is JvmCleanupResume.Return) capture.copy(resume = JvmCleanupResume.Return(null)) else capture
        }
        val changed = JvmEffectBlock(inner.id, inner.parameters, inner.instructions,
            JvmEffectTerminator.Cleanup(cleanup.protected, cleanup.cleanup, captures, cleanup.completed,
                    cleanup.successLayout, cleanup.failureMode, cleanup.stateful))
        val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === inner) changed else it }, worker.exceptionLayout)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target.withBodies(target.functions.map { if (it === worker) wrongWorker else it }), config)
        }.message.orEmpty(), "changes a cleanup capture or resume destination")

        val jar = root.resolve("return-cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(9, 11)", executable.display(true, false))
            assertEquals("(25, 25)", executable.display(false, false))
            assertEquals("(73, 11)", executable.display(true, true))
            assertEquals("(73, 25)", executable.display(false, true))
        }
    }

    @Test fun catchJoinsTheStateReachedByBothTheProtectedAndRecoveredPaths() {
        val source = Files.createDirectories(root.resolve("catchstate")).resolve("Entry.lym")
        source.writeText("""
            package catchstate
            public class Issue(var marker: Nat): RuntimeException("caught")

            public fun entry(seed: Nat, fail: Bool): Pair<Nat,Pair<Nat,Pair<Nat,Nat>>> {
                val issue = Issue(31)
                var left = seed
                var right = Nat.Succ(Nat.Succ(seed))
                val observed = try {
                    left = Nat.Succ(left)
                    if (fail) {
                        right = Nat.Succ(right)
                        throw issue
                    }
                    right = Nat.Succ(Nat.Succ(right))
                    left
                } catch { case right: Issue => {
                    val saved = left
                    right.marker = saved
                    left = Nat.Succ(Nat.Succ(Nat.Succ(saved)))
                    saved
                } };
                return (observed, (left, (right, issue.marker)))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("catchstate.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val worker = target.entry
        val handling = worker.blocks.map { it.terminator }.filterIsInstance<JvmEffectTerminator.Handle>().single()
        val recovered = worker.blocks.single { it.id == handling.handler }
        val jump = assertIs<JvmEffectTerminator.Jump>(recovered.terminator)
        assertEquals(3, recovered.parameters.size)
        assertEquals(3, jump.arguments.size)
        val transposed = JvmEffectBlock(recovered.id, recovered.parameters, recovered.instructions,
            JvmEffectTerminator.Jump(jump.target, listOf(jump.arguments[0], jump.arguments[2], jump.arguments[1])))
        val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === recovered) transposed else it }, worker.exceptionLayout)
        val wrongTarget = target.withBodies(listOf(wrongWorker) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, wrongTarget, config) }
            .message.orEmpty(), "changes an operand of jump in block ${recovered.id}")

        val jar = root.resolve("catch-state.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(8, (8, (11, 31)))", executable.display(7, false))
            assertEquals("(8, (11, (10, 8)))", executable.display(7, true))
        }
    }

    @Test fun statefulCleanupForwardsTheSavedValueAndOnlyTheCleanedLocals() {
        val source = root.resolve("statecleanup/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package statecleanup

            public class Cell(var left: Nat, var right: Nat)

            public fun run(cell: Cell, seed: Nat, choose: Bool, early: Bool): Nat {
                var left = seed
                var right = seed
                try {
                    try {
                        if (choose) { left = Nat.Succ(left) } else { right = Nat.Succ(right) }
                        if (early) { return left }
                        Nat.Succ(left)
                    } finally {
                        val oldLeft = left
                        val oldRight = right
                        left = Nat.Succ(Nat.Succ(oldRight))
                        right = Nat.Succ(Nat.Succ(oldLeft))
                    }
                } finally {
                    cell.left = left
                    cell.right = right
                }
            }

            public fun entry(seed: Nat, choose: Bool, early: Bool): Pair<Nat,Pair<Nat,Nat>> {
                val cell = Cell(0, 0)
                val saved = run(cell, seed, choose, early)
                return (saved, (cell.left, cell.right))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("statecleanup.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val runName = compilation.declarationName("statecleanup.run").value
        val worker = target.functions.single { it.sourceName == runName }
        val inner = worker.blocks.single { block ->
            val cleanup = block.terminator as? JvmEffectTerminator.Cleanup
            cleanup?.captures?.any { (it.resume as? JvmCleanupResume.Return)?.target != null } == true
        }
        val cleanup = assertIs<JvmEffectTerminator.Cleanup>(inner.terminator)
        assertTrue(cleanup.stateful)
        assertEquals(2, worker.blocks.single { it.id == cleanup.cleanup }.parameters.size)
        assertTrue(cleanup.captures.none { it.resume is JvmCleanupResume.Raise })
        assertEquals(JvmCleanupSuccessLayout.TAGGED, cleanup.successLayout)
        val next = cleanup.captures.single { it.resume is JvmCleanupResume.Next }
        val returning = cleanup.captures.single { it.resume is JvmCleanupResume.Return }
        assertEquals(assertNotNull(next.payload).type, assertNotNull(returning.payload).type)
        fun rejectReturn(replacement: JvmCleanupCapture, message: String) {
            val captures = cleanup.captures.map { if (it === returning) replacement else it }
            val changed = JvmEffectBlock(inner.id, inner.parameters, inner.instructions,
                JvmEffectTerminator.Cleanup(cleanup.protected, cleanup.cleanup, captures, cleanup.completed,
                    cleanup.successLayout, cleanup.failureMode, cleanup.stateful))
            val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
                worker.blocks.map { if (it === inner) changed else it }, worker.exceptionLayout)
            assertContains(assertFailsWith<IllegalArgumentException> {
                CheckedJvmEffect.verify(checked, target.withBodies(target.functions.map { if (it === worker) wrongWorker else it }), config)
            }.message.orEmpty(), message)
        }
        val resume = assertIs<JvmCleanupResume.Return>(returning.resume)
        assertEquals(2, resume.stateSlots.size)
        rejectReturn(returning.copy(resume = JvmCleanupResume.Return(resume.target, resume.stateSlots.reversed())),
            "changes a cleanup capture or resume destination")
        rejectReturn(returning.copy(tag = next.tag), "changes a saved cleanup tag")
        rejectReturn(returning.copy(payload = next.payload), "changes saved cleanup operands")

        val jar = root.resolve("state-cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(9, (9, 10))", executable.display(7, true, false))
            assertEquals("(8, (9, 10))", executable.display(7, true, true))
            assertEquals("(8, (10, 9))", executable.display(7, false, false))
            assertEquals("(7, (10, 9))", executable.display(7, false, true))
        }
    }

    @Test fun statefulCleanupUsesTheActualLocalAtAThrowOrFailedCall() {
        val source = root.resolve("failurecleanup/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package failurecleanup

            public class Cell(var written: Nat, var observed: Nat, var cleaned: Nat)
            public class Stop(var marker: Nat): RuntimeException("stop")

            private fun fail(cell: Cell, issue: Stop): Nat {
                cell.written = 73
                throw issue
            }

            public fun entry(seed: Nat, direct: Bool): Pair<Nat,Pair<Pair<Nat,Nat>,Pair<Nat,Pair<Nat,Nat>>>> {
                val cell = Cell(0, 0, 0)
                val directIssue = Stop(19)
                val calledIssue = Stop(37)
                val marker = try {
                    var reached = seed
                    try {
                        try {
                            if (direct) {
                                reached = 17
                                cell.written = 11
                                throw directIssue
                            } else {
                                reached = 29
                                fail(cell, calledIssue)
                            }
                        } finally {
                            cell.observed = reached
                            reached = Nat.Succ(reached)
                        }
                    } finally {
                        cell.cleaned = reached
                    }
                } catch { case caught: Stop => {
                    val saved = caught.marker
                    caught.marker = 99
                    saved
                } }
                return (marker, ((cell.observed, cell.cleaned), (cell.written, (directIssue.marker, calledIssue.marker))))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("failurecleanup.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val callBlock = worker.blocks.single { it.instructions.any { instruction -> instruction is MirEffectInstruction.Call } }
        val call = callBlock.instructions.filterIsInstance<MirEffectInstruction.Call>().single()
        val exceptional = assertNotNull(call.exceptional)
        val cleanup = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Cleanup>()
            .single { it.captures.any { capture -> capture.port == exceptional.target } }
        assertTrue(cleanup.stateful)
        val capture = cleanup.captures.single { it.port == exceptional.target }
        val resumed = assertIs<MirCleanupResume.Raise>(capture.resume)
        assertEquals(listOf(0), resumed.stateSlots)
        val seed = worker.blocks.first().parameters.first()
        assertEquals(MirEffectType.Data(MirBuiltinScalars.naturalType), seed.type)
        assertNotEquals(MirValue.BlockLocal(seed.slot), assertIs<MirValue.BlockLocal>(exceptional.arguments.single()))
        val replacement = MirEffectInstruction.Call(call.target, call.function, call.arguments,
            MirEffectEdge(exceptional.target, listOf(MirValue.BlockLocal(seed.slot))), call.publicException)
        val changedBlock = MirEffectBlock(callBlock.id, callBlock.parameters,
            callBlock.instructions.map { if (it === call) replacement else it }, callBlock.terminator)
        val changed = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === callBlock) changedBlock else it }, worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
        val candidate = MirProgram(listOf(changed) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, candidate) }
            .message.orEmpty(), "changed direct call exceptional state operand")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        val owner = emitted.blocks.single { (it.terminator as? JvmEffectTerminator.Cleanup)?.failureCapture?.port == exceptional.target }
        val failingCleanup = assertIs<JvmEffectTerminator.Cleanup>(owner.terminator)
        assertEquals(JvmCleanupFailureMode.RESTORE_STATE_AND_RETHROW, failingCleanup.failureMode)
        val lostState = JvmEffectTerminator.Cleanup(failingCleanup.protected, failingCleanup.cleanup, failingCleanup.captures,
            failingCleanup.completed, failingCleanup.successLayout, JvmCleanupFailureMode.RETHROW, failingCleanup.stateful)
        val changedOwner = JvmEffectBlock(owner.id, owner.parameters, owner.instructions, lostState)
        val wrongWorker = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            emitted.blocks.map { if (it === owner) changedOwner else it }, emitted.exceptionLayout)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target.withBodies(listOf(wrongWorker) + target.functions.drop(1)), config)
        }.message.orEmpty(), "changes how cleanup restores the failed exit")

        val jar = root.resolve("failure-cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(19, ((17, 18), (11, (99, 37))))", executable.display(5, true))
            assertEquals("(37, ((29, 30), (73, (19, 99))))", executable.display(5, false))
        }
    }

    @Test fun aSelfCallBeforeTheErrorCarrierIsKnownKeepsItsOwnCleanupState() {
        val source = root.resolve("lateerror/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package lateerror
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var observed: Nat, var cleanups: Nat)
            public class Stop(var marker: Nat): RuntimeException("late")

            private fun prior(value: Nat): Nat #total = natPredecessor(value)
            private fun walk(cell: Cell, issue: Stop, count: Nat, fail: Bool): Nat {
                var reached: Nat = 1
                val result: Nat = try {
                    reached = Nat.Succ(count)
                    if (natLe(1, count)) {
                        val inner = walk(cell, issue, prior(count), fail)
                        reached = Nat.Succ(reached)
                        Nat.Succ(inner)
                    } else {
                        if (fail) { throw issue }
                        reached = 17
                        29
                    }
                } finally {
                    cell.observed = reached
                    cell.cleanups = Nat.Succ(cell.cleanups)
                }
                return result
            }

            public fun entry(count: Nat, fail: Bool): Pair<Nat, Pair<Nat, Pair<Nat, Nat>>> {
                val cell = Cell(0, 0)
                val issue = Stop(37)
                val result = try {
                    walk(cell, issue, count, fail)
                } catch { case caught: Stop => {
                    val marker = caught.marker
                    caught.marker = 99
                    marker
                } }
                return (result, (cell.observed, (cell.cleanups, issue.marker)))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("lateerror.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        fun call(worker: MirFunction) = worker.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Call>().single()
        val worker = mir.functions[call(checked.entry).function]
        val recursive = call(worker)
        assertSame(worker, mir.functions[recursive.function])
        val failure = assertNotNull(recursive.exceptional)
        assertIs<MirValue.BlockLocal>(failure.arguments.single())
        val cleanup = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Cleanup>().single()
        assertTrue(cleanup.stateful)
        val capture = cleanup.captures.single { it.port == failure.target }
        assertNull(assertIs<MirCleanupResume.Raise>(capture.resume).target)

        val jar = root.resolve("late-recursive-error.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(31, (4, (3, 37)))", executable.display(2, false))
            assertEquals("(37, (3, (3, 99)))", executable.display(2, true))
        }
    }

    @Test fun measuredLoopBreaksThroughNestedCleanupWithItsActualCompletedState() {
        val source = Files.createDirectories(root.resolve("loopbreak")).resolve("Entry.lym")
        source.writeText("""
            package loopbreak
            import lym.math.nat.order.*
            import lym.math.nat.compare.natPredecessor

            public class Cell(var visits: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(rounds: Nat, early: Bool, replace: Bool): Pair<Nat,Pair<Nat,Nat>> {
                val cell = Cell(0)
                var remaining: Nat = rounds
                var next = prior(remaining)
                var answer: Nat = 5
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    try {
                        try {
                            if (early) {
                                answer = 17
                                break
                            }
                        } finally {
                            cell.visits = Nat.Succ(cell.visits)
                            answer = Nat.Succ(answer)
                            if (replace) {
                                answer = 73
                                break
                            }
                        }
                    } finally {
                        answer = Nat.Succ(answer)
                    }
                    remaining = next
                    next = prior(remaining)
                }
                return (remaining, (answer, cell.visits))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("loopbreak.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val inner = worker.blocks.filter { block ->
            (block.terminator as? MirEffectTerminator.Cleanup)?.captures?.any { it.resume is MirCleanupResume.Loop } == true
        }.single { block ->
            val capture = assertIs<MirEffectTerminator.Cleanup>(block.terminator).captures
                .single { it.resume is MirCleanupResume.Loop }
            val target = assertIs<MirCleanupResume.Loop>(capture.resume).target
            worker.blocks.single { it.id == target }.terminator is MirEffectTerminator.CleanupExit
        }
        val cleanup = assertIs<MirEffectTerminator.Cleanup>(inner.terminator)
        val swapped = cleanup.captures.map { capture ->
            val resume = capture.resume as? MirCleanupResume.Loop ?: return@map capture
            capture.copy(resume = MirCleanupResume.Loop(resume.direction, resume.target, resume.stateSlots.reversed()))
        }
        val wrongBlock = MirEffectBlock(inner.id, inner.parameters, inner.instructions,
            MirEffectTerminator.Cleanup(cleanup.protected, cleanup.cleanup, swapped, cleanup.completed, cleanup.stateful))
        val wrongWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === inner) wrongBlock else it }, worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
        val candidate = MirProgram(listOf(wrongWorker) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, candidate) }
            .message.orEmpty(), "changed cleanup loop exit state projection")

        val jar = root.resolve("loop-break.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(0, (5, 0))", executable.display(0, true, true))
            assertEquals("(0, (11, 3))", executable.display(3, false, false))
            assertEquals("(3, (19, 1))", executable.display(3, true, false))
            assertEquals("(3, (74, 1))", executable.display(3, false, true))
        }
    }

    @Test fun cleanupTransfersWithoutCarriedLocalsReachTheExactLoopDestination() {
        val source = Files.createDirectories(root.resolve("statelesscleanup")).resolve("Entry.lym")
        source.writeText("""
            package statelesscleanup
            import lym.core.True

            public class Counter(var active: Bool, var checks: Nat, var cleanups: Nat)

            private fun enter(cell: Counter): Bool {
                cell.checks = Nat.Succ(cell.checks)
                return cell.active
            }

            public fun entry(restart: Bool): Pair<Nat, Nat> {
                val cell = Counter(true, 0, 0)
                check { True } by proof { @exact(True.intro) }
                while (enter(cell)) #invariant { True } #exits { True } by proof { @exact(True.intro) } {
                    try {
                        if (restart) { continue } else { break }
                    } finally {
                        cell.cleanups = Nat.Succ(cell.cleanups)
                        cell.active = false
                        check { True } by proof { @exact(True.intro) }
                    }
                }
                return (cell.checks, cell.cleanups)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("statelesscleanup.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions[mir.roots.single()]
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        val cleanup = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Cleanup>().single()
        assertEquals(false, cleanup.stateful)
        assertEquals(emptyList(), loop.enter.arguments)
        val captures = cleanup.captures.associate { capture ->
            val resume = assertIs<MirCleanupResume.Loop>(capture.resume)
            assertEquals(emptyList(), resume.stateSlots)
            assertEquals(emptyList(), worker.blocks.single { it.id == capture.port }.parameters)
            resume.direction to capture.port
        }
        val back = captures.getValue(CleanupLoopTransfer.BACK)
        val exit = captures.getValue(CleanupLoopTransfer.EXIT)
        val swapped = mapOf(back to exit, exit to back)
        val changedBlocks = worker.blocks.map { block ->
            val jump = block.terminator as? MirEffectTerminator.Jump
            val destination = jump?.let { swapped[it.target] }
            if (destination == null) block else MirEffectBlock(block.id, block.parameters, block.instructions,
                MirEffectTerminator.Jump(destination, checkNotNull(jump).arguments))
        }
        val changed = MirFunction(worker.name, worker.parameterTypes, worker.returnType, changedBlocks, worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType)
        val candidate = MirProgram(listOf(changed) + mir.functions.drop(1), mir.layouts)
        val rejected = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, candidate) }
        assertContains(rejected.message.orEmpty(), "loop back edge target")

        val jar = root.resolve("stateless-cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(1, 1)", executable.display(false))
            assertEquals("(2, 1)", executable.display(true))
        }
    }

    @Test fun continueInCleanupOverridesABreakOrReturnAndRequiresDecrease() {
        val source = Files.createDirectories(root.resolve("cleanupcontinue")).resolve("Entry.lym")
        val program = """
            package cleanupcontinue
            import lym.math.nat.order.*
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.plus

            public class Cell(var visits: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(rounds: Nat, pendingBreak: Bool, restart: Bool): Pair<Nat,Nat> {
                val cell = Cell(0)
                var remaining: Nat = rounds
                var next = prior(remaining)
                var mirror = remaining
                while (natLe(Nat.Succ(next), remaining)) #invariant { mirror == remaining } #decreases { remaining }
                    #exits { natLe(mirror, plus(mirror, rounds)) } by proof { @exact(natLePlusPrefix(mirror)(rounds)) } {
                    check { mirror == remaining }
                    val lower = next
                    val original = remaining
                    try {
                        if (pendingBreak) { break } else { return (73, 99) }
                    } finally {
                        cell.visits = Nat.Succ(cell.visits)
                        remaining = lower
                        mirror = remaining
                        next = prior(remaining)
                        check { natLe(mirror, plus(mirror, rounds)) } by proof { @exact(natLePlusPrefix(mirror)(rounds)) }
                        if (restart) { continue }
                    }
                }
                check { natLe(mirror, plus(mirror, rounds)) }
                return (mirror, cell.visits)
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("cleanupcontinue.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val loop = checked.entry.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        assertEquals(3, loop.enter.arguments.size)
        val jar = root.resolve("cleanup-continue.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(0, 0)", executable.display(0, true, true))
            assertEquals("(0, 3)", executable.display(3, true, true))
            assertEquals("(0, 3)", executable.display(3, false, true))
            assertEquals("(2, 1)", executable.display(3, true, false))
            assertEquals("(73, 99)", executable.display(3, false, false))
        }

        source.writeText(program.replace("remaining = lower", "remaining = original"))
        val unchanged = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(unchanged.message.orEmpty(), "loop back edge needs evidence that its actual state decreases")
    }

    @Test fun deferredContinueThroughNestedCleanupUsesTheCompletedState() {
        val source = Files.createDirectories(root.resolve("deferredcontinue")).resolve("Entry.lym")
        val program = """
            package deferredcontinue
            import lym.math.nat.order.*
            import lym.math.nat.compare.natPredecessor

            public class Cell(var visits: Nat, var observed: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(rounds: Nat, stop: Bool): Pair<Nat,Pair<Nat,Pair<Nat,Nat>>> {
                val cell = Cell(0, 0)
                var remaining: Nat = rounds
                var next = prior(remaining)
                var carry: Nat = 7
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val lower = next
                    val original = remaining
                    try {
                        try {
                            continue
                        } finally {
                            cell.visits = Nat.Succ(cell.visits)
                            carry = Nat.Succ(carry)
                        }
                    } finally {
                        cell.observed = cell.visits
                        carry = Nat.Succ(carry)
                        if (stop) { break }
                        remaining = lower
                        next = prior(remaining)
                    }
                }
                return (remaining, (carry, (cell.visits, cell.observed)))
            }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("deferredcontinue.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        val owner = worker.blocks.single { block ->
            val cleanup = block.terminator as? MirEffectTerminator.Cleanup
            cleanup?.captures?.any { (it.resume as? MirCleanupResume.Loop)?.target == loop.enter.target } == true
        }
        val cleanup = assertIs<MirEffectTerminator.Cleanup>(owner.terminator)
        val captures = cleanup.captures.map { capture ->
            val resume = capture.resume as? MirCleanupResume.Loop ?: return@map capture
            assertEquals(3, resume.stateSlots.size)
            capture.copy(resume = MirCleanupResume.Loop(resume.direction, resume.target, resume.stateSlots.reversed()))
        }
        val wrongBlock = MirEffectBlock(owner.id, owner.parameters, owner.instructions,
            MirEffectTerminator.Cleanup(cleanup.protected, cleanup.cleanup, captures, cleanup.completed, cleanup.stateful))
        val wrongWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === owner) wrongBlock else it }, worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
        val candidate = MirProgram(listOf(wrongWorker) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, candidate) }
            .message.orEmpty(), "changed cleanup loop back state projection")
        val jar = root.resolve("deferred-continue.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(0, (7, (0, 0)))", executable.display(0, false))
            assertEquals("(0, (13, (3, 3)))", executable.display(3, false))
            assertEquals("(3, (9, (1, 1)))", executable.display(3, true))
        }

        source.writeText(program.replace("remaining = lower", "remaining = original"))
        val unchanged = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(unchanged.message.orEmpty(), "decrease proof for the completed locals")
    }

    @Test fun measuredLoopReturnsThroughCleanupAndKeepsItsNormalBackEdge() {
        val source = root.resolve("loopcleanup/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package loopcleanup
            import lym.math.nat.order.*
            import lym.math.nat.compare.natPredecessor

            public class Cell(var state: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun run(cell: Cell, rounds: Nat, early: Bool, replace: Bool): Nat {
                try {
                    var remaining: Nat = rounds
                    var next: Nat = prior(remaining)
                    while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                        try {
                            if (early) { return cell.state }
                        } finally {
                            cell.state = Nat.Succ(cell.state)
                            if (replace) { return 73 }
                        }
                        remaining = next
                        next = prior(remaining)
                    }
                    remaining
                } finally {
                    cell.state = Nat.Succ(cell.state)
                }
            }

            public fun entry(rounds: Nat, early: Bool, replace: Bool): Pair<Nat,Nat> {
                val cell = Cell(9)
                val saved = run(cell, rounds, early, replace)
                return (saved, cell.state)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("loopcleanup.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("loop-cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(0, 10)", executable.display(0, true, true))
            assertEquals("(0, 13)", executable.display(3, false, false))
            assertEquals("(9, 11)", executable.display(3, true, false))
            assertEquals("(73, 11)", executable.display(3, false, true))
            assertEquals("(73, 11)", executable.display(3, true, true))
        }
    }

    @Test fun terminalCleanupKeepsStrictEvaluationAndLeavesHostErrorsOutsideTheLanguageHandler() {
        val source = Files.createDirectories(root.resolve("strictcleanup")).resolve("Entry.lym")
        source.writeText("""
            package strictcleanup

            public class Stop(var marker: Nat): RuntimeException("stop")

            public fun literal(): Nat = try {
                try { 37 } finally { throw Stop(73) }
            } catch { case caught: Stop => caught.marker }

            public fun entry(input: Nat): Nat = try {
                try {
                    val size: Size = Size(input)
                    true
                } finally {
                    val size: Size = Size(2147483650)
                    throw Stop(73)
                }
            } catch { case caught: Stop => caught.marker }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("strictcleanup.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("strict-cleanup.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for ((input, failure) in listOf(17L to 2147483650L, 2147483648L to 2147483648L)) {
                assertContains(assertFailsWith<LymExecutionError> {
                    executable.call(input)
                }.message.orEmpty(), "Size $failure exceeds native capacity")
            }
        }
    }

    @Test fun appliesTheExactCapturedFunctionAfterEvaluatingItsEffectfulArgument() {
        val source = Files.createDirectories(root.resolve("effectclosures")).resolve("Entry.lym")
        source.writeText("""
            package effectclosures
            public class Cell(var state: Bool)

            private fun make(saved: Nat): Bool -> Nat #total = { flag: Bool -> if (flag) saved else 0 }
            private fun put(cell: Cell, flag: Bool): Bool #nothrow {
                cell.state = flag
                return cell.state
            }
            public fun entry(flag: Bool): Pair<Nat, Nat> #nothrow {
                val cell = Cell(false)
                val first = make(11)
                val second = make(17)
                val observed = first(put(cell, flag))
                val state = cell.state
                return (observed, second(state))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("effectclosures.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val mirBlock = worker.blocks.single()
        val (firstApply, secondApply) = mirBlock.instructions.filterIsInstance<MirEffectInstruction.Bind>()
            .filter { it.value is MirValue.Invoke }
        val application = assertIs<MirValue.Invoke>(firstApply.value)
        val replacement = assertIs<MirValue.Invoke>(secondApply.value)
        assertEquals(application.type, replacement.type)
        val differentFunction = MirValue.Invoke(application.type, application.steps, replacement.function, application.arguments)
        val wrongMirInstructions = mirBlock.instructions.map {
            if (it === firstApply) firstApply.copy(value = differentFunction) else it
        }
        val wrongMirBlock = MirEffectBlock(mirBlock.id, mirBlock.parameters, wrongMirInstructions, mirBlock.terminator)
        val wrongWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType, listOf(wrongMirBlock), worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType)
        val wrongMir = MirProgram(listOf(wrongWorker) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrongMir) }
            .message.orEmpty(), "changed callable operand")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        val jvmBlock = emitted.blocks.single()
        val (firstInvoke, secondInvoke) = jvmBlock.instructions.filterIsInstance<JvmEffectInstruction.Bind>()
            .filter { it.value is JvmValue.Invoke }
        val invocation = assertIs<JvmValue.Invoke>(firstInvoke.value)
        val alternate = assertIs<JvmValue.Invoke>(secondInvoke.value)
        val wrongJvmInstructions = jvmBlock.instructions.map {
            if (it === firstInvoke) firstInvoke.copy(value = JvmValue.Invoke(invocation.type, invocation.steps,
                alternate.function, invocation.arguments)) else it
        }
        val wrongJvmBlock = JvmEffectBlock(jvmBlock.id, jvmBlock.parameters, wrongJvmInstructions, jvmBlock.terminator)
        val wrongEmitted = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            listOf(wrongJvmBlock), emitted.exceptionLayout)
        val wrongTarget = target.withBodies(listOf(wrongEmitted) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, wrongTarget, config) }
            .message.orEmpty(), "changes the operand of value binding")

        val jar = root.resolve("effect-closures.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(11, 17)", executable.display(true))
            assertEquals("(0, 0)", executable.display(false))
        }
    }

    @Test fun discardingUnitRunsTheCallableAndRetainsItsCapacityCheck() {
        val source = Files.createDirectories(root.resolve("unitclosures")).resolve("Entry.lym")
        source.writeText("""
            package unitclosures
            import lym.core.*
            public class Cell(var state: Nat)

            private fun checkSize(value: Nat): Unit #total {
                val checked: Size = Size(value)
                return Unit.unit
            }
            private fun make(): Nat -> Unit #total = { value: Nat -> checkSize(value) }
            private fun put(cell: Cell, value: Nat): Nat #nothrow {
                cell.state = value
                return cell.state
            }
            public fun entry(value: Nat): Nat #nothrow {
                val cell = Cell(9)
                val action = make()
                action(put(cell, value));
                return cell.state
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("unitclosures.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val mirInstructions = worker.blocks.single().instructions
        val application = mirInstructions.filterIsInstance<MirEffectInstruction.Evaluate>().single()
        val put = assertIs<MirEffectInstruction.Call>(mirInstructions[mirInstructions.indexOf(application) - 1])
        assertEquals(FixtureFunctions(source)["unitclosures.put"], mir.functions[put.function].name)
        assertEquals(listOf(MirValue.BlockLocal(assertNotNull(put.target).slot)), assertIs<MirValue.Invoke>(application.value).arguments)

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        val block = emitted.blocks.single()
        val evaluate = block.instructions.filterIsInstance<JvmEffectInstruction.Evaluate>().single()
        assertEquals(JvmValueType.Unit, assertIs<JvmValue.Invoke>(evaluate.value).type.result)
        val wrongInstructions = block.instructions.map {
            if (it === evaluate) JvmEffectInstruction.Bind(100, evaluate.value) else it
        }
        val wrong = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            listOf(JvmEffectBlock(block.id, block.parameters, wrongInstructions, block.terminator)), emitted.exceptionLayout)
        val candidate = target.withBodies(listOf(wrong) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, candidate, config)
        }.message.orEmpty(), "drops or binds a Unit evaluation")

        val jar = root.resolve("unit-closures.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("23", executable.display(23))
            assertFailsWith<LymExecutionError> { executable.display(2147483648L) }
        }
    }

    @Test fun aLocalBoundMethodAliasKeepsItsOriginalReceiver() {
        val source = Files.createDirectories(root.resolve("boundmethods")).resolve("Entry.lym")
        source.writeText("""
            package boundmethods
            public class Cell(var state: Nat) {
                public fun put(value: Nat): Unit { this.state = value }
            }
            public fun entry(value: Nat): Pair<Nat, Nat> {
                val left = Cell(9)
                val right = Cell(5)
                val first = left.put
                val second = right.put
                val alias = first
                alias(value);
                second(17);
                return (left.state, right.state)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("boundmethods.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val mirBlock = worker.blocks.single()
        val (left, right) = mirBlock.instructions.filterIsInstance<MirEffectInstruction.BindMethod>()
        assertEquals(left.function, right.function)
        val (first, second) = mirBlock.instructions.filterIsInstance<MirEffectInstruction.InvokeBound>()
        assertEquals(MirValue.BlockLocal(left.target.slot), first.handle)
        assertEquals(MirValue.BlockLocal(right.target.slot), second.handle)
        assertNull(first.target)
        fun rejectMir(original: MirEffectInstruction, replacement: MirEffectInstruction, message: String) {
            val instructions = mirBlock.instructions.map { if (it === original) replacement else it }
            val block = MirEffectBlock(mirBlock.id, mirBlock.parameters, instructions, mirBlock.terminator)
            val changed = MirFunction(worker.name, worker.parameterTypes, worker.returnType, listOf(block), worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
            val candidate = MirProgram(listOf(changed) + mir.functions.drop(1), mir.layouts)
            assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, candidate) }
                .message.orEmpty(), message)
        }
        rejectMir(left, left.copy(receiver = right.receiver), "changed captured receiver")
        rejectMir(first, MirEffectInstruction.InvokeBound(first.target, first.type, second.handle,
            first.arguments, first.exceptional, first.publicException), "changed bound method handle")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        val block = emitted.blocks.single()
        val boundMethod = target.localAt(left.function).method
        val (firstCall, secondCall) = block.instructions.filterIsInstance<JvmEffectInstruction.Call>()
            .filter { it.method == boundMethod }
        assertEquals(JvmValue.Local(left.target.slot), firstCall.arguments.first())
        assertEquals(JvmValue.Local(right.target.slot), secondCall.arguments.first())
        val replacement = JvmEffectInstruction.Call(firstCall.target, firstCall.method,
            listOf(secondCall.arguments.first()) + firstCall.arguments.drop(1), firstCall.exceptional)
        val instructions = block.instructions.map { if (it === firstCall) replacement else it }
        val changed = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            listOf(JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)), emitted.exceptionLayout)
        val candidate = target.withBodies(listOf(changed) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, candidate, config)
        }.message.orEmpty(), "changes the bound handle")

        val jar = root.resolve("bound-methods.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable -> assertEquals("(73, 17)", executable.display(73)) }
    }

    @Test fun aLinkedBoundMethodPreservesItsExceptionAndEarlierWrite() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("boundprovider")).resolve("Cell.lym")
        provider.writeText("""
            package boundprovider
            private class Failure(var amount: Nat): RuntimeException("interrupted")
            public class Cell(var state: Nat) {
                public fun replace(first: Nat, second: Nat, fail: Bool): Nat {
                    this.state = first
                    if (fail) { throw Failure(first) }
                    this.state = second
                    return this.state
                }
            }
        """.trimIndent())
        val symbol = "boundprovider.Cell.replace"
        val providerJar = root.resolve("bound-provider.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf(symbol))
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val clientFile = Files.createDirectories(clientRoot.resolve("boundclient")).resolve("Entry.lym")
        clientFile.writeText("""
            package boundclient
            import boundprovider.*
            public fun entry(fail: Bool): Pair<Nat, Pair<Nat, Nat>> #nothrow {
                val left = Cell(9)
                val right = Cell(5)
                val first = left.replace
                val second = right.replace
                val alias = first
                return try {
                    second(17, 19, false);
                    var reached: Nat = 17
                    val result = try {
                        reached = 23
                        alias(73, 37, fail)
                    } finally {
                        right.state = reached
                    };
                    (result, (left.state, right.state))
                } catch { case caught: RuntimeException => (left.state, (left.state, right.state)) }
            }
        """.trimIndent())
        val client = CompilationSession(listOf(input)).use { it.check(listOf(clientFile), listOf(clientRoot)) }
        val entry = assertNotNull(client.effectExecutionEntry("boundclient.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val mirWorker = mir.functions[mir.roots.single()]
        val capturedCall = mirWorker.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.InvokeBound>()
            .single { it.exceptional?.arguments.orEmpty().isNotEmpty() }
        val (first, second, fail) = capturedCall.arguments
        val wrongCall = MirEffectInstruction.InvokeBound(capturedCall.target, capturedCall.type, capturedCall.handle,
            listOf(second, first, fail), capturedCall.exceptional, capturedCall.publicException)
        val changedBlocks = mirWorker.blocks.map { block ->
            if (capturedCall !in block.instructions) block else MirEffectBlock(block.id, block.parameters,
                block.instructions.map { if (it === capturedCall) wrongCall else it }, block.terminator)
        }
        val changedMir = MirFunction(mirWorker.name, mirWorker.parameterTypes, mirWorker.returnType, changedBlocks, mirWorker.exceptionType, mayEscape = mirWorker.mayEscape,
            publicExceptionType = mirWorker.publicExceptionType)
        val wrongMir = MirProgram(listOf(changedMir) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrongMir) }
            .message.orEmpty(), "changed bound call argument 1")

        val application = generateJvmFixture(checked, listOf(published), client.libraryOrigins)
        val target = application.checked.target
        val exported = target.effectExternals.getValue(symbol)
        assertNotNull(exported.exceptionLayout)
        val worker = target.entry
        val operations = worker.blocks.flatMap { it.instructions }
        val captures = mirWorker.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.BindMethod>()
        val bindings = operations.filterIsInstance<JvmEffectInstruction.Bind>().associateBy { it.target }
        for (binding in captures) assertEquals(JvmValue.Local(binding.receiver.slot), bindings.getValue(binding.target.slot).value)
        val handle = worker.blocks.map { it.terminator }.filterIsInstance<JvmEffectTerminator.Handle>().single()
        val cleanup = worker.blocks.map { it.terminator }.filterIsInstance<JvmEffectTerminator.Cleanup>().single()
        val capture = cleanup.captures.single { it.resume is JvmCleanupResume.Raise }
        val calls = operations.filterIsInstance<JvmEffectInstruction.Call>().filter { it.method == exported.method }
        assertEquals(listOf(handle.handler, capture.port), calls.map { it.exceptional?.target })
        assertEquals(listOf(0, 1), calls.map { it.exceptional?.arguments.orEmpty().size })
        assertEquals(listOf(4, 4), calls.map { it.arguments.size })

        val changed = calls.last()
        val protected = worker.blocks.single { it.instructions.any { instruction -> instruction === changed } }
        val wrong = JvmEffectInstruction.Call(changed.target, changed.method, changed.arguments)
        val wrongInstructions = protected.instructions.map { if (it === changed) wrong else it }
        val wrongBlock = JvmEffectBlock(protected.id, protected.parameters, wrongInstructions, protected.terminator)
        val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === protected) wrongBlock else it }, worker.exceptionLayout)
        val candidate = target.withBodies(listOf(wrongWorker) + target.functions.drop(1))
        val config = defaultJvmTarget(worker.method)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, candidate, config, target.effectExternals)
        }.message.orEmpty(), "changes the exceptional edge of bound effect call")

        val executable = root.resolve("bound-client.jar")
        application.compile().writeJar(executable)
        withJvmFixture(executable) {
            assertEquals("(37, (37, 23))", it.display(false))
            assertEquals("(73, (73, 23))", it.display(true))
        }
    }

    @Test fun aPureWorkerReturnsNormallyOrRaisesTheOriginalObject() {
        val source = root.resolve("purefailure/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package purefailure
            public class Signal(var marker: Nat): RuntimeException("interrupted")

            public fun entry(fail: Bool, value: Nat): Pair<Nat, Pair<Nat, Nat>> {
                val original = Signal(19)
                val other = Signal(37)
                val observed = try {
                    maybe(original, fail, value)
                } catch { case caught: Signal => {
                    val marker = caught.marker
                    caught.marker = 99
                    marker
                } }
                return (observed, (original.marker, other.marker))
            }

            public fun maybe(issue: Signal, fail: Bool, value: Nat): Nat #pure {
                if (fail) { throw issue }
                return value
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val worker = assertIs<CheckedExecutable.Effect>(compilation.executable("purefailure.maybe"))
        assertTrue(worker.entry.sir.pure)
        assertTrue(worker.entry.mayEscape)
        val entry = assertNotNull(compilation.effectExecutionEntry("purefailure.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("pure-failure.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(73, (19, 37))", executable.display(false, 73))
            assertEquals("(19, (99, 37))", executable.display(true, 73))
        }
    }

    @Test fun aPublishedRecursiveWorkerKeepsItsOwnCallAndSharesTheClientsObject() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("steps")).resolve("Walk.lym")
        provider.writeText("""
            package steps
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor

            public class Cell(var visits: Nat, var unwinds: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)
            private fun current(cell: Cell, remaining: Nat, early: Bool): Nat = cell.visits

            public fun walk(cell: Cell, remaining: Nat, early: Bool): Nat {
                if (natEqual(remaining, 0)) {
                    val result = current(cell, remaining, early)
                    return result
                }
                cell.visits = Nat.Succ(cell.visits)
                val visits = cell.visits
                if (early && natEqual(visits, 9)) { return visits }
                val result = walk(cell, prior(remaining), early)
                cell.unwinds = Nat.Succ(cell.unwinds)
                return result
            }
        """.trimIndent())
        val symbol = FixtureFunctions(provider)["steps.walk"]
        val providerJar = root.resolve("steps.jar")
        val (input, published) = publishJvmFixtureLibrary(provider, providerRoot, providerJar, listOf("steps.walk")) { selected ->
            val installed = assertIs<CheckedExecutable.Effect>(selected.programs.getValue(symbol)).entry
            assertSame(installed, installed.calleeOf(installed.sir.name))
            val mir = lowerEffectLibraryToMir(installed)
            val worker = mir.functions[mir.roots.single()]
            val calls = worker.blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.Call>()
            val self = calls.single { mir.functions[it.function] === worker }
            val base = calls.single { it !== self }
            assertEquals(worker.parameterTypes, mir.functions[base.function].parameterTypes)
            assertEquals(worker.returnType, mir.functions[base.function].returnType)
            val replacement = MirEffectInstruction.Call(self.target, base.function, self.arguments, self.exceptional, self.publicException)
            val changedBlocks = worker.blocks.map { block ->
                if (self !in block.instructions) block else MirEffectBlock(block.id, block.parameters,
                    block.instructions.map { if (it === self) replacement else it }, block.terminator)
            }
            val changed = MirFunction(worker.name, worker.parameterTypes, worker.returnType, changedBlocks, worker.exceptionType,
                mayEscape = worker.mayEscape, publicExceptionType = worker.publicExceptionType)
            val wrongMir = MirProgram(listOf(changed) + mir.functions.drop(1), mir.layouts)
            assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyLibraryErasure(installed, wrongMir) }
                .message.orEmpty(), "changed direct call target")
        }
        Files.delete(provider)
        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("client")).resolve("Entry.lym")
        client.writeText("""
            package client
            import steps.Cell
            import steps.walk

            public fun entry(remaining: Nat, early: Bool): Pair<Nat, Pair<Nat, Nat>> {
                val cell = Cell(7, 0)
                val result = try { walk(cell, remaining, early) } catch {
                    case caught: RuntimeException => 99
                }
                return (result, (cell.visits, cell.unwinds))
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("client.entry"))
        val applicationMir = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = generateJvmFixture(applicationMir, listOf(published), compilation.libraryOrigins)
        assertEquals(setOf(symbol), application.checked.target.effectExternals.keys)
        assertEquals(listOf(compilation.declarationName("client.entry").value), application.checked.target.functions.map { it.sourceName })
        val executable = root.resolve("client.jar")
        application.compile().writeJar(executable)
        withJvmFixture(executable) {
            assertEquals("(7, (7, 0))", it.display(0, false))
            assertEquals("(11, (11, 4))", it.display(4, false))
            assertEquals("(9, (9, 1))", it.display(4, true))
        }
    }

    @Test fun loopEdgesKeepTheExactOrderedStateInBothTranslations() {
        val fixture = Path.of("../../tests/fixtures/program-contracts/measured-linked-loop").toAbsolutePath().normalize()
        val providerRoot = root.resolve("provider")
        val providerSource = Files.copy(fixture.resolve("provider/model/Model.lym"),
            Files.createDirectories(providerRoot.resolve("model")).resolve("Model.lym"))
        val clientRoot = fixture.resolve("client")
        val source = clientRoot.resolve("client/Main.lym")
        val compilation = CompilationSession().use {
            it.check(listOf(source, providerSource), listOf(clientRoot, providerRoot))
        }
        val pureEntry = compilation.program("model.prior").prepare()
        val pureMir = CheckedMir.verifyErasure(pureEntry, lowerToMir(pureEntry))
        val standaloneMir = pureMir.program.functions.first()
        assertEquals(MirCallConvention.ORDINARY, standaloneMir.convention)
        assertNotNull(standaloneMir.returnExpression)
        val standalone = root.resolve("prior-application.jar")
        val standaloneApplication = generateJvmFixture(pureMir)
        val standalonePrior = standaloneApplication.checked.target.entry
        val priorName = compilation.declarationName("model.prior").value
        assertEquals(priorName, standalonePrior.sourceName)
        assertIs<JvmEffectTerminator.Return>(standalonePrior.blocks.single().terminator)
        assertNotNull(standalonePrior.returnExpression)
        standaloneApplication.compile().writeJar(standalone)
        withJvmFixture(standalone) { executable -> assertEquals("3", executable.display(4)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("client.main"))
        val mir = lowerEffectToMir(entry)
        val mixedMir = mir.functions.filter { it.name == priorName }
        assertEquals(2, mixedMir.size)
        for (body in mixedMir) {
            assertEquals(MirCallConvention.ORDINARY, body.convention)
            assertEquals(standaloneMir.ordinaryParameterTypes, body.ordinaryParameterTypes)
            assertNotNull(body.returnExpression)
        }
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        val back = worker.blocks.single { (it.terminator as? MirEffectTerminator.Jump)?.target == loop.enter.target }
        val jump = assertIs<MirEffectTerminator.Jump>(back.terminator)
        assertEquals(2, jump.arguments.size)
        assertNotEquals(jump.arguments[0], jump.arguments[1])
        val reversed = MirEffectTerminator.Jump(jump.target, jump.arguments.reversed())
        val wrongBlocks = worker.blocks.map { if (it === back) MirEffectBlock(it.id, it.parameters, it.instructions, reversed) else it }
        val wrong = MirFunction(worker.name, worker.parameterTypes, worker.returnType, wrongBlocks, worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType)
        val wrongMir = MirProgram(listOf(wrong) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrongMir) }
            .message.orEmpty(), "changed loop back edge operands")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val encoding = lowerJvmCommandResult(worker.returnType, config)
        val target = lowerJvmEffect(checked, config)
        val verified = CheckedJvmEffect.verify(checked, target, config)
        val mixedPrior = verified.target.functions.filter { it.sourceName == standalonePrior.sourceName }
        assertEquals(2, mixedPrior.size)
        for (body in mixedPrior) {
            assertIs<JvmEffectTerminator.Return>(body.blocks.single().terminator)
            assertNotNull(body.returnExpression)
            assertEquals(standalonePrior.parameters, body.parameters)
            assertEquals(standalonePrior.result, body.result)
        }
        val moved = target.slots.toMutableMap()
        val originalSlot = moved.keys.max()
        moved[originalSlot + 1] = moved.remove(originalSlot)!!
        val reindexed = JvmProgram(target.roots, moved, target.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, reindexed, config) }
            .message.orEmpty(), "changes the executable function slots")
        checkJvmResultEncoding(verified, encoding)
        val kotlin = renderKotlin(verified, JvmValueAbi.forSignatures(emptyList()), exportRoots = false)
        assertContains(kotlin, "loop${jump.target}@ while (true)")
        assertContains(kotlin, "continue@loop${jump.target}")
        assertContains(kotlin, "break@loop${jump.target}")

        val emitted = target.entry
        val changedBlocks = emitted.blocks.map { block ->
            if (block.id != back.id) block else {
                val transfer = assertIs<JvmEffectTerminator.Jump>(block.terminator)
                val changed = JvmEffectTerminator.Jump(transfer.target, transfer.arguments.reversed())
                JvmEffectBlock(block.id, block.parameters, block.instructions, changed)
            }
        }
        val changed = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result,
            changedBlocks, emitted.exceptionLayout)
        val candidate = target.withBodies(listOf(changed) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, candidate, config) }
            .message.orEmpty(), "JVM lowering changes an operand of jump in block ${back.id}")

        val (input, published) = publishJvmFixtureLibrary(providerSource, providerRoot, root.resolve("model.jar"),
            listOf("model.child", "model.prior"))
        Files.delete(providerSource)
        val client = CompilationSession(listOf(input)).use { it.check(listOf(source), listOf(clientRoot)) }
        val clientEntry = assertNotNull(client.effectExecutionEntry("client.main"))
        val linkedMir = CheckedEffectMir.verifyErasure(clientEntry, lowerEffectToMir(clientEntry))
        fun linked(
            origins: Map<String, String> = client.libraryOrigins,
            libraries: List<JvmLibraryInput> = listOf(published),
        ) = generateJvmFixture(linkedMir, libraries, origins)
        assertContains(assertFailsWith<KotlinBackendException> { linked(client.libraryOrigins - priorName) }
            .message.orEmpty(), "no installed logic library provides '$priorName'")
        assertContains(assertFailsWith<KotlinBackendException> { linked(client.libraryOrigins + (priorName to "0".repeat(64))) }
            .message.orEmpty(), "public interface or ABI differs for '$priorName'")
        assertContains(assertFailsWith<KotlinBackendException> { linked(libraries = listOf(published, published)) }
            .message.orEmpty(), "multiple JVM libraries provide")

        val prior = LibrarySnapshot.read(published).exports.getValue(priorName)
        val pureOwner = prior.getValue("owner").split('.').joinToString(".") { "`$it`" }
        val application = linked()
        val generated = root.resolve("loop-sources")
        application.writeSources(generated)
        assertContains(generated.resolve("LymEntry.kt").readText(), "$pureOwner.`${prior.getValue("method")}`(")
        assertContains(generated.resolve("lym-jvm.properties").readText(), "$JVM_LINKED_LIBRARY_COUNT=1\n")
        val jar = root.resolve("loop.jar")
        application.compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(0, (9, 5))", executable.display(0, false, false))
            assertEquals("(0, (1, 5))", executable.display(4, false, false))
            assertEquals("(3, (4, 5))", executable.display(4, true, false))
            assertEquals("(4, (4, 5))", executable.display(4, false, true))
        }
    }

    @Test fun anUnmeasuredLoopRunsWithTheExactOrderedStateAndCanReturnEarly() {
        val source = root.resolve("partialloop/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package partialloop
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(limit: Nat, early: Bool): Pair<Nat, Nat> {
                var remaining = limit
                var visits: Nat = 17
                while (natLe(1, remaining)) {
                    remaining = prior(remaining)
                    visits = Nat.Succ(visits)
                    if (early) { return (remaining, visits) }
                }
                return (remaining, visits)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("partialloop.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions[mir.roots.single()]
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        val back = worker.blocks.single { (it.terminator as? MirEffectTerminator.Jump)?.target == loop.enter.target }
        val jump = assertIs<MirEffectTerminator.Jump>(back.terminator)
        assertEquals(2, jump.arguments.size)
        assertNotEquals(jump.arguments[0], jump.arguments[1])
        val wrongBlocks = worker.blocks.map {
            if (it !== back) it else MirEffectBlock(it.id, it.parameters, it.instructions,
                MirEffectTerminator.Jump(jump.target, jump.arguments.reversed()))
        }
        val changed = MirFunction(worker.name, worker.parameterTypes, worker.returnType, wrongBlocks, worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType)
        val wrongMir = MirProgram(listOf(changed) + mir.functions.drop(1), mir.layouts)
        val rejected = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrongMir) }
        assertContains(rejected.message.orEmpty(), "changed loop back edge operands")

        val jar = root.resolve("partial-loop.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(0, 17)", executable.display(0, false))
            assertEquals("(0, 21)", executable.display(4, false))
            assertEquals("(3, 18)", executable.display(4, true))
        }
    }

    @Test fun relationalRecursionCatchesTheSameErrorAndPreservesEarlierWrites() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/exceptions/nested/Recover.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = assertNotNull(checked.effectExecutionEntry("nested.caller"))
        val mir = lowerEffectToMir(entry)
        val verified = CheckedEffectMir.verifyErasure(entry, mir)
        val jar = root.resolve("recover.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10, 23)) {
                assertEquals("($n, ((true, \"ok\"), true))", executable.display(n, false))
                assertEquals("($n, ((true, \"stopped\"), false))", executable.display(n, true))
            }
        }
    }

    @Test fun relationalRecursionRebuildsTheCursorAndWritesEveryReachedState() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/relations/nested/Route.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val walk = FixtureFunctions(source)["nested.walk"]
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = assertNotNull(checked.effectExecutionEntry("nested.caller"))
        val mir = lowerEffectToMir(entry)
        val verified = CheckedEffectMir.verifyErasure(entry, mir)
        assertEquals(3, mir.functions.single { it.name == walk }.parameterTypes.size)
        val erased = setOf("access", "measureAccessibility")
        assertTrue(mir.functions.none { it.name.substringAfterLast('.').substringBefore('$') in erased })
        val jar = root.resolve("route.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10, 23)) {
                val finalLight = n % 2 == 0
                assertEquals("($n, ($finalLight, $finalLight))", executable.display(n))
            }
        }
    }

    @Test fun relationalPeersMoveTheCursorBetweenSlotsAndShareOneMeter() {
        val fixture = Path.of("../../tests/installed-toolchain/worker-evidence/relay/nested/Relay.lym")
        val source = Files.copy(fixture, root.resolve("nested").createDirectories().resolve(fixture.fileName))
        val symbols = FixtureFunctions(source)
        val left = symbols["nested.left"]
        val right = symbols["nested.right"]
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        val entry = assertNotNull(checked.effectExecutionEntry("nested.caller"))
        val mir = lowerEffectToMir(entry)
        val verified = CheckedEffectMir.verifyErasure(entry, mir)
        val start = mir.functions.single { it.name == left }.parameterTypes
        val pass = mir.functions.single { it.name == right }.parameterTypes
        assertEquals(3, start.size)
        assertEquals(listOf(start[1], start[0], start[0]), pass)
        val erased = setOf("access", "measureAccessibility")
        assertTrue(mir.functions.none { it.name.substringAfterLast('.').substringBefore('$') in erased })
        val jar = root.resolve("relay.jar")
        generateJvmFixture(verified).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            for (n in listOf(0, 1, 2, 5, 10, 23)) {
                val finalLight = n % 2 == 0
                assertEquals("((${n / 2 + 1}, ${(n + 1) / 2}), ($finalLight, $finalLight))", executable.display(n))
            }
        }
    }

    @Test fun measuredPeersPreserveEveryReturnedIndexAndTheSharedCounter() {
        val fixture = Path.of("../../tests/fixtures/program-contracts/surface/MeasuredHeapPeers.lym")
        val source = Files.copy(fixture, root.resolve("ranked").createDirectories().resolve(fixture.fileName))
        val symbols = FixtureFunctions(source)
        val left = symbols["ranked.left"]
        val right = symbols["ranked.right"]
        val checked = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        Files.delete(source)
        fun vector(values: List<Int>): String = values.foldRight("Vec.nil") { value, tail -> "Vec.cons($value, $tail)" }
        for (start in listOf("run", "runRight")) {
            val entry = assertNotNull(checked.effectExecutionEntry("ranked.$start"))
            val mir = lowerEffectToMir(entry)
            val verified = CheckedEffectMir.verifyErasure(entry, mir)
            assertEquals(3, mir.functions.single { it.name == left }.parameterTypes.size)
            assertEquals(4, mir.functions.single { it.name == right }.parameterTypes.size)
            val jar = root.resolve("$start.jar")
            generateJvmFixture(verified).compile().writeJar(jar)
            withJvmFixture(jar) { executable ->
                for (n in listOf(0, 1, 2, 5, 9)) {
                    val fromRight = start == "runRight"
                    val expected = vector(List(n) { if (fromRight && it == 0) 29 else 17 })
                    val visits = 3 * n + if (fromRight) 1 else 2
                    val last = if (fromRight && n == 0) 29 else 17
                    assertEquals("($expected, ($visits, $last))", executable.display(n))
                }
            }
        }
    }

    @Test fun measuredPeersReturnTheSameObjectAtTheActualSmallerCalls() {
        val source = root.resolve("measuredpeers").createDirectories().resolve("Example.lym")
        source.writeText("""
            package measuredpeers
            import lym.core.*
            import lym.math.nat.order.*

            public class Cell(var visits: Nat)

            mutual {
                public fun count(c: Cell, n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => c.visits
                    case Succ(k) => {
                        check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
                        val seen = visit(k, c, c.visits)
                        Nat.Succ(seen.visits)
                    }
                }
                private fun visit(n: Nat, c: Cell, seed: Nat): Cell #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => {
                        c.visits = Nat.Succ(seed)
                        c
                    }
                    case Succ(k) => {
                        check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
                        c.visits = Nat.Succ(seed)
                        val later = count(c, k)
                        c.visits = Nat.Succ(later)
                        c
                    }
                }
            }

            public fun entry(n: Nat): Pair<Nat, Nat> {
                val c = Cell(7)
                val result = count(c, n)
                return (result, c.visits)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("measuredpeers.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val names = FixtureFunctions(source)
        val count = mir.functions.single { it.name == names["measuredpeers.count"] }
        val visit = mir.functions.single { it.name == names["measuredpeers.visit"] }
        fun call(worker: MirFunction) = worker.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Call>().single()
        val edge = call(count)
        assertSame(visit, mir.functions[edge.function])
        assertSame(count, mir.functions[call(visit).function])
        assertEquals(3, edge.arguments.size)
        assertEquals(2, call(visit).arguments.size)
        val swapped = MirEffectInstruction.Call(edge.target, edge.function, edge.arguments.reversed(),
            edge.exceptional, edge.publicException)
        val changedBlocks = count.blocks.map { block ->
            if (edge !in block.instructions) block else MirEffectBlock(block.id, block.parameters,
                block.instructions.map { if (it === edge) swapped else it }, block.terminator)
        }
        val changed = MirFunction(count.name, count.parameterTypes, count.returnType, changedBlocks, count.exceptionType,
            mayEscape = count.mayEscape, publicExceptionType = count.publicExceptionType)
        val wrong = MirProgram(mir.functions.map { if (it === count) changed else it }, mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrong) }
            .message.orEmpty(), "changed direct call argument 1")

        val jar = root.resolve("measured-peers.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(7, 7)", executable.display(0))
            assertEquals("(9, 8)", executable.display(1))
            assertEquals("(10, 9)", executable.display(2))
            assertEquals("(12, 11)", executable.display(3))
            assertEquals("(13, 12)", executable.display(4))
        }
    }

    @Test fun anUnmeasuredLoopCallsItsRecursivePeerAndResumesWithTheUpdatedLocals() {
        val source = root.resolve("jointloop/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package jointloop
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            public class Cell(var value: Nat, var visits: Nat)
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            mutual {
                fun walk(cell: Cell, count: Nat, early: Bool): Nat {
                    var remaining = count
                    var last: Nat = 7
                    while (natLe(1, remaining)) {
                        val lower = prior(remaining)
                        val result = hop(cell, lower, early)
                        if (early) {
                            last = Nat.Succ(result)
                            remaining = lower
                        } else {
                            last = result
                            remaining = lower
                        }
                        cell.value = Nat.Succ(last)
                        if (early) { break }
                    }
                    return last
                }

                fun hop(cell: Cell, remaining: Nat, early: Bool): Nat {
                    cell.visits = Nat.Succ(cell.visits)
                    if (natEqual(remaining, 0)) { return cell.value }
                    return walk(cell, remaining, early)
                }
            }

            public fun entry(count: Nat, early: Bool): Pair<Nat, Pair<Nat, Nat>> {
                val cell = Cell(9, 0)
                val result = walk(cell, count, early)
                return (result, (cell.value, cell.visits))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("jointloop.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val names = FixtureFunctions(source)
        val walk = mir.functions.single { it.name == names["jointloop.walk"] }
        val hop = mir.functions.single { it.name == names["jointloop.hop"] }
        fun call(worker: MirFunction) = worker.blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Call>().single()
        assertSame(hop, mir.functions[call(walk).function])
        assertSame(walk, mir.functions[call(hop).function])

        val blocks = walk.blocks.associateBy { it.id }
        val loop = walk.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        assertEquals(2, blocks.getValue(loop.enter.target).parameters.size)
        assertEquals(2, blocks.getValue(loop.exit).parameters.size)
        assertTrue(walk.blocks.mapNotNull { (it.terminator as? MirEffectTerminator.Branch)?.join }
            .any { blocks.getValue(it).parameters.size == 2 })

        val generated = generateJvmFixture(checked)
        val targetWalk = generated.checked.target.functions.single { it.sourceName == walk.name }
        val targetHop = generated.checked.target.functions.single { it.sourceName == hop.name }
        fun targetCall(worker: JvmFunction) = worker.blocks.flatMap { it.instructions }
            .filterIsInstance<JvmEffectInstruction.Call>().single()
        assertEquals(targetHop.method, targetCall(targetWalk).method)
        assertEquals(targetWalk.method, targetCall(targetHop).method)
        assertTrue(targetWalk.blocks.any { it.terminator is JvmEffectTerminator.Loop })

        val jar = root.resolve("joint-loop.jar")
        generated.compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(7, (9, 0))", executable.display(0, false))
            assertEquals("(12, (13, 7))", executable.display(3, false))
            assertEquals("(12, (13, 3))", executable.display(3, true))
        }
    }

    @Test fun aMeasuredLoopCarriesExactNominalReferencesAcrossNormalAndExceptionalEdges() {
        val source = root.resolve("loopreferences/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package loopreferences
            import lym.math.nat.order.*
            import lym.math.nat.compare.natPredecessor

            class Stamp<n: Nat>(var value: Nat)
            public class Stop(): RuntimeException("stop")
            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun entry(rounds: Nat, fail: Bool): Pair<Nat, Pair<Nat, Nat>> {
                val first = Stamp<0>(3)
                val second = Stamp<0>(5)
                val unrelated = Stamp<1>(17)
                val stop = Stop()
                return try {
                    var remaining = rounds
                    var next = prior(remaining)
                    var active = first
                    var spare = second
                    var intact = unrelated
                    while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                        active.value = remaining
                        var swapped = active
                        active = spare
                        spare = swapped
                        remaining = next
                        next = prior(remaining)
                        if (fail) { throw stop }
                    }
                    (active.value, (spare.value, intact.value))
                } catch { case caught: Stop => (first.value, (second.value, unrelated.value)) }
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("loopreferences.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        val loop = worker.blocks.map { it.terminator }.filterIsInstance<MirEffectTerminator.Loop>().single()
        val header = worker.blocks.single { it.id == loop.enter.target }
        val nominal = header.parameters.map { it.type }.filterIsInstance<MirEffectType.Nominal>().map { it.nominal }
        assertEquals(3, nominal.size)
        assertEquals(nominal[0], nominal[1])
        assertEquals(nominal[0].owner, nominal[2].owner)
        assertNotEquals(nominal[0], nominal[2])
        val back = worker.blocks.single { (it.terminator as? MirEffectTerminator.Jump)?.target == header.id }
        val jump = assertIs<MirEffectTerminator.Jump>(back.terminator)
        val firstReference = 2
        val secondReference = 3
        val distinctInstance = 4
        fun mirWithOperand(slot: Int): MirProgram {
            val arguments = jump.arguments.toMutableList().apply { this[firstReference] = this[slot] }
            val blocks = worker.blocks.map {
                if (it !== back) it else MirEffectBlock(it.id, it.parameters, it.instructions, MirEffectTerminator.Jump(header.id, arguments))
            }
            val changed = MirFunction(worker.name, worker.parameterTypes, worker.returnType, blocks, worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
            return MirProgram(listOf(changed) + mir.functions.drop(1), mir.layouts)
        }
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, mirWithOperand(secondReference)) }
            .message.orEmpty(), "changed loop back edge operands")
        assertContains(assertFailsWith<IllegalArgumentException> { mirWithOperand(distinctInstance) }
            .message.orEmpty(), "edge arguments do not match the block parameters")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val emitted = target.entry
        fun rejectsJvmOperand(slot: Int) {
            val blocks = emitted.blocks.map {
                if (it.id != back.id) it else {
                    val transfer = assertIs<JvmEffectTerminator.Jump>(it.terminator)
                    val args = transfer.arguments.toMutableList().apply { this[firstReference] = this[slot] }
                    JvmEffectBlock(it.id, it.parameters, it.instructions, JvmEffectTerminator.Jump(transfer.target, args))
                }
            }
            val changed = JvmFunction(emitted.sourceName, emitted.method, emitted.parameters, emitted.result, blocks, emitted.exceptionLayout)
            val wrongTarget = target.withBodies(listOf(changed) + target.functions.drop(1))
            assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, wrongTarget, config) }
                .message.orEmpty(), "changes an operand of jump in block ${back.id}")
        }
        rejectsJvmOperand(secondReference)
        rejectsJvmOperand(distinctInstance)

        val jar = root.resolve("loop-references.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(3, (5, 17))", executable.display(0, false))
            assertEquals("(5, (1, 17))", executable.display(1, false))
            assertEquals("(2, (1, 17))", executable.display(4, false))
            assertEquals("(4, (5, 17))", executable.display(4, true))
        }
    }

    @Test fun projectedArrayUpdatesReplaceOnlyTheCheckedFieldAndKeepOldSnapshots() {
        val source = root.resolve("indexedslots/Entry.lym")
        val fixtures = source.parent.resolve("Fixtures.lymx")
        source.parent.createDirectories()
        fixtures.writeText("""
            package indexedslots
            import lym.collections.array.*
            import lym.core.*

            public fun data(): Array<Nat,2> #transparent =
                tabulate<Nat>(2,{ i: Index<2> -> when (i.value.toNat) {
                    case Nat.Zero => 9
                    case Nat.Succ(_) => 17
                } })
            public fun first(): Index<2> #transparent = Index<2>(0,True.intro)
            public fun second(): Index<2> #transparent = Index<2>(1,True.intro)
        """.trimIndent())
        source.writeText("""
            package indexedslots
            import lym.collections.SizeRange
            import lym.collections.array.*
            import lym.collections.array.Array.indices as bounds
            import lym.core.*
            public class Box(var contents: Array<Nat,2>, var spare: Array<Nat,2>, var visits: Nat)

            private fun snapshot(box: Box): Array<Nat,2> #nothrow {
                box.visits = Nat.Succ(box.visits)
                return box.contents
            }

            public fun entry(value: Nat): Pair<Pair<Size,Pair<Size,Nat>>,Pair<Array<Nat,2>,Pair<Nat,Nat>>> #nothrow {
                val initial = data()
                val box = Box(initial,initial,0)
                val other = Box(initial,initial,0)
                val xs = box.contents
                val span = xs.indices
                val direct = snapshot(box).bounds
                val i = first()
                val j = second()
                box.contents = box.contents.updatedIndexed(i,value)
                return ((span.end,(direct.start,box.visits)),(xs,(box.contents.getIndexed(i),box.contents.getIndexed(j))))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source, fixtures), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("indexedslots.entry"))
        val points = effectTerminators(entry.sir.blocks).toList()
        val invokes = points.filterIsInstance<SirEffectTerminator.Invoke>()
        val snapshot = FixtureFunctions(source)["indexedslots.snapshot"]
        assertEquals(1, invokes.count { it.target.value == snapshot })
        val ranges = points.filterIsInstance<SirEffectTerminator.Evaluate>().mapNotNull { it.value as? SirValue.Call }
            .filter { it.name.value.startsWith("lym.collections.array.Array.indices\$overload") }
        assertEquals(2, ranges.size)
        ranges.forEach { assertIs<SirValue.Local>(it.arguments.single()) }
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val mirReads = mir.functions.first().blocks.flatMap { it.instructions }.filterIsInstance<MirEffectInstruction.ReadArrayField>()
        val mirBlocks = mir.functions.first().blocks.map { block ->
            val instructions = block.instructions.map { instruction ->
                if (instruction is MirEffectInstruction.UpdateArrayField) {
                    instruction.copy(index = mirReads.last().index)
                } else instruction
            }
            MirEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val worker = mir.functions.first()
        val changedWorker = MirFunction(worker.name, worker.parameterTypes, worker.returnType, mirBlocks, worker.exceptionType, mayEscape = worker.mayEscape,
            publicExceptionType = worker.publicExceptionType)
        val changedMir = MirProgram(listOf(changedWorker) + mir.functions.drop(1), mir.layouts)
        val wrongSourceIndex = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, changedMir) }
        assertContains(wrongSourceIndex.message.orEmpty(), "changed array field index")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val body = target.entry
        val operations = body.blocks.flatMap { it.instructions }
        val write = operations.filterIsInstance<JvmEffectInstruction.UpdateArrayField>().single()
        val read = operations.filterIsInstance<JvmEffectInstruction.ReadArrayField>().last()
        val other = operations.filterIsInstance<JvmEffectInstruction.Allocate>().last()
        assertIs<JvmValue.Local>(write.index)
        assertNotEquals(write.index, read.index)
        CheckedJvmEffect.verify(checked, target, config)

        fun rejects(replacement: JvmEffectInstruction, message: String) {
            val blocks = body.blocks.map { block ->
                val instructions = block.instructions.map { if (it === write) replacement else it }
                JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)
            }
            val changed = JvmFunction(body.sourceName, body.method, body.parameters, body.result, blocks, body.exceptionLayout)
            val candidate = target.withBodies(listOf(changed) + target.functions.drop(1))
            val failure = assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, candidate, config) }
            assertContains(failure.message.orEmpty(), message)
        }

        rejects(write.copy(index = read.index), "changes the index of array slot update")
        rejects(write.copy(receiver = JvmValue.Local(other.target)), "changes the receiver")
        rejects(write.copy(field = write.field.copy(field = 1)), "changes the field")
        rejects(write.copy(replacement = JvmValue.Natural(BigInteger.ONE)), "changes the replacement of array slot update")
        rejects(JvmEffectInstruction.Write(write.field, write.receiver, write.replacement), "changes the persistent array slot update")

        val jar = root.resolve("indexed.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("((2, (0, 1)), (Array(9, 17), (37, 17)))", it.display(37)) }
    }

    @Test fun effectWorkersExecuteTheExactPureSpecializationsInOrder() {
        val source = root.resolve("mixed/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package mixed
            import lym.core.*
            public class Cell(var value: Nat)

            private fun keep<A: Type>(value: A): A #total = value
            private fun forward(value: Nat): Nat #total = value
            private fun replace(value: Nat): Nat #total = forward(17)
            private fun checkedSize(value: Nat): Unit #total {
                val size: Size = Size(value)
                return Unit.unit
            }

            private fun store(cell: Cell, value: Nat): Unit #nothrow {
                val copy = keep(value)
                cell.value = copy
            }

            public fun entry(value: Nat): Pair<Nat, Nat> {
                val cell = Cell(9)
                val copied = keep(value)
                store(cell,copied)
                checkedSize(value);
                val result = (cell.value, replace(value))
                return result
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("mixed.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val roots = assertNotNull(checked.pureBodies).roots
        val names = FixtureFunctions(source)
        assertEquals(setOf(names["mixed.keep"], names["mixed.replace"], names["mixed.checkedSize"]),
            roots.mapTo(mutableSetOf()) { mir.functions[it].name })
        fun indexOf(name: String): Int = mir.functions.indexOfFirst { it.name == names["mixed.$name"] }
        val keep = indexOf("keep")
        val store = indexOf("store")
        val replace = indexOf("replace")
        val instructions = mir.functions.filter { it.convention == MirCallConvention.EFFECTFUL }.flatMap { function ->
            function.blocks.flatMap { it.instructions }
        }
        val pureCalls = instructions.filterIsInstance<MirEffectInstruction.Bind>().mapNotNull { it.value as? MirValue.Call }
        assertEquals(2, pureCalls.count { it.target == keep })
        assertEquals(listOf(store), instructions.filterIsInstance<MirEffectInstruction.Call>().map { it.function })
        val replacementFunction = mir.functions[replace]
        assertEquals(MirCallConvention.ORDINARY, replacementFunction.convention)
        assertEquals(indexOf("forward"), assertIs<MirValue.Call>(replacementFunction.returnExpression).target)

        val main = mir.functions.first()
        val mainInstructions = main.blocks.single().instructions
        val unit = mainInstructions.filterIsInstance<MirEffectInstruction.Evaluate>().single()
        assertEquals(indexOf("checkedSize"), assertIs<MirValue.Call>(unit.value).target)
        val storeCall = mainInstructions.filterIsInstance<MirEffectInstruction.Call>().single()
        val read = mainInstructions.filterIsInstance<MirEffectInstruction.Read>().single()
        assertTrue(mainInstructions.indexOf(storeCall) < mainInstructions.indexOf(unit))
        assertTrue(mainInstructions.indexOf(unit) < mainInstructions.indexOf(read))

        val wrongSourceBlocks = main.blocks.map { block ->
            val instructions = block.instructions.map { op ->
                val value = (op as? MirEffectInstruction.Bind)?.value as? MirValue.Call
                if (op is MirEffectInstruction.Bind && value != null && value.target == keep) {
                    op.copy(value = MirValue.Call(replace, value.arguments))
                } else op
            }
            MirEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val wrongSource = MirFunction(main.name, main.parameterTypes, main.returnType, wrongSourceBlocks, main.exceptionType,
            mayEscape = main.mayEscape, publicExceptionType = main.publicExceptionType)
        val wrongMir = MirProgram(listOf(wrongSource) + mir.functions.drop(1), mir.layouts)
        assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrongMir) }

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val functions = target.functions
        val replacement = functions.single { it.sourceName == names["mixed.replace"] }.method
        val original = functions.single { it.sourceName == names["mixed.keep"] }.method
        val worker = target.entry
        val strict = worker.blocks.single().instructions.filterIsInstance<JvmEffectInstruction.Evaluate>().single()
        val strictMethod = functions.single { it.sourceName == names["mixed.checkedSize"] }
        assertEquals(JvmValueType.Unit, strictMethod.result)
        assertIs<JvmValue.Let>(strictMethod.returnExpression)
        assertEquals(strictMethod.method, assertIs<JvmValue.Call>(strict.value).method)
        val storeMethod = functions.single { it.sourceName == names["mixed.store"] }
        assertNull(storeMethod.result)
        assertEquals(JvmEffectTerminator.ReturnUnit, storeMethod.blocks.single().terminator)
        val blocks = worker.blocks.map { block ->
            val instructions = block.instructions.map { op ->
                val value = (op as? JvmEffectInstruction.Bind)?.value as? JvmValue.Call
                if (op is JvmEffectInstruction.Bind && value != null && value.method == original) {
                    op.copy(value = JvmValue.Call(replacement, value.arguments))
                } else op
            }
            JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val wrong = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result, blocks, worker.exceptionLayout)
        val candidate = target.withBodies(listOf(wrong) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, candidate, config) }
            .message.orEmpty(), "changes the operand of value binding")

        val jar = root.resolve("mixed.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(23, 17)", executable.display(23))
            assertFailsWith<LymExecutionError> { executable.display(2147483648L) }
        }
    }

    @Test fun effectfulConditionsRunOnlyTheSelectedOperands() {
        val source = root.resolve("guards/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package guards
            public class Gate(var enabled: Bool, var state: Nat)

            private fun record(gate: Gate, answer: Bool): Bool {
                gate.state = 37
                return answer
            }

            public fun entry(enabled: Bool, answer: Bool): Pair<Nat, Pair<Nat, Pair<Bool, Bool>>> {
                val andGate = Gate(enabled, 11)
                val orGate = Gate(enabled, 19)
                val both = if (true) {
                    if (andGate.enabled && record(andGate, answer)) true else false
                } else false
                val either = orGate.enabled || record(orGate, answer)
                return (andGate.state, (orGate.state, (both, either)))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("guards.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val worker = mir.functions.first()
        assertEquals(2, worker.blocks.sumOf { block -> block.instructions.count { it is MirEffectInstruction.Call } })
        val constant = worker.blocks.single { block ->
            val guard = (block.terminator as? MirEffectTerminator.Branch)?.guard as? MirValue.Constructor
            guard != null && guard.type == MirBuiltinScalars.booleanType &&
                guard.constructor == MirConstructor(MirBuiltinScalars.trueConstructor)
        }
        val falseValue = MirValue.Constructor(MirBuiltinScalars.booleanType, MirConstructor(MirBuiltinScalars.falseConstructor))
        val changed = assertIs<MirEffectTerminator.Branch>(constant.terminator).copy(guard = falseValue)
        val wrongBlock = MirEffectBlock(constant.id, constant.parameters, constant.instructions, changed)
        val wrong = MirFunction(worker.name, worker.parameterTypes, worker.returnType,
            worker.blocks.map { if (it === constant) wrongBlock else it }, worker.exceptionType, mayEscape = worker.mayEscape,
                publicExceptionType = worker.publicExceptionType)
        val candidate = MirProgram(listOf(wrong) + mir.functions.drop(1), mir.layouts)
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, candidate) }
            .message.orEmpty(), "changed branch guard")

        val jar = root.resolve("guards.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(11, (37, (false, false)))", executable.display(false, false))
            assertEquals("(11, (37, (false, true)))", executable.display(false, true))
            assertEquals("(37, (19, (false, true)))", executable.display(true, false))
            assertEquals("(37, (19, (true, true)))", executable.display(true, true))
        }
    }

    @Test fun effectfulPatternGuardKeepsTheReachedHeapAndException() {
        val source = root.resolve("patternguard/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package patternguard
            public class Cell(var value: Nat)
            public class Stop(var marker: Nat): RuntimeException("pattern guard")
            private inductive class Trigger: Type { case ready(active: Bool): Trigger }

            public fun entry(raises: Bool, active: Bool): Pair<Nat, Pair<Nat, Nat>> {
                val cell = Cell(0)
                val issue = Stop(0)
                val seen: Nat = try {
                    when (Trigger.ready(active)) {
                        case Trigger.ready(true()) if {
                            val before = cell.value
                            cell.value = Nat.Succ(before)
                            if (raises) { throw issue }
                            false
                        } => 99
                        case Trigger.ready(_) => {
                            val written = cell.value
                            cell.value = Nat.Succ(written)
                            written
                        }
                    }
                } catch {
                    case caught: Stop => {
                        caught.marker = 73
                        cell.value
                    }
                }
                return (seen, (cell.value, issue.marker))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("patternguard.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("pattern-guard.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(1, (2, 0))", executable.display(false, true))
            assertEquals("(1, (1, 73))", executable.display(true, true))
            assertEquals("(0, (1, 0))", executable.display(true, false))
        }
    }

    @Test fun conditionalJoinsRetainTheValueAndEachMutableLocalWithoutAPacket() {
        val source = root.resolve("statejoin/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package statejoin

            public fun entry(seed: Nat, choose: Bool): Pair<Nat,Pair<Nat,Nat>> {
                var left = seed
                var right = seed
                var token: Unit = Unit.unit
                left = Nat.Succ(left)
                val selected: Nat = if (choose) {
                    val saved = left
                    left = right
                    right = saved
                    token = Unit.unit
                    val left = Nat.Succ(right)
                    left
                } else {
                    right = Nat.Succ(left)
                    seed
                }
                return (selected, (left, right))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("statejoin.entry"))
        val state = entry.sir.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Conditional>().single().state
        assertEquals(3, assertNotNull(state).types.size)
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val worker = target.entry
        val branch = worker.blocks.map { it.terminator }.filterIsInstance<JvmEffectTerminator.Branch>().single()
        val join = worker.blocks.single { it.id == branch.join }
        assertEquals(List(3) { JvmEffectType.Data(JvmValueType.Scalar.BIG_INTEGER) }, join.parameters.map { it.type })
        assertTrue(worker.blocks.filter { it.id != join.id }.flatMap { it.instructions }
            .filterIsInstance<JvmEffectInstruction.Bind>().none { it.value is JvmValue.ConstructRecord })
        for (armId in listOf(branch.whenTrue, branch.whenFalse)) {
            val edge = assertIs<JvmEffectTerminator.Jump>(worker.blocks.single { it.id == armId }.terminator)
            assertEquals(join.id, edge.target)
            assertEquals(3, edge.arguments.size)
            assertTrue(edge.arguments.none { it is JvmValue.ConstructRecord })
        }

        val arm = worker.blocks.single { it.id == branch.whenTrue }
        val jump = assertIs<JvmEffectTerminator.Jump>(arm.terminator)
        val (result, left, right) = jump.arguments
        val wrongArm = JvmEffectBlock(arm.id, arm.parameters, arm.instructions,
            JvmEffectTerminator.Jump(jump.target, listOf(result, right, left)))
        val wrongWorker = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === arm) wrongArm else it }, worker.exceptionLayout)
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target.withBodies(listOf(wrongWorker) + target.functions.drop(1)), config)
        }.message.orEmpty(), "JVM lowering changes an operand of jump in block ${arm.id}")

        val jar = root.resolve("state-join.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(9, (7, 8))", executable.display(7, true))
            assertEquals("(7, (8, 9))", executable.display(7, false))
        }
    }

    @Test fun effectfulPropositionsUseTheActualDecisionAndEachBranchProof() {
        val source = root.resolve("decisions/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package decisions
            import lym.core.Eq
            import lym.core.True
            import lym.logic.Decidable
            import lym.logic.Not

            public class Cell(var value: Nat)
            private fun same(left: Bool, right: Bool): Nat #total #requires static { left == right } = 37
            private fun different(left: Bool, right: Bool): Nat #total #requires static { Not<left == right> } = 73
            private fun certified(): Decidable<True> #total = Decidable.isTrue<True>(True.intro)
            private fun initialize(cell: Cell, context witness: Decidable<True>): Unit #nothrow {
                if (True) { cell.value = 5 } else { cell.value = 7 }
            }

            public fun entry(left: Bool, right: Bool): Pair<Nat, Nat> #nothrow {
                val cell = Cell(9)
                val witness = certified()
                initialize(cell, witness)
                val initial = cell.value
                val result: Nat = if (Eq<Bool>(left, right)) same(left, right) else different(left, right)
                cell.value = result
                return (initial, cell.value)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("decisions.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val decision = mir.functions.first().blocks.flatMap { it.instructions }
            .filterIsInstance<MirEffectInstruction.Bind>().mapNotNull { it.value as? MirValue.Call }
            .single { mir.functions[it.target].name == "lym.logic.bool.boolDecidableEq" }
        assertEquals(listOf(MirValue.BlockLocal(0), MirValue.BlockLocal(1)), decision.arguments)
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val worker = target.entry
        val block = worker.blocks.single { it.terminator is JvmEffectTerminator.Branch }
        val branch = assertIs<JvmEffectTerminator.Branch>(block.terminator)
        val guard = assertIs<JvmValue.Local>(branch.guard)
        val wrongBlock = JvmEffectBlock(block.id, block.parameters, block.instructions,
            branch.copy(guard = JvmValue.BooleanMatch(guard, JvmValue.BooleanValue(false), JvmValue.BooleanValue(true))))
        val wrong = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === block) wrongBlock else it }, worker.exceptionLayout)
        val candidate = target.withBodies(listOf(wrong) + target.functions.drop(1))
        assertContains(assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, candidate, config) }
            .message.orEmpty(), "changes the conditional guard")

        val jar = root.resolve("decisions.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { executable ->
            assertEquals("(5, 37)", executable.display(true, true))
            assertEquals("(5, 73)", executable.display(true, false))
        }
    }

    @Test fun preservesTheSelectedStableFieldAndInterleavedConstructorArguments() {
        val source = root.resolve("stablefields/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package stablefields
            public class Cell(val tag: Nat, var value: Nat, val spare: Nat)

            public fun entry(): Pair<Nat,Nat> {
                val cell = Cell(9,17,5)
                val tag = cell.tag
                val value = cell.value
                cell.value = tag
                return (value,cell.value)
            }
        """.trimIndent())
        val entry = CompilationSession().use { session ->
            assertNotNull(session.check(listOf(source), listOf(root)).effectExecutionEntry("stablefields.entry"))
        }
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val worker = target.entry
        val blocks = worker.blocks.map { block ->
            val instructions = block.instructions.map { instruction ->
                val bind = instruction as? JvmEffectInstruction.Bind
                val read = bind?.value as? JvmValue.ReadStableField
                if (bind == null || read == null) instruction else bind.copy(value = read.copy(slot = 1))
            }
            JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val wrong = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result, blocks, worker.exceptionLayout)
        val mismatch = assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target.withBodies(listOf(wrong)), config)
        }
        assertContains(mismatch.message.orEmpty(), "changes the projected stable field")

        val jar = root.resolve("stable-fields.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(17, 9)", it.display()) }
    }

    @Test fun keepsImmutableSnapshotsInLocalNominalFields() {
        val source = root.resolve("aggregates/Entry.lym")
        source.parent.createDirectories()
        val program = """
            package aggregates
            public class Seed(var value: Nat, var snapshots: Nat)
            public class Box(var contents: Pair<Nat,Nat>, var spare: Pair<Nat,Nat>)

            fun snapshot(seed: Seed): Pair<Nat,Nat> #nothrow {
                seed.snapshots = Nat.Succ(seed.snapshots)
                return (seed.value,17)
            }

            public fun entry(): Pair<Pair<Nat,Nat>,Pair<Pair<Nat,Nat>,Nat>> #nothrow {
                val seed = Seed(3,0)
                val (before, tag) = snapshot(seed)
                val initial = (before,tag)
                val box = Box(initial,initial)
                val saved = box.contents
                seed.value = 9
                val (updated, _) = snapshot(seed)
                box.contents = (updated,tag)
                val (_, _) = snapshot(seed)
                return (saved,(box.contents,seed.snapshots))
            }

            public inductive class Wrapped(value: Nat): Type
            public class Envelope(var payload: Wrapped)
            public fun read(box: Envelope): Wrapped { return box.payload }
        """.trimIndent()
        source.writeText(program)
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("aggregates.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val box = target.layouts.withIndex().single { it.value.owner == "aggregates.Box" }
        val (contents, spare) = box.value.fields
        assertEquals(contents.type, spare.type)
        val worker = target.entry
        val wrongBlocks = worker.blocks.map { block ->
            val instructions = block.instructions.map { instruction ->
                if (instruction is JvmEffectInstruction.Write && instruction.field == JvmFieldSlot(box.index, 0)) {
                    instruction.copy(field = JvmFieldSlot(box.index, 1))
                } else instruction
            }
            JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)
        }
        val wrong = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result, wrongBlocks, worker.exceptionLayout)
        val candidate = target.withBodies(listOf(wrong) + target.functions.drop(1))
        val mismatch = assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, candidate, config) }
        assertContains(mismatch.message.orEmpty(), "changes the field 'aggregates.Box.contents'")

        val jar = root.resolve("snapshots.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("((3, 17), ((9, 17), 3))", it.display()) }

        val read = assertNotNull(compilation.effectExecutionEntry("aggregates.read"))
        val library = CheckedEffectMir.verifyLibraryErasure(read, lowerEffectLibraryToMir(read))
        val libraryTarget = lowerJvmEffect(library, config)
        val shared = CheckedJvmEffect.verifyLibrary(library, libraryTarget, config)
        assertEquals(compilation.declarationName("aggregates.read").value, shared.entry.sourceName)

        source.writeText(program.replace("val (before, tag) = snapshot(seed)", "val (before, tag) = seed.value"))
        val nonPair = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(nonPair.message.orEmpty(), "two-name destructuring requires a Pair value")
    }

    @Test fun defaultsNestedAggregateLiteralsAndEvaluatesOperandsInOrder() {
        val source = root.resolve("literals/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package literals
            import lym.core.*
            import lym.math.nat.plus

            private class Trace(var visits: Nat)

            private fun stamp(trace: Trace, value: Nat): Nat {
                val visits = Nat.Succ(trace.visits)
                trace.visits = visits
                return plus(value, visits)
            }

            private fun keep<A: Type>(prefix: List<A>, value: A): A #total = value

            public fun entry(): Pair<Int,Pair<Pair<Nat,Pair<Nat,Int>>,Pair<Nat,Nat>>> {
                val trace = Trace(0)
                val (_, n) = (1, 3)
                val nested = (stamp(trace, 10), (stamp(trace, 20), 4))
                val chosen = keep([1], stamp(trace, 30))
                return (n, (nested, (trace.visits, chosen)))
            }
        """.trimIndent())
        val entry = CompilationSession().use { session ->
            assertNotNull(session.check(listOf(source), listOf(root)).effectExecutionEntry("literals.entry"))
        }
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("literals.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("(3, ((11, (22, 4)), (3, 33)))", it.display()) }
    }

    @Test fun checksExactJvmSlotsForSameOwnerAndShapeNominalInstances() {
        val source = root.resolve("instances/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package instances
            import lym.core.*
            public class Stamp<n: Nat>(var value: Nat)

            public fun entry(): List<Nat> #nothrow {
                val first = Stamp<0>(3)
                val second = Stamp<1>(5)
                first.value = 9
                return [first.value,second.value]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("instances.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val worker = target.entry
        val operations = worker.blocks.flatMap { it.instructions }
        val (first, second) = operations.filterIsInstance<JvmEffectInstruction.Allocate>()
        val firstLayout = target.layouts[first.layout]
        val secondLayout = target.layouts[second.layout]
        assertEquals(firstLayout.owner, secondLayout.owner)
        assertEquals(firstLayout.fields, secondLayout.fields)
        assertNotEquals(assertNotNull(firstLayout.instance), assertNotNull(secondLayout.instance))
        CheckedJvmEffect.verify(checked, target, config)

        fun rejects(original: JvmEffectInstruction, replacement: JvmEffectInstruction): String {
            val blocks = worker.blocks.map { block ->
                val instructions = block.instructions.map { if (it === original) replacement else it }
                JvmEffectBlock(block.id, block.parameters, instructions, block.terminator)
            }
            val changed = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result, blocks, worker.exceptionLayout)
            val candidate = target.withBodies(listOf(changed) + target.functions.drop(1))
            return assertFailsWith<IllegalArgumentException> {
                CheckedJvmEffect.verify(checked, candidate, config)
            }.message.orEmpty()
        }

        assertContains(rejects(first, JvmEffectInstruction.Allocate(first.target, second.layout, first.arguments)), "changes allocation")
        val read = operations.filterIsInstance<JvmEffectInstruction.Read>().single { it.field.layout == first.layout }
        assertContains(rejects(read, read.copy(field = read.field.copy(layout = second.layout))), "changes the field 'instances.Stamp.value'")
        val write = operations.filterIsInstance<JvmEffectInstruction.Write>().single()
        assertContains(rejects(write, write.copy(field = write.field.copy(layout = second.layout))), "changes the field 'instances.Stamp.value'")

        val jar = root.resolve("instances.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { assertEquals("[9, 5]", it.display()) }
    }

    @Test fun runsSpecializedFieldsAndInternalCallsWithDifferentJvmTypes() {
        val source = root.resolve("boxes/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package boxes
            import lym.core.*
            universe u
            public class Box<A: Type u, n: Size>(var payload: A)
            public class Compound<A: Type>(var payload: Pair<A, Nat>)

            fun flag(box: Box<Bool, 3>): Bool #nothrow { return box.payload }
            public fun writeCompound(box: Compound<Bool>): Unit #nothrow {
                val value = box.payload
                box.payload = value
            }

            public fun entry(value: Nat, enabled: Bool): Pair<Nat, Bool> #nothrow {
                val count = Box<Nat, 2>(value)
                val state = Box<Bool, 3>(enabled)
                count.payload = 37
                return (count.payload, flag(state))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("boxes.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val jar = root.resolve("boxes.jar")
        generateJvmFixture(checked).compile().writeJar(jar)
        withJvmFixture(jar) { application ->
            assertEquals("(37, true)", application.display(5, true))
            assertEquals("(37, false)", application.display(5, false))
        }
        val compound = assertNotNull(compilation.effectExecutionEntry("boxes.writeCompound"))
        val library = CheckedEffectMir.verifyLibraryErasure(compound, lowerEffectLibraryToMir(compound))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val libraryTarget = lowerJvmEffect(library, config)
        CheckedJvmEffect.verifyLibrary(library, libraryTarget, config)
        val layout = libraryTarget.layouts.single { it.owner == "boxes.Compound" }
        assertEquals(setOf(0), layout.erasedArguments.keys)
    }

    @Test fun requiresTheCheckedPrimitiveLayoutInEffectTargets() {
        val source = root.resolve("primitives/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package primitives
            public class FlagBox(var value: Bool)

            fun store(box: FlagBox, flag: Bool): Unit { box.value = flag }

            public fun entry(flag: Bool): Bool {
                val box = FlagBox(flag)
                return box.value
            }

            public fun nested(flag: Bool): Pair<Nat, Pair<Bool, Nat>> {
                val box = FlagBox(flag)
                store(box,flag)
                return (1,(box.value,2))
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("primitives.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        val encoding = lowerJvmCommandResult(checked.entry.returnType, config)
        checkJvmResultEncoding(CheckedJvmEffect.verify(checked, target, config), encoding)

        val bool = MirDataType(CorePrelude.BOOL.value)
        val nat = MirDataType(CorePrelude.NAT.value)
        val scalar = JvmValueType.Scalar.BIG_INTEGER
        val data = JvmEffectType.Data(scalar)
        val worker = target.entry
        val changedBlocks = worker.blocks.map { block ->
            JvmEffectBlock(block.id, block.parameters.map { it.copy(type = data) }, block.instructions, block.terminator)
        }
        val changedWorker = JvmFunction(worker.sourceName, worker.method, listOf(data), scalar, changedBlocks)
        val changedLayouts = target.layouts.map { layout ->
            JvmNominalLayout(layout.owner, layout.fields.map { it.copy(type = data) }, layout.exceptionMessage, layout.instance,
                layout.erasedStorage, layout.parent, layout.open)
        }
        val candidate = target.withBodies(listOf(changedWorker), changedLayouts)
        val naturalConfig = JvmTargetConfig(config.method, config.layouts + (bool to config.layouts.getValue(nat)))
        val wrongCarrier = assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, candidate, naturalConfig)
        }
        assertContains(wrongCarrier.message.orEmpty(), "JVM scalar layout does not match the checked constructors")

        val booleanLayout = assertIs<JvmDataLayout.BooleanData>(config.layouts.getValue(bool))
        val reversed = JvmDataLayout.BooleanData(booleanLayout.trueConstructor, booleanLayout.falseConstructor)
        val reversedConfig = JvmTargetConfig(config.method, config.layouts + (bool to reversed))
        val wrongTags = assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, target, reversedConfig)
        }
        assertContains(wrongTags.message.orEmpty(), "JVM scalar layout does not match the checked constructors")

        val nested = assertNotNull(compilation.effectExecutionEntry("primitives.nested"))
        val nestedMir = CheckedEffectMir.verifyErasure(nested, lowerEffectToMir(nested))
        val nestedTarget = lowerJvmEffect(nestedMir, config)
        val nestedEncoding = lowerJvmCommandResult(nestedMir.entry.returnType, config)
        assertIs<JvmCommandResult.Record>(nestedEncoding)
        assertNull(nestedTarget.functions.single { it !== nestedTarget.entry }.result)
        checkJvmResultEncoding(CheckedJvmEffect.verify(nestedMir, nestedTarget, config), nestedEncoding)

        // Nat occurs only inside the returned Pair, outside all parameter and field layouts.
        val nestedConfig = JvmTargetConfig(config.method, config.layouts + (nat to booleanLayout))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(nestedMir, nestedTarget, nestedConfig)
        }.message.orEmpty(), "JVM scalar layout does not match the checked constructors of 'lym.core.Nat'")
    }

    @Test fun preservesTheListConstructorAndOrderedFieldReplies() {
        val source = root.resolve("lists/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package lists
            public class Cell(var value: Nat)
            public fun entry(keep: Bool): List<Nat> {
                val first = Cell(9)
                val second = Cell(5)
                return if (keep) [first.value, second.value] else []
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("lists.entry"))
        val mir = lowerEffectToMir(entry)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val initial = mir.functions.first().blocks.single { it.id == 0 }
        val branch = assertIs<MirEffectTerminator.Branch>(initial.terminator)
        val populated = mir.functions.first().blocks.single { it.id == branch.whenTrue }
        val reads = populated.instructions.filterIsInstance<MirEffectInstruction.Read>()
        assertEquals(initial.instructions.filterIsInstance<MirEffectInstruction.Allocate>().map { it.target.slot },
            reads.map { it.receiver.slot })
        val jump = assertIs<MirEffectTerminator.Jump>(populated.terminator)
        val cons = assertIs<MirValue.Constructor>(jump.arguments.single())
        val tail = assertIs<MirValue.Constructor>(cons.fields[1])
        assertEquals(reads.map { MirValue.BlockLocal(it.target.slot) }, listOf(cons.fields[0], tail.fields[0]))
        val empty = mir.functions.first().blocks.single { it.id == branch.whenFalse }
        val nil = assertIs<MirValue.Constructor>(assertIs<MirEffectTerminator.Jump>(empty.terminator).arguments.single())
        assertEquals(emptyList(), nil.fields)
        assertEquals(nil.constructor, assertIs<MirValue.Constructor>(tail.fields[1]).constructor)

        val swapped = MirValue.Constructor(cons.type, cons.constructor, listOf(tail.fields[0],
            MirValue.Constructor(tail.type, tail.constructor, listOf(cons.fields[0], tail.fields[1]))))
        val wrongArm = MirEffectBlock(populated.id, populated.parameters, populated.instructions,
            MirEffectTerminator.Jump(jump.target, listOf(swapped)))
        val function = mir.functions.first()
        val wrongMir = MirProgram(listOf(MirFunction(function.name, function.parameterTypes, function.returnType,
            function.blocks.map { if (it === populated) wrongArm else it }, function.exceptionType, mayEscape = function.mayEscape,
                publicExceptionType = function.publicExceptionType)), mir.layouts)
        val rejectedMir = assertFailsWith<IllegalArgumentException> { CheckedEffectMir.verifyErasure(entry, wrongMir) }
        assertContains(rejectedMir.message.orEmpty(), "changed arm exit operand")

        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val encoding = assertIs<JvmCommandResult.Variant>(lowerJvmCommandResult(function.returnType, config))
        assertNotNull(encoding.list)
        val target = lowerJvmEffect(checked, config)
        checkJvmResultEncoding(CheckedJvmEffect.verify(checked, target, config), encoding)
        val actualArm = target.entry.blocks.single { it.id == populated.id }
        val actualJump = assertIs<JvmEffectTerminator.Jump>(actualArm.terminator)
        val actualCons = assertIs<JvmValue.ConstructVariant>(actualJump.arguments.single())
        val actualTail = assertIs<JvmValue.ConstructVariant>(actualCons.fields[1])
        val wrong = JvmValue.ConstructVariant(actualCons.type, actualCons.tag, listOf(actualTail.fields[0],
            JvmValue.ConstructVariant(actualTail.type, actualTail.tag, listOf(actualCons.fields[0], actualTail.fields[1]))))
        val wrongTargetArm = JvmEffectBlock(actualArm.id, actualArm.parameters, actualArm.instructions,
            JvmEffectTerminator.Jump(actualJump.target, listOf(wrong)))
        val worker = target.entry
        val wrongTarget = target.withBodies(listOf(JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
            worker.blocks.map { if (it === actualArm) wrongTargetArm else it }, worker.exceptionLayout)))
        val rejectedTarget = assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, wrongTarget, config) }
        assertContains(rejectedTarget.message.orEmpty(), "JVM lowering changes an operand of jump in block ${actualArm.id}")
    }

    @Test fun rejectsChangedExceptionalTargetsAndStaleHandlerResults() {
        val source = root.resolve("caught/Entry.lym")
        source.parent.createDirectories()
        source.writeText("""
            package caught
            public class Cell(var value: Nat, var spare: Nat)
            public class Failure(): Exception("caught")

            public fun recover(cell: Cell, issue: Failure, fail: Bool): Nat #nothrow
                #reads {cell.value} #modifies {cell.value}
                #ensures {cell.value == result}
                #ensures {cell.spare == old(cell.spare)} {
                val before = cell.value
                val observed = try {
                    if (fail) {
                        cell.value = 37
                        throw issue
                    }
                    cell.value = 73
                    cell.value
                } catch { case caught: Failure => cell.value }
                return observed
            }

            public fun entry(fail: Bool): Nat {
                val cell = Cell(9,17)
                val issue = Failure()
                return recover(cell,issue,fail)
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val workerName = compilation.declarationName("caught.recover").value
        val entry = assertNotNull(compilation.effectExecutionEntry("caught.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val config = defaultJvmTarget(JvmStaticMethod(JVM_ENTRY_CLASS, "lymEntry"))
        val target = lowerJvmEffect(checked, config)
        CheckedJvmEffect.verify(checked, target, config)

        val worker = target.functions.single { it.sourceName == workerName }
        fun replacing(block: JvmEffectBlock): JvmProgram {
            val changed = JvmFunction(worker.sourceName, worker.method, worker.parameters, worker.result,
                worker.blocks.map { if (it.id == block.id) block else it }, worker.exceptionLayout)
            return target.withBodies(target.functions.map { if (it === worker) changed else it })
        }
        val prefix = worker.blocks.single { it.terminator is JvmEffectTerminator.Handle }
        val handle = assertIs<JvmEffectTerminator.Handle>(prefix.terminator)
        val raising = worker.blocks.single { it.terminator is JvmEffectTerminator.Raise }
        val raise = assertIs<JvmEffectTerminator.Raise>(raising.terminator)
        assertEquals(handle.handler, raise.exceptional?.target)
        val wrongEdge = replacing(JvmEffectBlock(raising.id, raising.parameters, raising.instructions, raise.copy(exceptional = null)))
        assertContains(assertFailsWith<IllegalArgumentException> {
            CheckedJvmEffect.verify(checked, wrongEdge, config)
        }.message.orEmpty(), "JVM lowering changes the exceptional edge in block ${raising.id}")

        val before = assertIs<JvmEffectInstruction.Read>(prefix.instructions.single())
        val handler = worker.blocks.single { it.id == handle.handler }
        val after = assertIs<JvmEffectInstruction.Read>(handler.instructions.single())
        val exit = assertIs<JvmEffectTerminator.Jump>(handler.terminator)
        assertEquals(after.field, before.field)
        assertEquals(after.receiver, before.receiver)
        assertNotEquals(after.target, before.target)
        assertEquals(listOf(JvmValue.Local(after.target)), exit.arguments)

        val stale = JvmValue.Local(before.target)
        val changedHandler = JvmEffectBlock(handler.id, handler.parameters, handler.instructions,
            JvmEffectTerminator.Jump(exit.target, listOf(stale)))
        val candidate = replacing(changedHandler)

        // The JVM model preserves this MIR block and slot numbering. Check the same edge operand's type and
        // lexical scope with the MIR structural rules, while retaining the original verified MIR for correspondence.
        val mir = checked.program
        val mirWorker = mir.functions.single { it.name == workerName }
        val mirHandler = mirWorker.blocks.single { it.id == handler.id }
        val mirExit = assertIs<MirEffectTerminator.Jump>(mirHandler.terminator)
        val typedHandler = MirEffectBlock(mirHandler.id, mirHandler.parameters, mirHandler.instructions,
            MirEffectTerminator.Jump(mirExit.target, listOf(MirValue.BlockLocal(stale.slot))))
        val typedWorker = MirFunction(mirWorker.name, mirWorker.parameterTypes, mirWorker.returnType,
            mirWorker.blocks.map { if (it === mirHandler) typedHandler else it }, mirWorker.exceptionType, mayEscape = mirWorker.mayEscape,
                publicExceptionType = mirWorker.publicExceptionType)
        MirProgram(mir.functions.map { if (it === mirWorker) typedWorker else it }, mir.layouts)

        val rejected = assertFailsWith<IllegalArgumentException> { CheckedJvmEffect.verify(checked, candidate, config) }
        assertContains(rejected.message.orEmpty(), "JVM lowering changes an operand of jump in block ${handler.id}")
    }
}
