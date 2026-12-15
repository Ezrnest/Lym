package lymc.toolchain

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
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.abstractOccurrences
import lymc.core.bound
import lymc.core.instantiateArguments
import lymc.core.level
import lymc.elab.DeclarationCandidate
import lymc.signature.CallPhase
import lymc.signature.preludeName
import lymc.sir.RuntimeGuardCallee
import lymc.sir.SirEffectBlock
import lymc.sir.SirEffectCase
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectRegion
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.SirValue
import lymc.sir.effectTargets
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectCallReplayTest {
    @TempDir lateinit var root: Path

    @Test fun replayKeepsBothTheRegisteredModelAndThePerCallIndex() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/ranks/Args.lym", """
            package ranks
            import lym.core.*
            public inductive class Model(shape: Type): Type 1
            public fun keep<i: Nat, a: Model, b: Model>(n: Nat): Nat #nothrow
                #requires static { same: i == n } = n
            public fun entry(n: Nat): Nat #nothrow = keep<n,Model(Nat),Model(Bool)>(n)
        """)
        val name = provider.functionName("ranks.entry")
        val archive = root.resolve("ranks.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val valid = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            session.replaceLibraries(listOf(valid))
            assertNotNull(session.checkLibraryFor(name.value).effectExecutionEntry("ranks.entry"))
            val contents = PublishedLogicLibrary.read(valid).contents
            val module = contents.modules.getValue("ranks")
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            val call = sir.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Invoke>().single()
            assertEquals(2, call.typeArguments.size)
            assertEquals(1, call.valueIndices.size)
            for ((index, wrong) in listOf(
                SirEffectTerminator.Invoke(call.target, call.arguments, call.next, typeArguments = call.typeArguments.reversed(),
                    valueIndices = call.valueIndices, packsValueIndices = true),
                SirEffectTerminator.Invoke(call.target, call.arguments, call.next, typeArguments = call.typeArguments,
                    valueIndices = listOf(CorePrelude.natLiteral(java.math.BigInteger.ZERO)), packsValueIndices = true),
                SirEffectTerminator.Invoke(call.target, call.arguments, call.next, typeArguments = call.valueIndices + call.typeArguments),
            ).withIndex()) {
                val blocks = sir.blocks.map { if (it.end === call) it.copy(end = wrong) else it }
                val altered = module.copy(steps = module.steps.map {
                    if (it === step) it.copy(candidate = candidate.copy(sir = sir.replacingBlocks(blocks))) else it
                })
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("ranks" to altered)))
                val file = Files.write(root.resolve("wrong-$index.snapshot"), bytes)
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)))
                assertFailsWith<LogicInputError>("variant $index") { session.checkLibraryFor(name.value) }
            }
        }
    }

    @Test fun replayBindsEachLogicalArgumentToItsOwnSignedPosition() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/ranks/Args.lym", """
            package ranks
            import lym.core.*
            public fun keep(ghost before: Nat,n: Nat,ghost after: Nat): Nat #nothrow #terminating = n
            public fun entry(): Nat #nothrow #terminating = keep(3,3,4)
        """)
        val name = provider.functionName("ranks.entry")
        val archive = root.resolve("ranks.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val valid = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            session.replaceLibraries(listOf(valid))
            assertNotNull(session.checkLibraryFor(name.value).effectExecutionEntry("ranks.entry"))
            val contents = PublishedLogicLibrary.read(valid).contents
            val module = contents.modules.getValue("ranks")
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            val call = sir.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Invoke>().single()
            val (before, live, after) = call.arguments
            assertIs<SirValue.Ghost>(before)
            assertIs<SirValue.Ghost>(after)
            for ((index, changed) in listOf(
                listOf(after, live, before),
                listOf(live, live, after),
                listOf(before, before, after),
            ).withIndex()) {
                val wrong = SirEffectTerminator.Invoke(call.target, changed, call.next)
                val blocks = sir.blocks.map { if (it.end === call) it.copy(end = wrong) else it }
                val altered = module.copy(steps = module.steps.map {
                    if (it === step) it.copy(candidate = candidate.copy(sir = sir.replacingBlocks(blocks))) else it
                })
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("ranks" to altered)))
                val file = Files.write(root.resolve("wrong-$index.snapshot"), bytes)
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)))
                assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            }
        }
    }

    @Test fun replayGrantsAHiddenFieldReadOnlyAtItsExactSignedEntry() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/ranges/Bounds.lym", """
            package ranges
            import lym.core.*
            import lym.math.nat.order.*
            public class Window(private var first: Size, private var last: Size) {
                public ghost val start: Size = this.first
                public ghost val end: Size = this.last
                public fun admit(i: Size): Size #nothrow #requires { Lt(i.toNat, this.end.toNat) } = i
            }
            public fun probe(a: Window,b: Window,i: Size): Size = a.admit(i)
        """)
        val name = provider.functionName("ranges.probe")
        val archive = root.resolve("window.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val valid = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            session.replaceLibraries(listOf(valid))
            val restored = session.checkLibraryFor(name.value)
            assertNotNull(restored.effectExecutionEntry("ranges.probe"))
            val contents = PublishedLogicLibrary.read(valid).contents
            val module = contents.modules.getValue("ranges")
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            val read = sir.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.ReadField>().single()
            assertNotNull(read.observation)
            assertEquals(2, read.receiver.index) // system and exception type precede the three source parameters
            assertEquals("\$observed1", read.field.spelling)
            for ((index, changed) in listOf(
                read.copy(observation = null),
                read.copy(field = read.field.copy(spelling = "\$observed0")),
                read.copy(field = read.field.copy(spelling = "last")),
                read.copy(receiver = SirValue.Local(3)),
            ).withIndex()) {
                val changedSir = sir.replacingBlocks(sir.blocks.map { if (it.end === read) it.copy(end = changed) else it })
                val altered = module.copy(steps = module.steps.map {
                    if (it === step) it.copy(candidate = candidate.copy(sir = changedSir)) else it
                })
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("ranges" to altered)))
                val file = Files.write(root.resolve("guard-$index.snapshot"), bytes)
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)))
                assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            }
        }
    }

    @Test fun callbackEntryReadsAreTiedToTheExactCalleeFieldAndDecision() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/cells/Guarded.lym", """
            package cells
            import lym.core.*
            public class Cell(var n: Nat, var other: Nat)
            public class Failed(var code: Nat): RuntimeException("guard")
            public type Start = fun(c: Cell): Nat #nothrow #terminating #reads {c} #modifies {c.n}
                #requires { active: c.n == 0 } else throw Failed(41)
                #requires { other: c.other == 0 } else throw Failed(42)
                #ensures { c.n == Nat.Succ(old(c.n)) }
            public fun apply(c: Cell, op: Start): Nat #nothrow =
                try { op(c) } catch { case caught: Failed => caught.code }
            public fun pre(c: Cell, op: Start): Nat #terminating #nothrow #reads {c} #modifies {c.n}
                #requires static { c.n == 0 } #requires static { c.other == 0 }
                #ensures { c.n == Nat.Succ(old(c.n)) } = op(c)
            public fun enter(c: Cell,d: Cell,f: Start,g: Start): Nat = f(c)
        """)
        val name = provider.functionName("cells.enter")
        val archive = root.resolve("callback-entry.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val valid = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            session.replaceLibraries(listOf(valid))
            val restored = session.checkLibraryFor(name.value)
            val resolved = restored.selectExport("cells.pre")
            val pre = assertNotNull(resolved.owner.effectProgramOf(resolved.name))
            assertEquals(0, effectTerminators(pre.blocks).filterIsInstance<SirEffectTerminator.Decide>().count())
            val contents = PublishedLogicLibrary.read(valid).contents
            val module = contents.modules.getValue("cells")
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            val reads = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.ReadField>().toList()
            assertEquals(listOf("n","other"), reads.map { it.field.spelling })
            val read = reads.first()
            val observed = assertNotNull(read.observation)
            val guard = observed.guard
            val callback = assertIs<RuntimeGuardCallee.Callback>(guard.target)
            val wrong = RuntimeGuardCallee.Callback(SirValue.Local(callback.handle.index + 1))
            for ((index, changed) in listOf(
                read.copy(observation = null),
                read.copy(observation = observed.copy(position = 1)),
                read.copy(observation = observed.copy(guard = guard.copy(requirementIndex = 1))),
                read.copy(observation = observed.copy(guard = guard.copy(target = wrong))),
                read.copy(field = reads.last().field),
                read.copy(receiver = SirValue.Local(read.receiver.index + 1)),
            ).withIndex()) {
                val changedSir = sir.replacingBlocks(sir.blocks.map { if (it.end === read) it.copy(end = changed) else it })
                val altered = module.copy(steps = module.steps.map {
                    if (it === step) it.copy(candidate = candidate.copy(sir = changedSir)) else it
                })
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("cells" to altered)))
                val file = Files.write(root.resolve("entry-$index.snapshot"), bytes)
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)))
                assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            }
        }
    }

    @Test fun recursiveCallsBindDependentValuesToTheActualSize() {
        val providerRoot = root.resolve("producer")
        val path = "producer/dependent/Calls.lym"
        val program = """
            package dependent
            import lym.collections.array.Index
            mutual {
                public fun left(n: Size, m: Size, offset: Index<n>, again: Bool): Index<n> #nothrow {
                    if (again) { return right(offset = offset, n = n, m = m) }
                    return offset
                }
                private fun right(n: Size, m: Size, offset: Index<n>): Index<n> #nothrow = left(n, m, offset, false)
            }
        """
        val provider = source(path, program)
        val archive = root.resolve("dependent.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val consumer = source("consumer/use/Exports.lymx", "package use\npublic import dependent.left")
        val restored = check(consumer, LogicLibraryInput.localSnapshot(archive, digest))
        val exported = restored.selectExport("use.left")
        assertEquals(emptySet(), exported.owner.linkedEffectNormalExitsOf(exported.name).axioms)
        assertNotNull(restored.effectExecutionEntry("use.left"))

        val wrong = source(path, program.replace("n = n, m = m", "n = m, m = n"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(wrong), listOf(providerRoot)) }
        }
        assertContains(failure.message.orEmpty(), "type mismatch")
    }

    @Test fun measuredRecursiveCallUsesTheLiveEntryObservation() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/observed/Count.lym", """
            package observed
            import lym.core.*
            import lym.math.nat.order.*

            public class Cell(var flag: Bool)
            mutual {
                public fun count(n: Nat, cell: Cell, replacement: Bool): Nat #terminating #decreases { n }
                    #requires { cell.flag == true } = when (n) {
                    case Zero => 0
                    case Succ(smaller) => {
                        check { natLe(Nat.Succ(smaller),Nat.Succ(smaller)) } by proof {
                            @exact(natLeReflexive(Nat.Succ(smaller)))
                        }
                        cell.flag = replacement
                        count(smaller, cell, replacement)
                    }
                }
            }
        """)
        val name = provider.functionName("observed.count")
        val archive = root.resolve("observed.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val valid = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            session.replaceLibraries(listOf(valid))
            val exported = session.checkLibraryFor(name.value).selectExport(name.value)
            exported.owner.replay(name)
            assertNotNull(exported.owner.localDeclarationEvidence(name.child("\$termination")))

            val contents = PublishedLogicLibrary.read(valid).contents
            val module = contents.modules.getValue("observed")
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            assertNotNull(sir.coreErrorType)
            val block = sir.blocks.single { it.end is SirEffectTerminator.Match }
            val match = assertIs<SirEffectTerminator.Match>(block.end)
            val successor = match.cases.single { it.constructor == CorePrelude.NAT.child("Succ") }
            val steps = successor.region.blocks.map { it.end }
            val write = steps.filterIsInstance<SirEffectTerminator.WriteField>().single()
            val read = steps.filterIsInstance<SirEffectTerminator.ReadField>().single()
            val guard = steps.filterIsInstance<SirEffectTerminator.Decide>().single()
            assertTrue(steps.indexOf(write) < steps.indexOf(read))
            assertTrue(steps.indexOf(read) < steps.indexOf(guard))
            assertEquals(write.receiver, read.receiver)
            val observation = assertNotNull(read.observation)
            assertEquals(guard.runtimeGuard, observation.guard)
            assertEquals(name, observation.guard.callee)
            assertEquals(0, observation.position)
            val recursive = effectTerminators(guard.whenTrue.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single()
            assertEquals(name, recursive.target)
            assertEquals(read.receiver, recursive.arguments[1])
            assertNotNull(recursive.decrease)
            val failure = effectTerminators(guard.whenFalse.blocks).toList()
            assertEquals(preludeName("lym.core.RuntimeException"), failure.filterIsInstance<SirEffectTerminator.AllocateObject>().single().owner)
            assertEquals(1, failure.count { it is SirEffectTerminator.Raise })

            val changedRegion = SirEffectRegion(successor.region.blocks.map {
                if (it.end === read) it.copy(end = read.copy(observation = null)) else it
            })
            val changedMatch = SirEffectTerminator.Match(match.subject, match.subjectType, match.cases.map {
                if (it === successor) SirEffectCase(it.constructor, it.binders, changedRegion) else it
            }, match.join, match.observesSubject)
            val changedSir = sir.replacingBlocks(sir.blocks.map { if (it === block) it.copy(end = changedMatch) else it })
            val changedModule = module.copy(steps = module.steps.map {
                if (it === step) it.copy(candidate = candidate.copy(sir = changedSir)) else it
            })
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("observed" to changedModule)))
            val corrupt = Files.write(root.resolve("unmarked-recursive-read.snapshot"), bytes)
            session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex)))
            val rejected = assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            assertContains(rejected.message.orEmpty(), "observation")
        }
    }

    @Test fun replayChecksTheActualCallInstanceAndRuntimeGuardOrder() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/guards/Calls.lym", """
            package guards
            import lym.math.nat.order.*
            public fun keep<A: Type>(value: A, index: Size, limit: Size): A
                #requires { Lt(index.toNat, limit.toNat) } #nothrow = value
            public fun selected<B: Type>(value: B, flagIndex: Size, valueIndex: Size, limit: Size): B {
                val flag = keep<Bool>(true, flagIndex, limit)
                return keep<B>(value, valueIndex, limit)
            }
            public fun pass<A: Type>(item: A): A #terminating #nothrow #ensures { result == item } = item
            public fun forward<B: Type>(value: B): Option<B> #terminating #nothrow
                #ensures { result == Option.some<B>(value) } = pass<Option<B>>(Option.some<B>(value))
            public fun bind<B: Type>(value: B): Option<B> #nothrow #ensures {result == Option.some<B>(value)} {
                val handler: fun(item: Option<B>): Option<B> #nothrow #ensures { result == item } = pass<Option<B>>
                return handler(Option.some<B>(value))
            }
            public fun keepOrdered(start: Size, middle: Size, upper: Size): Size #nothrow
                #requires { Lt(start.toNat, middle.toNat) }
                #requires { Lt(middle.toNat, upper.toNat) } = middle
            public fun ordered(start: Size, middle: Size, upper: Size): Size = keepOrdered(start, middle, upper)
            public type Guarded = fun(n: Nat): Nat #nothrow #requires { n == 0 }
            public fun choose(f: Guarded, g: Guarded, n: Nat): Nat #throws Exception = f(n)
            public class First(): Exception("first")
            public class Second(): Exception("second")
            public class Missing(): Exception("body")
            public type Action = fun(x: Nat, y: Nat): Nat #throws Missing
                #requires { first: x == 0 } else throw First()
                #requires { second: y == 0 } else throw Second()
            public fun relay(f: Action, x: Nat, y: Nat): Nat #throws { First, Second, Missing } = f(x,y)
        """)
        val declared = provider.functionNames()
        val archive = root.resolve("guards.lymlib")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val original = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            val name = declared("guards.selected")
            val ordered = declared("guards.ordered")
            session.replaceLibraries(listOf(original))
            val installed = session.checkLibraryFor(name.value).modules.single { name in it.exports }
            assertNotNull(installed.effectProgramOf(name))
            assertNotNull(installed.effectProgramOf(ordered))
            val contents = PublishedLogicLibrary.read(original).contents
            val module = contents.modules.getValue("guards")

            fun replayAltered(name: LName, file: String, forceCertificate: Boolean = false,
                              exceptions: List<LName>? = null, alter: (List<SirEffectBlock>) -> List<SirEffectBlock>): LogicInputError {
                val step = module.steps.single { it.candidate.replayName == name }
                val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val sir = candidate.sir
                val changed = sir.replacingBlocks(alter(sir.blocks), forceCertificate || sir.certifiedResult,
                    exceptions ?: sir.declaredExceptions)
                val altered = module.copy(steps = module.steps.map {
                    if (it === step) it.copy(candidate = candidate.copy(sir = changed)) else it
                })
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("guards" to altered)))
                val wrong = Files.write(root.resolve(file), bytes)
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(wrong, ArtifactIdentity.content(bytes).hex)))
                return assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            }

            val relay = declared("guards.relay")
            assertNotNull(installed.effectProgramOf(relay))
            val alternatives = listOf("First", "Second", "Missing")
            for (missing in alternatives) {
                val kept = (alternatives - missing).map { LName("guards.$it") }
                val narrowed = replayAltered(relay, "missing-$missing.lymlib", exceptions = kept) { it }
                assertContains(narrowed.message.orEmpty(), "'guards.$missing' escape outside its declared #throws bound")
            }

            val direct = declared("guards.forward")
            val bindingName = declared("guards.bind")
            assertNotNull(installed.effectProgramOf(direct))
            assertNotNull(installed.effectProgramOf(bindingName))
            val falseReceipt = replayAltered(direct, "unearned-return.lymlib", forceCertificate = true) { it }
            assertContains(falseReceipt.message.orEmpty(), "a certified normal result requires")
            val wrongType = replayAltered(direct, "wrong-classifier.lymlib") { blocks ->
                blocks.map { block ->
                    val call = block.end as? SirEffectTerminator.Invoke ?: return@map block
                    val selected = assertIs<LymTerm.App>(call.typeArguments.single())
                    assertEquals(bound(0), selected.argument)
                    block.copy(end = SirEffectTerminator.Invoke(call.target, call.arguments, call.next,
                        typeArguments = listOf(LymTerm.Sort(level(0)))))
                }
            }
            assertContains(wrongType.message.orEmpty(), "type arguments in Type 0")
            val wrongCapture = replayAltered(bindingName, "wrong-element.lymlib") { blocks ->
                blocks.map { block ->
                    val binding = block.end as? SirEffectTerminator.BindFunction ?: return@map block
                    // The generated forwarder takes B. Its body instantiates pass at Option<B>.
                    assertEquals(listOf(bound(0)), binding.instance.typeArguments)
                    block.copy(end = binding.copy(instance = binding.instance.copy(typeArguments = listOf(CorePrelude.boolType()))))
                }
            }
            assertContains(wrongCapture.message.orEmpty(), "changes the SIR type")

            val wrongHandle = replayAltered(declared("guards.choose"), "wrong-handle.lymlib") { blocks ->
                blocks.map { block ->
                    val decision = block.end as? SirEffectTerminator.Decide ?: return@map block
                    val guard = assertNotNull(decision.runtimeGuard)
                    val callback = assertIs<RuntimeGuardCallee.Callback>(guard.target)
                    val wrong = callback.copy(handle = SirValue.Local(callback.handle.index + 1))
                    block.copy(end = decision.copy(runtimeGuard = guard.copy(target = wrong)))
                }
            }
            assertContains(wrongHandle.message.orEmpty(), "runtime guard needs its checked callback invocation")

            val selectedGuards = mutableListOf<List<LymTerm>>()
            val wrongInstance = replayAltered(name, "wrong-instance.lymlib") { blocks ->
                blocks.map { block ->
                    val decide = block.end as? SirEffectTerminator.Decide ?: return@map block
                    val guard = assertNotNull(decide.runtimeGuard)
                    val selected = assertIs<RuntimeGuardCallee.Effect>(guard.target)
                    selectedGuards.add(selected.instance.typeArguments)
                    if (selected.instance.typeArguments == listOf(CorePrelude.boolType())) return@map block
                    val wrong = selected.copy(instance = selected.instance.copy(typeArguments = listOf(CorePrelude.boolType())))
                    block.copy(end = decide.copy(runtimeGuard = guard.copy(target = wrong)))
                }
            }
            assertEquals(listOf(listOf(CorePrelude.boolType()), listOf(bound(0))), selectedGuards)
            assertContains(wrongInstance.message.orEmpty(), "runtime guard success does not supply evidence to its checked call")

            val wrongOrder = replayAltered(ordered, "wrong-order.lymlib") { blocks ->
                val guards = effectTerminators(blocks).filterIsInstance<SirEffectTerminator.Decide>().mapNotNull { it.runtimeGuard }.toList()
                assertEquals(listOf(0, 1), guards.map { it.requirementIndex })
                blocks.map outer@ { block ->
                    val outer = block.end as? SirEffectTerminator.Decide ?: return@outer block
                    val positive = outer.whenTrue.blocks.map inner@ { step ->
                        val inner = step.end as? SirEffectTerminator.Decide ?: return@inner step
                        step.copy(end = inner.copy(runtimeGuard = guards.first()))
                    }
                    block.copy(end = outer.copy(whenTrue = SirEffectRegion(positive)))
                }
            }
            assertContains(wrongOrder.message.orEmpty(), "preconditions in declaration order")
        }
    }

    @Test fun replayKeepsTheActualTypeInstanceOfABoundEffectCallback() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/callbacks/Calls.lym", """
            package callbacks
            import lym.core.*
            universe u
            public fun keep<A: Type>(value: A): A #nothrow = value
            public fun observe(input: Nat): Subtype<Nat, {value: Nat -> value == input}> #nothrow =
                Subtype<Nat, {value: Nat -> value == input}>(input, eqRefl(input))
            public fun selected<B: Type>(value: B): B #nothrow {
                val fixed: fun(input: Nat): Nat #nothrow = keep<Nat>
                val first = fixed(17)
                val forwarded: fun(input: B): B #nothrow = keep<B>
                val later = fixed(first)
                return forwarded(value)
            }
            public fun observed(n: Nat): Subtype<Nat, {value: Nat -> value == n}> #nothrow {
                val read: fun(input: Nat): Subtype<Nat, {value: Nat -> value == input}> #nothrow = observe
                return read(n)
            }

            public fun widened<A: Type u>(
                read: fun(input: Nat): Subtype<Nat, {value: Nat -> value == input}> #nothrow, n: Nat, tag: A
            ): A #nothrow {
                val value = read(n)
                return tag
            }

            public fun runWidened(n: Nat): Nat #nothrow {
                val read: fun(input: Nat): Subtype<Nat, {value: Nat -> value == input}> #nothrow = observe
                return widened(read, n, n)
            }

            public fun applyOpen<S: Sort u>(update: fun(input: S): S #nothrow, value: S): S #nothrow =
                update(value)

            public fun explicit(value: Bool): Bool #nothrow = applyOpen.{1}<Bool>({ input -> input }, value)
            public fun inferred(value: Bool): Bool #nothrow = applyOpen<Bool>({ input -> input }, value)

            public fun runOpen(update: fun(input: Bool): Bool #nothrow, value: Bool): Bool #nothrow {
                val reply = applyOpen(update, value)
                return reply
            }

            private inductive class Preparation(carrier: Type, payload: Nat): Type 1
            private fun prepare(value: Nat): Preparation #total = Preparation(Nat, value)
            public fun registerPrivately(value: Nat): Nat #nothrow {
                val prepared = prepare(value)
                val handle: fun(input: Nat): Nat #nothrow = keep<Nat>
                return prepared.payload
            }
        """)
        val archive = root.resolve("callbacks.lymlib")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val original = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            val contents = PublishedLogicLibrary.read(original).contents
            val module = contents.modules.getValue("callbacks")
            val name = module.functionName("callbacks.selected")
            val observed = module.functionName("callbacks.observed")
            session.replaceLibraries(listOf(original))
            val installed = session.checkLibraryFor(name.value).modules.single { name in it.exports }
            assertNotNull(installed.effectProgramOf(name))
            val replayed = assertNotNull(installed.effectProgramOf(observed))
            assertEquals(listOf(SirValue.Local(replayed.firstValueSlot)),
                replayed.blocks.mapNotNull { it.end as? SirEffectTerminator.InvokeCallback }.single().arguments)
            assertNotNull(module.steps.single { it.candidate.replayName == observed }.effectProofs?.normalExits)
            val wide = module.functionName("callbacks.widened")
            assertEquals(1, assertNotNull(installed.effectProgramOf(wide)).universeParameters.size)
            assertNotNull(module.steps.single { it.candidate.replayName == wide }.effectProofs?.normalExits)
            for (spelling in listOf("callbacks.runWidened", "callbacks.applyOpen", "callbacks.explicit", "callbacks.inferred")) {
                val target = module.functionName(spelling)
                assertNotNull(module.steps.single { it.candidate.replayName == target }.effectProofs?.normalExits)
            }
            val openName = module.functionName("callbacks.runOpen")
            val openStep = module.steps.single { it.candidate.replayName == openName }
            val openProofs = assertNotNull(openStep.effectProofs)
            assertNotNull(openProofs.normalExits)
            assertNull(openProofs.publicObservation)
            val linkedObservation = assertNotNull(installed.localDeclarationEvidence(openName.child("\$publicObservation")))
            assertEquals(emptySet(), linkedObservation.trustedAxioms)
            val open = assertIs<DeclarationCandidate.EffectProgram>(openStep.candidate).sir
            val adaptation = open.blocks.mapNotNull { it.end as? SirEffectTerminator.AdaptCallback }.single()
            val invocation = open.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }.single()
            assertEquals(SirValue.Local(open.firstValueSlot), adaptation.source)
            assertEquals(listOf(CorePrelude.boolType()), invocation.instance.typeArguments)
            assertEquals(listOf(level(1)), invocation.instance.universeArguments)
            val registered = module.functionName("callbacks.registerPrivately")
            val publicObservation = assertNotNull(installed.localDeclarationEvidence(registered.child("\$publicObservation")))
            assertEquals(emptySet(), publicObservation.trustedAxioms)
            assertNotNull(module.steps.single { it.candidate.replayName == registered }.effectProofs?.publicObservation)
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            val sir = candidate.sir
            val binds = sir.blocks.mapNotNull { it.end as? SirEffectTerminator.BindFunction }
            val (fixed, forwarded) = binds
            assertEquals(listOf(LymTerm.Const(CorePrelude.NAT)), fixed.instance.typeArguments)
            assertEquals(listOf(bound(0)), forwarded.instance.typeArguments)
            val blocks = sir.blocks.map { block ->
                if (block.end === forwarded) block.copy(end = forwarded.copy(instance = fixed.instance)) else block
            }
            val changed = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks,
                sir.errorType, coreErrorType = sir.coreErrorType, typeParameters = sir.arguments.typeParameters)
            val altered = module.copy(steps = module.steps.map { if (it === step) it.copy(candidate = candidate.copy(sir = changed)) else it })
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("callbacks" to altered)))
            val wrong = Files.write(root.resolve("wrong-callback.lymlib"), bytes)
            session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(wrong, ArtifactIdentity.content(bytes).hex)))
            val failure = assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            assertContains(failure.message.orEmpty(), "changes the SIR type")
        }
    }

    @Test fun recursiveWorkerPassesAnIssuedCallbackToAnExternalCall() {
        val input = source("callbacks/Calls.lym", """
            package callbacks
            import lym.core.*

            private fun identity(value: Nat): Nat #nothrow = value
            private fun use(f: fun(value: Nat): Nat #nothrow, value: Nat): Nat #nothrow = f(value)

            public fun entry(again: Bool, value: Nat): Nat #nothrow {
                if (again) { return entry(false, value) }
                val actual: fun(value: Nat): Nat #nothrow = identity
                return use(actual, value)
            }
        """)
        CompilationSession().use { session ->
            val checked = session.check(listOf(input), listOf(root))
            val entry = checked.selectExport("callbacks.entry")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
        }
    }

    @Test fun recursivePeerReceivesTheCallbackIssuedAtItsActualCall() {
        val input = source("callbacks/Calls.lym", """
            package callbacks
            import lym.core.*

            private fun identity(value: Nat): Nat #nothrow = value

            mutual {
                public fun entry(again: Bool, value: Nat): Nat #nothrow {
                    if (again) {
                        val actual: fun(value: Nat): Nat #nothrow = identity
                        return use(actual, true, value)
                    }
                    return value
                }

                private fun use(f: fun(value: Nat): Nat #nothrow, again: Bool, value: Nat): Nat #nothrow {
                    if (again) { return use(f, false, value) }
                    return entry(false, f(value))
                }
            }
        """)
        CompilationSession().use { session ->
            val entry = session.check(listOf(input), listOf(root)).selectExport("callbacks.entry")
            assertEquals(emptySet(), entry.owner.linkedEffectNormalExitsOf(entry.name).axioms)
        }
    }

    @Test fun replayRejectsReorderedLoopStateInsideARecursiveGroup() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/peers/Peers.lym", """
            package peers
            mutual {
                public fun run(active: Bool, initial: Nat): Nat {
                    var remaining = initial
                    var current: Nat = 1
                    while (active) {
                        current = peer(remaining)
                        break
                    }
                    return current
                }

                private fun peer(value: Nat): Nat = run(false, value)
            }
        """)
        val archive = root.resolve("peers.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        val published = LogicLibraryInput.localSnapshot(archive, identity)
        val contents = PublishedLogicLibrary.read(published).contents
        val module = contents.modules.getValue("peers")
        val (entry, peer) = module.steps
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(entry.candidate)
        val sir = candidate.sir
        val loopIndex = sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Loop }
        val loop = assertIs<SirEffectTerminator.Loop>(sir.blocks[loopIndex].end)
        val nat = LymTerm.Const(CorePrelude.NAT)
        assertEquals(listOf(nat, nat), loop.carriedTypes)
        val blocks = sir.blocks.toMutableList()
        blocks[loopIndex] = blocks[loopIndex].copy(end = SirEffectTerminator.Loop(
            loop.carriedTypes, loop.initial.reversed(), loop.control, loop.iteration, loop.normal))
        val changed = sir.replacingBlocks(blocks)
        val altered = module.copy(steps = listOf(entry.copy(candidate = candidate.copy(sir = changed)), peer))
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("peers" to altered)))
        val invalid = Files.write(root.resolve("wrong-loop-state.lymlib"), bytes)
        Files.delete(provider)

        val receiver = source("consumer/use/Peers.lymx", "package use\npublic import peers.run")
        assertNotNull(check(receiver, published).effectExecutionEntry("use.run"))
        val failure = assertFailsWith<LogicInputError> {
            check(receiver, LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "partial loop changes a carried argument")
    }

    @Test fun replayBindsTheActualPeerHandleEvenForIdenticalSignatures() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/peers/Peers.lym", """
            package peers
            mutual {
                public fun run(flag: Bool): Bool {
                    val a = first(flag)
                    val b = second(a)
                    return first(b)
                }

                private fun first(flag: Bool): Bool = if (flag) run(false) else false
                private fun second(flag: Bool): Bool = flag
            }
        """)
        val archive = root.resolve("peers.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        val published = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(published).contents
        val providerModule = contents.modules.getValue("peers")
        val (entry, first, second) = providerModule.steps
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(entry.candidate)
        val sir = candidate.sir
        val callBlock = sir.blocks.indexOfLast { it.end is SirEffectTerminator.Invoke }
        val call = assertIs<SirEffectTerminator.Invoke>(sir.blocks[callBlock].end)
        assertEquals(first.candidate.replayName, call.target)
        val blocks = sir.blocks.toMutableList()
        blocks[callBlock] = blocks[callBlock].copy(end = SirEffectTerminator.Invoke(second.candidate.replayName,
            call.arguments, call.next, call.failureState))
        val changed = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks)
        assertEquals(effectTargets(sir.blocks), effectTargets(changed.blocks))
        val altered = providerModule.copy(steps = listOf(entry.copy(candidate = candidate.copy(sir = changed)), first, second))
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("peers" to altered)))
        val invalid = Files.write(root.resolve("wrong-peer.lymlib"), bytes)
        Files.delete(provider)

        val consumer = source("consumer/use/Peers.lymx", "package use\npublic import peers.run")
        assertNotNull(check(consumer, published).effectExecutionEntry("use.run"))
        val failure = assertFailsWith<LogicInputError> {
            check(consumer, LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "changes the registered recursive handle")
    }

    @Test fun trustSummaryIncludesAllCodeInTheAtomicallyRegisteredGroup() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/peers/Peers.lym", """
            trusted package peers
            private axiom witnessed(value: Nat): value == value
            private fun certified(value: Nat): Nat #requires static { valid: value == value } = value
            mutual {
                public fun run(value: Nat): Nat = value
                private fun other(value: Nat): Nat = certified(value) using (valid = witnessed(value))
            }
        """)
        val archive = root.resolve("trusted-peers.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val receiver = source("consumer/use/Peers.lymx", "package use\npublic import peers.run")
        val entry = check(receiver, LogicLibraryInput.localSnapshot(archive, identity)).selectExport("use.run")
        val group = entry.owner.trustedAxioms.single()
        assertEquals(setOf(group), entry.owner.axiomsOf(entry.name))
    }

    @Test fun witnessedDecreaseIsReplayedAgainstTheWholeStateAndActualInitialTree() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/ranks/Count.lym", """
            package ranks
            import lym.core.*
            import lym.logic.*
            import lym.math.nat.order.*
            import lym.program.loop.*
            public inductive class Budget(left: Nat): Type 3
            public class Cell(var value: Nat)
            public fun countDown(cell: Cell, seed: Nat): Nat #nothrow #terminating {
                var total: Nat = 0
                var rest = seed
                ghost var budget = Budget(seed)
                while (true) #decreases { budget.left }
                    #invariant { budget.left == rest } {
                    when (rest) {
                        case Nat.Zero => { break }
                        case Nat.Succ(tail) => {
                            ghost val before = rest
                            rest = tail
                            total = Nat.Succ(total)
                            cell.value = rest
                            budget = Budget(rest)
                            check { Lt<rest,before> } by proof { @exact(ltSucc(tail)) }
                            continue
                        }
                    }
                }
                return total
            }
            public fun run(): Nat #nothrow = countDown(Cell(10),3)
        """)
        val name = provider.functionName("ranks.countDown")
        val archive = root.resolve("ranks.snapshot")
        CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            val valid = LogicLibraryInput.localSnapshot(archive, digest)
            Files.delete(provider)
            session.replaceLibraries(listOf(valid))
            val restored = session.checkLibraryFor(name.value)
            assertNotNull(restored.effectExecutionEntry("ranks.run"))
            val contents = PublishedLogicLibrary.read(valid).contents
            val module = contents.modules.getValue("ranks")
            val step = module.steps.single { it.candidate.replayName == name }
            val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
            assertNotNull(step.effectProofs?.termination)
            val sir = candidate.sir
            val loop = sir.blocks.map { it.end }.filterIsInstance<SirEffectTerminator.Loop>().single()
            assertEquals(List(2) { LymTerm.Const(CorePrelude.NAT) }, loop.carriedTypes)
            val control = assertIs<SirLoopControl.Partial>(loop.control)
            val access = assertNotNull(control.accessibility)
            assertNull(access.carriedSlot)
            val back = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.LoopBack>().single()
            assertNotNull(back.proof)
            assertNotNull(back.progress)
            for ((index, replacement) in listOf(
                null, access.copy(carriedSlot = 0), access.copy(initial = access.relation), access.copy(relation = access.initial),
            ).withIndex()) {
                val changed = SirEffectTerminator.Loop(loop.carriedTypes, loop.initial, control.copy(accessibility = replacement),
                    loop.iteration, loop.normal, loop.conclusion, loop.heapInvariant)
                val blocks = sir.blocks.map { if (it.end === loop) it.copy(end = changed) else it }
                val altered = module.copy(steps = module.steps.map {
                    if (it === step) it.copy(candidate = candidate.copy(sir = sir.replacingBlocks(blocks))) else it
                })
                val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("ranks" to altered)))
                val file = Files.write(root.resolve("wrong-rank-$index.snapshot"), bytes)
                session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex)))
                assertFailsWith<LogicInputError> { session.checkLibraryFor(name.value) }
            }
        }
    }

    @Test fun replaysAnUnmeasuredLoopWithItsCheckedAuxiliaryAndCapture() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/api/Loop.lym", """
            package api
            private fun seed(initial: Nat): Nat = initial
            public fun walk(run: Bool, stable: Nat, stop: Bool, initial: Nat): Nat {
                var value = seed(initial)
                while (run) {
                    value = stable
                    if (stop) {
                        value = 17
                        break
                    }
                }
                return value
            }
        """)
        val archive = root.resolve("loop.lymlib")
        val identity = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, identity)
        Files.delete(provider)

        val consumer = source("consumer/use/Loop.lymx", "package use\npublic import api.walk")
        val selected = check(consumer, input).selectExport("use.walk")
        val sir = assertNotNull(selected.owner.effectProgramOf(selected.name))
        val loop = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        val control = assertIs<SirLoopControl.Partial>(loop.control)
        val signature = sir.partialLoopSignatures.getValue(control.ordinal)
        val nat = LymTerm.Const(CorePrelude.NAT)
        val bool = CorePrelude.boolType()
        assertEquals(listOf(SirValue.Local(2), SirValue.Local(3), SirValue.Local(4)), signature.captures)
        assertEquals(listOf(bool, nat, bool), signature.captureTypes)
        assertEquals(listOf(nat), loop.carriedTypes)
        assertEquals(1, loop.initial.size)
        val back = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.LoopBack>().single()
        assertEquals(listOf(SirValue.Local(3)), back.values)
        assertNull(back.proof)
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("api")
        val seed = module.steps.single { it.candidate.replayName != selected.name }.candidate.replayName
        assertEquals(listOf(seed), effectTargets(sir.blocks))

        val altered = module.steps.map { step ->
            if (step.candidate.replayName != selected.name) step else {
                val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
                val worker = candidate.loopWorkers.single()
                assertEquals(control.ordinal, worker.ordinal)
                val before = CorePrelude.natLiteral(17.toBigInteger())
                val after = CorePrelude.natLiteral(19.toBigInteger())
                val changed = assertNotNull(worker.iteration.abstractOccurrences(before)).instantiateArguments(listOf(after))
                step.copy(candidate = candidate.copy(loopWorkers = listOf(worker.copy(iteration = changed))))
            }
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to module.copy(steps = altered))))
        val invalid = Files.write(root.resolve("wrong-iteration.lymlib"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            check(consumer, LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "program correspondence for '${selected.name}'")
    }

    @Test fun replayChecksAnOrdinaryValueAtItsAuthoredInitializer() {
        val provider = source("producer/initializers/Entry.lym", """
            package initializers
            public fun entry(): Pair<Nat, Nat> #nothrow {
                var count: Nat = 17
                val before = count
                count = Nat.Succ(before)
                return (before, count)
            }
        """)
        val archive = root.resolve("initializers.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(root.resolve("producer")), archive) }
        Files.delete(provider)

        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val consumer = source("consumer/use/Main.lymx", "package use\npublic import initializers.entry")
        val imported = check(consumer, input).selectExport("use.entry")
        val original = assertNotNull(imported.owner.effectProgramOf(imported.name))
        val initial = assertIs<SirEffectTerminator.Evaluate>(original.blocks.first().end)
        assertEquals(SirValue.Natural(17.toBigInteger()), initial.value)
        assertIs<SirValue.Constructor>(assertIs<SirEffectTerminator.Evaluate>(original.blocks[1].end).value)

        val contents = PublishedLogicLibrary.read(input).contents
        val publication = contents.modules.getValue("initializers")
        val step = publication.steps.single()
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val changedBlocks = listOf(original.blocks.first().copy(end = initial.copy(value = SirValue.Natural(18.toBigInteger())))) +
            original.blocks.drop(1)
        val changed = SirEffectFunction(original.name, original.parameterTypes, original.returnType, changedBlocks)
        val module = publication.copy(steps = listOf(step.copy(candidate = candidate.copy(sir = changed))))
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("initializers" to module)))
        val invalid = root.resolve("altered-initializer.lymlib")
        Files.write(invalid, bytes)
        val failure = assertFailsWith<LogicInputError> {
            check(consumer, LogicLibraryInput.localSnapshot(invalid, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "evaluation changes its checked value")
    }

    @Test fun replaysAnExplicitlyTypedPureCallWithADependentResult() {
        val provider = source("producer/initializers/Decision.lym", """
            package initializers
            import lym.core.boolDecidableEq
            import lym.logic.Decidable
            public fun decision(left: Bool, right: Bool): Bool #nothrow {
                val witness: Decidable<Eq<Bool>(left, right)> = boolDecidableEq(left, right)
                return left
            }
        """)
        val archive = root.resolve("decision.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(root.resolve("producer")), archive) }
        Files.delete(provider)

        val consumer = source("consumer/use/Decision.lymx", "package use\npublic import initializers.decision")
        val imported = check(consumer, LogicLibraryInput.localSnapshot(archive, digest)).selectExport("use.decision")
        val blocks = assertNotNull(imported.owner.effectProgramOf(imported.name)).blocks
        val initializer = assertIs<SirEffectTerminator.Evaluate>(blocks.first().end)
        assertEquals(preludeName("lym.logic.bool.boolDecidableEq"), assertIs<SirValue.Call>(initializer.value).name)
        assertEquals(initializer.result, blocks[initializer.next.target].replyType)
    }

    @Test fun ordinaryConditionalsUseTheSamePhaseInTailPositionAndAnInitializer() {
        val provider = source("producer/conditions/Condition.lym", """
            package conditions
            public fun tail(flag: Bool): Bool #nothrow = if (flag) false else true
            public fun initializer(flag: Bool): Bool #nothrow {
                val value = if (flag) false else true
                return value
            }
            public fun total(flag: Bool): Bool #total = if (flag) false else true
        """)
        val declared = provider.functionNames()
        val module = CompilationSession().use { it.check(listOf(provider), listOf(root.resolve("producer"))).modules.single() }
        val tailName = declared("conditions.tail")
        val tail = assertNotNull(module.effectProgramOf(tailName))
        val initializer = assertNotNull(module.effectProgramOf(declared("conditions.initializer")))
        assertEquals(CallPhase.EFFECTFUL, assertNotNull(module.effectInterfaceOf(tailName)).callSignature.phase)
        val tailBranch = assertIs<SirEffectTerminator.Branch>(tail.blocks.first().end)
        val initializerBranch = assertIs<SirEffectTerminator.Branch>(initializer.blocks.first().end)
        assertEquals(tailBranch.guard, initializerBranch.guard)
        fun returnedTag(region: lymc.sir.SirEffectRegion): LName =
            assertIs<SirValue.Constructor>(assertIs<SirEffectTerminator.Return>(region.blocks.single().end).value).name
        for (branch in listOf(tailBranch, initializerBranch)) {
            assertEquals(CorePrelude.BOOL.child("false"), returnedTag(branch.whenTrue))
            assertEquals(CorePrelude.BOOL.child("true"), returnedTag(branch.whenFalse))
        }
        assertEquals(tail.blocks.last(), initializer.blocks.last())
        assertNotNull(module.programOf(declared("conditions.total")))
    }

    @Test fun staticEvidenceFollowsActualArgumentsThroughSourceFreeEffectCalls() {
        val provider = source("producer/protectedcell/Store.lym", """
            package protectedcell
            public class Cell(var value: Nat)
            public fun store(cell: Cell, value: Nat): Nat #nothrow
                #requires static { allowed: value == 37 }
                #requires static { confirmed: value == value }
                #reads { cell.value } #modifies { cell.value } {
                cell.value = value
                return cell.value
            }
        """)
        val archive = root.resolve("protected-cell.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(root.resolve("producer")), archive) }
        val input = LogicLibraryInput.localSnapshot(archive, digest)
        Files.delete(provider)

        val clientPath = "consumer/use/Main.lym"
        val clientSource = """
            package use
            import protectedcell.*
            public fun run(value: Nat): Nat #nothrow #requires static { selected: value == 37 } {
                val cell = Cell(9)
                return store(value = value, cell = cell) using (allowed = selected)
            }
        """
        val consumer = source(clientPath, clientSource)
        val checked = check(consumer, input)
        val exported = checked.selectExport("use.run")
        assertFailsWith<CoreKernelException> { checked.effectExecutionEntry("use.run") }
        val signature = assertNotNull(exported.owner.effectInterfaceOf(exported.name))
        assertEquals(listOf("selected"), signature.callSignature.requirements.map { it.name })
        val normal = exported.owner.linkedEffectNormalExitsOf(exported.name)
        assertEquals(emptySet(), normal.axioms)

        source(clientPath, clientSource.replace("value == 37", "value == 38"))
        val wrong = assertFailsWith<IllegalArgumentException> { check(consumer, input) }
        assertContains(wrong.message.orEmpty(), "invalid using proof")
    }

    @Test fun replayBindsCanonicalTargetsAndAuthoredArgumentsIndependently() {
        val left = provider("left", "a")
        val right = provider("right", "c")
        val caller = source("producer/client/Main.lym", """
            package client
            import left.zero
            import left.measure as first
            import right.measure as second
            public fun run(a: Nat, b: Nat, c: Nat): Nat {
                val initial = zero()
                val observed = first(a, b, c)
                second(c, b, a)
                return first(observed, c, initial)
            }
        """)
        val leftName = left.functionNames()
        val rightName = right.functionNames()
        val archive = root.resolve("direct.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(caller), listOf(root.resolve("producer")), archive) }
        val published = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(published).contents
        val client = contents.modules.getValue("client")
        val step = client.steps.single()
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val sir = candidate.sir
        val calls = sir.blocks.mapNotNull { it.end as? SirEffectTerminator.Invoke }
        assertEquals(listOf(leftName("left.zero"), leftName("left.measure"), rightName("right.measure")), effectTargets(sir.blocks))
        assertEquals(emptyList(), calls[0].arguments)
        assertEquals(listOf(2, 3, 4).map { SirValue.Local(it) }, calls[1].arguments)
        assertEquals(listOf(4, 3, 2).map { SirValue.Local(it) }, calls[2].arguments)
        assertEquals(listOf(6, 4, 5).map { SirValue.Local(it) }, calls[3].arguments)
        assertEquals(SirEffectTerminator.Return(SirValue.Local(8)), sir.blocks.last().end)
        listOf(caller, left, right).forEach(Files::delete)

        val receiver = source("consumer/use/Main.lymx", "package use\npublic import client.run")
        val lastCall = calls.last()
        fun variant(target: LName, arguments: List<SirValue>): SirEffectTerminator.Invoke =
            SirEffectTerminator.Invoke(target, arguments, lastCall.next, lastCall.failureState, lastCall.capturesFailure,
                lastCall.typeArguments, lastCall.instance.universeArguments, lastCall.valueIndices,
                lastCall.instance.packsValueIndices, lastCall.decrease)
        val changes = listOf(
            variant(rightName("right.measure"), lastCall.arguments) to "changes the canonical target",
            variant(lastCall.target, lastCall.arguments.reversed()) to "changes authored argument 1",
        )
        for ((changedCall, message) in changes) {
            val blocks = sir.blocks.toMutableList()
            val position = blocks.lastIndex - 1
            blocks[position] = blocks[position].copy(end = changedCall)
            val changedSir = sir.replacingBlocks(blocks)
            val altered = client.copy(steps = listOf(step.copy(candidate = candidate.copy(sir = changedSir))))
            val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("client" to altered)))
            val file = Files.createTempFile(root, "bad-direct-call-", ".lymlib")
            Files.write(file, bytes)
            val rejected = assertFailsWith<LogicInputError> {
                check(receiver, LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex))
            }
            assertContains(rejected.message.orEmpty(), message)
        }
        val restored = check(receiver, published)
        val reopened = restored.selectExport("use.run")
        assertEquals(effectTargets(sir.blocks), effectTargets(assertNotNull(reopened.owner.effectProgramOf(reopened.name)).blocks))
        val entry = assertNotNull(restored.effectExecutionEntry("use.run"))
        val zero = assertNotNull(entry.calleeOf(leftName("left.zero")))
        val measure = leftName("left.measure")
        assertSame(assertNotNull(entry.calleeOf(measure)), zero.calleeOf(measure))
        assertNull(zero.calleeOf(rightName("right.measure")))
        assertNull(entry.calleeOf(entry.sir.name))
    }

    @Test fun replayBindsNestedProductToBothOrderedFieldReplies() {
        val producer = source("producer/assembled/Entry.lym", """
            package assembled
            public class Cell(var value: Nat, var spare: Nat)
            fun update(cell: Cell): Nat {
                cell.value = 37
                return 91
            }
            public fun assemble(): Pair<Nat,Pair<Nat,Nat>> {
                val cell = Cell(9,17)
                val observed = update(cell)
                return (observed,(cell.value,cell.spare))
            }
        """)
        val declared = producer.functionNames()
        val archive = root.resolve("assembled.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(producer), listOf(root.resolve("producer")), archive) }
        val published = LogicLibraryInput.localSnapshot(archive, digest)
        val contents = PublishedLogicLibrary.read(published).contents
        val publication = contents.modules.getValue("assembled")
        val step = publication.steps.single { it.candidate.replayName == declared("assembled.assemble") }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val sir = candidate.sir
        val pair = preludeName("lym.core.Pair")
        fun product(value: SirValue): SirValue.Constructor = assertIs<SirValue.Constructor>(value).also {
            assertEquals(pair, it.family)
            assertEquals(pair.child("intro"), it.name)
        }
        fun verifyReadsAndReturn(function: SirEffectFunction): Pair<SirValue.Constructor, SirValue.Constructor> {
            val reads = function.blocks.mapNotNull { it.end as? SirEffectTerminator.ReadField }
            assertEquals(listOf("value", "spare"), reads.map { it.field.spelling })
            assertEquals(listOf(SirValue.Local(3), SirValue.Local(3)), reads.map { it.receiver })
            val exit = assertIs<SirEffectTerminator.Return>(function.blocks.last().end)
            val outer = product(exit.value)
            assertEquals(2, outer.fields.size)
            assertEquals(SirValue.Local(4), outer.fields.first())
            val inner = product(outer.fields.last())
            assertEquals(listOf(SirValue.Local(5), SirValue.Local(6)), inner.fields)
            return outer to inner
        }
        val (outer, inner) = verifyReadsAndReturn(sir)
        Files.delete(producer)

        val consumer = source("consumer/use/Main.lymx", "package use\npublic import assembled.assemble")
        val checked = check(consumer, published)
        val reopened = checked.selectExport("use.assemble")
        verifyReadsAndReturn(assertNotNull(reopened.owner.effectProgramOf(reopened.name)))
        val entry = assertNotNull(checked.effectExecutionEntry("use.assemble"))
        val target = declared("assembled.update")
        val callee = assertNotNull(entry.calleeOf(target))
        assertEquals(target, callee.sir.name)
        val allocation = entry.sir.blocks.mapNotNull { it.end as? SirEffectTerminator.AllocateObject }.single()
        assertSame(assertNotNull(entry.allocationOf(allocation)), callee.nominalParameterOf(0))
        assertNull(reopened.owner.effectExecutionEntryOf(target))
        assertEquals(sir.returnType, entry.sir.returnType)

        val reversed = SirValue.Constructor(inner.family, inner.name, inner.universes, inner.genericArguments,
            inner.fields.reversed())
        val changed = SirValue.Constructor(outer.family, outer.name, outer.universes, outer.genericArguments,
            listOf(outer.fields.first(), reversed))
        val blocks = sir.blocks.toMutableList()
        blocks[blocks.lastIndex] = blocks.last().copy(end = SirEffectTerminator.Return(changed))
        val wrongSir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks, sir.errorType)
        val steps = publication.steps.map { if (it == step) it.copy(candidate = candidate.copy(sir = wrongSir)) else it }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules +
            ("assembled" to publication.copy(steps = steps))))
        val wrongArchive = root.resolve("wrong-product.lymlib")
        Files.write(wrongArchive, bytes)
        val rejected = assertFailsWith<LogicInputError> {
            check(consumer, LogicLibraryInput.localSnapshot(wrongArchive, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(rejected.message.orEmpty(), "SIR return operand")
    }

    @Test fun replayRejectsSwappedArgumentsOfTheActualBoundCall() {
        val providerRoot = root.resolve("producer")
        val provider = source("producer/api/BoundCall.lym", """
            package api
            public class Signal(var marker: Nat): RuntimeException("signal")
            public class Cell(var state: Nat) {
                public fun fail(first: Nat, second: Nat): Nat {
                    this.state = first
                    throw Signal(second)
                }
            }
            public fun run(cell: Cell, first: Nat, second: Nat, useBound: Bool): Nat {
                val invoke = cell.fail
                var reached = first
                return try {
                    if (useBound) {
                        reached = second
                        invoke(first, second)
                    } else {
                        cell.fail(first, second)
                    }
                } catch { case caught: Signal => reached }
            }
        """)
        val archive = root.resolve("bound-call.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive) }
        val original = LogicLibraryInput.localSnapshot(archive, digest)
        Files.delete(provider)
        val consumer = source("consumer/use/Main.lymx", "package use\npublic import api.run")
        val entry = assertNotNull(check(consumer, original).effectExecutionEntry("use.run"))
        val sites = effectTerminators(entry.sir.blocks).toList()
        val direct = sites.filterIsInstance<SirEffectTerminator.Invoke>().single()
        val bound = sites.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
        val binding = sites.filterIsInstance<SirEffectTerminator.BindMethod>().single()
        assertEquals(direct.target, bound.target)
        assertEquals(direct.arguments.drop(1), bound.arguments)
        assertEquals(listOf(SirValue.Local(3), SirValue.Local(4)), bound.arguments)
        assertEquals(1, direct.failureState.size)
        assertEquals(1, bound.failureState.size)
        val installed = assertNotNull(entry.invocationOf(bound))
        assertSame(binding, installed.binding)
        assertSame(assertNotNull(entry.invocationOf(direct)).target, installed.target)

        val contents = PublishedLogicLibrary.read(original).contents
        val publication = contents.modules.getValue("api")
        val step = publication.steps.single { it.candidate.replayName == entry.sir.name }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val sir = candidate.sir
        val handlerIndex = sir.blocks.indexOfFirst { it.end is SirEffectTerminator.Handle }
        val handler = assertIs<SirEffectTerminator.Handle>(sir.blocks[handlerIndex].end)
        val branchBlock = handler.protected.blocks.single { it.end is SirEffectTerminator.Branch }
        val branch = assertIs<SirEffectTerminator.Branch>(branchBlock.end)
        val changedArm = SirEffectRegion(branch.whenTrue.blocks.map { block ->
            val call = block.end as? SirEffectTerminator.InvokeBound ?: return@map block
            block.copy(end = SirEffectTerminator.InvokeBound(call.target, call.handle, call.arguments.reversed(),
                call.next, call.failureState, call.capturesFailure))
        })
        val protected = SirEffectRegion(handler.protected.blocks.map { block ->
            if (block === branchBlock) block.copy(end = branch.copy(whenTrue = changedArm)) else block
        })
        val changedBlocks = sir.blocks.toMutableList()
        changedBlocks[handlerIndex] = changedBlocks[handlerIndex].copy(end = handler.copy(protected = protected))
        val changedSir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, changedBlocks, sir.errorType,
            sir.arguments.requirements, sir.pure, coreErrorType = sir.coreErrorType)
        val steps = publication.steps.map { if (it === step) it.copy(candidate = candidate.copy(sir = changedSir)) else it }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = contents.modules + ("api" to publication.copy(steps = steps))))
        val file = Files.write(root.resolve("wrong-bound-arguments.lymlib"), bytes)
        val rejected = assertFailsWith<LogicInputError> {
            check(consumer, LogicLibraryInput.localSnapshot(file, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(rejected.message.orEmpty(), "changes authored argument 1")
    }

    @Test fun boundCallNormalityRequiresTheCalleeLawOnlyOutsideAHandler() {
        val path = "producer/boundexit/Entry.lym"
        val text = """
            package boundexit
            public class Failure(var amount: Nat): RuntimeException("interrupted")
            public class Cell(var state: Nat) {
                public fun fail(n: Nat): Nat {
                    this.state = n
                    throw Failure(n)
                }
            }
            public fun entry(cell: Cell, n: Nat): Nat #nothrow {
                val invoke = cell.fail
                return try { invoke(n) } catch { case caught: Failure => caught.amount }
            }
        """
        CompilationSession().use { it.check(listOf(source(path, text)), listOf(root.resolve("producer"))) }

        val uncaught = text.replace("return try { invoke(n) } catch { case caught: Failure => caught.amount }", "return invoke(n)")
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source(path, uncaught)), listOf(root.resolve("producer"))) }
        }
        assertContains(failure.message.orEmpty(), "program '${root.resolve(path).functionName("boundexit.entry")}' could not establish #nothrow")
    }

    private fun check(client: Path, input: LogicLibraryInput): CheckedCompilation =
        CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(root.resolve("consumer"))) }

    private fun SirEffectFunction.replacingBlocks(
        blocks: List<SirEffectBlock>, certify: Boolean = certifiedResult, errors: List<LName> = declaredExceptions,
    ): SirEffectFunction =
        SirEffectFunction(name, parameterTypes, returnType, blocks, errorType, arguments.requirements, pure, coreErrorType,
            partialLoopSignatures, arguments.callSignature.contextParameters, arguments.typeParameters, universeParameters,
            arguments.parameterSorts, measure, errors, arguments.entryObservations, staticCalls,
            virtualEntryRequirements, certify, arguments.callSignature.ghostParameters)

    private fun provider(name: String, written: String) = source("producer/$name/Measure.lym", """
        package $name
        public class Cell(var value: Nat)
        public fun measure(a: Nat, b: Nat, c: Nat): Nat {
            val cell = Cell(9)
            cell.value = $written
            return cell.value
        }
        public fun zero(): Nat = measure(17,17,17)
    """)

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }
}
