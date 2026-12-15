package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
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
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.core.CoreLiteral
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.elab.sourceDeclarationSpelling
import lymc.installation.CheckedExternalEffectTarget
import lymc.installation.EffectProofs
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFieldPost
import lymc.sir.SirFieldPostKind
import lymc.sir.SirHeapPost
import lymc.sir.SirHeapReceiver
import lymc.sir.SirPostExit
import lymc.sir.SirValue
import lymc.sir.SirValuePost
import lymc.sir.effectTargets
import lymc.sir.effectTerminators
import lymc.sir.nominalTypeHead
import org.junit.jupiter.api.io.TempDir

class EffectInterfaceReplayTest {
    @TempDir lateinit var root: Path

    @Test fun aSelectedPositionDependsOnTheActualFieldAtThatExit() {
        val providerRoot = root.resolve("provider")
        val source = """
            package cells
            import lym.core.*
            public class Cell(var n: Nat)
            public class Owner(var ref: Cell)
            public fun replace(owner: Owner,x: Nat): Unit #nothrow #terminating
                #ensures { owner.ref.n == x } {
                val next = Cell(x)
                owner.ref = next
            }
            public fun relay(owner: Owner,x: Nat): Nat #nothrow #terminating
                #ensures { (owner.ref.n == result) ∧ (result == x) } {
                replace(owner,x)
                return owner.ref.n
            }
        """.trimIndent()
        val provider = file("provider/cells/Change.lym", source)
        val target = provider.functionNames()("cells.replace")
        val archive = root.resolve("cells.snapshot")
        val local = CompilationSession().use { session ->
            val snapshot = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            for (bad in listOf(
                source.replace("owner.ref = next", ""),
                source.replace("Cell(x)", "Cell(0)"),
                source.replace("owner.ref.n == x", "old(owner.ref).n == x"),
            )) {
                provider.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(providerRoot)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
            LogicLibraryInput.localSnapshot(archive, snapshot)
        }
        Files.delete(provider)
        val consumer = file("consumer/client/Main.lym", """
            package client
            import cells.*
            public fun apply(b: Owner): Nat #nothrow #terminating
                #ensures { (b.ref.n == result) ∧ (result == 9) } { return relay(b,9) }
        """.trimIndent())
        fun check(input: LogicLibraryInput) = CompilationSession(listOf(input)).use {
            it.check(listOf(consumer), listOf(root.resolve("consumer")))
        }
        assertNotNull(check(local).effectExecutionEntry("client.apply"))
        val original = PublishedLogicLibrary.read(local).contents
        val module = original.modules.getValue("cells")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != target) step else {
                val post = assertIs<SirHeapPost>(worker.postconditions.single())
                val first = post.observations.first()
                val second = post.observations.last()
                assertEquals(SirHeapReceiver.Observed(SirHeapReceiver.Parameter(0)), second.receiver)
                val cycle = second.copy(receiver = SirHeapReceiver.Observed(SirHeapReceiver.Parameter(1)))
                step.copy(candidate = worker.copy(postconditions = listOf(post.copy(observations = listOf(first, cycle)))))
            }
        }
        val bytes = LogicLibraryCodec.encode(original.copy(modules = mapOf("cells" to module.copy(steps = changed))))
        val forged = Files.write(root.resolve("recursive.snapshot"), bytes)
        val input = LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex)
        assertContains(assertFailsWith<LogicInputError> { check(input) }.message.orEmpty(), "earlier")
    }

    @Test fun rechecksTheActualRecordPathInEveryHeapLaw() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/records/Write.lym", """
            package records
            import lym.core.*
            public class Cell(var n: Nat)
            public inductive class PairOf(left: Cell,right: Cell)
            public fun set(box: PairOf,x: Nat): Unit #nothrow #terminating
                #ensures { box.left.n == x } { box.left.n = x }
            public fun again(box: PairOf,x: Nat): Unit #nothrow #terminating
                #ensures { box.left.n == x } { set(box,x) }
            public fun direct(c: Cell,d: Cell,x: Nat): Unit #nothrow #terminating
                #ensures { c.n == x } { set(PairOf(c,d),x) }
        """.trimIndent())
        val target = provider.functionNames()("records.set")
        val archive = root.resolve("records.snapshot")
        val local = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive))
        }
        Files.delete(provider)
        val consumer = file("consumer/client/Main.lym", """
            package client
            import records.*
            public fun apply(b: PairOf): Unit #nothrow #terminating
                #ensures { b.left.n == 9 } { again(b,9) }
        """.trimIndent())
        fun check(input: LogicLibraryInput) = CompilationSession(listOf(input)).use {
            it.check(listOf(consumer), listOf(root.resolve("consumer")))
        }
        assertNotNull(check(local).effectExecutionEntry("client.apply"))
        val original = PublishedLogicLibrary.read(local).contents
        val module = original.modules.getValue("records")
        for (replacement in listOf("records.PairOf.right", "records.PairOf.left.n", "records.Cell.n")) {
            val changed = module.steps.map { step ->
                val worker = step.candidate as? DeclarationCandidate.EffectProgram
                if (worker?.sir?.name != target) step else {
                    val forged = worker.postconditions.map { post ->
                        if (post !is SirHeapPost) post else post.copy(observations = post.observations.map { observation ->
                            assertEquals(SirHeapReceiver.Parameter(0, listOf(LName("records.PairOf.left"))), observation.receiver)
                            observation.copy(receiver = SirHeapReceiver.Parameter(0, listOf(LName(replacement))))
                        })
                    }
                    step.copy(candidate = worker.copy(postconditions = forged))
                }
            }
            val bytes = LogicLibraryCodec.encode(original.copy(modules = mapOf("records" to module.copy(steps = changed))))
            val corrupt = Files.write(root.resolve("forged.snapshot"), bytes)
            val input = LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex)
            assertFailsWith<LogicInputError>(replacement) { check(input) }
        }
    }

    @Test fun replayKeepsTheActualUniversesOfCapturedCallbacks() {
        val source = file("providers/factories/Higher.lym", """
            package factories
            import lym.core.*
            universe u
            public inductive class Higher(value: Nat): Type 1
            public fun capture<A: Type u>(seed: A): (fun(n: Nat): A #nothrow) #nothrow = { n: Nat -> seed }
            public fun keep<A: Type u>(value: A): A #nothrow = value
        """.trimIndent())
        val declared = source.functionNames()
        val library = root.resolve("factory.lymi")
        val local = root.resolve("factory.snapshot")
        val inputs = CompilationSession().use { session ->
            val paths = listOf(source)
            val roots = listOf(root.resolve("providers"))
            val published = session.publishInterface(paths, roots, library)
            LogicLibraryInput(library, published.sha256) to
                LogicLibraryInput.localSnapshot(local, session.writeLocalBuildSnapshot(paths, roots, local))
        }
        Files.delete(source)
        val producer = declared("factories.capture")
        CompilationSession(listOf(inputs.second)).use { restored ->
            val proof = restored.checkLibraryFor(producer.value).selectExport(producer.value).owner.replayDependencies(producer)
            assertContains(proof.certificates.keys, producer.child("\$returnedClosure"))
            assertEquals(emptySet(), proof.axioms)
        }
        val accepted = """
            package client
            import lym.core.*
            import factories.*
            public fun read(seed: Higher): Higher #nothrow {
                val read = capture.{1}<Higher>(seed)
                val retained: fun(value: Higher): Higher #nothrow = keep
                return retained(read(7))
            }
        """.trimIndent()
        val client = file("client/Higher.lym", accepted)
        fun checked() = CompilationSession(listOf(inputs.first)).use { it.check(listOf(client), listOf(root)) }
        val reader = checked().selectExport("client.read")
        assertEquals(emptySet(), reader.owner.replayDependencies(reader.name).axioms)
        client.writeText(accepted.replace("capture.{1}", "capture.{0}"))
        assertFailsWith<LogicDiagnostic> { checked() }
    }

    @Test fun composesTheSignedExceptionalExitAndRechecksItsWorkerProof() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/attempts/Stamp.lym", """
            package attempts

            public class Cell(var value: Nat)
            public fun stamp(cell: Cell, fail: Bool, issue: RuntimeException): Unit
                #terminating #throws RuntimeException #reads {cell.value} #modifies {cell.value}
                #ensures {cell.value == Nat.Succ(old(cell.value))}
                #ensures {fail == false}
                #ensures throws {(cell.value == Nat.Succ(old(cell.value))) ∧ (error == issue) ∧ (fail == true)} {
                cell.value = Nat.Succ(cell.value)
                if (fail) { throw issue }
            }
        """.trimIndent())
        val declared = provider.functionNames()
        val api = root.resolve("attempts.lymi")
        val archive = root.resolve("attempts.snapshot")
        val (published, local) = CompilationSession().use { session ->
            val surface = session.publishInterface(listOf(provider), listOf(providerRoot), api)
            val snapshot = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
            LogicLibraryInput(api, surface.sha256) to LogicLibraryInput.localSnapshot(archive, snapshot)
        }
        Files.delete(provider)

        val consumer = file("consumer/client/Main.lym", """
            package client
            import attempts.*

            public fun observe(cell: Cell, fail: Bool, issue: RuntimeException): Pair<Nat,Option<Exception>>
                #terminating #nothrow #reads {cell.value} #modifies {cell.value}
                #ensures {result.first == Nat.Succ(old(cell.value))}
                #ensures {result.second == if (fail) Option.some<Exception>(issue) else Option.none<Exception>} {
                try { stamp(cell,fail,issue); return (cell.value, Option.none<Exception>) } catch { case caught: Exception => {
                    return (cell.value, Option.some<Exception>(caught))
                } }
            }
        """.trimIndent())
        val target = declared("attempts.stamp")
        val clientRoot = listOf(root.resolve("consumer"))
        for (providerInput in listOf(published, local)) CompilationSession(listOf(providerInput)).use { session ->
            val checked = session.check(listOf(consumer), clientRoot)
            val entry = assertNotNull(checked.effectExecutionEntry("client.observe"))
            val callee = assertNotNull(entry.targetOf(target))
            val exits = callee.sourceInterface.postconditions.filterIsInstance<SirHeapPost>().map { it.exit }
            assertEquals(listOf(SirPostExit.RETURNED, SirPostExit.RETURNED, SirPostExit.RAISED), exits)
        }

        val original = PublishedLogicLibrary.read(local).contents
        val module = original.modules.getValue("attempts")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != target) step else {
                val forged = worker.postconditions.map {
                    if (it is SirHeapPost && it.exit == SirPostExit.RAISED) it.copy(proposition = CorePrelude.falseType()) else it
                }
                step.copy(candidate = worker.copy(postconditions = forged))
            }
        }
        val bytes = LogicLibraryCodec.encode(original.copy(modules = mapOf("attempts" to module.copy(steps = changed))))
        val corrupt = Files.write(root.resolve("forged.snapshot"), bytes)
        val input = LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex)
        assertContains(assertFailsWith<LogicInputError> {
            CompilationSession(listOf(input)).use { it.check(listOf(consumer), clientRoot) }
        }.message.orEmpty(), "could not establish #terminating")
    }

    @Test fun replaysIndependentLiteralWorkersWithTheirActualCaptures() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/closures/Worker.lym", """
            package closures
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public class Cell(var value: Nat)
            public fun make(left: Cell, right: Cell): (fun(n: Nat): Nat #nothrow) #terminating #nothrow =
                { n: Nat -> { left.value = n; right.value } }
            private fun localFactory(value: Nat): (fun(n: Nat): Nat #nothrow) #nothrow = { n: Nat -> value }
            public fun issue(value: Nat): Nat #terminating #nothrow {
                val receipt = localFactory(value)
                return value
            }
            public ghost fun entry(left: Cell, right: Cell): LinkedComputation<Unit,Nothing,(fun(n: Nat): Nat #nothrow)>
                #transparent = make(left,right)
        """.trimIndent())
        val declared = provider.functionNames()
        val name = declared("closures.make")
        val archive = root.resolve("literals.snapshot")
        val input = CompilationSession().use { session ->
            val checked = session.check(listOf(provider), listOf(providerRoot))
            val entry = assertNotNull(checked.effectExecutionEntry(name.value))
            val binding = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.BindFunction>().single()
            assertEquals(listOf(SirValue.Local(2), SirValue.Local(3)), binding.captures)
            val literal = assertNotNull(entry.calleeOf(binding.target))
            assertTrue(effectTerminators(literal.sir.blocks).any { it is SirEffectTerminator.WriteField })
            val surface = checked.selectExport(name.value).owner.publicationInterface()
            assertTrue(surface.effects.single { it.name == name }.returnsNormalClosure)
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive))
        }
        Files.delete(provider)
        fun read(selected: LogicLibraryInput) = CompilationSession(listOf(selected)).use {
            it.checkLibraryFor(name.value).selectExport(name.value)
        }
        val selected = read(input)
        val literalProof = name.child("\$literal\$0").child("\$normalExits")
        val evidence = assertNotNull(selected.owner.localDeclarationEvidence(literalProof))
        assertTrue(evidence.localProofAvailable)
        assertEquals(emptySet(), evidence.trustedAxioms)
        val returned = selected.owner.replayDependencies(name)
        assertContains(returned.certificates.keys, name.child("\$returnedClosure"))
        assertContains(returned.certificates.keys, literalProof)
        assertEquals(emptySet(), returned.axioms)
        assertContains(returned.certificates.keys, name.child("\$termination"))
        val issued = selected.owner.replayDependencies(declared("closures.issue"))
        assertContains(issued.certificates.keys, declared("closures.issue").child("\$termination"))
        assertEquals(emptySet(), issued.axioms)

        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("closures")
        val withoutReceipt = module.steps.map { step ->
            if (step.candidate.replayName != name) step else {
                val proofs = assertNotNull(step.effectProofs)
                val normal = assertNotNull(proofs.normalExits)
                step.copy(effectProofs = EffectProofs(normal.copy(returnedClosure = null), proofs.dataAccess,
                    proofs.postconditions, proofs.purity, proofs.publicObservation, proofs.termination, proofs.completionPoints, proofs.literalWorkers))
            }
        }
        val incomplete = LogicLibraryCodec.encode(contents.copy(modules = mapOf("closures" to module.copy(steps = withoutReceipt))))
        val missing = Files.write(root.resolve("missing-returned-closure.snapshot"), incomplete)
        assertContains(assertFailsWith<LogicInputError> {
            read(LogicLibraryInput.localSnapshot(missing, ArtifactIdentity.content(incomplete).hex))
        }.message.orEmpty(), "missing its returned callback evidence")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != name) step else {
                val sir = worker.sir
                val blocks = sir.blocks.map { block ->
                    val end = block.end
                    if (end !is SirEffectTerminator.BindFunction) block else
                        block.copy(end = SirEffectTerminator.BindFunction(end.instance, end.next, end.captures.reversed()))
                }
                step.copy(candidate = worker.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks)))
            }
        }
        val forged = LogicLibraryCodec.encode(contents.copy(modules = mapOf("closures" to module.copy(steps = changed))))
        val path = Files.write(root.resolve("wrong-captures.snapshot"), forged)
        assertContains(assertFailsWith<LogicInputError> {
            read(LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(forged).hex))
        }.message.orEmpty(), "changes the registered function, factory or actual captures")
    }

    @Test fun aReturnedContractIsReplayedAtItsActualCapturesAndCannotBeDropped() {
        val source = file("signatures/Compose.lym", """
            package signatures
            import lym.core.*
            public class Count(var n: Nat)
            public type Op(c: Count) = fun(x: Nat): Nat #nothrow #terminating #ensures { c.n == Nat.Succ(old(c.n)) }
            public type PairOp(c: Count) = fun(x: Nat): Nat #nothrow #terminating #ensures { c.n == Nat.Succ(Nat.Succ(old(c.n))) }
            public fun compose(c: Count,f: Op<c>,g: Op<c>): PairOp<c> #nothrow #terminating = { x -> g(f(x)) }
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public type Take = fun(c: Count): Count #nothrow #terminating
            public fun withEffects(c: Count): Keep #nothrow = { x -> c.n = x; x }
            public fun touch(n: Nat): Take #nothrow = { c -> c.n = n; c }
            public fun reordered(a: Count,b: Count,unused: Count): Keep #nothrow =
                { x -> b.n = x; a.n = x; x }
        """.trimIndent())
        val declared = source.functionNames()
        val factory = declared("signatures.compose")
        val archive = root.resolve("signatures.snapshot")
        val input = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(source), listOf(root), archive))
        }
        Files.delete(source)
        fun read(selected: LogicLibraryInput) = CompilationSession(listOf(selected)).use {
            it.checkLibraryFor(factory.value).selectExport(factory.value).owner
        }
        val checked = read(input)
        val signatures = checked.publicationInterface().effects.associateBy { it.name }
        for (factoryName in listOf("compose", "withEffects", "touch", "reordered")) {
            val name = declared("signatures.$factoryName")
            assertTrue(signatures.getValue(name).returnsContractedClosure)
            val proof = checked.replayDependencies(name)
            assertContains(proof.certificates.keys, name.child("\$returnedClosureCompletion"))
            assertEquals(emptySet(), proof.axioms)
        }
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("signatures")
        val changed = module.steps.map { step ->
            if (step.candidate.replayName != factory) step else {
                val proofs = assertNotNull(step.effectProofs)
                val normal = assertNotNull(proofs.normalExits)
                step.copy(effectProofs = EffectProofs(normal.copy(returnedClosureCompletion = null), proofs.dataAccess,
                    proofs.postconditions, proofs.purity, proofs.publicObservation, proofs.termination, proofs.completionPoints, proofs.literalWorkers))
            }
        }
        val incomplete = LogicLibraryCodec.encode(contents.copy(modules = mapOf("signatures" to module.copy(steps = changed))))
        val path = Files.write(root.resolve("missing-contract.snapshot"), incomplete)
        assertContains(assertFailsWith<LogicInputError> {
            read(LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(incomplete).hex))
        }.message.orEmpty(), "missing its returned contract proof")
    }

    @Test fun aFactoryReusesTheReceiptsOfTheCallbacksItActuallyCaptures() {
        val source = file("provider/pipeline/Compose.lym", """
            package pipeline
            import lym.core.*
            public type Add = fun(x: Nat): Nat #nothrow
            public fun compose(f: Add,g: Add): Add #nothrow = { x -> g(f(x)) }
            public fun use(n: Nat): Nat #nothrow {
                val f = compose({ x -> Nat.Succ(x) },{ x -> Nat.Succ(x) })
                val step = compose(f,f)
                return step(n)
            }
        """.trimIndent())
        val declared = source.functionNames()
        val entry = declared("pipeline.use")
        val factory = declared("pipeline.compose")
        val archive = root.resolve("pipeline.snapshot")
        val input = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(source), listOf(root.resolve("provider")), archive))
        }
        Files.delete(source)
        fun read(selected: LogicLibraryInput) = CompilationSession(listOf(selected)).use {
            it.checkLibraryFor(entry.value).selectExport(entry.value).owner
        }
        val checked = read(input)
        val linked = checked.linkedEffectNormalExitsOf(entry)
        assertContains(termDependencies(linked.proof, null), factory.child("\$returnedClosure"))
        assertEquals(emptySet(), linked.axioms)

        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("pipeline")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != factory) step else {
                val sir = worker.sir
                val blocks = sir.blocks.map { block ->
                    val end = block.end
                    if (end !is SirEffectTerminator.BindFunction) block else {
                        assertEquals(2, end.captures.distinct().size)
                        block.copy(end = SirEffectTerminator.BindFunction(end.instance, end.next, end.captures.reversed()))
                    }
                }
                step.copy(candidate = worker.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks)))
            }
        }
        val forged = LogicLibraryCodec.encode(contents.copy(modules = mapOf("pipeline" to module.copy(steps = changed))))
        val path = Files.write(root.resolve("swapped.snapshot"), forged)
        assertContains(assertFailsWith<LogicInputError> {
            read(LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(forged).hex))
        }.message.orEmpty(), "changes the registered function, factory or actual captures")
    }

    @Test fun rejectsReplacingOneReturnedCallbackWithAnotherActualReply() {
        val sourceRoot = root.resolve("provider")
        val source = file("provider/replies/Main.lym", """
            package replies
            import lym.core.*
            public fun make(seed: Nat): (fun(n: Nat): Nat #nothrow) #nothrow =
                { n: Nat -> seed }
            public fun entry(): Pair<Nat,Nat> #nothrow {
                val left = make(10)
                val right = make(20)
                val alias = left
                val first = alias(0)
                return (first,right(0))
            }
        """.trimIndent())
        val declared = source.functionNames()
        val name = declared("replies.entry")
        val archive = root.resolve("replies.snapshot")
        val input = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(source), listOf(sourceRoot), archive))
        }
        Files.delete(source)
        fun read(selected: LogicLibraryInput) = CompilationSession(listOf(selected)).use {
            it.checkLibraryFor(name.value).selectExport(name.value).owner
        }
        val restored = read(input)
        val evidence = restored.replayDependencies(name)
        assertContains(evidence.certificates.keys, name.child("\$normalExits"))
        assertEquals(emptySet(), evidence.axioms)
        val linked = restored.linkedEffectNormalExitsOf(name)
        assertContains(termDependencies(linked.proof, null), declared("replies.make").child("\$returnedClosure"))
        assertEquals(emptySet(), linked.axioms)

        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("replies")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != name) step else {
                val sir = worker.sir
                val calls = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.InvokeCallback>().toList()
                assertEquals(2, calls.size)
                val blocks = sir.blocks.map { block ->
                    val end = block.end
                    if (end !== calls.first()) block else {
                        val actual = calls.first()
                        block.copy(end = SirEffectTerminator.InvokeCallback(calls.last().handle, actual.arguments, actual.next))
                    }
                }
                step.copy(candidate = worker.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks)))
            }
        }
        val forged = LogicLibraryCodec.encode(contents.copy(modules = mapOf("replies" to module.copy(steps = changed))))
        val path = Files.write(root.resolve("wrong-callback.snapshot"), forged)
        assertContains(assertFailsWith<LogicInputError> {
            read(LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(forged).hex))
        }.message.orEmpty(), "callback invocation changes the checked handle")
    }

    @Test fun rechecksTheActualResultFamilyOfADependentTerminalMatch() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/indices/Read.lym", """
            package indices
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            public inductive class Indexed<A: Type, n: Nat>: Type {
                case first: Indexed<A,Zero>
                case next<k: Nat>(value: A): Indexed<A,Succ(k)>
            }
            public class Cell<A: Type>(val value: A, var count: Nat)
            public fun read<A: Type>(cell: Cell<A>, n: Nat): Indexed<A,n> #nothrow {
                cell.count = Succ(cell.count)
                when (n) {
                    case Zero => Indexed.first<A>
                    case Succ(k) => Indexed.next<A,k>(cell.value)
                }
            }
        """.trimIndent())
        val name = provider.functionName("indices.read")
        val archive = root.resolve("dependent.snapshot")
        val input = CompilationSession().use { session ->
            val checked = session.check(listOf(provider), listOf(providerRoot))
            val entry = assertNotNull(checked.effectExecutionEntry(name.value))
            val match = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Match>().single()
            assertTrue(match.dependentResult)
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive))
        }
        Files.delete(provider)
        fun read(selected: LogicLibraryInput) = CompilationSession(listOf(selected)).use {
            it.checkLibraryFor(name.value).selectExport(name.value)
        }
        val selected = read(input)
        assertTrue(assertNotNull(selected.owner.localDeclarationEvidence(name.child("\$normalExits"))).localProofAvailable)

        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("indices")
        val changed = module.steps.map { step ->
            val worker = step.candidate as? DeclarationCandidate.EffectProgram
            if (worker?.sir?.name != name) step else {
                val sir = worker.sir
                val blocks = sir.blocks.map { block ->
                    val end = block.end
                    if (end !is SirEffectTerminator.Match) block else
                        block.copy(end = SirEffectTerminator.Match(end.subject, end.subjectType, end.cases))
                }
                step.copy(candidate = worker.copy(sir = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, blocks,
                    typeParameters = sir.arguments.typeParameters, parameterSorts = sir.arguments.parameterSorts)))
            }
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("indices" to module.copy(steps = changed))))
        val path = Files.write(root.resolve("nondependent-motive.snapshot"), bytes)
        assertContains(assertFailsWith<LogicInputError> {
            read(LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex))
        }.message.orEmpty(), "changes constructor parameters or the computation motive")
    }

    @Test fun signsHeapObservationsOfTheActualReceiver() {
        val providerRoot = root.resolve("provider")
        val heapPost = "a.snapshot() == old(a.snapshot()).updatedIndexed(i,7)"
        val source = """
            package views
            import lym.core.*
            import lym.collections.array.*

            public fun observe(a: MutableArray<Nat,2>, b: MutableArray<Nat,2>, i: Index<2>): Unit #nothrow
                #reads {} #modifies { a[i] } #ensures { $heapPost } = a.setIndexed(i,7)
        """.trimIndent()
        val provider = file("provider/views/Entry.lym", source)
        val interfaceFile = root.resolve("views.lymlib")
        val published = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), interfaceFile) }
        provider.writeText(source.replace("old(a.snapshot())", "old(b.snapshot())"))
        assertContains(assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(provider), listOf(providerRoot)) }
        }.message.orEmpty(), "could not establish #ensures")
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val authored = """
            package customer
            import lym.core.*
            import lym.collections.array.*
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            import views.observe

            private fun prior(value: Nat): Nat #total = natPredecessor(value)

            public fun forward(a: MutableArray<Nat,2>, b: MutableArray<Nat,2>, i: Index<2>): Unit #nothrow
                #ensures { $heapPost } = observe(a,b,i)

            public fun writeAfterLoop(a: MutableArray<Nat,2>, i: Index<2>, rounds: Nat): Unit #nothrow
                #ensures { a.getIndexed(i) == 7 } {
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    remaining = next
                    next = prior(remaining)
                }
                a.setIndexed(i,7)
            }
        """.trimIndent()
        val client = file("client/customer/Entry.lym", authored)
        val dependency = LogicLibraryInput(interfaceFile, published.sha256)
        val roots = listOf(clientRoot)
        val snapshot = root.resolve("customer.snapshot")
        val local = CompilationSession(listOf(dependency)).use { session ->
            val checked = session.check(listOf(client), roots)
            val entry = assertNotNull(checked.effectExecutionEntry("customer.forward"))
            val observe = entry.executionTargets.single { it.sourceDeclarationSpelling() == "views.observe" }
            val target = assertIs<CheckedExternalEffectTarget>(entry.targetOf(observe))
            assertFalse(target.sourceInterface.terminating)
            assertFalse(entry.sourceInterface.terminating)
            val post = assertIs<SirHeapPost>(target.sourceInterface.postconditions.single())
            assertEquals(post, entry.sourceInterface.postconditions.single())
            val saved = LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(client), roots, snapshot))

            client.writeText(authored.replace("observe(a,b,i)", "observe(b,a,i)"))
            val wrongReceiver = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertContains(wrongReceiver.message.orEmpty(), "could not establish #ensures")
            client.writeText(authored.replaceFirst("): Unit #nothrow", "): Unit #nothrow #terminating"))
            val unsigned = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertContains(unsigned.message.orEmpty(), "needs a signed #terminating guarantee")
            saved
        }
        Files.delete(client)
        CompilationSession(listOf(dependency, local)).use { session ->
            val checked = session.checkLibraryFor("customer.forward")
            val entry = checked.selectExport("customer.forward")
            val name = entry.name
            val certificate = name.child("\$heapPost\$0")
            val replay = entry.owner.replayDependencies(name)
            assertContains(replay.certificates.keys, certificate)
            assertFalse(name.child("\$termination") in replay.certificates.keys)
            assertTrue(replay.axioms.isEmpty())
            val type = assertNotNull(entry.owner.localDeclarationEvidence(certificate)).type
            val references = termDependencies(type, null)
            assertContains(references, preludeName("lym.program.semantics.ExitPost"))
            assertFalse(preludeName("lym.program.semantics.HasCompletion") in references)
            assertFalse(preludeName("lym.program.semantics.CompletionPost") in references)
            val afterLoop = checked.declarationName("customer.writeAfterLoop").child("\$heapPost\$0")
            val loopType = assertNotNull(entry.owner.localDeclarationEvidence(afterLoop)).type
            assertContains(termDependencies(loopType, null), preludeName("lym.program.semantics.ExitPost"))
        }
    }

    @Test fun provesTheCallersOwnHeapPostAfterUnsignedNamedAndBoundCalls() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/updates/Updates.lym", """
            package updates
            import lym.core.*
            import lym.collections.array.*

            public fun write(a: MutableArray<Nat,2>, i: Index<2>, v: Nat): Unit #nothrow = a.setIndexed(i,v)
            public class Writer(val value: Nat) {
                public fun put(a: MutableArray<Nat,2>, i: Index<2>): Unit #nothrow = a.setIndexed(i,this.value)
            }
        """.trimIndent())
        val archive = root.resolve("updates.lymlib")
        val published = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)

        val authored = """
            package use
            import lym.core.*
            import lym.collections.array.*
            import updates.Writer
            import updates.write

            public fun overwrite(writer: Writer, a: MutableArray<Nat,2>, i: Index<2>): Unit #nothrow
                #ensures { a.getIndexed(i) == 7 } {
                a.setIndexed(i,7)
                write(a,i,3)
                val put = writer.put
                put(a,i)
                a.setIndexed(i,7)
            }
        """.trimIndent()
        val client = file("client/use/Overwrite.lym", authored)
        val roots = listOf(root.resolve("client"))
        CompilationSession(listOf(LogicLibraryInput(archive, published.sha256))).use { session ->
            val checked = session.check(listOf(client), roots)
            val (name, owner) = checked.selectExport("use.overwrite")
            val entry = assertNotNull(checked.effectExecutionEntry(name.value))
            val write = entry.executionTargets.single { it.sourceDeclarationSpelling() == "updates.write" }
            assertContains(owner.replayDependencies(name).certificates.keys, name.child("\$heapPost\$0"))

            client.writeText(authored.replaceAfterLast("put(a,i)", "\n}\n"))
            assertContains(assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }.message.orEmpty(),
                "could not establish #ensures")
            client.writeText(authored.replace("): Unit #nothrow", "): Unit #nothrow #terminating"))
            assertContains(assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }.message.orEmpty(),
                "selected call to '${write}' needs a signed #terminating guarantee")
        }
    }

    @Test fun signsAndReplaysNormalValuePostconditions(): Unit = CompilationSession().use { session ->
        val providerRoot = root.resolve("provider")
        val code = """
            package guardcontract
            import lym.core.*

            public fun checkFlag(ok: Bool): Nat #ensures { ok == true } #ensures { result == 7 } =
                if (ok) 7 else throw RuntimeException("check failed")

            public class Gate(val marker: Nat) {
                public fun confirm(ok: Bool): Nat #ensures { ok == true } #ensures { result == this.marker } =
                    if (ok) this.marker else throw RuntimeException("check failed")
            }
        """.trimIndent()
        val provider = file("provider/guardcontract/Entry.lym", code)
        val name = provider.functionName("guardcontract.checkFlag")
        val surface = root.resolve("guard.lymlib")
        val published = session.publishInterface(listOf(provider), listOf(providerRoot), surface)
        val snapshot = root.resolve("guard-local.lymlib")
        val local = LogicLibraryInput.localSnapshot(snapshot,
            session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot))
        val step = PublishedLogicLibrary.read(local).contents.modules.getValue("guardcontract").steps
            .single { it.candidate.replayName == name }
        assertEquals(2, assertNotNull(step.effectProofs).postconditions.size)
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val clientSource = """
            package use
            import lym.core.*
            import lym.logic.And
            import guardcontract.Gate
            public import guardcontract.checkFlag

            public fun forward(ok: Bool, other: Bool): Nat
                #ensures { result == 7 } #ensures { And<ok == true, result == 7> } = checkFlag(ok)

            public fun recovered(ok: Bool): Nat #ensures { result == 7 } =
                try { checkFlag(ok) } catch { case caught: RuntimeException => 7 }

            public fun throughDirect(gate: Gate, ok: Bool): Nat
                #ensures { And<ok == true, result == gate.marker> } = gate.confirm(ok)

            public fun throughBound(gate: Gate, otherGate: Gate, ok: Bool, other: Bool): Nat
                #ensures { And<ok == true, result == gate.marker> } {
                val confirm = gate.confirm
                return confirm(ok)
            }
        """.trimIndent()
        val client = file("consumer/use/Entry.lym", clientSource)
        val thin = LogicLibraryInput(surface, published.sha256)
        session.replaceLibraries(listOf(thin))
        val checked = session.check(listOf(client), listOf(clientRoot))
        val target = assertIs<CheckedExternalEffectTarget>(assertNotNull(checked.effectExecutionEntry("use.forward")).targetOf(name))
        val authored = assertIs<DeclarationCandidate.EffectProgram>(step.candidate).postconditions
        assertTrue(authored.all { it is SirValuePost })
        assertEquals(authored, target.sourceInterface.postconditions)
        val clientSnapshot = root.resolve("forward-local.lymlib")
        val clientLocal = LogicLibraryInput.localSnapshot(clientSnapshot,
            session.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), clientSnapshot))
        Files.delete(client)
        session.replaceLibraries(listOf(thin, clientLocal))
        val forward = session.checkLibraryFor("use.forward").selectExport("use.forward")
        val replay = forward.owner.replayDependencies(forward.name)
        assertContains(replay.certificates.keys, forward.name.child("\$valuePost\$0"))
        assertContains(replay.certificates.keys, forward.name.child("\$valuePost\$1"))
        val bound = session.checkLibraryFor("use.throughBound").selectExport("use.throughBound")
        val boundReplay = bound.owner.replayDependencies(bound.name)
        assertContains(boundReplay.certificates.keys, bound.name.child("\$valuePost\$0"))

        session.replaceLibraries(listOf(thin))
        client.writeText(clientSource.replace("checkFlag(ok)", "checkFlag(other)"))
        assertContains(assertFailsWith<LogicDiagnostic> {
            session.check(listOf(client), listOf(clientRoot))
        }.message.orEmpty(), "program '${forward.name}' could not establish #ensures")
        for (replacement in listOf(
            clientSource.replace("val confirm = gate.confirm", "val confirm = otherGate.confirm"),
            clientSource.replace("return confirm(ok)", "return confirm(other)"),
            clientSource.replace("return confirm(ok)", "return try { confirm(ok) } catch { case caught: RuntimeException => gate.marker }"),
        )) {
            client.writeText(replacement)
            assertContains(assertFailsWith<LogicDiagnostic> {
                session.check(listOf(client), listOf(clientRoot))
            }.message.orEmpty(), "program '${bound.name}' could not establish #ensures")
        }
        client.writeText(clientSource)

        session.replaceLibraries(listOf(local))
        val restored = session.check(listOf(client), listOf(clientRoot)).selectExport("use.checkFlag")
        assertContains(restored.owner.replayDependencies(restored.name).certificates.keys, name.child("\$valuePost\$1"))

        session.replaceLibraries(emptyList())
        provider.writeText(code.replace("if (ok) 7", "if (ok) 8"))
        assertContains(assertFailsWith<LogicDiagnostic> {
            session.check(listOf(provider), listOf(providerRoot))
        }.message.orEmpty(), "could not establish #ensures")
    }

    @Test fun signsTheOriginalCaughtFieldEntryAndReplaysItsNamedPackage(): Unit = CompilationSession().use { session ->
        val original = file("original/CaughtField.lym", caughtField)
        val local = session.check(listOf(original))
        assertCaughtInterface(local, "main")
        Files.delete(original)

        val providerRoot = root.resolve("provider")
        val provider = file("provider/caughtboundary/CaughtField.lym", "package caughtboundary\n$caughtField")
        val setCaught = provider.functionName("caughtboundary.setCaught")
        val archive = root.resolve("caught.lymlib")
        val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
        Files.delete(provider)

        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val module = PublishedLogicLibrary.read(input).contents.modules.getValue("caughtboundary")
        val worker = module.steps.single { it.candidate.replayName == setCaught }
        val workerDefinition = assertIs<DeclarationCandidate.EffectProgram>(worker.candidate)
        assertEquals(listOf(SirFieldPostKind.RESULT, SirFieldPostKind.OLD),
            workerDefinition.postconditions.map { assertIs<SirFieldPost>(it).kind })
        val workerProofs = assertNotNull(worker.effectProofs)
        assertNotNull(workerProofs.dataAccess)
        assertEquals(2, workerProofs.postconditions.size)

        val client = file("consumer/use/Entry.lym", """
            package use
            public import caughtboundary.main
            public fun forward(fail: Bool): Pair<Nat,Pair<Nat,Nat>> #nothrow = main(fail)
        """.trimIndent())
        session.replaceLibraries(listOf(input))
        val restored = session.check(listOf(client), listOf(root.resolve("consumer")))
        assertCaughtInterface(restored, "use.main")
        assertCaughtInterface(restored, "use.forward")
        val entry = restored.selectExport("use.main")
        assertEquals(setOf(entry.name), entry.owner.exports)
        val forward = assertNotNull(restored.effectExecutionEntry("use.forward"))
        assertEquals(listOf(entry.name), effectTargets(forward.sir.blocks))
        assertNotNull(forward.calleeOf(entry.name))
        val replay = restored.modules.single().replayDependencies(forward.sir.name)
        assertContains(replay.certificates.keys, forward.sir.name.child("\$normalExits"))
        assertContains(replay.certificates.keys, entry.name.child("\$normalExits"))
        assertContains(replay.certificates.keys, workerDefinition.sir.name.child("\$normalExits"))
        assertEquals(emptySet(), replay.axioms)
        assertFalse(forward.mayEscape)
        assertTrue(forward.sir.coreErrorType == null || forward.sir.coreErrorType == LymTerm.Const(CorePrelude.NOTHING))
        val selected = restored.selectExport("use.forward")
        assertEquals(emptySet(), selected.owner.linkedEffectNormalExitsOf(selected.name).axioms)
    }

    @Test fun importsAndCallsAnEntryWhoseWorkerUsesAnInternalCell(): Unit = CompilationSession().use { session ->
        val providerRoot = root.resolve("provider")
        val provider = file("provider/boundary/Private.lym", cellEntry)
        val archive = root.resolve("cell.lymlib")
        val digest = session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), archive)
        Files.delete(provider)

        val input = LogicLibraryInput.localSnapshot(archive, digest)
        val client = file("consumer/use/Entry.lym", """
            package use
            public import boundary.main as imported
            public fun client(value: Nat): Nat = imported(value)
        """.trimIndent())
        session.replaceLibraries(listOf(input))
        val checked = session.check(listOf(client), listOf(root.resolve("consumer")))
        val imported = checked.selectExport("use.imported")
        val authored = assertNotNull(imported.owner.effectInterfaceOf(imported.name))
        val nat = LymTerm.Const(CorePrelude.NAT)
        assertEquals(LymTerm.Pi("value", nat, nat), authored.type)
        assertEquals(authored.type, imported.owner.typeOf(imported.name))
        assertEquals(listOf("value"), authored.parameterNames)
        assertEquals(preludeName("lym.core.RuntimeException"), authored.errorBound)
        assertEquals(setOf(imported.name), imported.owner.exports)

        val entry = assertNotNull(checked.effectExecutionEntry("use.client"))
        assertEquals(listOf(imported.name), effectTargets(entry.sir.blocks))
        val callee = assertNotNull(entry.calleeOf(imported.name))
        val update = effectTargets(callee.sir.blocks).single()
        assertNotNull(callee.calleeOf(update))
        assertNull(imported.owner.effectInterfaceOf(update))

        session.replaceLibraries(emptyList())
        provider.writeText("$cellEntry\npublic fun leaking(cell: Cell): Nat = cell.value\n")
        val rejected = assertFailsWith<CoreKernelException> {
            session.check(listOf(provider), listOf(providerRoot))
        }
        assertContains(rejected.message.orEmpty(), "public signature '${provider.functionName("boundary.leaking")}' exposes private declaration")
        assertContains(rejected.message.orEmpty(), "Cell")
    }

    @Test fun signsHigherPrivateValuesWithoutAReceiver(): Unit = CompilationSession().use { session ->
        val providerRoot = root.resolve("provider")
        val source = """
            package measure
            private inductive class Work(carrier: Type, stamp: Nat): Type 1
            private fun prepare(n: Nat): Work #total = Work(Nat, n)
            private fun makeWork(n: Nat): Work #pure #nothrow = prepare(n)
            internal fun relayWork(n: Nat): Work #pure #nothrow = makeWork(n)
            public fun score(n: Nat): Nat #pure #nothrow {
                val work = prepare(n)
                return work.stamp
            }
        """.trimIndent()
        val provider = file("provider/measure/Score.lym", """
            $source
            public class Cell(var value: Nat)
            public fun unprojected(cell: Cell): Nat #nothrow {
                val work = prepare(cell.value)
                return work.stamp
            }
        """.trimIndent())
        val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(providerRoot)) }
        assertContains(failure.message.orEmpty(), "cannot project this worker point to its shared public fields")

        provider.writeText(Files.readString(provider).replace(
            "unprojected(cell: Cell): Nat #nothrow", "unprojected(cell: Cell): Nat #pure #nothrow",
        ))
        val impure = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(providerRoot)) }
        assertContains(impure.message.orEmpty(), "could not establish #pure")

        provider.writeText("""
            $source
            public class Cell(var value: Nat)
            public fun newCell(n: Nat): Cell #nothrow {
                val work = prepare(n)
                return Cell(work.stamp)
            }
        """.trimIndent())
        val escaped = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(providerRoot)) }
        assertContains(escaped.message.orEmpty(), "public observation depends on a private allocation reply")

        provider.writeText(source)
        val declared = provider.functionNames()
        val score = declared("measure.score")
        val checked = session.check(listOf(provider), listOf(providerRoot)).selectExport(score.value)
        assertTrue(assertNotNull(checked.owner.localDeclarationEvidence(score.child("\$publicObservation"))).localProofAvailable)
        assertTrue(assertNotNull(checked.owner.localDeclarationEvidence(declared("measure.relayWork").child("\$purity"))).localProofAvailable)
        val archive = root.resolve("measure.lymlib")
        val published = session.publishInterface(listOf(provider), listOf(providerRoot), archive)
        val snapshot = root.resolve("measure-snapshot.lymlib")
        val local = LogicLibraryInput.localSnapshot(snapshot,
            session.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot))
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = file("consumer/use/Entry.lym", """
            package use
            public import measure.score
            public fun client(n: Nat): Nat #pure #nothrow = score(n)
        """.trimIndent())
        session.replaceLibraries(listOf(LogicLibraryInput(archive, published.sha256)))
        val imported = session.check(listOf(client), listOf(clientRoot))
        val entry = assertNotNull(imported.effectExecutionEntry("use.client"))
        assertFalse(entry.mayEscape)
        val target = assertIs<CheckedExternalEffectTarget>(entry.targetOf(score))
        assertNull(target.sourceInterface.access)
        assertTrue(target.sourceInterface.pure)

        session.replaceLibraries(listOf(local))
        val restored = session.check(listOf(client), listOf(clientRoot)).selectExport("use.score")
        val replayed = restored.owner.replayDependencies(restored.name).certificates.keys
        assertContains(replayed, score.child("\$publicObservation"))
        assertContains(replayed, score.child("\$purity"))

        val contents = PublishedLogicLibrary.read(local).contents
        val providerModule = contents.modules.getValue("measure")
        val step = providerModule.steps.single { it.candidate.replayName == score }
        val proofs = assertNotNull(step.effectProofs)
        val observation = assertNotNull(proofs.publicObservation)
        val projectedReturn = assertIs<LymTerm.App>(observation.computation)
        val wrongValue = projectedReturn.copy(argument = LymTerm.Literal(CoreLiteral.NatValue(42)))
        val wrongProofs = EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions, proofs.purity,
            observation.copy(computation = wrongValue))
        val changed = providerModule.copy(steps = providerModule.steps.map { if (it === step) it.copy(effectProofs = wrongProofs) else it })
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("measure" to changed)))
        val altered = Files.write(root.resolve("altered-observation.lymlib"), bytes)
        val rejected = assertFailsWith<LogicInputError> {
            session.replaceLibraries(listOf(LogicLibraryInput.localSnapshot(altered, ArtifactIdentity.content(bytes).hex)))
            session.check(listOf(client), listOf(clientRoot))
        }
        assertContains(rejected.message.orEmpty(), "type mismatch")
    }

    @Test fun composesPublishedThrowingCallsAtTheirPublicErrorBound(): Unit = CompilationSession().use { session ->
        val providerRoot = root.resolve("provider")
        fun publish(owner: String, entry: String, issue: String): LogicLibraryInput {
            val source = file("provider/$owner/Worker.lym", """
                package $owner
                private class $issue(var detail: Nat): RuntimeException("$owner")
                public fun $entry(value: Nat, fail: Bool): Nat {
                    if (fail) { throw $issue(value) }
                    return Nat.Succ(value)
                }
            """.trimIndent())
            val archive = root.resolve("$owner.lymlib")
            val digest = session.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), archive)
            Files.delete(source)
            return LogicLibraryInput.localSnapshot(archive, digest)
        }
        val first = publish("first", "write", "FirstIssue")
        val second = publish("second", "bump", "SecondIssue")
        val client = file("consumer/use/Entry.lym", """
            package use
            public import first.write
            public import second.bump
            public fun combined(value: Nat, firstFails: Bool, secondFails: Bool): Nat {
                val written = write(value, firstFails)
                return bump(written, secondFails)
            }
            public fun recover(value: Nat, firstFails: Bool, secondFails: Bool): Nat #nothrow =
                try { combined(value, firstFails, secondFails) } catch { case caught: RuntimeException => 37 }
        """.trimIndent())
        session.replaceLibraries(listOf(first, second))
        val checked = session.check(listOf(client), listOf(root.resolve("consumer")))

        val publicError = preludeName("lym.core.RuntimeException")
        val combined = assertNotNull(checked.effectExecutionEntry("use.combined"))
        val calls = listOf(checked.declarationName("use.write"), checked.declarationName("use.bump"))
        assertEquals(listOf("first.write", "second.bump"), calls.map { it.sourceDeclarationSpelling() })
        assertEquals(calls, effectTargets(combined.sir.blocks))
        assertEquals(LymTerm.Const(publicError), combined.sir.coreErrorType)
        assertTrue(combined.mayEscape)
        for ((name, spelling) in calls.zip(listOf("use.write", "use.bump"))) {
            val worker = assertNotNull(combined.calleeOf(name))
            assertTrue(worker.mayEscape)
            assertTrue(effectTerminators(worker.sir.blocks).any { it is SirEffectTerminator.Raise })
            val exported = checked.selectExport(spelling)
            assertEquals(setOf(name), exported.owner.exports)
            assertEquals(publicError, assertNotNull(exported.owner.effectInterfaceOf(name)).errorBound)
        }
        val owner = checked.modules.single()
        assertEquals(publicError, assertNotNull(owner.effectInterfaceOf(combined.sir.name)).errorBound)
        val recover = assertNotNull(checked.effectExecutionEntry("use.recover"))
        assertEquals(listOf(combined.sir.name), effectTargets(recover.sir.blocks))
        assertNull(assertNotNull(owner.effectInterfaceOf(recover.sir.name)).errorBound)
        val proof = owner.replayDependencies(recover.sir.name)
        assertContains(proof.certificates.keys, recover.sir.name.child("\$normalExits"))
        assertTrue(proof.axioms.isEmpty())
    }

    @Test fun publishedBoundMethodsKeepTheirOriginalReceiverAndDifferentErrorCarriers() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Cell.lym", """
            package api
            public class Problem(): Exception("stop")
            public class Cell(var value: Nat) {
                public fun first(issue: RuntimeException, fail: Bool): Unit #reads {} #modifies { this.value } {
                    this.value = 11
                    if (fail) { throw issue }
                }
                public fun second(issue: Problem): Unit #throws Problem #reads {} #modifies { this.value } {
                    this.value = 22
                    throw issue
                }
            }
        """.trimIndent())
        val archive = root.resolve("api.lymlib")
        CompilationSession().use { session ->
            val publication = session.publishInterface(listOf(provider), listOf(providerRoot), archive)
            Files.delete(provider)
            session.replaceLibraries(listOf(LogicLibraryInput(archive, publication.sha256)))
            val authored = """
                package client
                import api.Cell
                import api.Problem

                public fun recover(cell: Cell, other: Cell, runtime: RuntimeException, checked: Problem, fail: Bool):
                    Pair<Bool, Pair<Nat, Nat>> #nothrow #reads { cell.value, other.value } #modifies { cell.value } {
                    var receiver = cell
                    val first = receiver.first
                    val second = receiver.second
                    receiver = other
                    val same = try {
                        first(runtime, fail)
                        second(checked)
                        false
                    } catch {
                        case caught: RuntimeException => sameRef(caught, runtime)
                        case caught: Problem => sameRef(caught, checked)
                        case other: Exception => false
                    }
                    return (same, (cell.value, receiver.value))
                }

                public fun propagates(cell: Cell, issue: Problem): Unit #throws Problem {
                    val selected = cell.second
                    selected(issue)
                }
            """.trimIndent()
            val client = file("consumer/client/Use.lym", authored)
            val roots = listOf(root.resolve("consumer"))
            val checked = session.check(listOf(client), roots)
            val entry = assertNotNull(checked.effectExecutionEntry("client.recover"))
            assertFalse(entry.mayEscape)
            val terminators = effectTerminators(entry.sir.blocks).toList()
            val bindings = terminators.filterIsInstance<SirEffectTerminator.BindMethod>()
            val calls = terminators.filterIsInstance<SirEffectTerminator.InvokeBound>()
            assertEquals(2, bindings.size)
            assertEquals(2, calls.size)
            assertEquals(bindings[0].receiver, bindings[1].receiver)
            val carriers = listOf("lym.core.RuntimeException", "lym.core.Exception")
            for ((index, call) in calls.withIndex()) {
                val actual = assertNotNull(entry.invocationOf(call))
                assertTrue(actual.binding === bindings[index])
                val imported = assertIs<CheckedExternalEffectTarget>(actual.target)
                assertEquals(LName(carriers[index]), imported.publicExceptionBound)
            }
            val signed = checked.selectExport("client.recover")
            assertContains(signed.owner.replayDependencies(signed.name).certificates.keys, signed.name.child("\$normalExits"))
            val propagates = assertNotNull(checked.effectExecutionEntry("client.propagates"))
            assertTrue(propagates.mayEscape)
            assertContains(propagates.sourceInterface.contract.exceptions, LName("api.Problem"))
            client.writeText(authored.replace("#modifies { cell.value }", "#modifies { other.value }"))
            val excessive = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertContains(excessive.message.orEmpty(), "callee #modifies is not contained in the caller's entry #modifies range")
        }
    }

    @Test fun publishedBoundCompletionCarriesTheReturnedPositionAndChecksTheHandler() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Cell.lym", """
            package api
            import lym.core.*

            public class Cell(var value: Nat) {
                public fun finish(issue: RuntimeException, abort: Bool): Cell #terminating {
                    this.value = 11
                    if (abort) { throw issue }
                    return Cell(22)
                }

                public fun unchecked(issue: RuntimeException, abort: Bool): Cell #nothrow {
                    this.value = 33
                    return this
                }
            }
        """.trimIndent())
        val archive = root.resolve("api.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val dependency = LogicLibraryInput(archive, publication.sha256)
        val authored = """
            package use
            import api.Cell
            import lym.core.*

            public fun observe(cell: Cell, other: Cell, issue: RuntimeException, abort: Bool): Nat #terminating #nothrow {
                var receiver = cell
                val selected = receiver.finish
                receiver = other
                return try {
                    val actual = selected(issue, abort)
                    actual.value
                } catch {
                    case caught: RuntimeException => cell.value
                }
            }
        """.trimIndent()
        val client = file("consumer/use/Entry.lym", authored)
        val roots = listOf(root.resolve("consumer"))
        val name = client.functionName("use.observe")
        val snapshot = root.resolve("use.snapshot")
        val local = CompilationSession(listOf(dependency)).use { session ->
            val checked = session.check(listOf(client), roots)
            val entry = assertNotNull(checked.effectExecutionEntry(name.value))
            val terms = effectTerminators(entry.sir.blocks).toList()
            val binding = terms.filterIsInstance<SirEffectTerminator.BindMethod>().single()
            val invocation = terms.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            val actual = assertNotNull(entry.invocationOf(invocation))
            assertEquals(EffectCore.ambientBinders, binding.receiver.index)
            assertTrue(actual.binding === binding)
            val signed = assertIs<CheckedExternalEffectTarget>(actual.target)
            assertTrue(signed.sourceInterface.terminating)
            assertEquals(LName("api.Cell"), nominalTypeHead(signed.sourceInterface.returnType)?.name)
            assertNotNull(actual.exception)
            val saved = LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(client), roots, snapshot))
            for (unsupported in listOf(
                authored.replace("receiver.finish", "receiver.unchecked"),
                authored.replace("=> cell.value", "=> cell.unchecked(caught, abort).value"),
            )) {
                client.writeText(unsupported)
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
                assertContains(failure.message.orEmpty(), "could not establish #terminating")
            }
            saved
        }
        Files.delete(client)
        CompilationSession(listOf(dependency, local)).use { session ->
            val entry = session.checkLibraryFor(name.value).selectExport(name.value)
            val replay = entry.owner.replayDependencies(name)
            assertContains(replay.certificates.keys, name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())
        }
    }

    @Test fun publishedVirtualCompletionUsesTheActualSelectedReceiver() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Base.lym", virtualWriterProvider)
        val archive = root.resolve("api.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val dependency = LogicLibraryInput(archive, publication.sha256)
        val authored = """
            package use
            import api.Base
            import api.Box
            import lym.core.*

            public class Inherited(seed: Nat) : Base(seed)
            public class Child(seed: Nat) : Base(seed) {
                public override fun write(box: Box, n: Nat): Nat #terminating #nothrow {
                    box.value = Nat.Succ(n)
                    return box.value
                }
            }

            public fun observe(n: Nat): Pair<Pair<Nat,Nat>,Nat> #terminating #nothrow {
                val box = Box(0)
                val inherited: Base = Inherited(0)
                var receiver: Base = Child(0)
                val captured = receiver.write
                receiver = inherited
                val direct = receiver.write(box,n)
                val bound = captured(box,n)
                return ((direct,bound),box.value)
            }
        """.trimIndent()
        val source = file("consumer/use/Entry.lym", authored)
        val roots = listOf(root.resolve("consumer"))
        val slot = LName("api.Base.write")
        val name = source.functionName("use.observe")
        val snapshot = root.resolve("use.snapshot")
        val saved = CompilationSession(listOf(dependency)).use { session ->
            val base = session.checkLibraryFor("api.Base").selectExport("api.Base")
            assertTrue(assertNotNull(base.owner.effectInterfaceOf(slot)).terminating)
            val checked = session.check(listOf(source), roots)
            val entry = assertNotNull(checked.effectExecutionEntry(name.value))
            val terminators = effectTerminators(entry.sir.blocks).toList()
            val binding = terminators.filterIsInstance<SirEffectTerminator.BindMethod>().single()
            val direct = terminators.filterIsInstance<SirEffectTerminator.InvokeVirtual>().single()
            val bound = terminators.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            val directSite = assertNotNull(entry.virtualInvocationOf(direct))
            val boundSite = assertNotNull(entry.virtualInvocationOf(bound))
            assertEquals(slot, directSite.slot)
            assertEquals(slot, boundSite.slot)
            assertTrue(boundSite.binding === binding)
            assertEquals(binding.receiver, boundSite.receiver)
            assertFalse(directSite.receiver == boundSite.receiver)
            val digest = session.writeLocalBuildSnapshot(listOf(source), roots, snapshot)

            source.writeText(authored.replaceFirst("#terminating #nothrow", "#nothrow"))
            val weaker = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            assertContains(weaker.message.orEmpty(),
                "override 'use.Child.write' must preserve the declared termination guarantee of 'api.Base.write'")
            source.writeText(authored.replace("box.value = Nat.Succ(n)", "while (true) {}"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            assertContains(failure.message.orEmpty(), "use.Child.write")
            assertContains(failure.message.orEmpty(), "#terminating")
            LogicLibraryInput.localSnapshot(snapshot, digest)
        }
        Files.delete(source)
        CompilationSession(listOf(dependency, saved)).use { session ->
            val entry = session.checkLibraryFor(name.value).selectExport(name.value)
            val replay = entry.owner.replayDependencies(name)
            assertContains(replay.certificates.keys, name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())
        }
    }

    @Test fun publishedParameterVirtualCompletionUsesSignedSlot() {
        val authored = virtualWriterProvider + "\n" + """
            public class Child(seed: Nat) : Base(seed) {
                public override fun write(box: Box, n: Nat): Nat #terminating #nothrow {
                    box.value = Nat.Succ(n)
                    return box.value
                }
            }

            public fun forward(first: Base, second: Base, box: Box, n: Nat): Pair<Nat,Nat> #terminating #nothrow {
                var receiver = first
                val captured = receiver.write
                receiver = second
                val direct = receiver.write(box,n)
                val bound = captured(box,n)
                return (direct,bound)
            }
        """.trimIndent()
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Base.lym", authored)
        val archive = root.resolve("api.lymlib")
        val slot = LName("api.Base.write")
        val forward = provider.functionName("api.forward")
        val publication = CompilationSession().use { session ->
            val checked = session.check(listOf(provider), listOf(providerRoot))
            assertTrue(assertNotNull(checked.selectExport(forward.value).owner.effectInterfaceOf(slot)).terminating)
            val entry = assertNotNull(checked.effectExecutionEntry(forward.value))
            val terms = effectTerminators(entry.sir.blocks).toList()
            val binding = terms.filterIsInstance<SirEffectTerminator.BindMethod>().single()
            val direct = terms.filterIsInstance<SirEffectTerminator.InvokeVirtual>().single()
            val bound = terms.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            val directSite = assertNotNull(entry.virtualInvocationOf(direct))
            val boundSite = assertNotNull(entry.virtualInvocationOf(bound))
            assertEquals(slot, directSite.slot)
            assertEquals(slot, boundSite.slot)
            assertTrue(boundSite.binding === binding)
            assertEquals(binding.receiver, boundSite.receiver)
            assertFalse(directSite.receiver == boundSite.receiver)

            val original = session.publishInterface(listOf(provider), listOf(providerRoot), root.resolve("original.lymlib"))
            provider.writeText(authored.replace("return (direct,bound)", "return (bound,direct)"))
            val replacement = session.publishInterface(listOf(provider), listOf(providerRoot), archive)
            assertEquals(original.sha256, replacement.sha256)

            provider.writeText(authored.replaceFirst("#terminating #nothrow", "#nothrow"))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(provider), listOf(providerRoot)) }
            assertContains(failure.message.orEmpty(), slot.value)
            assertContains(failure.message.orEmpty(), "#terminating")
            replacement
        }
        Files.delete(provider)

        val dependency = LogicLibraryInput(archive, publication.sha256)
        val client = file("consumer/use/Entry.lym", """
            package use
            import api.Base
            import api.Box
            import api.Child
            import api.forward

            public fun entry(first: Base, second: Base, box: Box, n: Nat): Pair<Nat,Nat> #terminating #nothrow =
                forward(first,second,box,n)

            public fun allocate(n: Nat): Pair<Nat,Nat> #terminating #nothrow {
                val first: Base = Child(0)
                val second = Base(0)
                val box = Box(0)
                return forward(first,second,box,n)
            }
        """.trimIndent())
        val roots = listOf(root.resolve("consumer"))
        val declared = client.functionNames()
        val name = declared("use.entry")
        val snapshot = root.resolve("use.snapshot")
        val saved = CompilationSession(listOf(dependency)).use { session ->
            val checked = assertNotNull(session.check(listOf(client), roots).effectExecutionEntry(name.value))
            val target = assertIs<CheckedExternalEffectTarget>(checked.targetOf(forward))
            assertTrue(target.sourceInterface.terminating)
            assertNull(checked.calleeOf(forward))
            LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(client), roots, snapshot))
        }
        Files.delete(client)
        CompilationSession(listOf(dependency, saved)).use { session ->
            for (symbol in listOf(name, declared("use.allocate"))) {
                val entry = session.checkLibraryFor(symbol.value).selectExport(symbol.value)
                val replay = entry.owner.replayDependencies(symbol)
                assertContains(replay.certificates.keys, symbol.child("\$termination"))
                assertNull(replay.certificates[forward.child("\$termination")])
                assertTrue(replay.axioms.isEmpty())
            }
        }
    }

    @Test fun replaysVirtualCompletionThroughLoopsWithOriginalBoundReceiver() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Base.lym", virtualWriterProvider)
        val archive = root.resolve("api.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val dependency = LogicLibraryInput(archive, publication.sha256)

        val source = file("consumer/use/Entry.lym", """
            package use
            import api.Base
            import api.Box
            import lym.collections.NatRange
            import lym.core.*
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            import lym.program.iteration.*

            private fun prior(n: Nat): Nat #total = natPredecessor(n)

            public fun measured(first: Base, second: Base, box: Box, rounds: Nat): Pair<Nat,Nat> #terminating #nothrow {
                var receiver = first
                val captured = receiver.write
                receiver = second
                val active = receiver
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    active.write(box,remaining)
                    captured(box,next)
                    remaining = next
                    next = prior(remaining)
                }
                val direct = active.write(box,rounds)
                val bound = captured(box,Nat.Succ(rounds))
                return (direct,bound)
            }

            public fun finite(first: Base, second: Base, box: Box, end: Nat, early: Bool): Pair<Nat,Nat> #terminating #nothrow {
                val captured = first.write
                for (item in NatRange(0,end)) {
                    second.write(box,item)
                    captured(box,Nat.Succ(item))
                    if (early) { break }
                }
                val direct = second.write(box,end)
                val bound = captured(box,Nat.Succ(end))
                return (direct,bound)
            }

            public fun rotating(first: Base, second: Base, finalReceiver: Base, outside: Pair<Base,Nat>,
                box: Box, rounds: Nat, toggle: Bool, early: Bool): Pair<Nat,Nat> #terminating #nothrow {
                var receiver = first
                var spare = second
                var onBreak = finalReceiver
                var untouched = Pair.first(outside)
                val captured = first.write
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val active = if (early) {
                        receiver = onBreak
                        break
                    } else if (toggle) receiver else spare
                    active.write(box,remaining)
                    captured(box,next)
                    val previous = receiver
                    receiver = spare
                    spare = previous
                    remaining = next
                    next = prior(remaining)
                }
                val direct = receiver.write(box,rounds)
                val bound = captured(box,Nat.Succ(rounds))
                return (direct,bound)
            }

            public fun rotatingFinite(first: Base, second: Base, finalReceiver: Base, outside: Pair<Base,Nat>,
                box: Box, end: Nat, toggle: Bool, early: Bool): Pair<Nat,Nat> #terminating #nothrow {
                var receiver = first
                var spare = second
                val captured = first.write
                var onBreak = finalReceiver
                var untouched = Pair.first(outside)
                for (item in NatRange(0,end)) {
                    var active = receiver
                    if (toggle) { active = spare }
                    else { active = receiver }
                    val chosen = if (early) active else if (toggle) { continue } else receiver
                    val branchCall = chosen.write
                    branchCall(box,item)
                    captured(box,Nat.Succ(item))
                    val previous = receiver
                    receiver = spare
                    spare = previous
                    if (early) {
                        receiver = onBreak
                        break
                    }
                }
                val direct = receiver.write(box,end)
                val bound = captured(box,Nat.Succ(end))
                return (direct,bound)
            }
        """.trimIndent())
        val roots = listOf(root.resolve("consumer"))
        val declared = source.functionNames()
        val names = listOf(declared("use.measured"), declared("use.finite"), declared("use.rotating"), declared("use.rotatingFinite"))
        val slot = LName("api.Base.write")
        val snapshot = root.resolve("loops.snapshot")
        val saved = CompilationSession(listOf(dependency)).use { session ->
            val checked = session.check(listOf(source), roots)
            for (name in names) {
                val entry = assertNotNull(checked.effectExecutionEntry(name.value))
                val terms = effectTerminators(entry.sir.blocks).toList()
                val bindings = terms.filterIsInstance<SirEffectTerminator.BindMethod>()
                val captured = bindings.first()
                val bindsAfterTheJoin = name == declared("use.rotatingFinite")
                if (name == declared("use.rotating")) {
                    val receiverJoin = terms.filterIsInstance<SirEffectTerminator.Branch>().single { branch ->
                        nominalTypeHead(branch.joinedType)?.name == LName("api.Base") &&
                            effectTerminators(branch.whenTrue.blocks).any { it is SirEffectTerminator.LoopExit }
                    }
                    assertTrue(effectTerminators(receiverJoin.whenFalse.blocks).none { it is SirEffectTerminator.LoopExit })
                }
                val direct = terms.filterIsInstance<SirEffectTerminator.InvokeVirtual>()
                val bound = terms.filterIsInstance<SirEffectTerminator.InvokeBound>()
                assertEquals(if (bindsAfterTheJoin) 2 else 1, bindings.size)
                assertEquals(if (bindsAfterTheJoin) 1 else 2, direct.size)
                assertEquals(if (bindsAfterTheJoin) 3 else 2, bound.size)
                for (invoke in direct) {
                    val site = assertNotNull(entry.virtualInvocationOf(invoke))
                    assertEquals(slot, site.slot)
                    assertFalse(captured.receiver == site.receiver)
                }
                val usedBindings = bound.map { invoke ->
                    val site = assertNotNull(entry.virtualInvocationOf(invoke))
                    assertEquals(slot, site.slot)
                    val binding = assertNotNull(site.binding)
                    assertTrue(bindings.any { it === binding })
                    assertEquals(binding.receiver, site.receiver)
                    binding
                }
                assertTrue(bindings.all { binding -> usedBindings.any { it === binding } })
            }
            val positive = LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(source), roots, snapshot))
            val unadmitted = Files.readString(source).replaceFirst("if (toggle) receiver else spare", "if (toggle) receiver else untouched")
            source.writeText(unadmitted)
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            val message = rejected.message.orEmpty()
            assertContains(message, "receiver")
            assertTrue("#nothrow" in message || "#terminating" in message, message)
            positive
        }
        val steps = PublishedLogicLibrary.read(saved).contents.modules.getValue("use").steps
        for ((entry, rule) in listOf(
            "use.finite" to "linkedWorkerLoopNormalFromEntryWith",
            "use.rotatingFinite" to "linkedWorkerLoopNormalObservingAt",
        )) {
            val finite = steps.single { it.candidate.replayName == declared(entry) }
            val normal = assertNotNull(finite.effectProofs?.normalExits)
            val normalDependencies = termDependencies(normal.term, null)
            assertContains(normalDependencies, preludeName("lym.program.semantics.callable.$rule"))
            assertFalse(declared(entry).child("\$termination") in normalDependencies)
        }
        Files.delete(source)
        CompilationSession(listOf(dependency, saved)).use { session ->
            for (name in names) {
                val entry = session.checkLibraryFor(name.value).selectExport(name.value)
                val replay = entry.owner.replayDependencies(name)
                assertContains(replay.certificates.keys, name.child("\$termination"))
                assertContains(replay.certificates.keys, name.child("\$normalExits"))
                assertTrue(replay.axioms.isEmpty())
            }
        }
    }

    @Test fun replaysTheReceiverRestoredByCleanupOnBothLoopEdges() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Base.lym", virtualWriterProvider)
        val archive = root.resolve("api.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)

        val authored = """
            package use
            import api.Base
            import api.Box
            import lym.collections.NatRange
            import lym.core.*
            import lym.program.iteration.*

            public fun carry(first: Base, spare: Base, third: Base, outside: Pair<Base,Nat>,
                box: Box, end: Nat, early: Bool): Nat #terminating #nothrow {
                val untouched = Pair.first(outside)
                var receiver = first
                var standby = spare
                var replacement = third
                for (item in NatRange(0,end)) {
                    receiver.write(box,item)
                    try {
                        receiver = standby
                        if (early) { break }
                        continue
                    } finally {
                        receiver.write(box,Nat.Succ(item))
                        receiver = replacement
                        replacement = standby
                        standby = first
                    }
                }
                return receiver.write(box,end)
            }
        """.trimIndent()
        val source = file("consumer/use/Cleanup.lym", authored)
        val roots = listOf(root.resolve("consumer"))
        CompilationSession(listOf(LogicLibraryInput(archive, publication.sha256))).use { session ->
            val checked = session.check(listOf(source), roots)
            val entry = assertNotNull(checked.effectExecutionEntry("use.carry"))
            val loop = effectTerminators(entry.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
            val cleanup = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
            val receiverSlot = loop.initial.indexOf(SirValue.Local(EffectCore.ambientBinders))
            val replacementSlot = loop.initial.indexOf(SirValue.Local(EffectCore.ambientBinders + 2))
            assertTrue(receiverSlot >= 0 && replacementSlot >= 0)
            val completed = assertIs<SirEffectTerminator.Return>(cleanup.cleanup.blocks.last().end)
            val back = assertNotNull(cleanup.transfers.loopBack).outerState
            val leave = assertNotNull(cleanup.transfers.loopExit).outerState
            assertEquals(completed.state[back[receiverSlot]], completed.state[leave[receiverSlot]])
            assertNotEquals(completed.state[back[receiverSlot]], completed.state[back[replacementSlot]])
            val finalizerCall = effectTerminators(cleanup.cleanup.blocks).filterIsInstance<SirEffectTerminator.InvokeVirtual>().single()
            assertEquals(LName("api.Base.write"), assertNotNull(entry.virtualInvocationOf(finalizerCall)).slot)

            val selected = checked.selectExport("use.carry")
            val replay = selected.owner.replayDependencies(selected.name)
            assertContains(replay.certificates.keys, selected.name.child("\$normalExits"))
            assertContains(replay.certificates.keys, selected.name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())

            source.writeText(authored.replace("receiver = replacement", "receiver = untouched"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), roots) }
            val message = rejected.message.orEmpty()
            assertContains(message, "receiver")
            assertTrue("#nothrow" in message || "#terminating" in message, message)
        }
    }

    @Test fun replaysHeapPostsOfTheActualPublishedBoundReceiver() {
        val providerRoot = root.resolve("provider")
        val provider = file("provider/api/Writer.lym", """
            package api
            import lym.collections.array.*
            import lym.core.*
            import lym.math.nat.plus

            public class Receipt(var written: Nat)

            public class Writer(val marker: Nat) {
                public fun put(xs: MutableArray<Nat,3>, i: Index<3>, issue: RuntimeException, fail: Bool): Receipt
                    #terminating #reads { xs[i] } #modifies { xs[i] }
                    #ensures { xs.getIndexed(i) == plus(old(xs.getIndexed(i)),this.marker) } {
                    if (fail) {
                        xs.setIndexed(i, 3)
                        throw issue
                    }
                    xs.setIndexed(i, plus(xs.getIndexed(i),this.marker))
                    return Receipt(this.marker)
                }
            }
        """.trimIndent())
        val archive = root.resolve("api.lymlib")
        val publication = CompilationSession().use { it.publishInterface(listOf(provider), listOf(providerRoot), archive) }
        Files.delete(provider)
        val dependency = LogicLibraryInput(archive, publication.sha256)
        val authored = """
            package use
            import api.Receipt
            import api.Writer
            import lym.collections.array.*
            import lym.core.*
            import lym.math.nat.plus

            public fun observe(writer: Writer, other: Writer, xs: MutableArray<Nat,3>, i: Index<3>,
                issue: RuntimeException, otherIssue: Exception, fail: Bool, raiseOther: Bool): Nat
                #throws Exception #terminating #modifies { xs[i] }
                #ensures { xs.getIndexed(i) == plus(old(xs.getIndexed(i)),writer.marker) } {
                if (raiseOther) { throw otherIssue }
                var receiver = writer
                val put = receiver.put
                receiver = other
                val entryValue = xs.getIndexed(i)
                return try {
                    val receipt = put(xs, i, issue, fail)
                    receipt.written
                } catch {
                    case caught: RuntimeException => { xs.setIndexed(i, plus(entryValue,writer.marker)); writer.marker }
                }
            }

            public fun observeAfterWrite(writer: Writer, xs: MutableArray<Nat,3>, i: Index<3>, issue: RuntimeException): Unit
                #terminating #reads { xs[i] } #modifies { xs[i] } {
                val put = writer.put
                xs.setIndexed(i, 7)
                ghost val callEntry = xs.snapshot()
                put(xs, i, issue, false)
                check { xs.getIndexed(i) == plus(callEntry.getIndexed(i),writer.marker) }
            }
        """.trimIndent()
        val client = file("consumer/use/Entry.lym", authored)
        val roots = listOf(root.resolve("consumer"))
        val snapshot = root.resolve("use.snapshot")
        val local = CompilationSession(listOf(dependency)).use { session ->
            val checked = session.check(listOf(client), roots)
            val entry = assertNotNull(checked.effectExecutionEntry("use.observe"))
            assertEquals(LymTerm.Const(preludeName("lym.core.Exception")), entry.sir.coreErrorType)
            assertIs<SirHeapPost>(entry.sourceInterface.postconditions.single())
            val terms = effectTerminators(entry.sir.blocks).toList()
            val binding = terms.filterIsInstance<SirEffectTerminator.BindMethod>().single()
            val invocation = terms.filterIsInstance<SirEffectTerminator.InvokeBound>().single()
            val selected = assertNotNull(entry.invocationOf(invocation))
            assertEquals(EffectCore.ambientBinders, binding.receiver.index)
            assertTrue(selected.binding === binding)
            val target = assertIs<CheckedExternalEffectTarget>(selected.target)
            assertEquals(preludeName("lym.core.RuntimeException"), target.publicExceptionBound)
            assertEquals(LName("api.Receipt"), nominalTypeHead(target.sourceInterface.returnType)?.name)
            assertIs<SirHeapPost>(target.sourceInterface.postconditions.single())
            assertTrue(terms.filterIsInstance<SirEffectTerminator.ReadField>().any { it.field.owner == LName("api.Receipt") })
            val saved = LogicLibraryInput.localSnapshot(snapshot, session.writeLocalBuildSnapshot(listOf(client), roots, snapshot))
            client.writeText(authored.replace("val receipt = put(xs, i, issue, fail)", "val receipt = writer.put(xs, i, issue, fail)"))
            val named = assertNotNull(session.check(listOf(client), roots).effectExecutionEntry(entry.name.value))
            assertTrue(effectTerminators(named.sir.blocks).any { it is SirEffectTerminator.Invoke && it.target == LName("api.Writer.put") })
            client.writeText(authored.replace("xs.setIndexed(i, plus(entryValue,writer.marker)); ", ""))
            val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertContains(failure.message.orEmpty(), "could not establish #ensures")
            client.writeText(authored.replace("xs.setIndexed(i, 7)\n    ghost val callEntry = xs.snapshot()",
                "ghost val callEntry = xs.snapshot()\n    xs.setIndexed(i, 7)"))
            val stale = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertContains(stale.message.orEmpty(), "prove the heap assertion")
            saved
        }
        Files.delete(client)
        CompilationSession(listOf(dependency, local)).use { session ->
            val checked = session.checkLibraryFor("use.observe")
            val entry = checked.selectExport("use.observe")
            val name = entry.name
            val replay = entry.owner.replayDependencies(name)
            assertContains(replay.certificates.keys, name.child("\$heapPost\$0"))
            assertTrue(replay.axioms.isEmpty())
            val actualEntry = checked.selectExport("use.observeAfterWrite")
            val afterWrite = actualEntry.name
            val entryReplay = actualEntry.owner.replayDependencies(afterWrite)
            assertContains(entryReplay.certificates.keys, afterWrite.child("\$termination"))
            assertTrue(entryReplay.axioms.isEmpty())
        }
    }

    @Test fun signsTheDeclaredExceptionSetSeparatelyFromItsCommonCarrier() {
        val providerRoot = root.resolve("provider")
        val authored = """
            package api
            public class Missing(): Exception("missing")
            public class Broken(): Exception("broken")
            public class Unexpected(): Exception("unexpected")
            public type AlsoMissing = Missing

            public fun choose(flag: Bool): Nat #throws { Missing, Broken, AlsoMissing } {
                if (flag) { throw Missing() }
                throw Broken()
            }
        """.trimIndent()
        val source = file("provider/api/Choose.lym", authored)
        val archive = root.resolve("api.lymlib")
        val snapshot = root.resolve("api.snapshot")
        val inputs = CompilationSession().use { session ->
            val published = session.publishInterface(listOf(source), listOf(providerRoot), archive)
            val local = session.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), snapshot)
            LogicLibraryInput(archive, published.sha256) to LogicLibraryInput.localSnapshot(snapshot, local)
        }
        source.writeText(authored.replace("throw Broken()", "throw Unexpected()"))
        val wrongProvider = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(wrongProvider.message.orEmpty(), "'api.Unexpected' escape outside its declared #throws bound")
        Files.delete(source)

        val clientRoot = root.resolve("client")
        val forwarded = """
            package use
            import api.Broken
            import api.Missing
            public import api.choose
            public fun forward(flag: Bool): Nat #throws { Missing, Broken } = choose(flag)
            public fun recoverMissing(flag: Bool): Nat #throws Broken =
                try { choose(flag) } catch { case issue: Missing => 0 }
        """.trimIndent()
        val client = file("client/use/Forward.lym", forwarded)
        for (input in listOf(inputs.first, inputs.second)) {
            CompilationSession(listOf(input)).use { session ->
                val checked = session.check(listOf(client), listOf(clientRoot))
                val provider = checked.selectExport("use.choose")
                val signed = assertNotNull(provider.owner.effectInterfaceOf(provider.name))
                assertEquals(listOf("api.Broken", "api.Missing", "lym.core.RuntimeException").map(::LName), signed.contract.exceptions)
                assertEquals(preludeName("lym.core.Exception"), signed.errorBound)
                val caller = checked.selectExport("use.forward")
                assertEquals(signed.contract.exceptions, assertNotNull(caller.owner.effectInterfaceOf(caller.name)).contract.exceptions)
                val recovered = checked.selectExport("use.recoverMissing")
                assertEquals(listOf(LName("api.Broken"), preludeName("lym.core.RuntimeException")),
                    assertNotNull(recovered.owner.effectInterfaceOf(recovered.name)).contract.exceptions)
            }
        }
        client.writeText(forwarded.replace("#throws { Missing, Broken }", "#throws Missing"))
        val wrongClient = assertFailsWith<LogicDiagnostic> {
            CompilationSession(listOf(inputs.first)).use { it.check(listOf(client), listOf(clientRoot)) }
        }
        assertContains(wrongClient.message.orEmpty(), "'api.Broken' escape outside its declared #throws bound")
    }

    private fun assertCaughtInterface(checked: CheckedCompilation, export: String) {
        val selected = checked.selectExport(export)
        val authored = assertNotNull(selected.owner.effectInterfaceOf(selected.name))
        val bool = LymTerm.Const(CorePrelude.BOOL)
        assertEquals(LymTerm.Pi("fail", bool, authored.returnType), authored.type)
        assertEquals(authored.type, selected.owner.typeOf(selected.name))
        assertEquals(listOf("fail"), authored.parameterNames)
        assertTrue(authored.noThrow)
        assertNull(authored.errorBound)
    }

    private fun file(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text)
    }

    private val virtualWriterProvider = """
        package api
        import lym.core.*

        public class Box(var value: Nat)
        public open class Base(val marker: Nat) {
            public open fun write(box: Box, n: Nat): Nat #terminating #nothrow {
                box.value = n
                return n
            }
        }
    """.trimIndent()

    // The source of CheckedCaughtFieldEntryTest.aBoundedHandlerReadsTheHeapAfterTheActualThrow.
    private val caughtField = """
        class Cell(var value: Nat, var spare: Nat)
        class Failure(): Exception("caught")

        fun setCaught(cell: Cell, issue: Failure, fail: Bool): Nat #nothrow
            #reads {cell.value} #modifies {cell.value}
            #ensures {cell.value == result}
            #ensures {cell.spare == old(cell.spare)} {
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

        public fun main(fail: Bool): Pair<Nat,Pair<Nat,Nat>> #nothrow {
            val cell = Cell(9,17)
            val issue = Failure()
            val observed = setCaught(cell,issue,fail)
            return (observed,(cell.value,cell.spare))
        }
    """.trimIndent()

    private val cellEntry = """
        package boundary
        class Cell(var value: Nat)
        fun update(cell: Cell,value: Nat): Nat {
            cell.value = value
            return cell.value
        }
        public fun main(value: Nat): Nat {
            val cell = Cell(9)
            return update(cell,value)
        }
    """.trimIndent()
}
