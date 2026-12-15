package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.artifact.CoreTermCodec
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.termDependencies
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.CheckedExternalEffectTarget
import lymc.installation.EffectProofs
import lymc.signature.preludeName
import lymc.sir.EffectCore
import lymc.sir.SirEffectProofDirective
import lymc.sir.SirEffectTerminator
import lymc.sir.SirLoopControl
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import org.junit.jupiter.api.io.TempDir

class EffectTerminationTest {
    @TempDir lateinit var root: Path

    @Test fun aConstructorBranchChecksTheSelectedVersionOfAMutableCounter() {
        val source = root.resolve("cursor").createDirectories().resolve("Case.lym")
        val program = """
            package cursor
            import lym.core.*
            import lym.math.nat.order.*
            public fun previous(count: Nat, other: Nat): Nat #nothrow {
                var cursor = count
                when (cursor) {
                    case Nat.Zero => { return 0 }
                    case Nat.Succ(rest) => {
                        check { Lt<rest,cursor> } by proof { @exact(ltSucc(rest)) }
                        cursor = rest
                        return cursor
                    }
                }
            }
        """.trimIndent()
        fun check(text: String) = CompilationSession().use { session ->
            source.writeText(text)
            session.check(listOf(source), listOf(root)).selectExport("cursor.previous")
        }
        val entry = check(program)
        assertTrue(entry.owner.replayDependencies(entry.name).axioms.isEmpty())
        val assertion = "check { Lt<rest,cursor> }"
        for (replacement in listOf("check { Lt<rest,other> }", "cursor = rest\n                $assertion")) {
            val rejected = assertFailsWith<IllegalArgumentException> { check(program.replace(assertion, replacement)) }
            assertContains(rejected.message.orEmpty(), "type mismatch")
        }
    }

    @Test fun projectsThreeValueGuaranteesFromTheSameCompletedRun() {
        val source = root.resolve("valueposts").createDirectories().resolve("Result.lym")
        val authored = """
            package valueposts
            import lym.core.*
            public class Cell(var count: Nat, var spare: Nat)
            public fun advance(seed: Nat,initial: Nat,spare: Nat): Pair<Nat,Pair<Nat,Nat>> #terminating #nothrow
                #ensures { result.first == seed } by proof { @assumption() }
                #ensures { result.second.first == Nat.Succ(initial) } by proof { @assumption() }
                #ensures { result.second.second == spare } by proof { @assumption() } {
                val cell = Cell(initial,spare)
                cell.count = Nat.Succ(cell.count)
                return (seed,(cell.count,cell.spare))
            }
        """.trimIndent()
        val name = source.functionName("valueposts.advance", authored)
        val snapshot = root.resolve("values.snapshot")
        source.writeText(authored)
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val input = LogicLibraryInput.localSnapshot(snapshot, digest)
        Files.delete(source)
        val module = PublishedLogicLibrary.read(input).contents.modules.getValue("valueposts")
        val stored = assertNotNull(module.steps.single { it.candidate.replayName == name }.effectProofs)
        assertEquals(3, stored.postconditions.size)
        for (proof in stored.postconditions) {
            assertContains(termDependencies(proof, null), name.child("\$termination"))
        }
        CompilationSession(listOf(input)).use { session ->
            val replay = session.checkLibraryFor(name.value).selectExport(name.value).owner.replayDependencies(name)
            for (index in 0..2) assertContains(replay.certificates.keys, name.child("\$valuePost\$$index"))
            assertTrue(replay.axioms.isEmpty())
        }

        val wrongReturns = listOf(
            "return (seed," to "return (Nat.Succ(seed),",
            "cell.count = Nat.Succ(cell.count)" to "cell.count = cell.count",
            "Cell(initial,spare)" to "Cell(initial,Nat.Succ(spare))",
        )
        CompilationSession().use { session ->
            for ((before, after) in wrongReturns) {
                source.writeText(authored.replace(before, after))
                val rejected = assertFailsWith<IllegalArgumentException> { session.check(listOf(source), listOf(root)) }
                assertContains(rejected.message.orEmpty(), "could not establish #ensures")
            }
        }
    }

    @Test fun checksTheActualSmallerCallbackOfADependentResult() {
        val source = root.resolve("measuredclosure").createDirectories().resolve("Copies.lymx")
        val authored = """
            package measuredclosure
            import lym.core.*
            import lym.logic.And
            import lym.math.nat.order.ltSucc
            import lym.program.computation.*
            import lym.program.identity.Fn
            import lym.program.linking.*
            import lym.program.semantics.*
            import lym.program.semantics.callable.*

            public inductive class Copies<A: Type, n: Nat>: Type {
                case empty: Copies<A, Nat.Zero>
                case prepend<k: Nat>(head: A, tail: Copies<A, k>): Copies<A, Nat.Succ(k)>
            }

            public ghost fun copies<A: Type>(n: Nat, seed: A): Copies<A,n> #transparent = when (n) {
                case Nat.Zero => Copies.empty<A>
                case Nat.Succ(k) => Copies.prepend<A,k>(seed,copies(k,seed))
            }

            public type Callback(A: Type) = ClosureHandle<Nat,{ n: Nat -> Copies<A,n> },Nothing>
            public type Table = List<PublishedCode.{0}<Unit,Nothing>>
            public type State(table: Table) = EntryState.{0}<Unit,Nothing,table>

            public ghost fun next<A: Type>(k: Nat,seed: A,tail: Copies<A,k>): Computation<Unit,Nothing,Copies<A,Nat.Succ(k)>> #transparent =
                Computation.done<Unit,Nothing,Copies<A,Nat.Succ(k)>>(Copies.prepend<A,k>(seed,tail))

            public ghost fun worker<A: Type>(selected: Callback<A>,seed: A,n: Nat): Computation<Unit,Nothing,Copies<A,n>> #transparent = when (n) {
                case Nat.Zero => Computation.done<Unit,Nothing,Copies<A,Nat.Zero>>(Copies.empty<A>)
                case Nat.Succ(k) => Computation.bind<Unit,Nothing,Copies<A,k>,Copies<A,Nat.Succ(k)>>(callClosureIn.{0,0,0}<Unit,Nothing,Nothing,Nat,{ i: Nat -> Copies<A,i> }>(selected,k),{ tail -> next(k,seed,tail) })
            }

            public ghost fun observed<A: Type>(table: Table,n: Nat,seed: A,before: State<table>,out: Exit<Nothing,Copies<A,n>>,after: State<table>): Prop #transparent = when (out) {
                case Exit.ok(value) => And<value == copies(n,seed),after == before>
                case Exit.failed(_) => False
            }

            public theorem completesActualCopies<A: Type,table: Table,base: LinkedRegistry.{0}<Unit,Nothing,table>,wrapped: Callback<A>,
                raw: Fn.{0,0,0}<Unit,Nat,{ n: Nat -> Copies<A,n> }>,seed: A>(
                invokes: (n: Nat) -> callClosureIn.{0,0,0}<Unit,Nothing,Nothing,Nat,{ i: Nat -> Copies<A,i> }>(wrapped,n) == Computation.invoke<Unit,Nothing,Nat,{ i: Nat -> Copies<A,i> }>(raw,n),
                chosen: SelectedWorkerFrom.{0}<Unit,Nothing,table,Nat,{ n: Nat -> Copies<A,n> },raw,{ n: Nat -> worker(wrapped,seed,n) },base>,
                n: Nat,at: State<table>,entry: LinkedCompletionGrowth.{0}<Unit,Nothing,table,base,at>):
                LinkedClosureCompletionAt.{0,0,0}<Unit,Nothing,Nothing,Nat,{ i: Nat -> Copies<A,i> },table,wrapped,n,at,observed(table,n,seed,at)> by proof {
                @exact({
                    val Returns = { i: Nat -> Copies<A,i> }
                    val measure = { i: Nat -> i }
                    val ready = { _: Nat,_: State<table> -> Unit }
                    val post = { i: Nat,before: State<table>,_: Unit -> observed(table,i,seed,before) }
                    val run = { i: Nat -> worker(wrapped,seed,i) }
                    linkedMeasuredClosureCompletion.{0,0,0,0}<Unit,Nothing,Nothing,Nat,Returns,table,wrapped,raw,run,base>(
                        measure,ready,post,invokes,chosen,{ i -> when (i) {
                        case Nat.Zero => { before,_,_,_ ->
                            doneCompletion(m = entryMachine<Unit,Nothing>(table),post = observed(table,Nat.Zero,seed,before),
                                value = Copies.empty<A>,state = before,holds = And(eqRefl(Copies.empty<A>),eqRefl(before))) }
                        case Nat.Succ(k) => { before,growth,_,smaller -> {
                            val previous = smaller(k,before,ltSucc(k),growth,Unit.unit)
                            bindCompletionWithPost(m = entryMachine<Unit,Nothing>(table),known = observed(table,k,seed,before),
                                post = observed(table,Nat.Succ(k),seed,before),
                                first = callClosureIn.{0,0,0}<Unit,Nothing,Nothing,Nat,Returns>(wrapped,k),next = { tail: Copies<A,k> -> next(k,seed,tail) },
                                before = before,completed = previous,continues = { tail,reached,known ->
                                    doneCompletion(m = entryMachine<Unit,Nothing>(table),post = observed(table,Nat.Succ(k),seed,before),
                                        value = Copies.prepend<A,k>(seed,tail),state = reached,
                                        holds = And(congrArg({ part: Copies<A,k> -> Copies.prepend<A,k>(seed,part) },tail,copies(k,seed),known.left),known.right))
                                },fails = { _,_,impossible -> impossible })
                        } }
                    } },n,at,entry,Unit.unit)
                })
            }
        """.trimIndent()
        source.writeText(authored)
        CompilationSession().use { session ->
            val selected = session.check(listOf(source), listOf(root)).selectExport("measuredclosure.completesActualCopies")
            val evidence = assertNotNull(selected.owner.localDeclarationEvidence(selected.name))
            assertTrue(evidence.localProofAvailable)
            assertTrue(evidence.trustedAxioms.isEmpty())
        }

        source.writeText(authored.replace("smaller(k,before,ltSucc(k)", "smaller(Nat.Succ(k),before,ltSucc(k)"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "type mismatch")
        assertContains(failure.message.orEmpty(), "lym.math.nat.order.Lt")
    }

    @Test fun framesTheSameFieldOnlyAcrossSeparatedReceivers() {
        val source = root.resolve("frames").createDirectories().resolve("Keep.lym")
        val premise = "#requires static { apart: sameRef(left,right) == false }"
        val authored = """
            package frames
            import lym.core.*
            public class Cell(var value: Nat)
            public fun keep(left: Cell, right: Cell, n: Nat): Unit #terminating #nothrow
                $premise #reads {} #modifies { left.value }
                #ensures { right.value == old(right.value) }
                #ensures { Eq<Nat,right.value,old(right.value)> } { left.value = n }
            public fun other(left: Cell, right: Cell, n: Nat): Unit #terminating #nothrow
                $premise #reads {} #modifies { right.value }
                #ensures { left.value == old(left.value) } { right.value = n }
        """.trimIndent()
        source.writeText(authored)
        val declared = source.functionNames()
        val snapshot = root.resolve("frames.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
            for (entry in listOf("frames.keep", "frames.other")) {
                val name = declared(entry)
                val replay = session.checkLibraryFor(entry).selectExport(entry).owner.replayDependencies(name)
                if (entry == "frames.keep") assertContains(replay.certificates.keys, name.child("\$heapPost\$1"))
                assertTrue(replay.axioms.isEmpty())
            }
        }
        source.writeText(authored.replace(premise, ""))
        val failure = assertFailsWith<IllegalArgumentException> { CompilationSession().use { it.check(listOf(source), listOf(root)) } }
        assertContains(failure.message.orEmpty(), "could not establish #ensures")
    }

    @Test fun measuredRecursionReplaysBothActualDecreases() {
        val source = root.resolve("measured").createDirectories().resolve("Count.lym")
        val authored = """
            package measured
            import lym.collections.array.*
            import lym.core.*
            import lym.math.nat.order.*

            public class Receipt(var written: Nat)

            mutual {
                public fun count(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => 0
                    case Succ(smaller) => {
                        val step = check { natLe(Nat.Succ(smaller),Nat.Succ(smaller)) } by proof {
                            @exact(natLeReflexive(Nat.Succ(smaller)))
                        }
                        count(smaller)
                        count(smaller)
                    }
                }
            }

            mutual {
                public fun fill(n: Nat, xs: MutableArray<Nat,3>, i: Index<3>): Receipt
                    #terminating #nothrow #decreases { n } #reads {} #modifies { xs[i] }
                    #ensures { xs.getIndexed(i) == 5 } = when (n) {
                    case Zero => {
                        xs.setIndexed(i, 5)
                        Receipt(5)
                    }
                    case Succ(smaller) => {
                        check { natLe(Nat.Succ(smaller),Nat.Succ(smaller)) } by proof {
                            @exact(natLeReflexive(Nat.Succ(smaller)))
                        }
                        fill(smaller, xs, i)
                    }
                }
            }
        """.trimIndent()
        source.writeText(authored)
        val snapshot = root.resolve("measured.lymlib")
        val digest = CompilationSession().use { session ->
            session.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot)
        }
        val library = LogicLibraryInput.localSnapshot(snapshot, digest)
        CompilationSession(listOf(library)).use { session ->
            val checked = session.checkLibraryFor("measured.count")
            val (entry, owner) = checked.selectExport("measured.count")
            owner.replay(entry)
            assertNotNull(owner.localDeclarationEvidence(entry.child("\$termination")))
            val fill = checked.declarationName("measured.fill")
            owner.replay(fill)
            assertNotNull(owner.localDeclarationEvidence(fill.child("\$heapPost\$0")))
        }
        val call = "count(smaller)"
        val second = authored.lastIndexOf(call)
        source.writeText(authored.replaceRange(second, second + call.length, "count(n)"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "needs evidence that its actual measure decreases")
    }

    @Test fun aComputedSmallerArgumentKeepsItsDefinitionWithoutAnIndexedResultOrPrecondition() {
        val source = root.resolve("smaller").createDirectories().resolve("Step.lym")
        val body = """
            package smaller
            import lym.core.*
            import lym.math.nat.order.*
            public fun step(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                case Zero => 0
                case Succ(k) => when (k) {
                    case Zero => 1
                    case Succ(j) => {
                        check { Lt<Nat.Succ(j), Nat.Succ(Nat.Succ(j))> } by proof { @exact(ltSucc(Nat.Succ(j))) }
                        step(Nat.Succ(j))
                    }
                }
            }
        """.trimIndent()
        CompilationSession().use { session ->
            source.writeText(body)
            val (name, owner) = session.check(listOf(source), listOf(root)).selectExport("smaller.step")
            assertTrue(assertNotNull(owner.localDeclarationEvidence(name.child("\$termination"))).trustedAxioms.isEmpty())
            source.writeText(body.replace("step(Nat.Succ(j))", "step(Nat.Succ(Nat.Succ(j)))"))
            val rejected = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertContains(rejected.message.orEmpty(), "actual measure decreases")
        }
    }

    @Test fun measuredGroupClosesEveryCallPremiseAtTheActualSelectedWorkers() {
        val source = root.resolve("joint").createDirectories().resolve("Proof.lym")
        val authored = """
            package joint
            import lym.core.*
            import lym.math.nat.order.*

            mutual {
                public fun first(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => 0
                    case Succ(k) => {
                        check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
                        val a = third(k)
                        val b = first(k)
                        second(k, Nat.Succ(a))
                        second(k, b)
                    }
                }
                public fun second(n: Nat, seed: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => seed
                    case Succ(k) => {
                        check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
                        third(k)
                    }
                }
                public fun third(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => 1
                    case Succ(k) => {
                        check { Lt<k, Nat.Succ(k)> } by proof { @exact(ltSucc(k)) }
                        first(k)
                    }
                }
            }
        """.trimIndent()
        source.writeText(authored)
        val snapshot = root.resolve("peers.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        Files.delete(source)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { session ->
            val checked = session.checkLibraryFor("joint.first")
            val members = listOf("first", "second", "third").map { checked.declarationName("joint.$it") }
            val owner = checked.selectExport("joint.first").owner
            fun dependencies(name: LName): Set<LName> {
                val certificate = assertNotNull(owner.localDeclarationEvidence(name))
                assertTrue(certificate.localProofAvailable)
                assertTrue(certificate.trustedAxioms.isEmpty())
                return termDependencies(certificate.type, null)
            }
            val below = LName("lym.program.semantics.callable.LinkedRankedWorkerBelow")
            val group = dependencies(members.first().child("\$groupBelow"))
            assertContains(group, below)
            assertContains(group, LName("lym.logic.wellfounded.AccessibilityTree"))
            for (name in members) {
                owner.replay(name)
                assertTrue(assertNotNull(owner.effectInterfaceOf(name)).terminating)
                assertContains(dependencies(name.child("\$terminationStep")), below)
                val final = dependencies(name.child("\$termination"))
                assertFalse(below in final)
                assertContains(final, LName("lym.program.semantics.HasCompletion"))
                assertContains(final, LName("lym.program.semantics.callable.SelectedWorkerFrom"))
                assertTrue(final.containsAll(members))
            }
        }
        source.writeText(authored.replace("second(k, b)", "second(b, k)"))
        val failure = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(failure.message.orEmpty(), "needs evidence that its actual measure does not increase")
    }

    @Test fun measuredGroupAcceptsAProvenBoundOnlyOnLaterMembers() {
        val source = root.resolve("phasebounds").createDirectories().resolve("Bounds.lym")
        val authored = """
            package phasebounds

            import lym.core.*
            import lym.math.nat.order.*

            mutual {
                public fun start(n: Nat, k: Nat): Nat #terminating #nothrow
                    #requires static { natLe(k,n) } #decreases { n } = pass(k)
                public fun strict(n: Nat, k: Nat): Nat #terminating #nothrow
                    #requires static { Lt<k,n> } #decreases { n } = pass(k)
                public fun pass(n: Nat): Nat #terminating #nothrow #decreases { n } = when (n) {
                    case Zero => 0
                    case Succ(k) => {
                        check { natLe(k,k) } by proof { @exact(natLeReflexive(k)) }
                        start(k, k)
                    }
                }
            }
        """.trimIndent()
        source.writeText(authored)
        CompilationSession().use { session ->
            val checked = session.check(listOf(source), listOf(root))
            for (method in listOf("start", "strict", "pass")) {
                val (name, owner) = checked.selectExport("phasebounds.$method")
                assertTrue(assertNotNull(owner.localDeclarationEvidence(name.child("\$termination"))).trustedAxioms.isEmpty())
            }
        }
        fun reject(change: String, diagnostic: String) {
            source.writeText(change)
            val failure = assertFailsWith<IllegalArgumentException> {
                CompilationSession().use { it.check(listOf(source), listOf(root)) }
            }
            assertContains(failure.message.orEmpty(), diagnostic)
        }
        reject(authored.replace("natLe(k,n)", "natLe(n,k)"), "actual measure does not increase")
        reject(authored.replace("check { natLe(k,k) } by proof { @exact(natLeReflexive(k)) }", ""),
            "missing static evidence for precondition")
    }

    @Test fun discardedSourceDoesNotConsumeHeapSnapshotIdentities() {
        val source = root.resolve("points").createDirectories().resolve("Keep.lym")
        val authored = """
            package points
            import lym.collections.array.*
            import lym.core.*

            private type Observed(value: Nat) = Nat
            public fun keep(xs: MutableArray<Nat,3>, i: Index<3>, j: Index<3>, choose: Bool): Nat #terminating #nothrow {
                if (choose) {
                    ghost val first: Observed<xs.getIndexed(i)> = 0
                    return xs.getIndexed(i)
                    ghost val unreachable = xs.snapshot()
                } else {
                    ghost val second: Eq<Nat,xs.getIndexed(i),xs.getIndexed(i)> = eqRefl(xs.getIndexed(i))
                    return xs.getIndexed(i)
                }
            }
        """.trimIndent()
        source.writeText(authored)
        val snapshot = root.resolve("points.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val module = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(snapshot, digest)).contents.modules.getValue("points")
        val keep = module.functionName("points.keep")
        val worker = module.steps.single { it.candidate.replayName == keep }
        val sir = assertIs<DeclarationCandidate.EffectProgram>(worker.candidate).sir
        val choice = effectTerminators(sir.blocks).filterIsInstance<SirEffectTerminator.Selection>().single()
        val ids = listOf(choice.whenTrue, choice.whenFalse).map { arm ->
            arm.blocks.flatMap { it.proofDirectives }.filterIsInstance<SirEffectProofDirective.Freeze>().single().id
        }
        assertEquals(listOf(0, 1), ids.sorted())
        assertEquals(2, effectTerminators(sir.blocks).count { it is SirEffectTerminator.ReadIndexedSlot })
        assertTrue(effectTerminators(sir.blocks).none { it is SirEffectTerminator.SnapshotIndexed })

        source.writeText(authored.replace("eqRefl(xs.getIndexed(i))", "eqRefl(xs.getIndexed(j))"))
        val wrongIndex = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertEquals(authored.lineSequence().indexOfFirst { "ghost val second" in it } + 1, wrongIndex.span.start.line)
    }

    @Test fun replaysPrivateCompletionPointsAfterRestoringAHeapProof() {
        val source = root.resolve("points").createDirectories().resolve("Keep.lym")
        source.writeText("""
            package points
            import lym.collections.array.*
            import lym.core.*
            import lym.logic.And
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*

            private fun prior(value: Nat): Nat #total = natPredecessor(value)
            public fun keep(xs: MutableArray<Nat,3>, i: Index<3>, rounds: Nat): Nat
                #terminating #nothrow #reads { xs[i] } #modifies { xs[i] }
                #ensures { Eq<Nat, xs.getIndexed(i), result> }
                #ensures { xs.getIndexed(i) == old(xs.getIndexed(i)) } {
                ghost val before: Array<Nat,3> = xs.snapshot()
                val saved = xs.getIndexed(i)
                check { Eq<Nat, xs.getIndexed(i), saved> && Eq<Nat, saved, before.getIndexed(i)> }
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining }
                    #invariant { xs.getIndexed(i) == before.getIndexed(i) } {
                    xs.setIndexed(i,saved)
                    remaining = next
                    next = prior(remaining)
                }
                return xs.getIndexed(i)
            }
        """.trimIndent())
        val snapshot = root.resolve("points.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        Files.delete(source)
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("points")
        val name = module.functionName("points.keep")
        CompilationSession(listOf(saved)).use { session ->
            val restored = session.checkLibraryFor(name.value).selectExport(name.value)
            val replay = restored.owner.replayDependencies(name)
            assertTrue(replay.certificates.keys.any { it.value.startsWith("$name.\$termination.\$completionPoint\$") })
            assertContains(replay.certificates.keys, name.child("\$heapPost\$0"))
            assertContains(replay.certificates.keys, name.child("\$heapPost\$1"))
            assertTrue(replay.certificates.keys.none { it.value.startsWith("$name.\$heapPost") &&
                ".\$completionPoint\$" in it.value })
            assertTrue(replay.axioms.isEmpty())
        }

        val worker = module.steps.single { it.candidate.replayName == name }
        val proofs = assertNotNull(worker.effectProofs)
        assertTrue(proofs.completionPoints.isNotEmpty())
        fun reject(points: List<LymTerm>) {
            val changed = EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions, proofs.purity,
                proofs.publicObservation, proofs.termination, points)
            val steps = module.steps.map { if (it === worker) it.copy(effectProofs = changed) else it }
            val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("points" to module.copy(steps = steps))))
            val corrupt = root.resolve("corrupt-points.lymlib")
            Files.write(corrupt, bytes)
            val failure = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex))).use {
                    it.checkLibraryFor(name.value)
                }
            }
            assertContains(failure.message.orEmpty(), "could not establish #terminating")
        }
        reject(proofs.completionPoints.dropLast(1))
        reject(listOf(LymTerm.Const(preludeName("lym.core.Nat"))) + proofs.completionPoints.drop(1))
    }

    @Test fun linearHeapProofsShareTheSurroundingContextAndRecheckTheirFinalStep() {
        val chain = (1..16).joinToString("\n") { "            write(xs,i,$it)" }
        val source = root.resolve("linear").createDirectories().resolve("Set.lym")
        val program = """
            package linear
            import lym.core.*
            import lym.collections.array.*

            private fun write(xs: MutableArray<Nat,3>, i: Index<3>, x: Nat): Unit #nothrow #terminating
                #reads { xs[i] } #modifies { xs[i] }
                #ensures { xs.getIndexed(i) == x } = xs.setIndexed(i,x)

            public fun fill(xs: MutableArray<Nat,3>, i: Index<3>): Unit #nothrow #terminating
                #reads { xs[i] } #modifies { xs[i] }
                #ensures { xs.getIndexed(i) == 16 } {
                ghost val initial = xs.snapshot()
                check { xs.getIndexed(i) == initial.getIndexed(i) }
            $chain
            }
        """.trimIndent()
        source.writeText(program)
        val archive = root.resolve("linear.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), archive) }
        val saved = LogicLibraryInput.localSnapshot(archive, digest)
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("linear")
        val name = module.functionName("linear.fill")
        val worker = module.steps.single { it.candidate.replayName == name }
        val proofs = assertNotNull(worker.effectProofs)
        assertTrue(proofs.completionPoints.size in 2..8, "one assertion and grouped intermediate proofs, found ${proofs.completionPoints.size}")
        Files.delete(source)
        CompilationSession(listOf(saved)).use { it.checkLibraryFor(name.value).selectExport(name.value) }
        // A forged root must fail even when the intermediate proofs were left intact.
        val changed = EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions, proofs.purity,
            proofs.publicObservation, proofs.completionPoints.last(), proofs.completionPoints)
        val steps = module.steps.map { if (it === worker) it.copy(effectProofs = changed) else it }
        val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("linear" to module.copy(steps = steps))))
        val forged = root.resolve("forged.lymlib")
        Files.write(forged, bytes)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex))).use {
                it.checkLibraryFor(name.value)
            }
        }
        assertContains(failure.message.orEmpty(), "completion root does not match the checked worker")
    }

    @Test fun sharesHeapContinuationsAndChecksUnusedBranchAssertionsOnReplay() {
        val source = root.resolve("joins").createDirectories().resolve("Keep.lym")
        fun worker(name: String, guards: List<String>): String {
            val branches = guards.mapIndexed { index, guard ->
                """
                if ($guard) {
                    xs.setIndexed(i,saved)
                    check { xs.getIndexed(i) == saved }
                } else {
                    val read$index = xs.getIndexed(i)
                    xs.setIndexed(i,saved)
                }
                """.trimIndent()
            }.joinToString("\n")
            return """
                public fun $name(xs: MutableArray<Nat,3>, i: Index<3>, a: Bool, b: Bool, c: Bool, d: Bool): Nat #terminating {
                    ghost val initial = xs.snapshot()
                    val saved = xs.getIndexed(i)
                    check { saved == initial.getIndexed(i) }
                    $branches
                    return xs.getIndexed(i)
                }
            """.trimIndent()
        }
        source.writeText("package joins\nimport lym.core.*\nimport lym.collections.array.*\n" +
            worker("one", listOf("a")) + "\n" + worker("four", listOf("a", "b", "c", "d")))
        val archive = root.resolve("joins.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), archive) }
        val saved = LogicLibraryInput.localSnapshot(archive, digest)
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("joins")
        fun workerStep(name: LName) = module.steps.single { it.candidate.replayName == name }
        val one = assertNotNull(workerStep(module.functionName("joins.one")).effectProofs)
        val fourStep = workerStep(module.functionName("joins.four"))
        val four = assertNotNull(fourStep.effectProofs)
        fun bytes(proofs: EffectProofs): Int = CoreTermCodec().encode(proofs.completionPoints + assertNotNull(proofs.termination)).size
        assertTrue(four.completionPoints.size <= 4 * one.completionPoints.size)
        assertTrue(bytes(four) <= 4 * bytes(one))
        assertTrue(four.completionPoints.size >= 5, "each unused heap assertion needs replay evidence")
        Files.delete(source)
        CompilationSession(listOf(saved)).use { it.checkLibraryFor("joins.four").selectExport("joins.four") }

        val reduced = EffectProofs(four.normalExits, four.dataAccess, four.postconditions, four.purity,
            four.publicObservation, four.termination, four.completionPoints.dropLast(1))
        val steps = module.steps.map { if (it === fourStep) it.copy(effectProofs = reduced) else it }
        val damaged = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("joins" to module.copy(steps = steps))))
        val corrupt = root.resolve("missing-assertion.lymlib")
        Files.write(corrupt, damaged)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(damaged).hex))).use {
                it.checkLibraryFor("joins.four")
            }
        }
        assertContains(failure.message.orEmpty(), "could not establish #terminating")
    }

    @Test fun carriesNominalPositionsAcrossPublishedCalls() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("counts").createDirectories().resolve("Counter.lym")
        provider.writeText("""
            package counts
            import lym.core.*

            public class Counter(var value: Nat)
            public fun set(counter: Counter, value: Nat): Unit #terminating #nothrow {
                counter.value = value
            }
            private fun newCounter(value: Nat): Counter #terminating #nothrow {
                return Counter(value)
            }
            public fun makeCounter(value: Nat): Counter #terminating #nothrow {
                return newCounter(value)
            }
        """.trimIndent())
        val library = root.resolve("counts.lymlib")
        val published = CompilationSession().use { session ->
            session.publishInterface(listOf(provider), listOf(providerRoot), library)
        }
        Files.delete(provider)

        val consumerRoot = root.resolve("consumer")
        val consumer = consumerRoot.resolve("usecounts").createDirectories().resolve("Use.lym")
        consumer.writeText("""
            package usecounts
            import counts.*
            import lym.core.*

            public fun update(counter: Counter, value: Nat): Nat #terminating #nothrow {
                val same = counter
                set(same, value)
                return counter.value
            }
            public fun fresh(value: Nat): Nat #terminating #nothrow {
                val local = Counter(0)
                set(local, value)
                val counter = makeCounter(local.value)
                return update(counter, value)
            }
        """.trimIndent())
        val dependency = LogicLibraryInput(library, published.sha256)
        CompilationSession(listOf(dependency)).use { session ->
            val checked = session.check(listOf(consumer), listOf(consumerRoot))
            for (spelling in listOf("usecounts.update", "usecounts.fresh")) {
                val (name, owner) = checked.selectExport(spelling)
                assertTrue(owner.effectInterfaceOf(name)?.terminating == true)
                assertNotNull(owner.localDeclarationEvidence(name.child("\$termination")))
            }
        }
    }

    @Test fun signsAndReplaysCompletionOfTheActualWorker() {
        val providerRoot = root.resolve("provider")
        val source = providerRoot.resolve("api/Entry.lym")
        source.parent.createDirectories()
        val program = """
            package api
            import lym.core.*

            public fun choose(flag: Bool): Nat #terminating #nothrow {
                if (flag) { return 7 }
                return 3
            }
            public fun alternative(flag: Bool): Nat #terminating #nothrow = 5
            public fun fail(error: RuntimeException): Nat #terminating = throw error
            public fun recover(error: RuntimeException): Nat #terminating #nothrow =
                try { throw error } catch { case caught: RuntimeException => 11 }
            public fun chooseOrRaise<A: Type>(value: A, error: RuntimeException, abort: Bool): A #terminating {
                if (abort) { throw error }
                return value
            }
            public class Ticket(val payload: Nat) {
                public fun value(): Nat #terminating #nothrow = this.payload
            }
        """.trimIndent()
        source.writeText(program)
        val apiName = source.functionNames()
        val snapshot = root.resolve("local.lymlib")
        val surface = root.resolve("surface.lymlib")
        val withdrawnSurface = root.resolve("withdrawn.lymlib")
        val (localDigest, publicDigest, withdrawnDigest) = CompilationSession().use { session ->
            val local = session.writeLocalBuildSnapshot(listOf(source), listOf(providerRoot), snapshot)
            val original = session.publishInterface(listOf(source), listOf(providerRoot), surface).sha256
            val changed = root.resolve("replacement.lymlib")
            source.writeText(program.replace("return 7", "return 9"))
            val replacement = session.publishInterface(listOf(source), listOf(providerRoot), changed).sha256
            assertEquals(original, replacement)
            source.writeText(program.replace("abort: Bool): A #terminating", "abort: Bool): A"))
            val withdrawn = session.publishInterface(listOf(source), listOf(providerRoot), withdrawnSurface).sha256
            assertNotEquals(original, withdrawn)
            Triple(local, original, withdrawn)
        }
        source.writeText(program + "\npublic fun spin(flag: Bool): Unit #terminating { while (flag) {} }\n")
        val divergent = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(providerRoot)) }
        }
        assertContains(divergent.message.orEmpty(), "could not establish #terminating")
        Files.delete(source)

        val choose = apiName("api.choose")
        val chooseOrRaise = apiName("api.chooseOrRaise")

        val clientRoot = root.resolve("consumer")
        val client = clientRoot.resolve("use/Main.lym")
        client.parent.createDirectories()
        client.writeText("""
            package use
            import api.chooseOrRaise
            import lym.core.*

            public fun overrideExit(value: RuntimeException, error: RuntimeException, abort: Bool): RuntimeException #terminating {
                try { return chooseOrRaise(value, error, abort) } finally { return value }
            }
            public fun entry(value: RuntimeException, error: RuntimeException, abort: Bool): RuntimeException #terminating #nothrow =
                try { chooseOrRaise(value, error, abort) } catch { case caught: RuntimeException => caught }
        """.trimIndent())
        val declared = client.functionNames()
        val entry = declared("use.entry")
        val thin = LogicLibraryInput(surface, publicDigest)
        val clientSnapshot = root.resolve("client.lymlib")
        val clientDigest = CompilationSession(listOf(thin)).use { session ->
            val module = session.checkLibraryFor(choose.value).modules.single { choose in it.exports }
            val guarantees = module.publicationInterface().effects.associate { it.name to it.contract.guarantees }
            assertTrue(guarantees.getValue(choose).terminating)
            val failed = guarantees.getValue(apiName("api.fail"))
            assertTrue(failed.terminating)
            assertFalse(failed.noThrow)
            val handled = guarantees.getValue(apiName("api.recover"))
            assertTrue(handled.terminating && handled.noThrow)
            assertTrue(guarantees.getValue(LName("api.Ticket.value")).terminating)
            assertNull(module.localDeclarationEvidence(choose.child("\$termination")))
            assertNull(module.effectProgramOf(chooseOrRaise))
            assertNull(module.localDeclarationEvidence(chooseOrRaise.child("\$termination")))

            val checked = session.check(listOf(client), listOf(clientRoot))
            val owner = checked.selectExport(entry.value).owner
            val term = assertNotNull(owner.localDeclarationEvidence(entry.child("\$termination")))
            assertTrue(term.localProofAvailable)
            assertTrue(owner.effectInterfaceOf(entry)?.terminating == true)
            assertTrue(owner.effectInterfaceOf(declared("use.overrideExit"))?.terminating == true)
            val body = assertNotNull(checked.effectExecutionEntry(entry.value))
            val handler = assertIs<SirEffectTerminator.Handling>(body.sir.blocks.first().end)
            val invoke = assertIs<SirEffectTerminator.Invoke>(handler.protected.blocks.first().end)
            assertEquals(listOf(LymTerm.Const(preludeName("lym.core.RuntimeException"))), invoke.typeArguments)
            val imported = assertIs<CheckedExternalEffectTarget>(body.invocationOf(invoke)?.target)
            assertEquals(chooseOrRaise, imported.name)
            assertTrue(imported.sourceInterface.terminating && !imported.sourceInterface.noThrow)
            assertTrue(invoke.capturesFailure)
            val reply = SirValue.Local(EffectCore.ambientBinders + body.sir.parameterTypes.size)
            assertEquals(reply, assertIs<SirEffectTerminator.Return>(handler.protected.blocks.last().end).value)
            assertEquals(reply, assertIs<SirEffectTerminator.Return>(handler.handler.blocks.last().end).value)
            session.writeLocalBuildSnapshot(listOf(client), listOf(clientRoot), clientSnapshot)
        }
        val savedClient = LogicLibraryInput.localSnapshot(clientSnapshot, clientDigest)
        CompilationSession(listOf(thin, savedClient)).use { session ->
            val restored = session.checkLibraryFor(entry.value).selectExport(entry.value)
            restored.owner.replay(entry)
        }
        val unterminating = LogicLibraryInput(withdrawnSurface, withdrawnDigest)
        val missing = assertFailsWith<IllegalArgumentException> {
            CompilationSession(listOf(unterminating)).use { it.check(listOf(client), listOf(clientRoot)) }
        }
        assertContains(missing.message.orEmpty(), "could not establish #terminating")
        assertContains(missing.message.orEmpty(), "use.overrideExit")
        assertContains(missing.message.orEmpty(), chooseOrRaise.value)

        val local = LogicLibraryInput.localSnapshot(snapshot, localDigest)
        client.writeText("package use\npublic import api.Ticket\npublic import api.choose")
        CompilationSession(listOf(local)).use { session ->
            val restored = session.check(listOf(client), listOf(clientRoot)).selectExport("use.choose")
            restored.owner.replay(choose)
            assertEquals(emptySet(), restored.owner.axiomsOf(choose))
        }

        val image = PublishedLogicLibrary.read(local).contents
        val provider = image.modules.getValue("api")
        val other = provider.steps.single { it.candidate.replayName == apiName("api.alternative") }
        val wrongProof = assertNotNull(other.effectProofs?.termination)
        val changedSteps = provider.steps.map { step ->
            if (step.candidate.replayName != choose) step else {
                val checked = assertNotNull(step.effectProofs)
                assertNotNull(checked.termination)
                step.copy(effectProofs = EffectProofs(checked.normalExits, checked.dataAccess, checked.postconditions,
                    checked.purity, checked.publicObservation, termination = wrongProof))
            }
        }
        val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("api" to provider.copy(steps = changedSteps))))
        val corrupt = root.resolve("changed.lymlib")
        Files.write(corrupt, bytes)
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex))).use {
                it.check(listOf(client), listOf(clientRoot))
            }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #terminating")
    }

    @Test fun signsMeasuredLoopCompletionWithTheActualLinkedIteration() {
        val source = root.resolve("measured/Entry.lym")
        source.parent.createDirectories()
        val program = """
            package measured
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            import lym.math.nat.plus

            private fun prior(value: Nat): Nat #total = natPredecessor(value)
            private fun rank(base: Nat, current: Nat): Nat #total #transparent
                #requires static { natLe(base, plus(base, current)) } = current

            public fun observe(value: Nat, issue: RuntimeException, abort: Bool): Nat #terminating {
                if (abort) { throw issue }
                return value
            }

            public fun entry(rounds: Nat, early: Bool, cleanup: Bool, issue: RuntimeException, abort: Bool): Pair<Nat,Nat> #terminating {
                var remaining = rounds
                var next = prior(remaining)
                var mirror = rounds
                var observed: Nat = 0
                check { natLe(rounds, plus(rounds, remaining)) } by proof { @exact(natLePlusPrefix(rounds)(remaining)) }
                while (natLe(Nat.Succ(next), remaining))
                    #invariant { mirror == remaining }
                    #invariant { natLe(rounds, plus(rounds, remaining)) }
                    #decreases { rank(rounds, remaining) } {
                    check { mirror == remaining }
                    check { natLe(rounds, plus(rounds, remaining)) }
                    observed = observe(remaining, issue, abort)
                    if (early) { break }
                    if (cleanup) {
                        val lower = next
                        try { continue } finally {
                            remaining = lower
                            mirror = lower
                            next = prior(remaining)
                            check { natLe(rounds, plus(rounds, remaining)) } by proof { @exact(natLePlusPrefix(rounds)(remaining)) }
                        }
                    }
                    remaining = next
                    mirror = remaining
                    next = prior(remaining)
                    check { natLe(rounds, plus(rounds, remaining)) } by proof { @exact(natLePlusPrefix(rounds)(remaining)) }
                }
                return (remaining, observed)
            }
        """.trimIndent()
        source.writeText(program)
        val declared = source.functionNames()
        val snapshot = root.resolve("measured.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val steps = PublishedLogicLibrary.read(saved).contents
            .modules.getValue("measured").steps.associateBy { it.candidate.replayName }
        val observe = declared("measured.observe")
        assertNotNull(steps.getValue(observe).effectProofs?.termination)
        val name = declared("measured.entry")
        val entry = steps.getValue(name)
        val worker = assertIs<DeclarationCandidate.EffectProgram>(entry.candidate)
        val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertNotNull(assertIs<SirLoopControl.Measured>(loop.control).refinement)
        val iteration = effectTerminators(loop.iteration.blocks).toList()
        assertEquals(observe, iteration.filterIsInstance<SirEffectTerminator.Invoke>().single().target)
        assertEquals(2, iteration.filterIsInstance<SirEffectTerminator.LoopExit>().size)
        assertNotNull(iteration.filterIsInstance<SirEffectTerminator.LoopBack>().single().proof)
        val cleanup = iteration.filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNotNull(cleanup.transfers.loopBack)
        assertNotNull(assertIs<SirEffectTerminator.Return>(cleanup.cleanup.blocks.last().end).cleanupProof)
        val dependencies = termDependencies(assertNotNull(entry.effectProofs?.termination), null)
        assertContains(dependencies, preludeName("lym.program.loop.measuredComputationCompletion"))
        assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedCompletionPost"))
        Files.delete(source)
        CompilationSession(listOf(saved)).use { session ->
            session.checkLibraryFor(name.value).selectExport(name.value).owner.replay(name)
        }

        source.writeText(program.replace("mirror = lower", "mirror = rounds"))
        val stale = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(stale.message.orEmpty(), "invariant proof for the completed locals")

        source.writeText(program.replace("abort: Bool): Nat #terminating", "abort: Bool): Nat"))
        val rejected = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(rejected.message.orEmpty(), "selected call to '$observe' needs a signed #terminating guarantee")
    }

    @Test fun replaysMeasuredLoopExitProofsWithTheirLexicalCapture() {
        val source = Files.createDirectories(root.resolve("lexicalexit")).resolve("Entry.lym")
        val exitProof = "check { natLe(remaining, plus(remaining, original)) } by proof { @exact(natLePlusPrefix(remaining)(original)) }"
        val program = """
            package lexicalexit
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            import lym.math.nat.plus

            public fun entry(rounds: Nat, cutoff: Nat, early: Bool): Nat #terminating #nothrow {
                val original = cutoff
                var remaining = rounds
                var next = natPredecessor(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining }
                    #exits { natLe(cutoff, plus(cutoff, remaining)) } by proof { @exact(natLePlusPrefix(cutoff)(remaining)) }
                    #exits { natLe(remaining, plus(remaining, cutoff)) } by proof { @exact(natLePlusPrefix(remaining)(cutoff)) } {
                    if (early) {
                        try { break } finally {
                            val cutoff = remaining
                            remaining = Nat.Succ(cutoff)
                            check { natLe(original, plus(original, remaining)) } by proof { @exact(natLePlusPrefix(original)(remaining)) }
                            $exitProof
                        }
                    }
                    remaining = next
                    next = natPredecessor(remaining)
                }
                check { natLe(cutoff, plus(cutoff, remaining)) }
                check { natLe(remaining, plus(remaining, cutoff)) }
                return remaining
            }
        """.trimIndent()
        source.writeText(program)
        val snapshot = root.resolve("lexicalexit.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val name = source.functionName("lexicalexit.entry")
        val entry = PublishedLogicLibrary.read(saved).contents.modules.getValue("lexicalexit").steps
            .single { it.candidate.replayName == name }
        val proof = assertNotNull(entry.effectProofs?.termination)
        assertContains(termDependencies(proof, null), preludeName("lym.program.loop.measuredComputationCompletion"))

        Files.delete(source)
        CompilationSession(listOf(saved)).use { session ->
            session.checkLibraryFor(name.value).selectExport(name.value).owner.replay(name)
        }

        source.writeText(program.replace(exitProof, exitProof.replace("original", "cutoff")))
        val shadowed = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(shadowed.message.orEmpty(), "break after cleanup needs evidence for the actual #exits state")
    }

    @Test fun signsAndReplaysFiniteForCompletion() {
        val source = Files.createDirectories(root.resolve("finite")).resolve("Entry.lym")
        val program = """
            package finite
            import lym.collections.NatRange
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            import lym.math.nat.plus
            import lym.program.iteration.*
            universe u

            public fun entry(start: Nat, end: Nat, cutoff: Nat, early: Bool): Nat #terminating {
                val original = cutoff
                val range = NatRange(start, end)
                val view = range.traversal()
                var last: Nat = 0
                check { natLe(last, plus(last, cutoff)) } by proof { @exact(natLePlusPrefix(last)(cutoff)) }
                for (item in view)
                    #invariant { natLe(last, plus(last, cutoff)) }
                    #exits { natLe(last, plus(last, cutoff)) } by proof { @exact(natLePlusPrefix(last)(cutoff)) } {
                    try {
                        if (early) { break }
                        continue
                    } finally {
                        last = item
                        check { natLe(last, plus(last, original)) } by proof { @exact(natLePlusPrefix(last)(original)) }
                    }
                }
                check { natLe(last, plus(last, cutoff)) }
                return last
            }

            public fun walk(rounds: Nat, cutoff: Nat, early: Bool): Nat #nothrow {
                val original = cutoff
                var remaining = rounds
                check { natLe(remaining, plus(remaining, cutoff)) } by proof { @exact(natLePlusPrefix(remaining)(cutoff)) }
                while (natLe(1, remaining))
                    #invariant { natLe(remaining, plus(remaining, cutoff)) }
                    #exits { natLe(remaining, plus(remaining, cutoff)) } by proof { @exact(natLePlusPrefix(remaining)(cutoff)) } {
                    if (early) {
                        try { break } finally {
                            val cutoff = remaining
                            remaining = Nat.Succ(cutoff)
                            check { natLe(remaining, plus(remaining, original)) } by proof { @exact(natLePlusPrefix(remaining)(original)) }
                        }
                    }
                    remaining = natPredecessor(remaining)
                    check { natLe(remaining, plus(remaining, cutoff)) } by proof { @exact(natLePlusPrefix(remaining)(cutoff)) }
                }
                check { natLe(remaining, plus(remaining, cutoff)) }
                return remaining
            }

            public fun choose<A: Sort u>(start: Nat, end: Nat, early: Bool, exhausted: A, stopped: A): A
                #terminating #nothrow {
                var leftEarly = false
                val range = NatRange(start, end)
                for (_ in range) {
                    try {
                        if (early) { break }
                        continue
                    } finally {
                        leftEarly = early
                    }
                }
                return if (leftEarly) stopped else exhausted
            }
        """.trimIndent()
        source.writeText(program)
        val declared = source.functionNames()
        val snapshot = root.resolve("finite.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val name = declared("finite.entry")
        val walk = declared("finite.walk")
        val choose = declared("finite.choose")
        val steps = PublishedLogicLibrary.read(saved).contents.modules.getValue("finite").steps.associateBy { it.candidate.replayName }
        val entry = steps.getValue(name)
        assertNotNull(steps.getValue(walk).effectProofs?.normalExits)
        val worker = assertIs<DeclarationCandidate.EffectProgram>(entry.candidate)
        val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        val control = assertIs<SirLoopControl.Partial>(loop.control)
        val signature = worker.sir.partialLoopSignatures.getValue(control.ordinal)
        val frozen = assertNotNull(control.refinement).frozen.single().local
        assertEquals(1, signature.captures.count { it == frozen })
        assertTrue(signature.actionType.maxLooseBVarIndex >= 0)
        val cleanup = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNotNull(cleanup.transfers.loopBackProgress)
        val proof = assertNotNull(entry.effectProofs?.termination)
        assertContains(termDependencies(proof, null), preludeName("lym.program.semantics.callable.linkedWorkerLoopCompletionFromEntryWith"))
        val open = steps.getValue(choose)
        val openWorker = assertIs<DeclarationCandidate.EffectProgram>(open.candidate)
        val outlined = effectTerminators(openWorker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertNotNull(assertIs<SirLoopControl.Partial>(outlined.control).accessibility)
        val openCleanup = effectTerminators(outlined.iteration.blocks).filterIsInstance<SirEffectTerminator.Cleanup>().single()
        assertNotNull(openCleanup.transfers.loopExit)
        assertNotNull(openCleanup.transfers.loopBackProgress)
        val openProofs = assertNotNull(open.effectProofs)
        assertNotNull(openProofs.normalExits)
        val openProof = assertNotNull(openProofs.termination)
        assertContains(termDependencies(openProof, null), preludeName("lym.program.semantics.callable.linkedWorkerLoopCompletionFromEntryWith"))

        Files.delete(source)
        CompilationSession(listOf(saved)).use { session ->
            val restored = session.checkLibraryFor(name.value)
            for (entryName in listOf(name, walk, choose)) restored.selectExport(entryName.value).owner.replay(entryName)
        }

        source.writeText(program.replace("for (item in view)", "for (item in view.iterator)"))
        val rejected = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(rejected.message.orEmpty(), "#terminating")
    }

    @Test fun signsAndReplaysEffectfulForWithAccessibilityAtTheActualStart() {
        val source = Files.createDirectories(root.resolve("effectfulfinite")).resolve("Entry.lym")
        val program = """
            package effectfulfinite
            import lym.core.*
            import lym.math.nat.order.*
            import lym.math.nat.recursion.natAccessibility
            import lym.program.iteration.*

            private class Cell(var value: Nat)

            private fun spec(): TraversalSpec.{0, 0}<Nat> #transparent #total =
                TraversalSpec.{0, 0}<Nat>(Nat, 2, { _, _, _ -> True }, { _ -> True })
            private fun position(at: Nat): Nat #transparent #total = at
            private fun positions(): TraversalPositions.{0, 0, 0}<Nat, spec(), Nat, Lt> #total =
                TraversalPositions.{0, 0, 0}<Nat, spec(), Nat, Lt>(2, position, eqRefl<Nat>(2))

            private fun pull(model: Nat -> Nat, at: Nat, item: Nat):
                SpecifiedPull.{0, 0, 0}<Nat, spec(), Nat, model, Lt, at> #total = when (at) {
                case Nat.Zero => SpecifiedPull.end.{0, 0, 0}<Nat, spec(), Nat, model, Lt, Nat.Zero>(True.intro)
                case Nat.Succ(prior) => SpecifiedPull.item.{0, 0, 0}<Nat, spec(), Nat, model, Lt, Nat.Succ(prior)>(
                    item, prior, ltSucc(prior), True.intro)
            }

            private fun next(this: EffectTraversalView.{0, 0, 0, 0}<Unit, Nat, spec(), Nat, Lt>, at: Nat):
                SpecifiedPull.{0, 0, 0}<Nat, spec(), Nat, this.positions.model, Lt, at> #terminating #nothrow {
                val fresh = Cell(at)
                return pull(this.positions.model, at, fresh.value)
            }

            public fun entry(early: Bool): Nat #terminating {
                val view = EffectTraversalView.{0, 0, 0, 0}<Unit, Nat, spec(), Nat, Lt>(unit, positions())
                ghost val finite = natAccessibility(view.positions.initial)
                var last: Nat = 0
                for (item in view) {
                    last = item
                    if (early) { break }
                }
                return last
            }
        """.trimIndent()
        source.writeText(program)
        val snapshot = root.resolve("effectfulfinite.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val name = source.functionName("effectfulfinite.entry")
        val steps = PublishedLogicLibrary.read(saved).contents.modules.getValue("effectfulfinite").steps.associateBy { it.candidate.replayName }
        val entry = steps.getValue(name)
        val worker = assertIs<DeclarationCandidate.EffectProgram>(entry.candidate)
        val loop = effectTerminators(worker.sir.blocks).filterIsInstance<SirEffectTerminator.Loop>().single()
        assertNotNull(assertIs<SirLoopControl.Partial>(loop.control).accessibility)
        val next = effectTerminators(loop.iteration.blocks).filterIsInstance<SirEffectTerminator.Invoke>().single().target
        val nextProof = assertNotNull(steps.getValue(next).effectProofs?.termination)
        assertContains(termDependencies(nextProof, null), preludeName("lym.program.semantics.entryHeapRequestCompletion"))
        val entryProof = assertNotNull(entry.effectProofs?.termination)
        assertContains(termDependencies(entryProof, null), preludeName("lym.program.semantics.callable.linkedWorkerLoopCompletionFromEntryWith"))

        Files.delete(source)
        CompilationSession(listOf(saved)).use { session ->
            session.checkLibraryFor(name.value).selectExport(name.value).owner.replay(name)
        }

        source.writeText(program.replace("natAccessibility(view.positions.initial)", "natAccessibility(Nat.Zero)"))
        val wrongStart = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(wrongStart.message.orEmpty(), "accessibility evidence for the selected view's actual initial cursor")

        source.writeText(program.replace("Lt, at> #terminating #nothrow", "Lt, at> #nothrow")
            .replace("val fresh = Cell(at)", "val fresh = Cell(at)\n    while (true) { fresh.value = at }"))
        val uncheckedNext = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(uncheckedNext.message.orEmpty(), "#terminating")
    }

    @Test fun anOpenReceiverUsesTheFieldOfItsActualAllocation() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Slots.lym")
        provider.writeText("""
            package api
            import lym.core.*
            universe u
            public inductive class Stored<A: Type u,x: A>(value: A, same: value == x): Type u
            public open class Slot<A: Type u>(var current: A) {
                public fun store(next: A): Stored<A,next> #terminating #nothrow #reads {this} #modifies {this}
                    #ensures {result.value == next} by proof { @exact(result.same) } {
                    this.current = next
                    return Stored.{u}<A,next>(next,eqRefl(next))
                }
            }
            public class Marked(initial: Nat, var uses: Nat): Slot<Nat>(initial)
        """.trimIndent())
        val archive = root.resolve("slots.lymi")
        val input = CompilationSession().use { session ->
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val source = """
            package use
            import lym.core.*
            import api.*
            universe u
            public fun relay<A: Type u>(view: Slot<A>, other: Slot<A>, next: A): Stored<A,next> #terminating #nothrow
                #reads {view} #modifies {view} #ensures {result.value == next} = view.store(next)
            public fun entry(): List<Nat> #terminating #nothrow {
                val first = Marked(5,2)
                val idle = Marked(11,7)
                val firstView: Slot<Nat> = first
                val idleView: Slot<Nat> = idle
                val got = relay(firstView,idleView,23)
                return [got.value,first.current,idle.current]
            }
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (name in listOf("relay", "entry")) {
                val entry = checked.selectExport("use.$name")
                val replay = entry.owner.replayDependencies(entry.name)
                assertContains(replay.certificates.keys, entry.name.child("\$termination"))
                assertTrue(replay.axioms.isEmpty())
            }
            client.writeText(source.replace("= view.store(next)", "= other.store(next)"))
            val wrongReceiver = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wrongReceiver.message.orEmpty(), "needs the actual nominal field's current heap position")
        }
    }

    @Test fun signsHeapTerminationAtTheActualSymbolicUniverse() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("api")).resolve("Box.lym")
        provider.writeText("""
            package api
            import lym.core.*
            universe u
            public class Box<A: Type u>(var value: A)
            public fun update<A: Type u>(box: Box<A>, next: A): A #terminating #nothrow
                #reads {} #modifies {box.value} #ensures {box.value == result} {
                box.value = next
                return next
            }
        """.trimIndent())
        val archive = root.resolve("symbolic.lymi")
        val input = CompilationSession().use { session ->
            val update = session.check(listOf(provider), listOf(providerRoot)).selectExport("api.update")
            val replay = update.owner.replayDependencies(update.name)
            assertContains(replay.certificates.keys, update.name.child("\$termination"))
            LogicLibraryInput(archive, session.publishInterface(listOf(provider), listOf(providerRoot), archive).sha256)
        }
        Files.delete(provider)

        val clientRoot = root.resolve("consumer")
        val client = Files.createDirectories(clientRoot.resolve("use")).resolve("Main.lym")
        val source = """
            package use
            import lym.core.*
            import api.*
            universe u
            public fun relay<A: Type u>(box: Box<A>, other: Box<A>, next: A): A #terminating #nothrow
                #reads {} #modifies {box.value,other.value} #ensures {box.value == result} = update(box,next)
        """.trimIndent()
        CompilationSession(listOf(input)).use { compiler ->
            client.writeText(source)
            val relay = compiler.check(listOf(client), listOf(clientRoot)).selectExport("use.relay")
            val replay = relay.owner.replayDependencies(relay.name)
            assertContains(replay.certificates.keys, relay.name.child("\$termination"))
            assertTrue(replay.axioms.isEmpty())
            client.writeText(source.replace("update(box,next)", "update(other,next)"))
            val wrongObject = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertContains(wrongObject.message.orEmpty(), "could not establish #ensures")
        }
    }

    @Test fun signsAndReplaysCompletionOfLocalHeapRequests() {
        val providerRoot = root.resolve("provider")
        val provider = Files.createDirectories(providerRoot.resolve("heapapi")).resolve("Api.lym")
        provider.writeText("""
            package heapapi
            import lym.core.*

            private class Cell(var value: Nat)

            public fun readFresh(value: Nat): Nat #terminating #nothrow {
                val fresh = Cell(value)
                return fresh.value
            }
            public fun fail(issue: RuntimeException): Nat #terminating = throw issue
        """.trimIndent())
        val surface = root.resolve("heapapi.lymlib")
        val providerDigest = CompilationSession().use {
            it.publishInterface(listOf(provider), listOf(providerRoot), surface).sha256
        }
        val dependency = LogicLibraryInput(surface, providerDigest)
        Files.delete(provider)

        val clientRoot = root.resolve("client")
        val source = Files.createDirectories(clientRoot.resolve("localheap")).resolve("Entry.lym")
        source.writeText("""
            package localheap
            import heapapi.*
            import lym.core.*

            private class Cell(var value: Nat)

            public fun entry(initial: Nat, replacement: Nat, issue: RuntimeException): Nat #terminating #nothrow {
                val cell = Cell(initial)
                val alias = cell
                val other = Cell(replacement)
                alias.value = readFresh(other.value)
                val recovered = try { fail(issue) } catch { case caught: RuntimeException => cell.value }
                alias.value = recovered
                return cell.value
            }
        """.trimIndent())
        val snapshot = root.resolve("localheap.lymlib")
        val digest = CompilationSession(listOf(dependency)).use {
            it.writeLocalBuildSnapshot(listOf(source), listOf(clientRoot), snapshot)
        }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val name = source.functionName("localheap.entry")
        val entry = PublishedLogicLibrary.read(saved).contents.modules.getValue("localheap").steps
            .single { it.candidate.replayName == name }
        val proof = assertNotNull(entry.effectProofs?.termination)
        val dependencies = termDependencies(proof, null)
        assertContains(dependencies, preludeName("lym.program.semantics.entryHeapRequestCompletion"))
        assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedAllocatedCompletionPost"))
        assertContains(dependencies, preludeName("lym.program.semantics.callable.linkedAllocatedCaptureCompletionPost"))

        Files.delete(source)
        CompilationSession(listOf(dependency, saved)).use { session ->
            session.checkLibraryFor(name.value).selectExport(name.value).owner.replay(name)
        }

        val borrowed = """
            package localheap
            import lym.core.*

            private class Cell(var value: Nat)

            private fun borrowed(left: Cell, right: Cell): Nat
                #terminating #nothrow #reads { left.value, right.value } #modifies {}
                #ensures { left.value == result } {
                val receiver = left
                return receiver.value
            }
        """.trimIndent()
        source.writeText(borrowed)
        CompilationSession().use { it.check(listOf(source), listOf(clientRoot)) }

        source.writeText(borrowed.replace("val receiver = left", "val receiver = right"))
        val wrongReceiver = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(clientRoot)) }
        }
        assertContains(
            wrongReceiver.message.orEmpty(),
            "program '${source.functionName("localheap.borrowed")}' could not establish #ensures: " +
                "no established nominal field observation matches this normal exit",
        )
    }

    @Test fun signsAndReplaysCompletionOfWitnessedArraySlotRequests() {
        val source = Files.createDirectories(root.resolve("indexedheap")).resolve("Entry.lym")
        source.writeText("""
            package indexedheap
            import lym.collections.array.*
            import lym.core.*

            private class Box(var contents: Array<Nat,2>)

            public fun replaceAndRead(inputSlots: Array<Nat,2>, first: Index<2>, second: Index<2>, replacement: Nat):
                Pair<Nat,Nat> #terminating #nothrow {
                val box = Box(inputSlots)
                val before = box.contents.getIndexed(first)
                box.contents = box.contents.updatedIndexed(first, replacement)
                val after = box.contents.getIndexed(second)
                return (before, after)
            }
        """.trimIndent())
        val snapshot = root.resolve("indexedheap.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("indexedheap")
        val name = module.functionName("indexedheap.replaceAndRead")
        val step = module.steps.single { it.candidate.replayName == name }
        val candidate = assertIs<DeclarationCandidate.EffectProgram>(step.candidate)
        val requests = effectTerminators(candidate.sir.blocks)
        assertEquals(2, requests.filterIsInstance<SirEffectTerminator.ReadArraySlot>().count())
        assertEquals(1, requests.filterIsInstance<SirEffectTerminator.WriteArraySlot>().count())
        val proof = assertNotNull(step.effectProofs?.termination)
        val dependencies = termDependencies(proof, null)
        assertContains(dependencies, preludeName("lym.program.semantics.entryHeapRequestCompletion"))
        assertContains(dependencies, preludeName("lym.program.semantics.HeapStep.inspect"))
        assertContains(dependencies, preludeName("lym.program.semantics.HeapStep.update"))

        // Preserve the parameter types, request sequence and final heap, but exchange the
        // reply from before the write with the reply from after it in the returned pair.
        source.writeText(Files.readString(source).replace("return (before, after)", "return (after, before)"))
        val swapped = root.resolve("swapped.lymlib")
        val swappedDigest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), swapped) }
        val alternate = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(swapped, swappedDigest)).contents
        val supplied = assertNotNull(alternate.modules.getValue("indexedheap").steps.single { it.candidate.replayName == name }.effectProofs)
        val original = assertNotNull(step.effectProofs)
        val mixed = EffectProofs(original.normalExits, original.dataAccess, original.postconditions,
            original.purity, original.publicObservation, supplied.termination, supplied.completionPoints)
        val steps = module.steps.map { if (it === step) it.copy(effectProofs = mixed) else it }
        val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("indexedheap" to module.copy(steps = steps))))
        val corrupt = root.resolve("wrong-continuation.lymlib")
        Files.write(corrupt, bytes)
        Files.delete(source)
        val rejected = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(corrupt, ArtifactIdentity.content(bytes).hex))).use {
                it.checkLibraryFor(name.value)
            }
        }
        assertContains(rejected.message.orEmpty(), "could not establish #terminating")
        CompilationSession(listOf(saved)).use { session ->
            session.checkLibraryFor(name.value).selectExport(name.value).owner.replay(name)
        }
    }

    @Test fun signsAndReplaysLoopsWithAnAllocatedReceiver() {
        val source = Files.createDirectories(root.resolve("loopheap")).resolve("Entry.lym")
        source.writeText("""
            package loopheap
            import lym.collections.NatRange
            import lym.core.*
            import lym.math.nat.compare.natPredecessor
            import lym.math.nat.order.*
            import lym.program.iteration.*

            private class Cell(var visits: Nat) {
                public fun advance(): Nat #terminating #nothrow = Nat.Succ(this.visits)
            }
            private fun prior(value: Nat): Nat #total = natPredecessor(value)
            private fun addVisit(value: Nat): Nat #terminating #nothrow {
                val temporary = Cell(value)
                return Nat.Succ(temporary.visits)
            }

            public fun measured(rounds: Nat, early: Bool): Pair<Nat, Nat> #terminating #nothrow {
                val cell = Cell(0)
                val alias = cell
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    try {
                        if (early) { break }
                    } finally {
                        alias.visits = Nat.Succ(alias.visits)
                    }
                    remaining = next
                    next = prior(remaining)
                }
                return (remaining, cell.visits)
            }

            public fun bound(rounds: Nat): Nat #terminating #nothrow {
                var seen: Nat = 0
                var remaining = rounds
                var next = prior(remaining)
                while (natLe(Nat.Succ(next), remaining)) #decreases { remaining } {
                    val cell = Cell(seen)
                    val advance = cell.advance
                    seen = advance()
                    remaining = next
                    next = prior(remaining)
                }
                return seen
            }

            public fun finite(start: Nat, end: Nat): Nat #terminating #nothrow {
                val cell = Cell(0)
                val alias = cell
                val range = NatRange(start, end)
                for (_ in range) {
                    alias.visits = addVisit(alias.visits)
                }
                return cell.visits
            }

            private fun canVisit(value: Nat): Bool #terminating #nothrow {
                val visited = addVisit(value)
                return natLeBool(visited, 1)
            }

            public fun single(initial: Nat, again: Bool): Nat #terminating #nothrow {
                val cell = Cell(initial)
                while (canVisit(cell.visits)) {
                    cell.visits = 7
                    break
                }
                return cell.visits
            }
        """.trimIndent())
        val declared = source.functionNames()
        val snapshot = root.resolve("loopheap.lymlib")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(source), listOf(root), snapshot) }
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val rules = mapOf(
            declared("loopheap.measured") to preludeName("lym.program.loop.measuredComputationCompletion"),
            declared("loopheap.finite") to preludeName("lym.program.semantics.callable.linkedWorkerLoopCompletionFromEntryWith"),
            declared("loopheap.single") to preludeName("lym.program.semantics.callable.linkedWorkerLoopCompletionFromEntryWith"),
        )
        val steps = PublishedLogicLibrary.read(saved).contents.modules.getValue("loopheap").steps.associateBy { it.candidate.replayName }
        for ((name, rule) in rules) {
            val proof = assertNotNull(steps.getValue(name).effectProofs?.termination)
            val dependencies = termDependencies(proof, null)
            assertContains(dependencies, rule)
            assertContains(dependencies, preludeName("lym.program.semantics.entryHeapRequestCompletion"))
            assertContains(dependencies, preludeName("lym.program.semantics.nominalAllocationReadyIntro"))
            if (name == declared("loopheap.single")) {
                assertContains(dependencies, preludeName("lym.logic.wellfounded.AccessibilityTree.step"))
            }
        }
        val bound = declared("loopheap.bound")
        val boundProof = assertNotNull(steps.getValue(bound).effectProofs?.termination)
        val boundReferences = termDependencies(boundProof, null)
        assertContains(boundReferences, preludeName("lym.program.loop.measuredComputationCompletion"))
        assertContains(boundReferences, preludeName("lym.program.semantics.callable.linkedFactoryBindCompletionAt"))
        assertContains(boundReferences, preludeName("lym.program.semantics.callable.linkedWorkerInvokeCompletion"))

        source.writeText(Files.readString(source).replace("cell.visits = 7", "if (again) { continue }; cell.visits = 7"))
        val missing = assertFailsWith<IllegalArgumentException> {
            CompilationSession().use { it.check(listOf(source), listOf(root)) }
        }
        assertContains(missing.message.orEmpty(), "a loop needs a checked termination proof for its actual iterations")

        Files.delete(source)
        CompilationSession(listOf(saved)).use { session ->
            val restored = session.checkLibraryFor(rules.keys.first().value)
            for (name in rules.keys + bound) {
                val worker = restored.selectExport(name.value)
                val checked = assertNotNull(worker.owner.localDeclarationEvidence(name.child("\$termination")))
                assertTrue(checked.localProofAvailable)
                worker.owner.replay(name)
            }
        }
    }
}
