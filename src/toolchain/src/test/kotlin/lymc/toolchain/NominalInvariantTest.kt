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
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.sir.NominalClassRecipe
import lymc.sir.NominalObservation
import org.junit.jupiter.api.io.TempDir

class NominalInvariantTest {
    @TempDir lateinit var root: Path

    private val provider = """
        package paired
        import lym.core.*

        public class PairCell(private var left: Nat, private var right: Nat) {
            public ghost val first: Nat = this.left
            public #invariant aligned { this.first == this.right }
            private #invariant hidden { this.right == this.left }
            public fun put(n: Nat, fail: Bool): Unit {
                this.left = n
                try {
                    if (fail) { throw RuntimeException("early") }
                } finally {
                    this.right = n
                }
            }
            public fun reset(n: Nat): Unit #nothrow {
                this.left = n
                this.right = n
            }
            public fun current(): Nat #nothrow = this.left
        }

    """.trimIndent()
    private val client = """
        package clients
        import lym.core.*
        import paired.PairCell
        public fun make(n: Nat): PairCell #nothrow #ensures {result.aligned} {
            val c = PairCell(n,n)
            val alias = c
            alias.reset(Nat.Succ(n))
            return c
        }
    """.trimIndent()

    @Test fun constructionAndRestorationFollowTheActualReceiverAndExit() {
        val file = root.resolve("paired").createDirectories().resolve("Pair.lym")
        CompilationSession().use { session ->
            val bad = listOf(
                provider.replace("private var right", "var right") to "private mutable storage",
                provider.replace("this.right = n\n    }", "return Unit.unit\n    }") to "normal exit",
                provider.replace("this.right = n", "this.right = Nat.Succ(n)") to "normal exit",
                provider.replace("this.right = n", "if (!fail) { this.right = n }") to "exceptional exit",
                provider.replace("reset(n: Nat)", "reset(n: Nat, other: PairCell)").replace("this.right = n\n    }", "other.right = n\n    }") to "current receiver",
                provider.replace("reset(n: Nat)", "reset(n: Nat, f: fun(): Nat #nothrow)").replace("this.right = n\n    }", "f()\n        this.right = n\n    }") to "open class invariant",
            )
            for ((source, diagnosis) in bad) {
                file.writeText(source)
                val error = assertFailsWith<LogicDiagnostic>(source) { session.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), diagnosis)
            }
        }
    }

    @Test fun publicLawsSurviveInterfacePublicationAndReplayButPrivateNamesDoNot() {
        val file = root.resolve("paired").createDirectories().resolve("Pair.lym")
        file.writeText(provider)
        val snapshot = root.resolve("pair.snapshot")
        val header = root.resolve("pair.lymlib")
        val libraries = CompilationSession().use { session ->
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            val abi = session.publishInterface(listOf(file), listOf(root), header)
            listOf(LogicLibraryInput.localSnapshot(snapshot, digest), LogicLibraryInput(header, abi.sha256))
        }
        Files.delete(file)
        val published = assertNotNull(PublishedLogicLibrary.read(libraries.last()).contents.modules.getValue("paired").surface)
        assertEquals(listOf("aligned"), published.nominalClasses.single().observations.filter { it.invariant }.map { it.spelling })
        val use = root.resolve("clients").createDirectories().resolve("Main.lym")
        for (library in libraries) CompilationSession(listOf(library)).use { compiler ->
            use.writeText(client)
            val checked = compiler.check(listOf(use), listOf(root)).selectExport("clients.make")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf(
                client.replace("result.aligned", "result.hidden"),
                client.replace("PairCell(n,n)", "PairCell(n,Nat.Succ(n))"),
                client.replace("alias.reset(Nat.Succ(n))", "alias.right = 2"),
            )) {
                use.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(use), listOf(root)) }
            }
        }
    }

    @Test fun aReadOnlyCallbackStillNeedsBothLinksRestoredBeforeReentry() {
        val file = root.resolve("views").createDirectories().resolve("View.lym")
        val provider = """
            package views
            import lym.core.*
            public class PairCell(private var left: Nat, private var right: Nat) {
                public #invariant aligned { this.left == this.right }
                public fun current(): Nat #terminating #nothrow #reads {this} #modifies {} = this.left
                public fun put(n: Nat, f: fun(): Nat #nothrow #terminating #reads {this} #modifies {}): Nat #nothrow {
                    this.left = n
                    this.right = n
                    val r = f()
                    return r
                }
            }
            public fun run(): Nat #nothrow {
                val c = PairCell(0,0)
                return c.put(7, { -> c.current() })
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(provider)
            compiler.check(listOf(file), listOf(root))
            for (bad in listOf(
                provider.replace("this.right = n\n        val r = f()", "val r = f()\n        this.right = n"),
                provider.replace("#modifies {}): Nat", "#modifies {this}): Nat"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "class invariant")
            }
        }
    }

    @Test fun separatedCallsCanOccurBetweenWritesButCannotChangeTheEarlierWriteOrReenter() {
        val file = root.resolve("isolated").createDirectories().resolve("Call.lym")
        val delegated = """
            package isolated
            import lym.core.*
            public class PairCell(private var left: Nat, private var right: Nat) {
                public #invariant aligned { this.left == this.right }
                public fun put(other: PairCell, n: Nat, f: fun(x: PairCell): Nat #nothrow #terminating #reads {x} #modifies {x}): Nat #nothrow {
                    if (sameRef(this,other)) { return 0 }
                    this.left = n
                    val r = f(other)
                    this.right = n
                    return r
                }
            }
        """.trimIndent()
        val direct = """
            package isolated
            import lym.core.*
            public class Counter(var calls: Nat)
            public fun count(c: Counter): Nat #nothrow #terminating #reads {c} #modifies {c} {
                c.calls = Nat.Succ(c.calls)
                return c.calls
            }
            public class PairCell(private var left: Nat, private var right: Nat) {
                public #invariant aligned { this.left == this.right }
                public fun put(other: Counter, n: Nat): Nat #nothrow {
                    this.left = n
                    val r = count(other)
                    this.right = n
                    return r
                }
            }
        """.trimIndent()
        val snapshot = root.resolve("isolated.snapshot")
        val digest = CompilationSession().use { compiler ->
            for (valid in listOf(direct, delegated, delegated.replace("this,other", "other,this"))) {
                file.writeText(valid)
                compiler.check(listOf(file), listOf(root))
            }
            for (bad in listOf(
                delegated.replace("if (sameRef(this,other)) { return 0 }", ""),
                delegated.replace("f(other)", "f(this)"),
                delegated.replace("#reads {x}", "#reads {x,this}"),
                delegated.replace("#modifies {x}", "#modifies {x,this}"),
                direct.replace("#reads {c}", ""),
                direct.replace("this.right = n", "this.right = 0"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "class invariant")
            }
            file.writeText(delegated)
            compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val entry = "isolated.PairCell.put"
            val checked = compiler.checkLibraryFor(entry).selectExport(entry)
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
        }
    }

    @Test fun onlyDistinctRegisteredClassesCanSeparateWritesWithoutIdentityEvidence() {
        val file = root.resolve("classes").createDirectories().resolve("Call.lym")
        val source = """
            package classes
            import lym.core.*
            public class A(var number: Nat) {
                public ghost val value: Nat = this.number
            }
            public class B(var number: Nat)
            public fun keep(c: A,d: B,f: fun(x: B): Nat #nothrow #reads {x} #modifies {x}): Nat #nothrow
                #ensures {c.value == old(c.value)} = f(d)
        """.trimIndent()
        val snapshot = root.resolve("classes.snapshot")
        val digest = CompilationSession().use { compiler ->
            file.writeText(source)
            val snapshotIdentity = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            file.writeText(source.replace("public class B(var number: Nat)", "public type B = A"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
            assertContains(failure.message.orEmpty(), "#ensures")
            snapshotIdentity
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val entry = "classes.keep"
            val checked = compiler.checkLibraryFor(entry).selectExport(entry)
            val proof = checked.owner.replayDependencies(checked.name)
            assertEquals(emptySet(), proof.axioms)
            assertContains(proof.certificates.keys.map { it.value }, "lym.program.semantics.distinctClassAllocationNumbers")
        }
    }

    @Test fun genericStorageCanBeRestoredWithoutKnowingItsElementType() {
        val file = root.resolve("cells").createDirectories().resolve("Duo.lym")
        file.writeText("""
            package cells
            import lym.core.*
            public class Duo<A: Type>(private var x: A, private var y: A) {
                public #invariant agree { this.x == this.y }
                public fun change(value: A): Unit #nothrow {
                    this.x = value
                    this.y = value
                }
            }
            public fun changed<A:Type>(a:A, b:A): Duo<A> #nothrow #ensures {result.agree} {
                val d = Duo<A>(a,a)
                d.change(b)
                return d
            }
        """.trimIndent())
        CompilationSession().use { session ->
            val entry = session.check(listOf(file), listOf(root)).selectExport("cells.changed")
            assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
        }
    }

    @Test fun everyReachedPathMustBeRepairedBeforeTheObserverEvenIfTheExitIsRepaired() {
        val file = root.resolve("observe").createDirectories().resolve("Call.lym")
        val partial = """
            package observe
            import lym.core.*
            public class PairCell(private var left: Nat, private var right: Nat) {
                public #invariant aligned { this.left == this.right }
                public fun current(): Nat #terminating #nothrow = this.left
                public fun put(n: Nat, b: Bool, f: fun(): Nat #nothrow #terminating): Nat #nothrow {
                    this.left = n
                    if (b) { this.right = n }
                    val r = f()
                    this.left = r
                    this.right = r
                    return r
                }
            }
            public fun run(): Nat #nothrow {
                val c = PairCell(0,0)
                return c.put(7, true, { -> c.current() })
            }
        """.trimIndent()
        val repaired = partial.replace("this.right = n }", "this.right = n } else { this.left = 1; this.right = 1 }")
        val snapshot = root.resolve("observe.snapshot")
        val digest = CompilationSession().use { compiler ->
            for (bad in listOf(partial, repaired.replace("this.right = 1", "this.right = 0"))) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "restore open class invariant 'aligned' before observation")
            }
            file.writeText(repaired)
            val checked = compiler.check(listOf(file), listOf(root)).selectExport("observe.PairCell.put")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { it.checkLibraryFor("observe.run") }
    }

    @Test fun updatesRestoreEachWrittenPeerEvenOnExceptionAndInReplay() {
        val file = root.resolve("peers").createDirectories().resolve("Pair.lym")
        val code = """
            package peers
            import lym.core.*
            public class Cell<A:Type>(private var x: A, private var y: A) {
                public #invariant aligned { this.x == this.y }
                private #invariant hidden { this.y == this.x }
                public fun resetBoth(other: Cell<A>, n: A, fail: Bool): Unit {
                    if (sameRef(this,other)) { return Unit.unit }
                    this.x = n
                    this.y = n
                    other.x = n
                    try {
                        if (fail) { throw RuntimeException("interrupt") }
                    } finally {
                        other.y = n
                    }
                }
            }
        """.trimIndent()
        val snapshot = root.resolve("peers.snapshot")
        val digest = CompilationSession().use { session ->
            file.writeText(code)
            val identity = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for ((edit, diagnosis) in listOf(
                "if (!fail) { other.y = n }" to "exceptional exit",
                "if (fail) { other.y = n }" to "normal exit",
                "this.y = n" to "parameter 2",
            )) {
                file.writeText(code.replace("other.y = n", edit))
                val failure = assertFailsWith<LogicDiagnostic>(edit) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), diagnosis)
            }
            identity
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            val name = "peers.Cell.resetBoth"
            val checked = compiler.checkLibraryFor(name).selectExport(name)
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
        }
    }

    @Test fun replayRequiresTheWrittenPeersInvariantBeforeWritingAnotherObject() {
        val file = root.resolve("peers").createDirectories().resolve("Pair.lym")
        file.writeText("""
            package peers
            import lym.core.*
            public class Cell(private var x: Nat, private var y: Nat, private var last: Nat) {
                public #invariant aligned { this.x == this.y }
                public fun resetPeer(other: Cell, n: Nat): Unit #nothrow {
                    if (sameRef(this,other)) { return Unit.unit }
                    other.x = n
                    other.y = n
                    this.last = n
                }
            }
        """.trimIndent())
        val snapshot = root.resolve("peers.snapshot")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot) }
        Files.delete(file)
        val saved = LogicLibraryInput.localSnapshot(snapshot, digest)
        val entry = "peers.Cell.resetPeer"
        CompilationSession(listOf(saved)).use { it.checkLibraryFor(entry).selectExport(entry) }
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("peers")
        val cell = module.steps.single { it.candidate is DeclarationCandidate.NominalClass }
        val proof = cell.memberProofs.single()
        // The only assertion is other.aligned at this.last. It precedes the
        // grouped continuation proofs, which are saved on the way back out.
        val altered = EffectProofs(proof.normalExits, proof.dataAccess, proof.postconditions, proof.purity,
            proof.publicObservation, proof.termination, proof.completionPoints.drop(1), proof.literalWorkers)
        val steps = module.steps.map { if (it === cell) it.copy(memberProofs = listOf(altered)) else it }
        val bytes = LogicLibraryCodec.encode(image.copy(modules = image.modules + ("peers" to module.copy(steps = steps))))
        val path = Files.write(root.resolve("missing-point.snapshot"), bytes)
        val forged = LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(forged)).use { it.checkLibraryFor(entry) }
        }
        assertContains(failure.message.orEmpty(), "its heap proof obligations")
    }

    @Test fun observationOfAnIndependentFieldDoesNotRequirePrematureRepair() {
        val file = root.resolve("parts").createDirectories().resolve("Parts.lym")
        val code = """
            package parts
            import lym.core.*
            public class Cell(private var x: Nat, private var y: Nat, private var count: Nat) {
                public ghost val first: Nat = this.x
                public ghost val calls: Nat = this.count
                public #invariant aligned { this.first == this.y }
                public fun update(n: Nat, f: fun(): Nat #terminating #nothrow #reads {this.calls} #modifies {}): Nat #nothrow {
                    this.x = n
                    val value = f()
                    this.y = n
                    return value
                }
            }
        """.trimIndent()
        CompilationSession().use { compiler ->
            file.writeText(code)
            compiler.check(listOf(file), listOf(root))
            val peer = code.replace("update(n:", "update(other: Cell, n:")
                .replace("this.x = n", "other.x = n").replace("this.y = n", "other.y = n")
                .replace("this.calls}", "other.first}")
            for (bad in listOf(
                peer, peer.replace("other.first}", "this.first}"),
                code.replace("this.calls}", "this.first}"),
                code.replace("this.calls}", "this.calls,this.aligned}"),
                code.replace("#modifies {}", "#modifies {this.first}"),
                code.replace("this.calls}", "this}"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "open class invariant 'aligned'")
            }
        }
    }

    @Test fun changingAPropertyIntoAnInvariantInvalidatesUncheckedAllocations() {
        val file = root.resolve("raw").createDirectories().resolve("Cell.lym")
        file.writeText("""
            package raw
            public class Cell(private var x: Nat, private var y: Nat) {
                public ghost val same: Prop = this.x == this.y
            }
            public fun make(): Cell #nothrow = Cell(1,2)
        """.trimIndent())
        val snapshot = root.resolve("raw.snapshot")
        val digest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot) }
        val contents = PublishedLogicLibrary.read(LogicLibraryInput.localSnapshot(snapshot, digest)).contents
        val module = contents.modules.getValue("raw")
        val steps = module.steps.map { step ->
            val owner = step.candidate as? DeclarationCandidate.NominalClass ?: return@map step
            val value = owner.recipe.observations.single()
            val altered = NominalObservation(value.spelling, false, value.inputs, value.type, value.body, invariant = true)
            val recipe = NominalClassRecipe(owner.recipe.parameters, observations = listOf(altered))
            step.copy(candidate = DeclarationCandidate.NominalClass(owner.name, recipe, true))
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("raw" to module.copy(steps = steps))))
        val path = Files.write(root.resolve("tampered.snapshot"), bytes)
        val forged = LogicLibraryInput.localSnapshot(path, ArtifactIdentity.content(bytes).hex)
        val error = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(forged)).use { it.checkLibraryFor("raw.make") }
        }
        assertContains(error.message.orEmpty(), "invariant premises")
    }
}
