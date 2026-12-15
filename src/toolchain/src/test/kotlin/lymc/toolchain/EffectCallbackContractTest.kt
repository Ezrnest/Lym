package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertFailsWith
import lymc.artifact.ArtifactIdentity
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.sir.EffectLiteralWorkerCandidate
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.sir.effectTerminators
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

class EffectCallbackContractTest {
    @TempDir lateinit var root: Path

    @Test fun aTotalViewCannotReplaceItsSignedLocalDuringReplay() {
        val file = root.resolve("projections").createDirectories().resolve("Select.lym")
        file.writeText("""
            package projections
            import lym.core.*

            public type Read = fun(n: Nat): Pair<Nat,Nat> #nothrow #ensures { result.first == n }
            public type Plain = fun(n: Nat): Pair<Nat,Nat> #nothrow
            public fun select(left: Read, right: Read): Plain #total = right

            public fun apply(f: Read, g: Read, n: Nat): Nat #nothrow {
                val picked = select(f,g)
                return picked(n).second
            }
        """.trimIndent())
        val archive = root.resolve("projection.snapshot")
        val saved = CompilationSession().use { session ->
            LogicLibraryInput.localSnapshot(archive, session.writeLocalBuildSnapshot(listOf(file), listOf(root), archive))
        }
        Files.delete(file)
        CompilationSession(listOf(saved)).use { restored ->
            val api = restored.checkLibraryFor("projections.apply")
            val call = api.selectExport("projections.apply")
            assertEquals(emptySet(), call.owner.replayDependencies(call.name).axioms)
        }
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("projections")
        val select = module.functionName("projections.select")
        val steps = module.steps.map { step ->
            if (step.candidate.replayName != select) return@map step
            val program = step.candidate as DeclarationCandidate.Program
            val sir = program.sir
            assertEquals(SirValue.Local(1), sir.returned)
            val changed = SirFunction(sir.name, sir.universeParameters, sir.parameterTypes, sir.returnType,
                SirValue.Local(0), sir.genericParameterCount, assertNotNull(sir.postcondition))
            step.copy(candidate = program.copy(sir = changed))
        }
        val bytes = LogicLibraryCodec.encode(image.copy(modules = mapOf("projections" to module.copy(steps = steps))))
        val forged = Files.write(root.resolve("wrong.snapshot"), bytes)
        assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex))).use {
                it.checkLibraryFor("projections.apply")
            }
        }
    }

    @Test fun forwardingAHandleIncludesTheDependentReplyRankEvenWhenBothPublicDataTypesAreSmall() {
        val file = root.resolve("ranks").createDirectories().resolve("Pass.lym")
        val source = """
            package ranks
            import lym.core.*
            public inductive class Box<n: Nat>(value: Nat): Type 2
            public type Read = fun(n: Nat): Box<n> #nothrow #ensures { result.value == n }
            public fun read(f: Read,n: Nat): Nat #nothrow {
                val r = f(n)
                check { r.value == n } by proof { @assumption() }
                return r.value
            }
            public fun pass(f: Read,n: Nat): Nat #nothrow = read(f,n)
            public fun make(): Read #nothrow = { n -> Box<n>(n) }
            public fun test(): Nat #nothrow {
                val f = make()
                return pass(f,3)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            val symbol = checked.declarationName("ranks.test")
            assertEquals(emptySet(), checked.modules.single().replayDependencies(symbol).axioms)
            file.writeText(source.replace("Box<n>(n)", "Box<n>(0)"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun assertionsUseTheActualCallbackReplyAndCarryOnlyCheckedLocalEvidence() {
        val surface = testResource("fixtures/program-contracts/surface")
        val file = root.resolve("opencheck").createDirectories().resolve("Open.lym")
        val source = Files.readString(surface.resolve("OpenCallbackCheck.lym"))
        val archive = root.resolve("open.snapshot")
        val saved = CompilationSession().use { session ->
            file.writeText(source)
            val snapshot = LogicLibraryInput.localSnapshot(archive,
                session.writeLocalBuildSnapshot(listOf(file), listOf(root), archive))
            for (bad in listOf(
                source.replace("f(input)", "f(0)"),
                source.replace("second == following", "second == n"),
                source.replace("f(following)", "f(n)"),
                source.replace(" #ensures { result == n }", ""),
                source.replace("eqSym(saved,n,kept)", "eqSym(n,saved,kept)"),
                source.replace("n: Nat): Nat #nothrow {", "n: Nat): Nat #nothrow #terminating {"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
            Files.delete(file)
            snapshot
        }
        val image = PublishedLogicLibrary.read(saved).contents
        val module = image.modules.getValue("opencheck")
        val name = module.functionName("opencheck.twice")
        CompilationSession(listOf(saved)).use { restored ->
            val entry = restored.checkLibraryFor(name.value).selectExport(name.value)
            val replay = entry.owner.replayDependencies(name)
            assertEquals(emptySet(), replay.axioms)
            assertContains(replay.certificates.keys, name.child("\$heapProof"))
        }
        val step = module.steps.single { it.candidate.replayName == name }
        val proof = assertNotNull(step.effectProofs)
        val changed = EffectProofs(proof.normalExits, proof.dataAccess, proof.postconditions, proof.purity,
            proof.publicObservation, proof.termination, proof.completionPoints.dropLast(1))
        val steps = module.steps.map { if (it === step) it.copy(effectProofs = changed) else it }
        val bytes = LogicLibraryCodec.encode(image.copy(modules = mapOf("opencheck" to module.copy(steps = steps))))
        val forged = Files.write(root.resolve("missing.snapshot"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex))).use {
                it.checkLibraryFor(name.value)
            }
        }
        assertContains(failure.message.orEmpty(), "checks after calls")
    }

    @Test fun theIssuedResultHasOneMeaningInChecksAndAtThePublicExit() {
        val file = root.resolve("demo").createDirectories().resolve("Call.lym")
        val source = """
            package demo
            import lym.core.*
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun make(): Keep #nothrow = { x -> x }
            public fun call(n: Nat): Nat #nothrow #ensures { result == n } {
                val step = make()
                val first = step(n)
                val ok = check { first == n } by proof { @assumption() }
                val twice = step(first)
                check { twice == first } by proof { @assumption() }
                check { n == first } by proof { @exact(eqSym(first,n,ok)) }
                return twice
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val call = session.check(listOf(file), listOf(root)).selectExport("demo.call")
            assertEquals(emptySet(), call.owner.replayDependencies(call.name).axioms)
            for (bad in listOf(
                source.replace("step(first)", "step(0)"),
                source.replace("twice == first", "twice == 0"),
                source.replace("result == n", "result == 0"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun certifiedReplyProvidesEvidenceForTheNextApplication() {
        val file = root.resolve("positive").createDirectories().resolve("Library.lym")
        val source = """
            package positive
            import lym.core.*
            import lym.math.nat.order.*
            public type Positive = fun(x: Nat): Nat #nothrow
                #requires static { valid: Lt<0,x> } #ensures { Lt<0,result> }
            public fun twice(f: Positive, x: Nat): Nat #nothrow
                #requires static { start: Lt<0,x> } #ensures { Lt<0,result> } = f(f(x) using (valid = start))
            public fun saved(f: Positive, x: Nat): Nat #nothrow
                #requires static { start: Lt<0,x> } #ensures { Lt<0,result> } {
                val y = f(x)
                return f(y)
            }
            public fun run(): Nat #nothrow = twice({ n -> Nat.Succ(n) }, 1)
            private fun advance(n: Nat): Nat #total #requires static { Lt<0,n> }
                #ensures { Lt<0,result> } by proof { @exact(True.intro) } = Nat.Succ(n)
            public fun direct(): Nat #nothrow = twice(advance, 1)
            public fun step(x: Nat): Nat #nothrow #requires static { Lt<0,x> }
                #ensures { Lt<0,result> } = Nat.Succ(x)
            public fun named(): Nat #nothrow = twice(step, 1)
            public fun chain(x: Nat): Nat #nothrow #requires static { Lt<0,x> }
                #ensures { Lt<0,result> } = step(step(x))
            public type Action = fun(x: Nat): Nat #nothrow #requires static { start: Lt<0,x> }
            public fun forget(f: Positive): Action #nothrow = f
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            val run = checked.selectExport("positive.run")
            assertEquals(emptySet(), run.owner.linkedEffectNormalExitsOf(run.name).axioms)
            val snapshot = root.resolve("positive.snapshot")
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.delete(file)
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { restored ->
                val entry = restored.checkLibraryFor("positive.saved").selectExport("positive.saved")
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
            }
            for (bad in listOf(
                source.replace("f(y)", "f(0)"),
                source.replace("forget(f: Positive): Action", "forget(f: Action): Positive"),
                source.replace("Nat.Succ(n)", "0"),
                source.replace("Nat.Succ(x)", "0"),
                source.replace("step(x: Nat): Nat #nothrow #requires static { Lt<0,x>", "step(x: Nat): Nat #nothrow #requires static { Lt<10,x>"),
                source.replace("Lt<0,result> } = Nat.Succ(x)", "result == result } = Nat.Succ(x)"),
                source.replaceFirst("Lt<0,result>", "Lt<0,x>"),
                source.replaceFirst("Lt<0,x>", "Lt<10,x>"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun executableCallbackChecksFollowThePublicHandleAndReplay() {
        val file = root.resolve("guarded").createDirectories().resolve("Library.lym")
        val source = """
            package guarded
            import lym.core.*
            public class Failed(var code: Nat): RuntimeException("guard")
            public type Guarded = fun(x: Nat, y: Nat): Nat #nothrow
                #requires { first: x == 0 } else throw Failed(41)
                #requires { second: y == 0 } else throw Failed(y)
            public fun run(f: Guarded, x: Nat, y: Nat): Nat #nothrow =
                try { f(x,y) } catch { case caught: Failed => caught.code }
            public fun known(f: Guarded): Nat #nothrow = f(0,0)
            public fun use(n: Nat): Nat #nothrow = run({ x, y -> x }, n, n)
            public fun select(f: Guarded, g: Guarded, n: Nat): Nat #throws Exception = f(n,n)
            public fun guarded(x: Nat, y: Nat): Nat #nothrow #requires static { x == 0 } #requires static { y == 0 } = x
            public fun forward(): Guarded #nothrow = guarded
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val snapshot = root.resolve("guards.snapshot")
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.delete(file)
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use {
                val library = it.checkLibraryFor("guarded.use")
                val entry = library.selectExport("guarded.use")
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
                val run = assertNotNull(library.effectExecutionEntry("guarded.run"))
                val known = assertNotNull(library.effectExecutionEntry("guarded.known"))
                fun decisions(sir: SirEffectFunction) = effectTerminators(sir.blocks)
                    .filterIsInstance<SirEffectTerminator.Decide>().mapNotNull { it.runtimeGuard?.requirementIndex }.toList()
                assertEquals(listOf(0, 1), decisions(run.sir))
                assertEquals(emptyList(), decisions(known.sir))
            }
            val adapt = source + """
                |
                |public type Changed = fun(x: Nat, y: Nat): Nat #nothrow
                |    #requires { first: x == 0 } else throw Failed(41)
                |    #requires { second: y == 0 } else throw Failed(y)
                |public fun adapt(f: Guarded): Changed #nothrow = f
            """.trimMargin()
            file.writeText(adapt)
            session.check(listOf(file), listOf(root)).selectExport("guarded.adapt")
            for (bad in listOf(
                adapt.replaceFirst("Failed(41)", "Failed(42)"),
                adapt.replaceFirst("first: x == 0", "first: y == 0").replaceFirst("second: y == 0", "second: x == 0"),
                source.replace("f(0,0)", "f(0,1)"),
                source.replace("#requires static { y == 0 }", "#requires static { y == 1 }"),
                source.replace("#requires { second:", "#requires static { second:").replace(" else throw Failed(y)", ""),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun currentCallbackPremisesCanBeProvedOnlyUntilTheNextAliasedWrite() {
        val file = root.resolve("calls").createDirectories().resolve("Current.lym")
        val source = """
            package calls
            import lym.core.*
            public class Cell(var n: Nat, var other: Nat)
            public class Failed(var code: Nat): RuntimeException("guard")
            public type Start = fun(c: Cell): Nat #nothrow #requires { active: c.n == 0 } else throw Failed(41)
            public fun apply(c: Cell, op: Start): Nat #nothrow =
                try { op(c) } catch { case caught: Failed => caught.code }
            public fun inc(c: Cell): Nat #nothrow #requires { c.n == 0 } else throw Failed(41) {
                c.n = Nat.Succ(c.n)
                return c.n
            }
            public fun entry(): List<Nat> #nothrow {
                val c = Cell(0,0)
                val f: Start = inc
                return [apply(c,f),apply(c,f),c.n]
            }
            public fun known(c: Cell,f: Start): Nat #nothrow #requires static { c.n == 0 } {
                val alias = c
                return f(c)
            }
            public type Other = fun(c: Cell): Nat #nothrow #requires { c.n == 0 } else throw Failed(41)
            public fun forward(f: Start): Other #nothrow = f
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("calls.entry")
            for (bad in listOf(
                source.replace("return f(c)", "alias.n = 1; return f(c)"),
                source.replaceFirst("requires { c.n == 0 }", "requires { c.other == 0 }"),
                source.replace("Other = fun(c: Cell): Nat #nothrow #requires { c.n",
                    "Other = fun(c: Cell): Nat #nothrow #requires { c.other"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun indexedAccessRetainsTheActualArrayAndHalfOpenEndpoints() {
        val file = root.resolve("slices").createDirectories().resolve("Library.lym")
        val source = """
            package slices
            import lym.collections.array.*
            import lym.core.*

            public class Box(var contents: Array<Nat,2>)
            public type Put = fun(a: MutableArray<Nat,2>, i: Index<2>): Unit #nothrow #reads {} #modifies { a[i] }
            public fun apply(a: MutableArray<Nat,2>, i: Index<2>, put: Put): Unit
                #nothrow #reads {} #modifies { a[i] } = put(a, i)
            public fun change(a: MutableArray<Nat,2>, i: Index<2>, j: Index<2>): Unit
                #nothrow #reads {} #modifies { a[i] } = apply(a, i, { xs, k -> xs.setIndexed(k,7) })
            public fun update(b: Box, i: Index<2>, f: fun(k: Index<2>): Unit
                #nothrow #reads { b.contents[0..<2] } #modifies { b.contents[k..<2] }): Unit
                #nothrow #reads { b.contents[0..<2] } #modifies { b.contents[i..<2] } = f(i)
            public fun send(b: Box, i: Index<2>): Unit
                #nothrow #reads { b.contents[0..<2] } #modifies { b.contents[i..<2] } =
                update(b, i, { k -> {
                    val n = b.contents.getIndexed(k)
                    b.contents = b.contents.updatedIndexed(k, n)
                } })
            public fun write(b: Box, i: Index<2>, j: Index<2>): Unit #nothrow #reads {} #modifies { b.contents[i] } {
                val set: fun(n: Nat): Unit #nothrow #reads {} #modifies { b.contents[i] } =
                    { n -> { b.contents = b.contents.updatedIndexed(i, n) } }
                return set(3)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            for (name in listOf("slices.change", "slices.send", "slices.write")) {
                val selected = checked.selectExport(name)
                assertEquals(emptySet(), selected.owner.linkedEffectAccessOf(selected.name).axioms)
            }
            for (bad in listOf(
                source.replace("apply(a, i, {", "apply(a, j, {"),
                source.replace("updatedIndexed(i, n)", "updatedIndexed(j, n)"),
                source.replace("b.contents[k..<2]", "b.contents[k..<3]"),
                source.replace("b.contents[k..<2]", "b.contents[0..<1]"),
                source.replace("a[i] } = put", "a[0..<1] } = put"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#reads/#modifies")
            }
            file.writeText(source)
            val header = root.resolve("slices.lymlib")
            val published = session.publishInterface(listOf(file), listOf(root), header)
            Files.delete(file)
            val client = root.resolve("client").createDirectories().resolve("Use.lym")
            val use = """
                package client
                import lym.collections.array.*
                import lym.core.*
                import slices.Put
                import slices.apply
                public fun put(a: MutableArray<Nat,2>, i: Index<2>, j: Index<2>): Unit
                    #nothrow #reads {} #modifies { a[i] } = apply(a, i, { xs, k -> xs.setIndexed(k,9) })
            """.trimIndent()
            CompilationSession(listOf(LogicLibraryInput(header, published.sha256))).use { consumer ->
                client.writeText(use)
                val entry = consumer.check(listOf(client), listOf(root)).selectExport("client.put")
                assertEquals(emptySet(), entry.owner.replayDependencies(entry.name).axioms)
                client.writeText(use.replace("setIndexed(k,", "setIndexed(j,"))
                assertContains(assertFailsWith<LogicDiagnostic> {
                    consumer.check(listOf(client), listOf(root))
                }.message.orEmpty(), "#reads/#modifies")
            }
        }
    }

    @Test fun localAccessFollowsSelectedCapturesThroughFurtherRegistrations() {
        val file = root.resolve("frames").createDirectories().resolve("Library.lym")
        val source = """
            package frames
            public class Cell(var value: Nat)
            public fun local(c: Cell, d: Cell): Nat #nothrow #reads {c.value} #modifies {c.value} {
                val set: fun(n: Nat): Nat #nothrow #reads {c.value} #modifies {c.value} = { n -> { c.value = n; c.value } }
                val other: fun(n: Nat): Nat #nothrow #reads {d.value} #modifies {d.value} = { n -> { d.value = n; d.value } }
                val alias = set
                return alias(set(5))
            }
            public fun create(c: Cell): Nat #nothrow #reads {} #modifies {} {
                val later: fun(n: Nat): Nat #nothrow = { n -> { c.value = n; c.value } }
                return 0
            }
            public fun ignore(c: Cell, op: fun(n: Nat): Nat #nothrow #reads {c.value} #modifies {c.value}): Nat
                #nothrow #reads {} #modifies {} = 0
            public fun use(c: Cell, op: fun(n: Nat): Nat #nothrow #reads {c.value} #modifies {c.value}): Nat
                #nothrow #reads {c.value} #modifies {c.value} = op(7)
            public fun send(c: Cell): Nat #nothrow #reads {c.value} #modifies {c.value} =
                use(c, { n -> { c.value = n; c.value } })
            public fun relay(c: Cell, op: fun(n: Nat): Nat #nothrow #reads {c.value} #modifies {c.value}): Nat
                #nothrow #reads {c.value} #modifies {c.value} = use(c, op)
            public fun again(c: Cell, d: Cell): Nat #nothrow #reads {c.value} #modifies {c.value} {
                val first: fun(n: Nat): Nat #nothrow #reads {c.value} #modifies {c.value} = { n -> { c.value = n; c.value } }
                val second: fun(n: Nat): Nat #nothrow #reads {d.value} #modifies {d.value} = { n -> { d.value = n; d.value } }
                return relay(c, first)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.check(listOf(file), listOf(root))
            for (name in listOf("frames.local", "frames.create", "frames.ignore", "frames.send", "frames.again")) {
                val selected = checked.selectExport(name)
                assertEquals(emptySet(), selected.owner.linkedEffectAccessOf(selected.name).axioms)
            }
            for (bad in listOf(
                source.replace("val alias = set", "val alias = other"),
                source.replace("alias(set(5))", "alias(other(5))"),
                source.replace("return 0", "return later(0)"),
                source.replace("send(c: Cell): Nat #nothrow #reads {c.value}", "send(c: Cell): Nat #nothrow #reads {}"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#reads/#modifies")
            }
        }
    }

    @Test fun eachInvocationMustFitTheCallersActualReadAndWriteRanges() {
        val file = root.resolve("access").createDirectories().resolve("Library.lym")
        val source = """
            package access
            import lym.core.*
            public class Cell(var value: Nat, var other: Nat)
            public type Change = fun(x: Cell): Nat #nothrow #reads {x.value} #modifies {x.value}
            public fun both(a: Cell, b: Cell, op: Change): Nat #nothrow
                #reads {a.value, b.value} #modifies {a.value, b.value} {
                val n = op(a)
                return op(b)
            }
            public fun again(c: Cell, d: Cell, op: Change): Nat #nothrow #reads {c.value} #modifies {c.value} {
                val alias = c
                val n = op(alias)
                return op(c)
            }
            public fun captured(a: Cell, b: Cell, f: fun(x: Nat): Nat #nothrow #terminating
                #reads {a.value} #modifies {b.value} #ensures { result == x }, n: Nat): Nat
                #nothrow #terminating #reads {a.value} #modifies {b.value} #ensures { result == n } = f(f(n))
            public fun inspect(c: Cell, f: fun(): Nat #nothrow #modifies {}): Nat #nothrow #modifies {} = f()
            public fun forward(c: Cell, op: Change): Nat #nothrow #reads {c.value} #modifies {c.value} =
                both(c, c, op)
            public fun unused(c: Cell, f: fun(): Nat #nothrow): Nat #nothrow #reads {} #modifies {} = 0
            public fun same(n: Nat, f: fun(x: Nat): Nat #nothrow #reads {} #modifies {}
                #requires static { exact: x == n }): Nat #nothrow #reads {} #modifies {} = f(n)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val snapshot = root.resolve("access.snapshot")
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.delete(file)
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use {
                val checked = it.checkLibraryFor("access.both").selectExport("access.both")
                val replay = checked.owner.replayDependencies(checked.name)
                assertContains(replay.certificates.keys, checked.name.child("\$dataAccess"))
                assertEquals(emptySet(), replay.axioms)
            }
            for (bad in listOf(
                source.replace("#reads {a.value, b.value}", "#reads {a.value}"),
                source.replace("#modifies {a.value, b.value}", "#modifies {a.value}"),
                source.replace("val alias = c", "val alias = d"),
                source.replace("#reads {a.value} #modifies {b.value} #ensures { result == n }",
                    "#reads {b.value} #modifies {a.value} #ensures { result == n }"),
                source.replace("fun(): Nat #nothrow #modifies {}", "fun(): Nat #nothrow"),
                source.replace("#reads {x.value}", "#reads {x.other}"),
                source.replace("#modifies {x.value}", "#modifies {x.other}"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#reads/#modifies")
            }
        }
    }

    @Test fun callbackFramesNeedTheActualReadOnlyOrSeparatedWriteBoundAtEachApplication() {
        val file = root.resolve("kept").createDirectories().resolve("Proof.lym")
        val source = """
            package kept
            import lym.core.*
            public class Counter(var calls: Nat) {
                public ghost val count: Nat = this.calls
            }
            public fun keep(c: Counter, f: fun(x: Nat): Nat #nothrow #reads {c} #modifies {}): Nat
                #nothrow #ensures { c.count == old(c.count) } = f(f(6))
            public fun completed(c: Counter, f: fun(x: Nat): Nat #nothrow #terminating
                    #modifies {} #ensures {result == x}): Nat #nothrow #terminating
                #ensures {c.count == old(c.count)} #ensures {result == 6} = f(f(6))
            public fun apart(c: Counter, other: Counter, f: fun(x: Counter): Nat #nothrow #reads {x} #modifies {x}): Nat
                #nothrow #ensures { c.count == old(c.count) } {
                if (sameRef(c,other)) { return 0 }
                return f(other)
            }
            public fun distinct(c: Counter, other: Counter, f: fun(x: Counter): Nat #nothrow #reads {x} #modifies {x}): Nat
                #nothrow #requires static { apart: sameRef(c,other) == false } #ensures { c.count == old(c.count) } {
                return f(other)
            }
        """.trimIndent()
        val snapshot = root.resolve("kept.snapshot")
        val digest = CompilationSession().use { compiler ->
            file.writeText(source)
            val digest = compiler.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                source.replace("#modifies {}", "#modifies {c}"),
                source.replace("#reads {c} #modifies {}", "#reads {c}"),
                source.replace("if (sameRef(c,other)) { return 0 }", ""),
                source.replace("return f(other)", "return f(c)"),
                source.replace("sameRef(c,other) == false", "sameRef(c,other) == true"),
                source.replace("result == 6", "result == 5"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
            digest
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { compiler ->
            for (entry in listOf("kept.keep", "kept.completed", "kept.apart", "kept.distinct")) {
                val checked = compiler.checkLibraryFor(entry).selectExport(entry)
                val replay = checked.owner.replayDependencies(checked.name)
                assertEquals(emptySet(), replay.axioms)
                assertContains(replay.certificates.keys, checked.name.child("\$heapPost\$0"))
            }
        }
    }

    @Test fun repeatedCompletionUsesEachSelectedHandleAndTheReachedHeap() {
        val file = root.resolve("finish").createDirectories().resolve("Library.lym")
        val source = """
            package finish
            import lym.core.*
            public class Cell(var value: Nat)
            public type End = fun(x: Nat): Nat #nothrow #terminating
            public fun twice(f: End, n: Nat): Nat #terminating #nothrow = f(f(n))
            public fun keep(f: fun(x: Nat): Nat #nothrow #terminating #ensures { result == x }, n: Nat): Nat
                #terminating #nothrow #ensures { result == n } = f(f(n))
            public fun two(c: Cell, op: fun(): Nat #terminating #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) }): Nat
                #terminating #nothrow #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
                val a = op()
                return op()
            }
            public fun keepLocal(n: Nat): Nat #terminating #nothrow #ensures { result == n } {
                val cb: fun(x: Nat): Nat #nothrow #terminating #ensures { result == x } = { x -> x }
                return cb(cb(n))
            }
            public fun local(n: Nat): Nat #terminating #nothrow {
                val h: End = { x -> x }
                val g: End = { x -> 0 }
                return h(g(n))
            }
            public fun attempt(c: Cell, issue: RuntimeException, f: fun(stop: Bool): Nat #throws RuntimeException #terminating
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures throws { if (stop) ((error == issue) ∧ (c.value == Nat.Succ(old(c.value)))) else False }
            ): RuntimeException #terminating #nothrow
                #ensures { result == issue } #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
                try { f(false); f(true); issue } catch { case caught: RuntimeException => caught }
            public fun count(c: Cell): Nat #terminating #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) } {
                val h: fun(): Nat #terminating #nothrow #ensures { c.value == Nat.Succ(old(c.value)) } =
                    { -> { c.value = Nat.Succ(c.value); 1 } }
                return h()
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            val snapshot = root.resolve("finish.snapshot")
            val digest = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            Files.delete(file)
            CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use {
                val checked = it.checkLibraryFor("finish.twice").selectExport("finish.twice")
                assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            }
            for (bad in listOf(
                source.replace("End = fun(x: Nat): Nat #nothrow #terminating", "End = fun(x: Nat): Nat #nothrow"),
                source.replace("op: fun(): Nat #terminating", "op: fun(): Nat"),
                source.replace("val a = op()", "val a = 0"),
                source.replace("f(false)", "f(true)"),
                source.replace("return cb(cb(n))", "return cb(cb(0))"),
                source.replace("#throws RuntimeException #terminating", "#throws RuntimeException"),
                source.replace("val g: End", "val g: fun(x: Nat): Nat #nothrow"),
                source.replace("= f(f(n))", "= f(f(0))"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun accessAndTerminationAreCheckedAgainstTheLiftedWorker() {
        val file = root.resolve("bounds").createDirectories().resolve("Library.lym")
        val source = """
            package bounds
            public class Cell(var value: Nat, var other: Nat)
            public type Edit = fun(c: Cell): Nat #nothrow #terminating #reads {c.value} #modifies {c.value}
            public type Read = fun(c: Cell): Nat #nothrow #reads {c.value} #modifies {}
            public fun run(c: Cell, op: Edit): Nat #nothrow = op(c)
            public fun tick(c: Cell): Nat #nothrow #terminating #reads {c.value} #modifies {c.value} {
                c.value = 2
                return c.value
            }
            public fun localOnly(c: Cell): Nat #nothrow #reads {c.value} #modifies {c.value} {
                c.value = 2
                return c.value
            }
            public fun apply(c: Cell, d: Cell): Nat #nothrow {
                val cb: fun(): Nat #nothrow #terminating #reads {c.value} #modifies {c.value}
                    #ensures { result == c.value } = { -> { c.value = 1; c.value } }
                val a = cb()
                val b = run(c, tick)
                return run(c, { x -> { x.value = b; x.value } })
            }
            public type NoWrite = fun(x: Cell): Nat #nothrow #modifies {}
            public fun weaken(r: Read): NoWrite #nothrow = r
        """.trimIndent()
        val archive = root.resolve("bounds.snapshot")
        CompilationSession().use { session ->
            file.writeText(source)
            val snapshot = session.writeLocalBuildSnapshot(listOf(file), listOf(root), archive)
            val archiveInput = LogicLibraryInput.localSnapshot(archive, snapshot)
            val program = PublishedLogicLibrary.read(archiveInput).contents.modules.getValue("bounds").steps
                .map { it.candidate }.filterIsInstance<DeclarationCandidate.EffectProgram>()
                .single { it.sir.name.value.startsWith("bounds.apply") }
            assertEquals(listOf(true, true, true), program.literalWorkers.map { it.terminating })
            val header = root.resolve("bounds.lymi")
            val published = session.publishInterface(listOf(file), listOf(root), header)
            Files.delete(file)
            CompilationSession(listOf(archiveInput)).use {
                val checked = it.checkLibraryFor("bounds.apply").selectExport("bounds.apply")
                assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            }
            CompilationSession(listOf(LogicLibraryInput(header, published.sha256))).use {
                val entry = root.resolve("consumer").createDirectories().resolve("Call.lym")
                val call = """
                    package consumer
                    import bounds.*
                    public fun use(c: Cell): Nat #nothrow = run(c, tick)
                """.trimIndent()
                entry.writeText(call)
                it.check(listOf(entry), listOf(root)).selectExport("consumer.use")
                for (ref in listOf("localOnly", "{ k -> localOnly(k) }")) {
                    entry.writeText(call.replace("tick", ref))
                    val failure = assertFailsWith<LogicDiagnostic>(ref) { it.check(listOf(entry), listOf(root)) }
                    assertContains(failure.message.orEmpty(), "#terminating")
                }
            }
            // The local leaf has a checked equation. It can supply a completion proof here.
            file.writeText(source.replace("run(c, tick)", "run(c, localOnly)"))
            session.check(listOf(file), listOf(root)).selectExport("bounds.apply")
            for (bad in listOf(
                source.replace("c.value = 1", "d.value = 1"),
                source.replace("x.value = b", "x.other = b"),
                source.replace("x.value = b", "x.value = x.other"),
                source.replace("x.value = b", "while (true) { x.value = b }"),
                source.replace("weaken(r: Read)", "weaken(r: Edit)"),
                source.replace("NoWrite = fun(x: Cell): Nat #nothrow", "NoWrite = fun(x: Cell): Nat #nothrow #terminating"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun savedHandlesAndForwardedCallsUseThePublishedPredicate() {
        val file = root.resolve("steps").createDirectories().resolve("Library.lym")
        file.writeText("""
            package steps
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun twice(f: Keep, n: Nat): Nat #nothrow #ensures { result == n } = f(f(n))
            public fun keep(n: Nat): Nat #nothrow #ensures { result == n } = n
            public fun local(n: Nat): Nat #nothrow #ensures { result == n } {
                val cb: Keep = { x -> x }
                return cb(n)
            }
        """.trimIndent())
        val header = root.resolve("steps.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), listOf(root), header) }
        Files.delete(file)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val program = """
            package client
            import steps.*
            public fun saved(f: Keep, x: Nat): Nat #nothrow #ensures { result == x } {
                val cb = f
                return cb(cb(x))
            }
            public fun forward(f: Keep, x: Nat): Nat #nothrow #ensures { result == x } = twice(f, x)
            public fun entry(x: Nat): Nat #nothrow #ensures { result == x } = twice(keep, x)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(program)
            val checked = session.check(listOf(client), listOf(root)).selectExport("client.entry")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf("twice(keep, 0)", "twice({ n -> 0 }, x)")) {
                client.writeText(program.replace("twice(keep, x)", bad))
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(root)) }
            }
        }
    }

    @Test fun droppingBothTheWorkerClauseAndItsProofCannotForgeAHandle() {
        checkStrippedWorker("#ensures { result == x }", "#ensures")
        checkStrippedWorker("#reads {} #modifies {}", "#reads")
        checkStrippedWorker("#terminating", "#terminating")
    }

    private fun checkStrippedWorker(clause: String, missing: String) {
        val file = root.resolve("binding").createDirectories().resolve("Maker.lym")
        file.writeText("""
            package binding
            public type Keep = fun(x: Nat): Nat #nothrow $clause
            public fun make(): Keep #nothrow = { x -> x }
        """.trimIndent())
        val name = file.functionNames()("binding.make")
        val archive = root.resolve("maker.snapshot")
        val input = CompilationSession().use { publisher ->
            LogicLibraryInput.localSnapshot(archive, publisher.writeLocalBuildSnapshot(listOf(file), listOf(root), archive))
        }
        Files.delete(file)
        fun check(library: LogicLibraryInput) = CompilationSession(listOf(library)).use {
            it.checkLibraryFor(name.value).selectExport(name.value)
        }
        val checked = check(input)
        val deps = checked.owner.replayDependencies(name)
        assertEquals(emptySet(), deps.axioms)
        val contents = PublishedLogicLibrary.read(input).contents
        val module = contents.modules.getValue("binding")
        val changed = module.steps.map { step ->
            if (step.candidate.replayName != name) return@map step
            val program = step.candidate as DeclarationCandidate.EffectProgram
            val proofs = assertNotNull(step.effectProofs)
            val actual = program.literalWorkers.single()
            val stripped = EffectLiteralWorkerCandidate(actual.sir, actual.definition, actual.loopWorkers)
            val proof = proofs.literalWorkers.single()
            step.copy(candidate = program.copy(literalWorkers = listOf(stripped)),
                effectProofs = EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions, proofs.purity,
                    proofs.publicObservation, proofs.termination, proofs.completionPoints,
                    listOf(EffectProofs(proof.normalExits, null, emptyList()))))
        }
        val bytes = LogicLibraryCodec.encode(contents.copy(modules = mapOf("binding" to module.copy(steps = changed))))
        val forged = Files.write(root.resolve("missing.snapshot"), bytes)
        val failure = assertFailsWith<LogicInputError> {
            check(LogicLibraryInput.localSnapshot(forged, ArtifactIdentity.content(bytes).hex))
        }
        assertContains(failure.message.orEmpty(), "lacks the requested $missing")
    }

    @Test fun aWeakerViewCanForgetButCannotInventAResultLaw() {
        val file = root.resolve("views").createDirectories().resolve("Views.lym")
        val source = """
            package views
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public type Plain = fun(x: Nat): Nat #nothrow
            public type Zero = fun(x: Nat): Nat #nothrow #ensures { result == 0 }
            public fun apply(f: Keep): Nat #nothrow {
                val g: Plain = f
                return g(4)
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("views.apply")
            for (bad in listOf(
                source.replace("g: Plain", "g: Zero"),
                source.replace("f: Keep", "f: Plain").replace("g: Plain", "g: Keep"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun eachInvocationUsesTheHeapAtItsOwnEntry() {
        val file = root.resolve("state").createDirectories().resolve("Counter.lym")
        val source = """
            package state
            import lym.core.*
            public class Counter(var value: Nat)
            public fun twice(c: Counter, f: fun(x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) }, n: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } = f(f(n))
            public fun run(c: Counter, n: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
                twice(c, { x -> { c.value = Nat.Succ(c.value); x } }, n)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.run")
            for (bad in listOf(
                source.replace("f(f(n))", "f(n)"),
                source.replace("c.value = Nat.Succ(c.value)", "c.value = 0"),
                source.replace("c.value = Nat.Succ(c.value); ", ""),
                source.replace("run(c: Counter,", "run(c: Counter, d: Counter,").replace("c.value = Nat.Succ(c.value)", "d.value = Nat.Succ(d.value)"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun callbacksUseTheActualObjectOperandAcrossPublication() {
        val file = root.resolve("state").createDirectories().resolve("Counter.lym")
        file.writeText("""
            package state
            import lym.core.*
            public class Counter(var value: Nat)
            public type Step = fun(c: Counter, n: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures { result == n }
            public fun apply(f: Step, c: Counter, x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) }
                #ensures { result == x } = f(c, f(c, x))
        """.trimIndent())
        val header = root.resolve("counter.lymi")
        val publication = CompilationSession().use { it.publishInterface(listOf(file), listOf(root), header) }
        Files.delete(file)
        val client = root.resolve("client").createDirectories().resolve("Entry.lym")
        val program = """
            package client
            import state.*
            import lym.core.*
            public fun run(c: Counter, d: Counter, x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } #ensures { result == x } =
                apply({ box, y -> { box.value = Nat.Succ(box.value); y } }, c, x)
        """.trimIndent()
        CompilationSession(listOf(LogicLibraryInput(header, publication.sha256))).use { session ->
            client.writeText(program)
            val checked = session.check(listOf(client), listOf(root)).selectExport("client.run")
            assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            for (bad in listOf(
                program.replace("}, c, x)", "}, d, x)"),
                program.replace("; y }", "; 0 }"),
                program.replace("box.value =", "c.value ="),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(client), listOf(root)) }
            }
        }
    }

    @Test fun aLocalClosureRetainsItsActualCaptureAfterAnotherBinding() {
        val file = root.resolve("state").createDirectories().resolve("Local.lym")
        val source = """
            package state
            import lym.core.*
            public class Cell(var value: Nat)
            public fun local(c: Cell, d: Cell, x: Nat): Nat #nothrow
                #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
                val tick: fun(n: Nat): Nat #nothrow #ensures { c.value == Nat.Succ(old(c.value)) } =
                    { n -> { c.value = Nat.Succ(c.value); n } }
                val other: fun(n: Nat): Nat #nothrow #ensures { d.value == Nat.Succ(old(d.value)) } =
                    { n -> { d.value = Nat.Succ(d.value); n } }
                return tick(tick(x))
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.local")
            file.writeText(source.replace("tick(tick(x))", "tick(other(x))"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun aCallbackCanRelateTheReachedFieldToTheActualReply() {
        val file = root.resolve("state").createDirectories().resolve("Cell.lym")
        val source = """
            package state
            public class Cell(var value: Nat)
            public fun read(c: Cell, f: fun(): Nat #nothrow #ensures { c.value == result }): Nat
                #nothrow #ensures { c.value == result } = f()
            public fun unchanged(c: Cell, f: fun(): Nat #nothrow #ensures { c.value == old(c.value) }): Nat
                #nothrow #ensures { c.value == old(c.value) } = f()
            public fun use(c: Cell): Nat #nothrow {
                val n = unchanged(c, { -> 0 })
                return read(c, { -> c.value })
            }
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.use")
            file.writeText(source.replace("-> c.value", "-> 0"))
            assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
        }
    }

    @Test fun aHandlerSeesTheWriteBeforeFailure() {
        val file = root.resolve("state").createDirectories().resolve("Attempt.lym")
        val source = """
            package state
            import lym.core.*
            public class Count(var value: Nat)
            public class Missing(): Exception("missing")
            public fun attempt(c: Count, f: fun(fail: Bool): Nat #throws Missing
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures throws { c.value == Nat.Succ(old(c.value)) }, fail: Bool): Nat #nothrow
                #ensures { c.value == Nat.Succ(old(c.value)) } =
                try { f(fail) } catch { case caught: Exception => c.value }
            public fun run(c: Count, issue: Missing, fail: Bool): Nat #nothrow =
                attempt(c, { stop -> {
                    c.value = Nat.Succ(c.value)
                    if (stop) { throw issue }
                    7
                } }, fail)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.run")
            for (bad in listOf(
                source.replace("c.value = Nat.Succ(c.value)", "").replace("7", "c.value = Nat.Succ(c.value); 7"),
                source.replace("throw issue", "c.value = 0; throw issue"),
                source.replace("#ensures throws { c.value == Nat.Succ(old(c.value)) }", ""),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun aSecondFailureRetainsTheFirstWriteAndTheSameException() {
        val file = root.resolve("state").createDirectories().resolve("Retry.lym")
        val source = """
            package state
            import lym.core.*
            public class Count(var value: Nat)
            public fun retry(c: Count, issue: RuntimeException, f: fun(stop: Bool): Nat #throws RuntimeException
                #ensures { c.value == Nat.Succ(old(c.value)) }
                #ensures throws { if (stop) ((error == issue) ∧ (c.value == Nat.Succ(old(c.value)))) else False }
            ): RuntimeException #nothrow
                #ensures { result == issue } #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
                try { f(false); f(true); issue } catch { case caught: RuntimeException => caught }
            public fun run(c: Count, issue: RuntimeException, other: RuntimeException): RuntimeException #nothrow =
                retry(c, issue, { stop -> {
                    c.value = Nat.Succ(c.value)
                    if (stop) { throw issue }
                    7
                } })
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("state.run")
            for (bad in listOf(
                source.replace("throw issue", "throw other"),
                source.replace("f(false)", "f(true)"),
                source.replace("if (stop) { throw issue }", "if (true) { throw issue }"),
                source.replace("error == issue", "error == error"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }

    @Test fun aPropagatedExitIdentifiesTheOnlyPossibleGuardAndItsState() {
        val file = root.resolve("guarded").createDirectories().resolve("Propagation.lym")
        val source = """
            package guarded
            import lym.core.*
            public class Counter(var n: Nat)
            public fun observe(t: Counter,issue: RuntimeException,fail: Bool,
                visit: (fun(stop: Bool): Unit #throws RuntimeException
                    #ensures { t.n == Nat.Succ(old(t.n)) }
                    #ensures throws { if (stop) ((error == issue) ∧ (t.n == Nat.Succ(old(t.n)))) else False })): Unit
                #throws RuntimeException
                #ensures { t.n == Nat.Succ(Nat.Succ(old(t.n))) }
                #ensures throws { t.n == Nat.Succ(Nat.Succ(old(t.n))) }
                #ensures throws { fail == true }
                #ensures throws { error == issue } {
                visit(false)
                visit(fail)
            }
            public fun converse(fail: Bool, operation: fun(allowed: Bool): Unit #throws RuntimeException
                #ensures throws { if (allowed) False else True }): Unit #throws RuntimeException
                #ensures throws { fail == false } = operation(fail)
        """.trimIndent()
        val snapshot = root.resolve("guarded.snapshot")
        val digest = CompilationSession().use { session ->
            file.writeText(source)
            val checked = session.writeLocalBuildSnapshot(listOf(file), listOf(root), snapshot)
            for (bad in listOf(
                source.replace("else False", "else True"),
                source.replace("if (allowed) False", "if (allowed) True"),
                source.replace("fail == true", "fail == false"),
                source.replace("fail == false", "fail == true"),
                source.replace("visit(false)", "visit(fail)"),
                source.replaceFirst("error == issue", "error == error"),
            )) {
                file.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
                assertContains(failure.message.orEmpty(), "#ensures")
            }
            checked
        }
        Files.delete(file)
        CompilationSession(listOf(LogicLibraryInput.localSnapshot(snapshot, digest))).use { restored ->
            for (name in listOf("guarded.observe", "guarded.converse")) {
                val checked = restored.checkLibraryFor(name).selectExport(name)
                assertEquals(emptySet(), checked.owner.replayDependencies(checked.name).axioms)
            }
        }
    }

    @Test fun resultFollowsTheActualArgumentAndBinding() {
        val file = root.resolve("calls").createDirectories().resolve("Calls.lym")
        val source = """
            package calls
            public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }
            public fun twice(f: Keep, n: Nat): Nat #nothrow #ensures { result == n } = f(f(n))
            private fun identity(x: Nat): Nat #nothrow #ensures { result == x } = x
            public fun apply(n: Nat): Nat #nothrow = twice(identity, n)
            public fun run(n: Nat): Nat #nothrow = twice({ x -> x }, n)
        """.trimIndent()
        CompilationSession().use { session ->
            file.writeText(source)
            session.check(listOf(file), listOf(root)).selectExport("calls.run")
            for (bad in listOf(
                source.replace("f(f(n))", "f(f(0))"),
                source.replace("x -> x", "x -> 0"),
                source.replace("#ensures { result == x } = x", "#ensures { result == 0 } = 0"),
            )) {
                file.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { session.check(listOf(file), listOf(root)) }
            }
        }
    }
}
