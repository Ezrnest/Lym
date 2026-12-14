package lymc.toolchain

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.atomic.AtomicReference
import kotlin.io.path.createDirectories
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotSame
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.core.LDeclarationKind
import lymc.core.LName
import lymc.core.LymTerm
import lymc.elab.LogicDiagnostic
import lymc.frontend.sourceTextDigest
import lymc.signature.preludeName
import org.junit.jupiter.api.io.TempDir

class CompilationSessionTest {
    @TempDir lateinit var root: Path

    private companion object {
        val checkedPrelude by lazy { CompilationSession().use { it.checkPrelude() } }
    }

    @Test fun failedUserCheckCanShareThePreludeItInstalled() {
        val shared = AtomicReference<CheckedModuleSnapshot>()
        val text = """
            package client
            public import lym.core.boolDecidableEq
            public ghost fun answer(): Nat = true
        """.trimIndent()
        val source = source("client/Answer.lymx", text)
        CompilationSession(null, sharedSourcePrelude = shared).use { session ->
            val diagnostic = assertFailsWith<LogicDiagnostic> { session.check(listOf(source), listOf(root)) }
            assertEquals(source.toRealPath().toString(), diagnostic.span.sourcePath)
        }

        val prelude = assertNotNull(shared.get()).module
        source.writeText(text.replace("Nat = true", "Nat = 1"))
        val checked = CompilationSession(null, sharedSourcePrelude = shared).use { it.check(listOf(source), listOf(root)) }
        assertSame(prelude, checked.selectExport("client.boolDecidableEq").owner)
        assertEquals(0, checked.moduleWork.getValue("<prelude>").elaborationAttempts)
        assertTrue(checked.moduleWork.getValue("client").elaborationAttempts > 0)
        assertEquals(listOf("client"), checked.rebuiltModules)
    }

    @Test fun ordinarySessionsShareOnlyConstructivePrelude() {
        val text = """
            package client
            public import lym.core.boolDecidableEq
            public ghost fun answer(): Nat = 1
        """.trimIndent()
        val source = source("client/Answer.lymx", text)
        val first = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        source.writeText(text.replace("Nat = 1", "Bool = true"))
        val warm = CompilationSession.forProject(emptyList(), standardLibrary = null).use {
            it.check(listOf(source), listOf(root))
        }
        val log = ByteArrayOutputStream()
        val cold = CompilationSession.forProject(emptyList(), standardLibrary = null, persist = false,
            timings = CompilationTimings(PrintStream(log))).use {
            it.check(listOf(source), listOf(root))
        }
        for (phase in listOf("source-inputs", "prelude-read-parse", "prelude-scope", "prelude-install", "source-check")) {
            assertContains(log.toString(), "timing $phase finished")
        }
        assertTrue("prelude-reuse" !in log.toString() && "prelude-decode" !in log.toString())

        assertEquals(listOf("<prelude>"), warm.reusedModules)
        assertEquals(listOf("client"), warm.rebuiltModules)
        val prelude = warm.selectExport("client.boolDecidableEq").owner
        assertSame(first.selectExport("client.boolDecidableEq").owner, prelude)
        assertTrue(prelude.trustedAxioms.isEmpty())
        assertNotSame(first.module("client"), warm.module("client"))
        assertTrue(cold.rebuiltModules.contains("<prelude>"))
        assertTrue(cold.moduleWork.getValue("<prelude>").elaborationAttempts > 0)
        assertNotSame(cold.selectExport("client.boolDecidableEq").owner, prelude)
        val answer = cold.declarationName("client.answer")
        assertEquals(assertNotNull(cold.module("client").typeOf(answer)), warm.module("client").typeOf(answer))
    }

    @Test fun aWorkspaceGoalRechecksItsSourceWithoutReinstallingTheBundledPrelude() {
        val file = source("client/Proof.lymx", """
            package client
            public theorem keeps(n: Nat): n == n by proof { @exact(refl) }
        """)
        val sources = listOf(file)
        val roots = listOf(root)
        val before = CompilationSession().use { it.check(sources, roots) }
        val goal = LogicObservations(file.toRealPath().toString(), line = 2, column = 51)
        CompilationSession.forProject(emptyList(), null, persist = false).use { session ->
            val observed = session.inspect(sources, roots, goal)
            assertContains(assertNotNull(goal.describeGoals()), "⊢")
            assertEquals(listOf("<prelude>"), observed.reusedModules)
            assertEquals(listOf("client"), observed.rebuiltModules)
            assertNotSame(before.module("client"), observed.module("client"))
            assertTrue(observed.publishedModules.isEmpty())
        }
    }

    @Test fun sourceFreeClientsReuseThePreludeAndIndependentlyInstallTheSelectedPublication() {
        val file = source("provider/Answer.lymx", """
            package provider
            public import lym.core.boolDecidableEq
            public ghost fun answer(): Nat = 1
        """)
        val archive = root.resolve("provider.lymlib")
        val (original, digest) = CompilationSession().use { publisher ->
            val checked = publisher.check(listOf(file), listOf(root))
            checked to publisher.publish(listOf(file), listOf(root), archive)
        }
        Files.delete(file)
        val checked = CompilationSession(listOf(LogicLibraryInput(archive, digest))).use {
            it.checkLibraryFor("provider.answer")
        }
        assertEquals(listOf("<prelude>"), checked.reusedModules)
        assertSame(original.selectExport("provider.boolDecidableEq").owner, checked.selectExport("provider.boolDecidableEq").owner)
        assertNotSame(original.module("provider"), checked.module("provider"))
        assertEquals(listOf("provider"), checked.importedPackages)
        assertEquals(ModuleCheckWork(0, 0, 0), checked.moduleWork.getValue("<prelude>"))
    }

    @Test fun anInterfaceLawRequiresAnInstanceAndAnInvalidLawBlocksPublication() {
        val interfaceSource = """
            package schema
            public interface Authority {
                theorem witness(): False
            }
        """.trimIndent()
        val provider = source("schema/Authority.lymx", interfaceSource)
        val client = source("client/Use.lymx", """
            package client
            import schema.Authority
            public theorem use(authority: Authority): False by proof { @exact(authority.witness) }
        """)
        CompilationSession().use { session ->
            val checked = session.check(listOf(client, provider), listOf(root))
            val authority = checked.selectExport("schema.Authority")
            val projection = assertNotNull(authority.owner.localDeclarationEvidence(authority.name.child("witness")))
            assertEquals(LDeclarationKind.CHECKED_DEFINITION, projection.kind)
            assertEquals(authority.name, assertIs<LymTerm.Const>(assertIs<LymTerm.Pi>(projection.type).domain).name)
            val theorem = checked.selectExport("client.use")
            assertTrue(theorem.owner.replayDependencies(theorem.name).axioms.isEmpty())

            provider.writeText(interfaceSource.replace("witness(): False", "witness(): Bool"))
            val archive = root.resolve("client.lymlib")
            val error = assertFailsWith<LogicDiagnostic> { session.publishInterface(listOf(client), listOf(root), archive) }
            assertEquals(provider.toRealPath().toString(), error.span.sourcePath)
            assertContains(error.message.orEmpty(), "type mismatch")
            assertTrue(Files.notExists(archive))
        }
    }

    @Test fun publishesTheMeasuredComputationAndReplaysItsTheorem() {
        val source = source("client/Measured.lymx", """
            package client
            import lym.core.*
            import lym.core.Nat.Zero
            import lym.core.Nat.Succ
            import lym.math.nat.order.*
            import lym.program.computation.Computation
            import lym.program.control.LoopStep
            import lym.program.loop.measuredComputation
            public import lym.program.loop.measuredComputationLinkedNormal

            private ghost fun step(current: Nat):
                Computation<Unit,Unit,LoopStep<Subtype<Nat,{ next: Nat -> Lt<next,current> }>,Nat>> #transparent =
                when (current) {
                    case Zero => Computation.done(LoopStep.exit(17))
                    case Succ(previous) => Computation.done(LoopStep.next(Subtype(previous, ltSucc(previous))))
                }

            public ghost fun counted(value: Nat): Computation<Unit,Unit,Nat> #transparent =
                measuredComputation<Unit,Unit,Nat,Nat>({ current: Nat -> current }, step, value)
        """)
        val compiled = CompilationSession().use { it.check(listOf(source), listOf(root)) }
        val theorem = compiled.selectExport("client.measuredComputationLinkedNormal")
        assertTrue(theorem.owner.replayDependencies(theorem.name).axioms.isEmpty())
        val counted = compiled.selectExport("client.counted")
        assertNotNull(counted.owner.typeOf(counted.name))
    }

    @Test fun preludeBuildsCrossPackageDeclarationsAndKeepsReexportOwners() {
        val client = source("client/Size.lymx", """
            package client
            import lym.core.boolDecidableEq
            import lym.logic.Decidable
            import lym.program.computation.Computation
            public import lym.program.heap.projectedStoreViewKeepsNumber
            public import lym.program.heap.registeredFieldWriteIndependentAtAllocation
            public theorem ordered(): sizeLess(Size(2), Size(3)) == true by proof { @exact(refl) }
            public theorem same(c: Computation.{0}<Unit, Unit, Nat>): c == c by proof { @exact(refl) }
            public fun decision(): Decidable<true == true> = boolDecidableEq(true, true)
        """)
        CompilationSession().use { session ->
            val checked = session.checkPrelude()
            assertEquals(listOf("<prelude>"), checked.rebuiltModules)
            val fromCore = checked.selectExport("lym.core.boolDecidableEq")
            assertEquals(preludeName("lym.logic.bool.boolDecidableEq"), fromCore.name)
            assertSame(checked.modules.single(), fromCore.owner)
            assertTrue(fromCore.owner.trustedAxioms.isEmpty())
            assertFailsWith<LogicInputError> { checked.selectExport("lym.math.nat.boolDecidableEq") }
            assertEquals(preludeName("lym.program.computation.Computation"), checked.selectExport("lym.program.computation.Computation").name)
            assertEquals(preludeName("lym.collections.array.getUpdatedOther"), checked.selectExport("lym.collections.array.getUpdatedOther").name)
            val indexEquality = checked.selectExport("lym.collections.array.index.indexEqOfValue")
            assertSame(fromCore.owner, indexEquality.owner)
            indexEquality.owner.replay(indexEquality.name)
            val listEquality = checked.selectExport("lym.collections.listEqualBySound")
            assertSame(fromCore.owner, listEquality.owner)
            listEquality.owner.replay(listEquality.name)
            for (name in listOf("int32AddWraps", "int64AddWraps")) {
                val wrapping = checked.selectExport("lym.core.$name")
                assertSame(fromCore.owner, wrapping.owner)
                wrapping.owner.replay(wrapping.name)
            }

            val arithmetic = "lym/math/nat/Arithmetic.lymx"
            val manifest = checkNotNull(javaClass.getResourceAsStream("/META-INF/lym-prelude-sources")).use { it.readBytes() }
            val report = session.checkPreludeEvidence(source = arithmetic)
            assertEquals(ArtifactIdentity.content(manifest).hex, report.manifestSha256)
            assertEquals(manifest.toString(Charsets.UTF_8).lineSequence().count(String::isNotBlank), report.manifestSourceCount)
            val file = report.files.single()
            val text = checkNotNull(javaClass.getResourceAsStream("/$arithmetic")).bufferedReader().use { it.readText() }
            assertEquals(sourceTextDigest(text), file.sourceTextSha256)
            val theorem = file.declarations.single { it.name == preludeName("lym.math.nat.plusZeroLeft") }
            assertEquals(LDeclarationKind.CHECKED_THEOREM, theorem.evidence?.kind)
            assertTrue(report.trustedAxioms.isEmpty())

            val after = session.check(listOf(client), listOf(root))
            assertEquals(listOf("<prelude>"), after.reusedModules)
            after.module("client").replay(LName("client.ordered"))
            after.module("client").replay(LName("client.same"))
            for (name in listOf("projectedStoreViewKeepsNumber", "registeredFieldWriteIndependentAtAllocation")) {
                val theorem = after.selectExport("client.$name")
                assertSame(fromCore.owner, theorem.owner)
                val evidence = assertNotNull(theorem.owner.localDeclarationEvidence(theorem.name))
                assertEquals(LDeclarationKind.CHECKED_THEOREM, evidence.kind)
                assertTrue(evidence.trustedAxioms.isEmpty())
            }
        }
    }

    @Test fun installsCoreDeclarationsWithoutExtensionDeclarations() {
        val checked = checkedPrelude
        val prelude = checked.modules.single()
        val theorem = checked.selectExport("lym.core.uint8InRange")
        assertSame(prelude, theorem.owner)
        assertTrue(theorem.owner.replayDependencies(theorem.name).axioms.isEmpty())
        val formerPreludeDeclarations = listOf(
            "lym.program.files.FileReadReply",
            "lym.program.files.FileWriteReply",
            "lym.text.textIsEmptyIff",
            "lym.text.textSubstringLength",
            "lym.collections.listFoldAppend",
        )
        for (name in formerPreludeDeclarations) {
            assertNull(prelude.typeOf(LName(name)))
        }
    }

    @Test fun checksPreludeProofPlanAndReplaysStructuralProgramContracts() {
        val checked = checkedPrelude
        val prelude = checked.modules.single()
        for (name in listOf("lym.proof.plan.ProofPlan", "lym.proof.plan.proofStepping")) {
            val declaration = checked.selectExport(name)
            assertSame(prelude, declaration.owner)
            assertNotNull(prelude.typeOf(declaration.name))
        }
        assertFailsWith<LogicInputError> { checked.selectExport("lym.proof.plan.ProofRef.slot") }
        for (name in listOf(
            "lym.program.semantics.checkedStructuralWorker",
            "lym.program.semantics.guardedGroupWlp",
            "lym.program.semantics.callable.linkedWorkerLoopCompletionFromEntryWith",
            "lym.program.semantics.bindEntryValuePost",
            "lym.program.semantics.sourceIssuedSelection",
            "lym.program.semantics.callable.workerRequests",
            "lym.program.semantics.callable.boundedCheckedNormal",
            "lym.program.semantics.callable.immediateContract",
            "lym.program.semantics.callable.issuedRequestContract",
            "lym.program.semantics.callable.receiptCompletion",
        )) {
            val theorem = checked.selectExport(name)
            assertSame(prelude, theorem.owner)
            assertTrue(prelude.replayDependencies(theorem.name).axioms.isEmpty())
        }
    }

    @Test fun typedTraversalEvidenceBelongsToTheSelectedIteratorAndStart() {
        val text = """
            package client
            import lym.program.iteration.*

            public ghost fun attach(spec: TraversalSpec.{0,0}<Nat>, selected: Iterator<Nat, Bool>, other: Iterator<Nat, Bool>,
                laws: StepLaws<Nat, spec, Bool, selected, selected.initial>,
                finite: Finite<Nat, Bool, selected, selected.initial>): TraversalWithLaws<Nat, spec, Bool> =
                TraversalWithLaws<Nat, spec, Bool>(selected, laws, finite)
        """.trimIndent()
        val file = source("client/Traversal.lymx", text)
        CompilationSession().use { session ->
            session.check(listOf(file), listOf(root)).selectExport("client.attach")
            for (mismatched in listOf(
                text.replace("(selected, laws, finite)", "(other, laws, finite)"),
                text.replace("Bool, selected, selected.initial>", "Bool, selected, other.initial>"),
            )) {
                file.writeText(mismatched)
                val error = assertFailsWith<LogicDiagnostic> { session.check(listOf(file), listOf(root)) }
                assertContains(error.message.orEmpty(), "StepLaws")
            }
        }
    }

    @Test fun changingTheClientKeepsTheCheckedProviderAndItsGenericBindings() {
        val provider = source("api/Box.lymx", """
            package api
            public inductive class Box<A: Type>(item: A): Type
            public fun readBox<A: Type>(box: Box<A>): A #transparent = box.item
            public fun pick(a: Nat)(b: Nat)(c: Nat): Nat = b
        """)
        val text = """
            package client
            import api.Box
            import api.readBox
            public fun entry(): Nat #ensures { result == 7 } = readBox(Box(7))
        """.trimIndent()
        val client = source("client/Main.lymx", text)
        val entry = client.functionName("client.entry")
        val files = listOf(client, provider)
        val first = CompilationSession().use { session ->
            val first = session.check(files, listOf(root))
            first.module("client").replay(entry)

            client.writeText(text.replace('7', '8'))
            val changed = session.check(files, listOf(root))
            assertEquals(listOf("client"), changed.rebuiltModules)
            assertEquals(setOf("api", "<prelude>"), changed.reusedModules.toSet())
            assertSame(first.module("api"), changed.module("api"))
            changed.module("client").replay(entry)
            assertEquals(entry, changed.program("client.entry").sir.name)
            assertEquals(client.toRealPath().toString(), changed.origin(entry))
            first
        }
        // JVM metadata is also available on the original result after the session closes.
        assertEquals(provider.toRealPath().toString(), first.origin(first.declarationName("api.readBox")))
        assertTrue(first.libraryOrigins.isEmpty())
        assertEquals(listOf(1, 1, 1), first.callableGroups[first.declarationName("api.pick").value])
    }

    @Test fun changedBytesInvalidateAPublicationEvenWithTheSameTimestamp() {
        val library = "package api\npublic fun value(): Nat #transparent = 7"
        val provider = source("api/Value.lymx", library)
        val modified = Files.getLastModifiedTime(provider)
        val bytes = Files.size(provider)
        val client = source("client/Main.lymx", """
            package client
            import api.value
            public fun entry(): Nat #ensures { result == 7 } = value()
        """)
        val files = listOf(client, provider)
        CompilationSession().use { session ->
            val accepted = session.check(files, listOf(root))
            provider.writeText(library.replace('7', '8'))
            Files.setLastModifiedTime(provider, modified)
            assertEquals(bytes, Files.size(provider))
            assertEquals(modified, Files.getLastModifiedTime(provider))
            assertFailsWith<LogicDiagnostic> { session.check(files, listOf(root)) }

            accepted.module("client").replay(accepted.declarationName("client.entry"))
            provider.writeText(library)
            val retry = session.check(files, listOf(root))
            assertEquals(emptyList(), retry.rebuiltModules)
            assertSame(accepted.module("api"), retry.module("api"))
            assertSame(accepted.module("client"), retry.module("client"))
        }
    }

    @Test fun packageChangesRefreshSourceOriginsAndDiagnosticQueriesKeepTheLastSnapshot() {
        val providerText = "package api\npublic fun value(): Nat = 1"
        val provider = source("api/Value.lymx", providerText)
        val client = source("client/Main.lymx", "package client\nimport api.*\npublic fun entry(): Nat = value()")
        val files = listOf(client, provider)
        val roots = listOf(root)
        CompilationSession().use { session ->
            session.check(files, roots)
            val added = source("api/Added.lymx", "package api\npublic fun added(): Nat = 2")
            val addedName = added.functionName("api.added")
            val value = provider.functionName("api.value")
            val expanded = session.check(files, roots)
            assertEquals(listOf("api", "client"), expanded.rebuiltModules)
            assertNotNull(expanded.module("api").typeOf(addedName))

            val reads = LogicObservations(recordReads = true)
            session.inspect(files, roots, reads)
            assertTrue(reads.reads().any { "value -> [$value]" in it })
            assertSame(expanded.module("client"), session.check(files, roots).module("client"))

            Files.delete(added)
            val reduced = session.check(files, roots)
            assertEquals(listOf("api", "client"), reduced.rebuiltModules)
            assertNull(reduced.module("api").typeOf(addedName))
            assertNull(reduced.origin(addedName))

            assertEquals(provider.toRealPath().toString(), reduced.origin(value))
            val moved = Files.move(provider, provider.resolveSibling("Moved.lymx"))
            val movedPath = moved.toRealPath().toString()
            val relocated = session.check(listOf(client), roots)
            assertEquals(movedPath, relocated.origin(value))
            assertContains(relocated.rebuiltModules, "api")

            moved.writeText("package api\npublic fun value(:")
            val parseFailure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }
            assertEquals(movedPath, parseFailure.span.sourcePath)
            moved.writeText(providerText)
            val repaired = session.check(listOf(client), roots)
            assertContains(repaired.reusedModules, "api")
            assertEquals(movedPath, repaired.origin(value))
        }
    }

    private fun CheckedCompilation.module(name: String) = modules.single { it.name == name }

    private fun source(path: String, text: String): Path = root.resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }
}
