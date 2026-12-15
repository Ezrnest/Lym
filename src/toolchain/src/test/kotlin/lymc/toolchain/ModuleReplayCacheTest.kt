package lymc.toolchain

import java.math.BigInteger
import java.nio.ByteBuffer
import java.nio.file.FileAlreadyExistsException
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardOpenOption.CREATE_NEW
import java.nio.file.attribute.FileTime
import java.util.concurrent.CancellationException
import java.util.concurrent.CountDownLatch
import java.util.concurrent.ExecutionException
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit.SECONDS
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicReference
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.artifact.LocalArtifactCache
import lymc.artifact.LocalArtifactEnvelope
import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.type
import lymc.core.universeParam
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits
import lymc.installation.CheckedExecutable
import lymc.installation.ModuleInstallation
import lymc.installation.RuntimeNominalType
import lymc.installation.RuntimeTypeParameter
import lymc.signature.preludeMember
import lymc.signature.preludeName
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

// Client-only scenarios share the checked resource provider, never the client's session,
// cache key or files. Tests of bootstrap publication and recovery use an unseeded session.
private val checkedPrelude by lazy {
    val sources = ModuleSources(emptyList(), emptyList())
    val checker = ModuleChecker(sources)
    checker.checkRequested(sources.preludeModule.packages)
    AtomicReference(checker.snapshot().getValue(sources.preludeModule.name))
}

internal abstract class ReplayCacheFixture {
    @TempDir lateinit var root: Path
    protected val sourcePrelude get() = checkedPrelude.get().module

    protected fun compileClient(vararg files: Path): CheckedCompilation =
        clientSession().use { session ->
            session.check(files.toList(), listOf(root.resolve("sources"))).also {
                assertEquals(listOf("<prelude>"), it.reusedModules)
            }
        }

    protected fun clientSession(libraries: List<LogicLibraryInput> = emptyList()) =
        CompilationSession(replayCache(), libraries, sharedSourcePrelude = checkedPrelude)

    protected fun compile(vararg files: Path, tacticLimits: TacticLimits = TacticLimits()): CheckedCompilation =
        cachedSession(tacticLimits).use {
            it.check(files.toList(), listOf(root.resolve("sources")))
        }

    protected fun cachedSession(tacticLimits: TacticLimits = TacticLimits()) =
        CompilationSession(replayCache(), tacticLimits = tacticLimits)

    private fun replayCache() = ModuleReplayCache(cache(), ArtifactIdentity.content(byteArrayOf(1)))

    protected fun stagingCount(): Long = Files.list(cache().modules).use { paths ->
        paths.filter { it.fileName.toString().endsWith(".tmp") }.count()
    }

    protected fun cache() = assertNotNull(LocalArtifactCache.open(root.resolve("local").createDirectories()))

    protected fun cachedPaths(): Set<Path> = Files.list(cache().modules).use { it.toList().toSet() }

    protected fun source(path: String, text: String): Path = root.resolve("sources").resolve(path).also {
        it.parent.createDirectories()
        it.writeText(text.trimIndent())
    }
}

internal class ModuleReplayCacheTest : ReplayCacheFixture() {
    @Test fun restoredProjectionsRetainTheExactPublicationForProofExport() {
        val files = listOf(source("algebra/Ring.lymx", testResource("fixtures/proofs/polynomial/algebra/Ring.lymx").readText()))
        val roots = listOf(root.resolve("sources"))
        val first = root.resolve("cold.lymlib")
        val second = root.resolve("restored.lymlib")
        val digest = clientSession().use { it.publishInterface(files, roots, first).sha256 }
        clientSession().use { session ->
            assertContains(session.check(files, roots).restoredModules, "algebra")
            assertEquals(digest, session.publishInterface(files, roots, second).sha256)
            assertContentEquals(Files.readAllBytes(first), Files.readAllBytes(second))
        }
        clientSession().use { session ->
            session.exportProof("algebra.squareSum", files, roots, root.resolve("square.lymproof"),
                expectedPublication = digest)
        }
    }

    @Test fun waitsOnlyForTheMissingForwardDeclaration() {
        val depth = 20
        val chain = buildString {
            appendLine("package chain")
            for (i in 0 until depth) appendLine("public fun f$i(): Nat #total = f${i + 1}()")
            appendLine("public fun f$depth(): Nat #total = 17")
        }
        val input = source("chain/Functions.lymx", chain)
        val checked = compileClient(input)
        val work = checked.moduleWork.getValue("chain")
        assertTrue(work.elaborationAttempts in depth + 1..2 * depth + 1, "attempts: ${work.elaborationAttempts}")
        checked.selectExport("chain.f0")
        input.writeText(chain.replace("= 17", "= f0()"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(input) }.message.orEmpty(), "is not installed yet")
    }

    @Test fun installsACommonPrerequisiteBeforeRetryingItsConsumers() {
        val consumers = 48
        val input = source("chain/Fanout.lymx", buildString {
            appendLine("package chain")
            repeat(consumers) { appendLine("public fun f$it(): Nat #total = common()") }
            appendLine("private fun common(): Nat #total = 17")
        })
        val work = compileClient(input).moduleWork.getValue("chain")
        assertTrue(work.elaborationAttempts in consumers + 1..consumers + 2, "attempts: ${work.elaborationAttempts}")
    }

    @Test fun editsReuseLogicalDefinitionsAndCheckSavedProofsAgainstFreshEffectBodies() {
        val original = """
            package points
            import lym.core.*
            public type Answer(n: Nat) = Nat
            private fun value(): Nat #total = 5
            public fun keep(): Nat #terminating #nothrow = value()
        """.trimIndent()
        val input = source("points/Client.lym", original)
        fun exercise(check: () -> CheckedCompilation) {
            input.writeText(original)
            val cold = check().moduleWork.getValue("points")
            assertTrue(cold.generatedContractConditions >= 2)

            val editedSource = original + "\nprivate fun marker(): Nat #total = 1"
            input.writeText(editedSource)
            val edited = check().moduleWork.getValue("points")
            assertEquals(2, edited.replayedProofGroups)
            assertEquals(3, edited.elaborationAttempts)
            assertEquals(0, edited.generatedContractConditions)
            val unchanged = check()
            assertTrue("points" in unchanged.restoredModules || "points" in unchanged.reusedModules)

            input.writeText(editedSource.replace("value(): Nat #total = 5", "value(): Bool #total = true"))
            assertFailsWith<LogicDiagnostic> { check() }
        }
        exercise { compileClient(input) }
        CompilationSession().use { session ->
            exercise { session.check(listOf(input), listOf(root.resolve("sources"))) }
        }
    }

    @Test fun opaqueEffectReplayPreservesParameterGroupsAndFinalRequirements() {
        val original = """
            package api
            public fun pick(a: Nat)(b: Nat, c: Nat): Nat #nothrow
                #requires static { same: a == b } = b
        """.trimIndent()
        val provider = source("api/Pick.lym", original)
        val client = source("client/Main.lym", """
            package client
            import api.pick
            public fun use(x: Nat, y: Nat): Nat #nothrow = pick(x)(x, y)
        """)
        compileClient(client, provider).selectExport("client.use")

        provider.writeText(original.replace("} = b", "} = c"))
        assertContains(compileClient(client, provider).restoredModules, "client")

        // The flattened worker has the same arguments, but the client must issue another application.
        provider.writeText(original.replace("b: Nat, c: Nat", "b: Nat)(c: Nat"))
        val regrouped = assertFailsWith<LogicDiagnostic> { compileClient(client, provider) }
        assertContains(regrouped.message.orEmpty(), "parameter group")

        provider.writeText(original.replace("a == b", "a == c"))
        val strengthened = assertFailsWith<LogicDiagnostic> { compileClient(client, provider) }
        assertContains(strengthened.message.orEmpty(), "missing static evidence for precondition 'same'")
    }

    @Test fun sourceWorkRecordsFreshEffectElaborationEvenWhenItsConditionsReplay() {
        val source = """
            package counts
            public fun keep(): Nat #terminating #nothrow = 5
            public theorem stable(n: Nat): n == n by proof { @exact(refl) }
        """.trimIndent()
        val input = source("counts/Work.lym", source)
        clientSession().use { session ->
            val roots = listOf(root.resolve("sources"))
            session.check(listOf(input), roots)
            input.writeText(source + "\npublic theorem more(n: Nat): n == n by proof { @exact(refl) }")
            val events = mutableListOf<DeclarationWork>()
            val edited = session.checkForReport(listOf(input), roots, null, events)
            val counts = edited.moduleWork.getValue("counts")
            assertEquals(counts.elaborationAttempts, events.count { !it.replayed })
            assertEquals(counts.replayedProofGroups, events.count { it.replayed })
            val keep = edited.selectExport("counts.keep").name
            assertEquals(listOf(false, true), events.filter { it.name == keep }.map { it.replayed })
            assertEquals(listOf(true), events.filter { it.name == LName("counts.stable") }.map { it.replayed })
            assertEquals(listOf(false), events.filter { it.name == LName("counts.more") }.map { it.replayed })
            events.clear()
            val repeated = session.checkForReport(listOf(input), roots, null, events)
            assertContains(repeated.reusedModules, "counts")
            assertTrue(events.isEmpty())
        }
    }

    @Test fun proofGroupsReplayAcrossProviderChangesOnlyWhileTheirActualReadsMatch() {
        val original = """
            package api
            public fun unchanged(value: Nat): Nat #total #transparent = value
            public fun left(): Nat #total #transparent = 21
            public fun right(): Nat #total #transparent = 37
            public fun unused(): Nat #total #transparent = 0
        """.trimIndent()
        val provider = source("api/Values.lymx", original)
        val consumer = source("client/Main.lymx", """
            package client
            import api.left
            import api.right
            public theorem keepsLeft(): left() == 21 by proof { @exact(refl) }
            public theorem keepsRight(): right() == 37 by proof { @exact(refl) }
            public fun read(): Nat #total = right()
        """)
        val cold = compileClient(consumer, provider)
        assertEquals(3, cold.moduleWork.getValue("client").elaborationAttempts)
        assertEquals(0, cold.moduleWork.getValue("client").replayedProofGroups)
        val group = cachedPaths().single { it.fileName.toString().endsWith(".proof-groups") }
        Files.setLastModifiedTime(group, FileTime.fromMillis(0))
        val originalModifiedTime = Files.getLastModifiedTime(group)

        provider.writeText(original.replace("= 0", "= 1"))
        val unrelated = compileClient(consumer, provider)
        assertTrue("api" in unrelated.rebuiltModules)
        assertEquals(1, unrelated.moduleWork.getValue("client").elaborationAttempts)
        assertEquals(2, unrelated.moduleWork.getValue("client").replayedProofGroups)
        assertEquals(originalModifiedTime, Files.getLastModifiedTime(group))
        unrelated.selectExport("client.keepsLeft").owner.replay(LName("client.keepsLeft"))

        provider.writeText(original.replace("left(): Nat #total #transparent = 21", "left(): Nat #total #transparent = unchanged(21)"))
        val used = compileClient(consumer, provider)
        assertEquals(2, used.moduleWork.getValue("client").elaborationAttempts)
        assertEquals(1, used.moduleWork.getValue("client").replayedProofGroups)
        assertNotEquals(originalModifiedTime, Files.getLastModifiedTime(group))

        provider.writeText(original.replace("= 21", "= 22"))
        val rejected = assertFailsWith<LogicDiagnostic> { compileClient(consumer, provider) }
        assertContains(rejected.message.orEmpty(), "type mismatch")
    }

    @Test fun proofGroupsInvalidateWhenAnUnchangedPublicTheoremChangesItsAxiomUse() {
        val original = """
            package api
            import lym.logic.iffRefl
            import lym.logic.extensionality.propExt

            public theorem stable(P: Prop): P == P by proof { @exact(refl) }
        """.trimIndent()
        val provider = source("api/Assurance.lymx", original)
        val consumer = source("client/Main.lymx", """
            package client
            import api.stable

            public theorem usesStable(P: Prop): P == P by proof { @exact(stable(P)) }
            public theorem independent(P: Prop): P == P by proof { @exact(refl) }
        """)
        val originalCheck = compileClient(consumer, provider)
        val axiom = preludeName("lym.logic.extensionality.propExt")
        assertEquals(listOf(axiom.value), originalCheck.trustedAxioms())
        val affected = listOf("api.stable", "client.usesStable")
        val types = affected.associateWith { name ->
            val declaration = originalCheck.selectExport(name)
            assertEquals(emptySet(), declaration.owner.axiomsOf(declaration.name))
            assertEquals(emptySet(), declaration.owner.replayDependencies(declaration.name).axioms)
            assertNotNull(declaration.owner.typeOf(declaration.name))
        }

        provider.writeText(original.replace("@exact(refl)", "@exact(propExt(P, P, iffRefl(P)))"))
        val changed = compileClient(consumer, provider)
        val cold = CompilationSession().use { it.check(listOf(consumer, provider), listOf(root.resolve("sources"))) }
        val restored = compileClient(consumer, provider)
        assertEquals(ModuleCheckWork(1, 0, 1, replayedProofGroups = 1), changed.moduleWork.getValue("client"))
        assertEquals(ModuleCheckWork(2, 0, 0), cold.moduleWork.getValue("client"))
        assertEquals(ModuleCheckWork(0, 0, 0), restored.moduleWork.getValue("client"))
        assertContains(restored.restoredModules, "client")

        for (result in listOf(changed, cold, restored)) {
            assertEquals(listOf(axiom.value), result.trustedAxioms())
            for ((name, type) in types) {
                val declaration = result.selectExport(name)
                assertEquals(type, declaration.owner.typeOf(declaration.name))
                assertEquals(setOf(axiom), declaration.owner.axiomsOf(declaration.name))
                assertEquals(setOf(axiom), declaration.owner.replayDependencies(declaration.name).axioms)
            }
            val independent = result.selectExport("client.independent")
            assertEquals(emptySet(), independent.owner.replayDependencies(independent.name).axioms)
        }
    }

    @Test fun proofGroupsFollowUnchangedDeclarationsThroughClientEdits() {
        val original = """
            package client
            private fun same(value: Nat): Nat #total = value
            public fun left(): Nat #total = 21
            public fun right(): Nat #total #transparent = 37
            public theorem keepsLeft(): left() == 21 by proof { @exact(refl) }
            public theorem keepsRight(): right() == 37 by proof { @exact(refl) }
        """.trimIndent()
        val consumer = source("client/Main.lymx", original)
        assertEquals(0, compileClient(consumer).moduleWork.getValue("client").replayedProofGroups)

        val moved = original.replace("package client\n", "package client\npublic fun unrelated(): Nat #total = 55\n")
        consumer.writeText(moved)
        val rebuilt = compileClient(consumer).moduleWork.getValue("client")
        assertEquals(4, rebuilt.elaborationAttempts)
        assertEquals(2, rebuilt.replayedProofGroups)
        val restored = compileClient(consumer)
        assertContains(restored.restoredModules, "client")
        restored.selectExport("client.keepsRight").owner.replay(LName("client.keepsRight"))

        consumer.writeText(moved.replace("#total = 21", "#total = same(21)"))
        val changedEquation = compileClient(consumer).moduleWork.getValue("client")
        assertEquals(5, changedEquation.elaborationAttempts)
        assertEquals(1, changedEquation.replayedProofGroups)

        consumer.writeText(moved.replace("right() == 37", "right() == 38"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(consumer) }.message.orEmpty(), "type mismatch")
        consumer.writeText(moved.replace("#total = 21", "#total = 22"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(consumer) }.message.orEmpty(), "type mismatch")
    }

    @Test fun tacticLimitsApplyAfterModuleAndProofGroupArtifactsExist() {
        val original = """
            package budgeted
            import lym.core.*
            import lym.proof.plan.*

            @tactic public fun close(): ProofPlan = ProofPlan.sequence([ProofAction.refl])
            public theorem direct(flag: Bool): flag == flag by proof { @exact(refl) }
            public theorem planned(flag: Bool): flag == flag by proof { @close() }
        """.trimIndent()
        val input = source("budgeted/Proof.lymx", original)
        val tighter = TacticLimits(execution = 1)

        assertEquals(0, compile(input).moduleWork.getValue("budgeted").replayedProofGroups)
        assertContains(compile(input).restoredModules, "budgeted")
        fun exhausted() = assertContains(assertFailsWith<LogicDiagnostic> {
            compile(input, tacticLimits = tighter)
        }.message.orEmpty(), "execution budget exhausted")
        exhausted()

        val edited = original + "\nprivate fun marker(): Nat #total = 1"
        input.writeText(edited)
        val samePolicy = compile(input)
        assertContains(samePolicy.rebuiltModules, "budgeted")
        assertEquals(1, samePolicy.moduleWork.getValue("budgeted").replayedProofGroups)
        exhausted()

        input.writeText(edited.replace("@close()", "@exact(refl)"))
        val tighterPolicy = compile(input, tacticLimits = tighter)
        assertContains(tighterPolicy.restoredModules, "<prelude>")
        assertEquals(0, tighterPolicy.moduleWork.getValue("budgeted").replayedProofGroups)
    }

    @Test fun importedCandidatesChangingAReadSpellingInvalidateTheProofGroup() {
        val first = source("first/Values.lymx", """
            package first
            public fun selected(): Nat #total #transparent = 7
        """)
        val second = source("second/Values.lymx", """
            package second
            public fun other(): Nat #total #transparent = 7
        """)
        val consumer = source("client/Main.lymx", """
            package client
            import first.*
            import second.*
            public theorem chosen(): selected() == 7 by proof { @exact(refl) }
        """)
        val initial = compileClient(consumer, first, second)
        assertEquals(ModuleCheckWork(1, 0, 1), initial.moduleWork.getValue("client"))
        assertEquals(ModuleCheckWork(0, 0, 0), compileClient(consumer, first, second).moduleWork.getValue("client"))
        val paths = cachedPaths()
        // `second.*` originally contributed no candidate for `selected`.
        second.writeText(Files.readString(second) + "\npublic fun selected(): Nat #total #transparent = 7")
        val ambiguous = assertFailsWith<LogicDiagnostic> { compileClient(consumer, first, second) }
        assertContains(ambiguous.message.orEmpty(), "ambiguous logical name 'selected'")
        assertEquals(paths, cachedPaths())
    }

    @Test fun anEmptyImportedCandidateBucketRejectsWithoutPublishingAndCanRecover() {
        val withoutSelection = """
            package api
            public fun other(): Nat #total #transparent = 5
            public theorem keepsOther(): other() == 5 by proof { @exact(refl) }
        """.trimIndent()
        val selection = "public fun selected(): Nat #total #transparent = 7"
        val provider = source("api/Values.lymx", "$withoutSelection\n$selection")
        val consumer = source("client/Main.lymx", """
            package client
            import api.*
            public theorem chosen(): selected() == 7 by proof { @exact(refl) }
        """)
        compileClient(consumer, provider)
        val before = cachedPaths()

        provider.writeText(withoutSelection)
        val missing = assertFailsWith<LogicDiagnostic> { compileClient(consumer, provider) }
        assertContains(missing.message.orEmpty(), "unknown logical name 'selected'")
        assertEquals(before, cachedPaths())

        provider.writeText("$withoutSelection\n$selection\npublic fun spare(): Nat #total = 0")
        val recovered = compileClient(consumer, provider)
        assertEquals(0, recovered.moduleWork.getValue("client").elaborationAttempts)
        assertEquals(1, recovered.moduleWork.getValue("client").replayedProofGroups)
        recovered.selectExport("client.chosen").owner.replay(LName("client.chosen"))
    }

    @Test fun aPreviouslyEmptyLookupInvalidatesTheImplicitReferenceIdentity() {
        val original = "package api\npublic class Cell(var value: Nat)"
        val provider = source("api/Cell.lym", original)
        val client = source("client/Main.lym", """
            package client
            import api.*
            public fun same(cell: Cell): Bool #total = sameRef(cell, cell)
        """)
        val cold = compileClient(client)
        assertEquals(ModuleCheckWork(1, 0, 1), cold.moduleWork.getValue("client"))
        val warm = compileClient(client)
        assertEquals(ModuleCheckWork(0, 0, 0), warm.moduleWork.getValue("client"))
        val reads = LogicObservations(recordReads = true)
        CompilationSession().use { it.inspect(listOf(client), listOf(root.resolve("sources")), reads) }
        assertTrue(reads.reads().any { it.endsWith("sameRef -> []") }, "reads: ${reads.reads()}")
        val paths = cachedPaths()

        provider.writeText("$original\npublic fun sameRef(left: Nat, right: Nat): Bool #total = false")
        val rejected = assertFailsWith<LogicDiagnostic> { compileClient(client) }
        assertContains(rejected.message.orEmpty(), "type mismatch")
        assertEquals(paths, cachedPaths())
    }

    @Test fun restoresAProjectOnlyWhileItsImplicitDecisionRemainsAuthorized() {
        root.resolve("lym.project").writeText("source sources\nrun app sources/policy/Client.lym use\n")
        source("policy/Ready.lymx", "package policy\npublic inductive class Ready: Prop { case ok: Ready }")
        source("policy/Client.lym", """
            package policy
            import lym.logic.*
            public fun use(): Bool = if (Ready) plain() else false
        """)
        val original = """
            package policy
            import lym.logic.*
            public fun plain(): Bool = true
            @decisionFor(Ready)
            public fun decideReady(): Decidable<Ready> = Decidable.isTrue<Ready>(Ready.ok)
        """.trimIndent()
        val decision = source("policy/Decision.lymx", original)
        fun check() = clientSession().use { it.checkProject(discoverProject(root)).compilation }
        assertContains(check().publishedModules, "policy")
        assertContains(check().restoredModules, "policy")
        val paths = cachedPaths()

        decision.writeText(original.replace("@decisionFor(Ready)\n", ""))
        val restoredFailure = assertFailsWith<LogicDiagnostic> { check() }
        val coldFailure = assertFailsWith<LogicDiagnostic> {
            CompilationSession().use { it.checkProject(discoverProject(root)) }
        }
        assertContains(restoredFailure.message.orEmpty(), "missing executable Decidable")
        assertEquals(coldFailure.message, restoredFailure.message)
        assertEquals(paths, cachedPaths())

        decision.writeText(original)
        assertEquals(ModuleCheckWork(0, 0, 0), check().moduleWork.getValue("policy"))
    }

    @Test fun workspacePreludeUsesTheManifestAndRestoresOnlyMatchingSourceRevisions() {
        fun resource(path: String): String = checkNotNull(javaClass.classLoader.getResourceAsStream(path))
            .bufferedReader().use { it.readText() }
        val workspace = root.resolve("prelude")
        val manifest = resource("META-INF/lym-prelude-sources").lineSequence().filter(String::isNotBlank)
        for (path in manifest) {
            val file = workspace.resolve(path)
            file.parent.createDirectories()
            file.writeText(resource(path))
        }
        workspace.resolve("lym/core/Unlisted.lymx").writeText("this file is outside the manifest")
        val state = cache()
        fun checkPrelude(sourceRoot: Path? = null, verify: (CheckedCompilation) -> Unit = {}) =
            CompilationSession(ModuleReplayCache(state, ArtifactIdentity.content(byteArrayOf(1)))).use {
                verify(if (sourceRoot == null) it.checkPrelude() else it.checkPrelude(sourceRoot))
            }
        val module = listOf("<prelude>")
        val nat = workspace.resolve("lym/core/Nat.lymx")
        val natName = preludeName("lym.core.Nat")
        val workspaceOrigin = nat.toRealPath().toString()
        checkPrelude { assertEquals(module, it.publishedModules) }
        checkPrelude(workspace) {
            assertEquals(module, it.rebuiltModules)
            assertEquals(module, it.publishedModules)
            assertEquals(workspaceOrigin, it.origin(natName))
        }
        checkPrelude(workspace) {
            assertEquals(module, it.restoredModules)
            assertEquals(workspaceOrigin, it.origin(natName))
        }

        val marker = preludeName("lym.core.workspacePreludeMarker")
        nat.writeText(Files.readString(nat) + "\npublic theorem workspacePreludeMarker(n: Nat): n == n by proof { @exact(refl) }\n")
        checkPrelude(workspace) {
            assertEquals(module, it.rebuiltModules)
            assertEquals(module, it.publishedModules)
            it.selectExport(marker.value).owner.replay(marker)
        }
        checkPrelude {
            assertEquals(module, it.restoredModules)
            assertFailsWith<LogicInputError> { it.selectExport(marker.value) }
        }

        val array = workspace.resolve("lym/collections/array/Basic.lymx")
        val originalArray = Files.readString(array)
        val readZero = "case Zero => { valid: Lt<Zero, Succ(k.toNat)> -> head }"
        assertContains(originalArray, readZero)
        val extraWork = originalArray.replace(readZero, """
            case Zero => { valid: Lt<Zero, Succ(k.toNat)> ->
                val oversized: Size = Size(2147483648)
                head
            }
        """.trimIndent())
        array.writeText(extraWork)
        val rejected = assertFailsWith<LogicDiagnostic> { checkPrelude(workspace) }
        assertContains(rejected.message.orEmpty(), "the zero branch must return the original head without extra evaluation")

        array.writeText(extraWork.replaceFirst("@intrinsic(\"array.read\")\n", ""))
        checkPrelude(workspace) { assertEquals(module, it.rebuiltModules) }
    }

    @Test fun restoresTheBundledQuotientAndReducesItsPublicLift() {
        val client = source("client/Quotient.lymx", """
            package client
            import lym.core.*
            public import lym.core.quotLift

            public ghost fun same(left: Nat, right: Nat): Prop #transparent = left == right
            public fun identity(value: Nat): Nat #transparent = value
            public ghost fun sameValue<A: Type>(left: A, right: A): Prop #transparent = left == right
            public fun packValue<A: Type>(value: A): Quot<A, sameValue<A>> = quotMk<A, sameValue<A>>(value)

            public theorem liftRepresentative(): quotLift<Nat, same, Nat>(identity,
                { (a: Nat, b: Nat, equality: same(a, b)) -> equality }, quotMk<Nat, same>(7)) == 7
                by proof { @exact(refl) }
        """.trimIndent())
        val cold = compile(client)
        assertTrue("<prelude>" in cold.rebuiltModules)
        val restored = compile(client)
        assertTrue("<prelude>" in restored.restoredModules)
        val prelude = restored.selectExport("client.quotLift").owner
        assertContains(prelude.kernelRules, "quotient.lift-mk.v1")
        assertTrue(listOf("mk", "lift", "ind").none { preludeName("lym.core.Quot.$it") in prelude.exports })
        val proof = restored.selectExport("client.liftRepresentative")
        assertTrue(proof.owner.replayDependencies(proof.name).axioms.isEmpty())
        val pack = assertIs<CheckedExecutable.Pure>(restored.executable("client.packValue")).libraryFunction
        val call = pack.runtimeCall(assertIs<SirValue.Call>(pack.returned))
        assertEquals(listOf(RuntimeTypeParameter(0)), call.parameterTypes)

        client.writeText("""
            package client
            universe u
            @primitive("quotient")
            public type Rogue(A: Sort u, R: A -> A -> Prop): Sort u
        """.trimIndent())
        val rejected = assertFailsWith<LogicDiagnostic> { compile(client) }
        assertContains(rejected.message.orEmpty(), "requires the bundled Prelude")
    }

    @Test fun nominalClassReplaysAsOneSourceDeclarationWithItsCheckedLayout() {
        val provider = source("api/Cell.lymx", """
            package api
            import lym.collections.array.Array
            universe u
            public class Cell(var value: Nat, var spare: Nat)
            public class Buffer<A: Type u, n: Size>(seed: Nat, val tag: A, var slots: Array<A, n>, var count: Nat)
            public fun keep(cell: Cell): Cell = cell
        """)
        val client = source("client/Main.lymx", """
            package client
            import api.Buffer
            import api.Cell
            import api.keep
            universe v
            public fun handoff(cell: Cell): Cell = keep(cell)
            public theorem keepsBuffer<A: Type v, n: Size>(value: Buffer<A, n>): value == value by proof { @exact(refl) }
        """)
        val name = LName("api.Cell")
        val bufferName = LName("api.Buffer")
        val cold = compile(client, provider).modules.single { it.name == "api" }
        val layout = assertNotNull(cold.nominalClassOf(name))
        assertEquals(setOf(name, bufferName, provider.functionName("api.keep")), cold.exports)
        assertEquals(listOf("value", "spare"), layout.fields.map { it.spelling })
        assertEquals(List(2) { LymTerm.Const(CorePrelude.NAT) }, layout.fields.map { it.type })
        assertNotEquals(layout.fields[0].key, layout.fields[1].key)
        assertNull(cold.typeOf(layout.referenceConstructor.name))
        assertNull(cold.typeOf(layout.descriptor.name))
        assertNull(cold.typeOf(layout.separatedFieldLayout.name))

        val template = assertNotNull(cold.nominalClassOf(bufferName))
        val family = assertIs<LymTerm.Pi>(cold.typeOf(bufferName))
        val universe = universeParam(0)
        assertEquals(listOf("A", "n"), template.typeParameters.map { it.nameHint })
        assertEquals(type(universe), family.domain)
        assertEquals(universe, template.storageUniverse)
        val array = LymTerm.Const(preludeName("lym.collections.array.Array"), listOf(universe))
        val slots = template.fields.first()
        assertEquals("slots", slots.spelling)
        assertEquals(LymTerm.App(LymTerm.App(array, bound(1)), bound(0)), slots.type)
        assertEquals("count", template.fields[1].spelling)
        assertEquals(LymTerm.Const(CorePrelude.NAT), template.fields[1].type)
        assertNotEquals(slots.key, template.fields[1].key)
        val tag = assertNotNull(template.stable).fields.single()
        assertEquals("tag", tag.spelling)
        assertEquals(bound(1), tag.type)
        assertNull(cold.typeOf(template.descriptor.name))

        val replay = compile(client, provider)
        assertEquals(listOf("<prelude>", "api", "client"), replay.restoredModules)
        val parameter = replay.program("client.handoff").prepare().function.runtimeParameters.single()
        val runtimeLayout = assertIs<RuntimeNominalType>(parameter.type)
        assertEquals(name, runtimeLayout.name)
        assertEquals(layout.fields.map { it.key }, runtimeLayout.declaration.fields.map { it.key })
        val reopened = assertNotNull(replay.modules.single { it.name == "api" }.nominalClassOf(name))
        assertEquals(layout.referenceConstructor, reopened.referenceConstructor)
        assertEquals(layout.addressAccessor, reopened.addressAccessor)
        assertEquals(layout.bodyType, reopened.bodyType)
        assertEquals(layout.bodyConstructor, reopened.bodyConstructor)
        assertEquals(layout.descriptor, reopened.descriptor)
        assertEquals(layout.separatedFieldLayout, reopened.separatedFieldLayout)
        assertEquals(layout.fields.map { it.key }, reopened.fields.map { it.key })
        val restoredTemplate = assertNotNull(replay.modules.single { it.name == "api" }.nominalClassOf(bufferName))
        assertEquals(template.typeParameters.map { it.nameHint }, restoredTemplate.typeParameters.map { it.nameHint })
        assertEquals(template.typeParameters, restoredTemplate.typeParameters)
        assertEquals(template.storageUniverse, restoredTemplate.storageUniverse)
        assertEquals(template.descriptor, restoredTemplate.descriptor)
        assertEquals(template.separatedFieldLayout, restoredTemplate.separatedFieldLayout)
        assertEquals(template.fields.map { it.type }, restoredTemplate.fields.map { it.type })
        assertEquals(tag.getter, assertNotNull(restoredTemplate.stable).fields.single().getter)
        replay.modules.single { it.name == "client" }.replay(LName("client.keepsBuffer"))

        client.writeText(Files.readString(client) + "\n" +
            "public ghost fun wrongLength(value: Buffer<Nat, 2>): Buffer<Nat, 3> = value")
        val wrongLength = assertFailsWith<LogicDiagnostic> { compile(client, provider) }
        assertContains(wrongLength.message.orEmpty(), "type mismatch")
    }

    @Test fun nominalFieldSeparationChecksSingletonAndNestedProductLayouts() {
        val prelude = sourcePrelude
        val installation = ModuleInstallation().apply { reuse(prelude) }
        val natural = LymTerm.Const(CorePrelude.NAT)
        val boolean = LymTerm.Const(CorePrelude.BOOL)
        val pair = LymTerm.Const(preludeName("lym.core.Pair"), listOf(level(1), level(1)))
        val payload = LymTerm.App(LymTerm.App(pair, natural), boolean)
        val singleName = LName("api.Single")
        val manyName = LName("api.Many")
        val module = installation.install("api", listOf(prelude)) {
            nominalClass(singleName, listOf("only" to natural))
            nominalClass(manyName, listOf("value" to natural, "spare" to natural, "payload" to payload))
            val single = assertNotNull(queryNominalClass(singleName))
            val many = assertNotNull(queryNominalClass(manyName))
            val kernel = queryKernel()
            val family = LymTerm.Const(preludeName("lym.program.heap.SeparatedObjectFieldLayout"), listOf(level(0)))
            val singleType = LymTerm.App(family, single.descriptor)
            val manyType = LymTerm.App(family, many.descriptor)
            kernel.checkTerm(CoreContext.empty, single.separatedFieldLayout, singleType)
            kernel.checkTerm(CoreContext.empty, many.separatedFieldLayout, manyType)
            assertFailsWith<CoreKernelException> {
                kernel.checkTerm(CoreContext.empty, single.separatedFieldLayout, manyType)
            }
        }
        assertTrue(module.trustedAxioms.isEmpty())
        assertEquals(setOf(singleName, manyName), module.exports)
    }

    @Test fun kernelResolvesTheGeneratedDescriptorByActualOwnerAndField() {
        val prelude = sourcePrelude
        val installation = ModuleInstallation().apply { reuse(prelude) }
        val rank = level(0)
        val heap = preludeName("lym.program.heap")
        val first = LName("api.Cell")
        val second = LName("api.Other")
        val natural = LymTerm.Const(CorePrelude.NAT)
        val fields = listOf("value" to natural, "spare" to natural)
        installation.install("api", listOf(prelude)) {
            nominalClass(first, fields)
            nominalClass(second, fields)
            val cell = assertNotNull(queryNominalClass(first))
            val other = assertNotNull(queryNominalClass(second))
            val kernel = queryKernel()
            val context = CoreContext.empty
            fun apply(function: LymTerm, vararg arguments: LymTerm) = arguments.fold(function, LymTerm::App)
            val resultType = LymTerm.Const(heap.preludeMember("ObjectFieldResolution"))
            val found = heap.preludeMember("ObjectFieldResolution.found")
            val missing = LymTerm.Const(heap.preludeMember("ObjectFieldResolution.missing"))
            val view = LymTerm.Const(heap.preludeMember("nominalFieldView"), listOf(rank))
            val resolve = LymTerm.Const(heap.preludeMember("resolveObjectFieldIndex"), listOf(rank, rank))
            fun resolveField(key: LymTerm) = apply(resolve, cell.descriptor, apply(view, natural, key))
            val address = CorePrelude.natLiteral(BigInteger.valueOf(9))
            assertTrue(kernel.isDefEq(context, natural, address,
                apply(cell.addressAccessor, apply(cell.referenceConstructor, address))))
            cell.fields.forEachIndexed { index, field ->
                // Prelude locations count from the tail. The descriptor stores members in source order.
                val slot = CorePrelude.natLiteral(BigInteger.valueOf((cell.fields.lastIndex - index).toLong()))
                val resolved = resolveField(field.key)
                assertTrue(kernel.isDefEq(context, resultType, apply(LymTerm.Const(found), slot), resolved),
                    "field ${field.spelling} must resolve to its registered location")
            }
            assertTrue(kernel.isDefEq(context, resultType, missing, resolveField(other.fields.first().key)))
        }
    }

    @Test fun nominalClassInstallationRejectsAPrivateTypeInAPublicSignature() {
        val provider = source("api/Cell.lymx", """
            package api
            private type Hidden = Nat
            public class Cell(var value: Hidden)
        """)
        val error = assertFailsWith<LogicDiagnostic> { compileClient(provider) }
        assertTrue(error.message.orEmpty().contains("public signature 'api.Cell' exposes private declaration"))

        provider.writeText("""
            package api
            public open class Base(val marker: Nat)
            private type HiddenParent = Base
            public class Cell(marker: Nat): HiddenParent(marker)
        """.trimIndent())
        val parent = assertFailsWith<LogicDiagnostic> { compileClient(provider) }
        assertContains(parent.message.orEmpty(), "public signature 'api.Cell' exposes private declaration")
        assertContains(parent.message.orEmpty(), "HiddenParent")
    }

    @Test fun nominalClassStorageHasNoPureSourceOperations() {
        val provider = source("api/Cell.lymx", "package api\npublic class Cell(var value: Nat)")
        val programs = listOf(
            "public fun make(): Cell = Cell(9)",
            "public fun read(cell: Cell): Nat = cell.value",
            "public fun unpack(cell: Cell): Nat = when (cell) { case _ => 0 }",
        )
        for (program in programs) {
            val client = source("client/Main.lymx", "package client\nimport api.Cell\n$program")
            val diagnostic = assertFailsWith<LogicDiagnostic>(program) { compileClient(client, provider) }
            if (program.startsWith("public fun unpack")) {
                assertTrue(diagnostic.message.orEmpty().contains("requires checked object lowering"))
            }
        }
    }
}

internal class ModuleReplayCacheTransactionTest : ReplayCacheFixture() {
    @Test fun freshSessionRestoresTheProviderAndItsFileScopedProofs() {
        source("api/Family.lymx", """
            package api
            public inductive class Box<A: Type>(item: A): Type
        """)
        val api = source("api/ClientView.lymx", """
            package api
            public fun readBox<A: Type>(box: Box<A>): A #transparent = box.item
            public theorem reflexive(n: Nat): n == n by proof { @exact(localProof(n)) }
            private theorem localProof(n: Nat): n == n by proof { @exact(refl) }
        """)
        val text = """
            package client
            import api.Box
            import api.readBox
            public fun entry(): Nat #ensures { result == 7 } = readBox(Box(7))
        """.trimIndent()
        val client = source("client/Main.lymx", text)
        val cold = compile(client, api)
        assertEquals(listOf("<prelude>", "api", "client"), cold.publishedModules)
        assertEquals(ModuleCheckWork(1, 1, 1), cold.moduleWork.getValue("client"))
        assertTrue(cold.moduleWork.getValue("api").elaborationAttempts > 0)
        cold.modules.first { it.name == "api" }.replay(LName("api.reflexive"))

        client.writeText(text.replace('7', '8'))
        val changed = compile(client, api)
        assertEquals(listOf("client"), changed.rebuiltModules)
        assertEquals(listOf("<prelude>", "api"), changed.restoredModules)
        assertEquals(listOf("client"), changed.publishedModules)
        assertEquals(ModuleCheckWork(0, 0, 0), changed.moduleWork.getValue("api"))
        assertEquals(ModuleCheckWork(1, 1, 1), changed.moduleWork.getValue("client"))
        changed.modules.first { it.name == "api" }.replay(LName("api.reflexive"))
        changed.modules.first { it.name == "client" }.replay(client.functionName("client.entry"))
        assertEquals(cold.modules.first { it.name == "api" }.exports, changed.modules.first { it.name == "api" }.exports)

        val replayed = compile(client, api)
        assertEquals(listOf("<prelude>", "api", "client"), replayed.restoredModules)
        assertTrue(replayed.rebuiltModules.isEmpty())
        assertTrue(replayed.publishedModules.isEmpty())
        assertTrue(replayed.moduleWork.values.all { it == ModuleCheckWork(0, 0, 0) })
        replayed.modules.first { it.name == "client" }.replay(client.functionName("client.entry"))
    }

    @Test fun authenticatedRecordsStillRequireProgramCorrespondence() {
        val source = source("client/Main.lymx", """
            package client
            public fun entry(): Nat = 7
        """)
        val state = cache()
        val envelope = LocalArtifactEnvelope(state.key, ModuleReplayCodec.maxBytes)
        compile(source)
        val (path, steps) = clientArtifact(state, envelope, source.functionName("client.entry"))
        val entry = steps.single().candidate as DeclarationCandidate.Program
        val sir = entry.sir
        val replacement = SirFunction(
            sir.name, sir.universeParameters, sir.parameterTypes, sir.returnType,
            SirValue.Natural(BigInteger.valueOf(8)), sir.genericParameterCount,
        )
        val key = ArtifactIdentity.parse(path.fileName.toString().removeSuffix(".replay")).bytes()
        val substituted = steps.map { it.copy(candidate = entry.copy(sir = replacement)) }
        Files.write(path, envelope.seal(key, ModuleReplayCodec.encode(substituted)))

        val checked = compile(source)
        assertEquals(mapOf("client" to ArtifactRestoreFailure.INSTALLATION), checked.rejectedArtifacts)
        assertContains(checked.artifactRejections.getValue("client").detail.orEmpty(), "checked body differs from the SIR natural literal")
        assertEquals(listOf("client"), checked.rebuiltModules)
        assertEquals(SirValue.Natural(BigInteger.valueOf(7)), checked.program("client.entry").sir.returned)

        val wrongOrder = listOf(steps.single().copy(declaration = 1))
        Files.write(path, envelope.seal(key, ModuleReplayCodec.encode(wrongOrder)))
        val afterWrongOrder = compile(source)
        assertEquals(mapOf("client" to ArtifactRestoreFailure.DECLARATION_ORDER), afterWrongOrder.rejectedArtifacts)
        assertContains(afterWrongOrder.artifactRejections.getValue("client").detail.orEmpty(), "unknown declaration index 1")
        assertEquals(listOf("client"), afterWrongOrder.rebuiltModules)

        val oldFormat = ModuleReplayCodec.encode(steps)
        ByteBuffer.wrap(oldFormat).putInt(ModuleReplayCodec.formatVersion - 1)
        Files.write(path, envelope.seal(key, oldFormat))
        val afterOldFormat = compile(source)
        assertEquals(mapOf("client" to ArtifactRestoreFailure.FORMAT), afterOldFormat.rejectedArtifacts)
        assertEquals("unknown module replay format", afterOldFormat.artifactRejections.getValue("client").detail)
        assertEquals(listOf("client"), afterOldFormat.rebuiltModules)

        val corrupt = Files.readAllBytes(path)
        corrupt[corrupt.lastIndex] = (corrupt.last().toInt() xor 1).toByte()
        Files.write(path, corrupt)
        val afterDamage = compile(source)
        assertEquals(mapOf("client" to ArtifactRestoreFailure.AUTHENTICATION), afterDamage.rejectedArtifacts)
        assertEquals(null, afterDamage.artifactRejections.getValue("client").detail)
        assertEquals(listOf("client"), afterDamage.rebuiltModules)
        assertEquals(listOf("<prelude>", "client"), compile(source).restoredModules)
    }

    @Test fun failedRequestDoesNotPublishStagedDependencies() {
        source("api/Value.lymx", "package api\npublic fun value(): Nat #transparent = 7")
        val client = source("client/Main.lymx", """
            package client
            import api.value
            public fun entry(): Nat #ensures { result == 8 } = value()
        """)
        assertFailsWith<LogicDiagnostic> { compile(client) }
        assertTrue(Files.list(cache().modules).use { it.findAny().isEmpty })

        client.writeText(Files.readString(client).replace('8', '7'))
        val checked = compile(client)
        assertEquals(listOf("<prelude>", "api", "client"), checked.publishedModules)
        checked.modules.single().replay(client.functionName("client.entry"))
    }

    @Test fun aFailedTargetBindingPublishesNothing() {
        val client = source("client/Main.lym", "package client\npublic fun entry(): Nat #total = 7")
        val plan = root.resolve("lym.project")
        val invalid = "source sources\nrun app sources/client/Main.lym missing\n"
        plan.writeText(invalid)
        cachedSession().use { session ->
            val error = assertFailsWith<ProjectConfigurationException> { session.checkProject(discoverProject(root)) }
            assertContains(error.message.orEmpty(), "has no checked source function 'missing'")
            assertTrue(cachedPaths().isEmpty())

            plan.writeText(invalid.replace("missing", "entry"))
            val retried = session.checkProject(discoverProject(root))
            assertEquals(listOf("<prelude>", "client"), retried.compilation.publishedModules)
            assertEquals(client.toRealPath().toString(), retried.compilation.origin(client.functionName("client.entry")))
        }
    }

    @Test fun cancelledRequestDiscardsStagingAndRetainsTheLastCompleteSnapshot() {
        val providerText = "package api\npublic fun value(): Nat #total #transparent = 7"
        val provider = source("api/Value.lym", providerText)
        val client = source("client/Main.lym", "package client\nimport api.value\npublic fun entry(): Nat #total = value()")
        val roots = listOf(root.resolve("sources"))
        cachedSession().use { session ->
            val before = session.check(listOf(client), roots)
            val paths = cachedPaths()
            provider.writeText(providerText.replace("= 7", "= 8"))
            assertFailsWith<CancellationException> {
                session.check(listOf(client), roots) {
                    if (stagingCount() == 2L) throw CancellationException("cancel after staging both modules")
                }
            }
            assertEquals(paths, cachedPaths())
            provider.writeText(providerText)
            val retry = session.check(listOf(client), roots)
            assertEquals(listOf("<prelude>", "api", "client"), retry.reusedModules)
            assertEquals(before.modules, retry.modules)
            assertTrue(retry.moduleWork.values.all { it == ModuleCheckWork(0, 0, 0) })

            provider.writeText(providerText.replace("= 7", "= 8"))
            assertEquals(listOf("api", "client"), session.check(listOf(client), roots).publishedModules)
        }
    }

    @Test fun aConcurrentEditRejectsTheOlderRequestAfterTheNewerGenerationPublishes() {
        val original = "package api\npublic fun value(): Nat #total #transparent = 7"
        val provider = source("api/Value.lym", original)
        val client = source("client/Main.lym", "package client\nimport api.value\npublic fun entry(): Nat #total = value()")
        compile(client)
        val initial = cachedPaths()
        val roots = listOf(root.resolve("sources"))
        val staged = CountDownLatch(1)
        val finish = CountDownLatch(1)
        Executors.newSingleThreadExecutor().use { worker ->
            provider.writeText(original.replace("= 7", "= 8"))
            val old = worker.submit<CheckedCompilation> {
                cachedSession().use { session ->
                    session.check(listOf(client), roots) {
                        if (stagingCount() == 2L) {
                            staged.countDown()
                            assertTrue(finish.await(20, SECONDS), "new generation did not finish")
                        }
                    }
                }
            }
            try {
                assertTrue(staged.await(20, SECONDS), "old generation did not stage both modules")
                provider.writeText(original.replace("= 7", "= 9"))
                assertEquals(listOf("api", "client"), compile(client).publishedModules)
            } finally {
                finish.countDown()
            }
            val failure = assertIs<LogicInputError>(assertFailsWith<ExecutionException> { old.get(20, SECONDS) }.cause)
            assertContains(failure.message.orEmpty(), "source changed while checking")
        }
        assertEquals(2, (cachedPaths() - initial).size)
        val current = compile(client)
        assertEquals(listOf("<prelude>", "api", "client"), current.restoredModules)
        assertTrue(current.moduleWork.values.all { it == ModuleCheckWork(0, 0, 0) })
    }

    @Test fun staleOrCancelledPublicationPreservesThePreviousInterfaceAndJar() {
        val original = "package api\npublic fun value(): Nat #total #transparent = 7"
        val source = source("api/Values.lym", original)
        val surface = root.resolve("api.lymlib")
        val previousJar = root.resolve("previous.jar")
        val newJar = root.resolve("new.jar")
        val roots = listOf(root.resolve("sources"))
        fun publish(jar: Path, receipt: String) = clientSession().use { session ->
            var created = false
            try {
                session.publishExecutables(listOf(source), roots, surface) { targets ->
                    Files.writeString(jar, "$receipt ${targets.logicSha256}", CREATE_NEW)
                    created = true
                    targets.logicSha256
                }.also { created = false }
            } finally {
                if (created) Files.deleteIfExists(jar)
            }
        }
        val (interfaceDigest, jarInterfaceDigest) = publish(previousJar, "original")
        fun moduleIdentity(digest: String) = PublishedLogicLibrary.read(LogicLibraryInput(surface, digest)).moduleIdentity("api").hex
        assertEquals(moduleIdentity(interfaceDigest), jarInterfaceDigest)
        val previousSurface = Files.readAllBytes(surface)
        val previousJvm = Files.readAllBytes(previousJar)
        val previousCache = cachedPaths()
        fun assertPreviousPublication() {
            assertContentEquals(previousSurface, Files.readAllBytes(surface))
            assertContentEquals(previousJvm, Files.readAllBytes(previousJar))
            assertTrue(Files.notExists(newJar))
            assertEquals(previousCache, cachedPaths())
        }
        source.writeText(original.replace("= 7", "= 8"))
        assertFailsWith<FileAlreadyExistsException> { publish(previousJar, "replace existing JAR") }
        assertPreviousPublication()

        val stale = rejectWhileAwaitingPublication(whileBlocked = {
            assertTrue(Files.exists(newJar), "the new JAR must be ready before attempting to commit the interface")
            source.writeText(original.replace("= 7", "= 9"))
        }) { publish(newJar, "replacement") }
        assertContains(assertIs<LogicInputError>(stale).message.orEmpty(), "source changed while checking")
        assertPreviousPublication()

        val cancelled = AtomicBoolean()
        val unchanged = Files.readAllBytes(source)
        val cancellation = rejectWhileAwaitingPublication(whileBlocked = { cancelled.set(true) }) {
            clientSession().use { session ->
                session.publishInterface(listOf(source), roots, surface, checkpoint = {
                    if (cancelled.get()) throw CancellationException("cancelled while awaiting the cache publication lock")
                })
            }
        }
        assertIs<CancellationException>(cancellation)
        assertContentEquals(unchanged, Files.readAllBytes(source))
        assertPreviousPublication()

        val (retried, actual) = publish(newJar, "retry")
        assertEquals(moduleIdentity(retried), actual)
        assertNotEquals(interfaceDigest, retried)
        assertEquals(retried, ArtifactIdentity.file(surface).hex)
        assertContains(Files.readString(newJar), "retry $actual")
        assertContentEquals(previousJvm, Files.readAllBytes(previousJar))
    }

    private fun rejectWhileAwaitingPublication(whileBlocked: () -> Unit, publish: () -> Unit): Throwable? {
        val locked = CountDownLatch(1)
        val release = CountDownLatch(1)
        val started = CountDownLatch(1)
        val publishingThread = AtomicReference<Thread>()
        Executors.newFixedThreadPool(2).use { workers ->
            val lockHolder = workers.submit {
                val identity = ArtifactIdentity.content(byteArrayOf(2))
                ModuleReplayCache(cache(), identity).Request().use { request ->
                    request.stage("parked", identity, emptyList())
                    assertFailsWith<CancellationException> {
                        request.publish(requireCurrent = {
                            locked.countDown()
                            assertTrue(release.await(20, SECONDS))
                            throw CancellationException("release the lock without publishing")
                        })
                    }
                }
            }
            val publication = try {
                assertTrue(locked.await(20, SECONDS))
                val publishing = workers.submit {
                    publishingThread.set(Thread.currentThread())
                    started.countDown()
                    publish()
                }
                assertTrue(started.await(20, SECONDS))
                val deadline = System.nanoTime() + SECONDS.toNanos(10)
                val thread = checkNotNull(publishingThread.get())
                fun waitingForCacheCommit() = thread.state == Thread.State.BLOCKED && thread.stackTrace.any {
                    it.className == ModuleReplayCache.Request::class.java.name && it.methodName == "publish"
                }
                while (!waitingForCacheCommit() && !publishing.isDone && System.nanoTime() < deadline) {
                    Thread.sleep(5)
                }
                assertTrue(waitingForCacheCommit(), "publisher did not reach the cache commit boundary")
                whileBlocked()
                publishing
            } finally {
                release.countDown()
            }
            lockHolder.get(20, SECONDS)
            return assertFailsWith<ExecutionException> { publication.get(20, SECONDS) }.cause
        }
    }

    private fun clientArtifact(state: LocalArtifactCache, envelope: LocalArtifactEnvelope, entry: LName): Pair<Path, List<ModuleReplayStep>> =
        Files.list(state.modules).use { files ->
            files.filter { it.fileName.toString().endsWith(".replay") }.map { path ->
                val key = ArtifactIdentity.parse(path.fileName.toString().removeSuffix(".replay")).bytes()
                val payload = assertNotNull(envelope.verify(key, Files.readAllBytes(path)))
                path to payload.input().use { ModuleReplayCodec.decode(it) }
            }.filter { (_, steps) ->
                steps.any { (it.candidate as? DeclarationCandidate.Program)?.definition?.name == entry }
            }.findFirst().orElseThrow()
        }
}
