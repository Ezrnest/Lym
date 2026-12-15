package lymc.cli.check

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.nio.ByteBuffer
import java.nio.file.Files
import java.nio.file.Path
import lymc.artifact.ArtifactIdentity
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.toolchain.CompilationSession
import lymc.toolchain.functionName
import lymc.toolchain.functionNames
import lymc.toolchain.ModuleChecker
import lymc.toolchain.LogicInputError
import lymc.toolchain.ModuleSources
import lymc.toolchain.checkApplication
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals

class LogicCheckTest {
    @TempDir lateinit var root: Path

    private fun source(path: String, text: String): String {
        val target = root.resolve(path)
        Files.createDirectories(target.parent)
        Files.writeString(target, text.trimIndent())
        return target.toString()
    }

    private fun run(expected: Int, vararg args: String): String = output(expected) {
        runLogic(args.toList(), it, it)
    }

    private fun maintain(expected: Int, vararg args: String): String = output(expected) {
        runMaintenance(args.toList(), it, it)
    }

    private fun output(expected: Int, action: (PrintStream) -> Int): String {
        val buffer = ByteArrayOutputStream()
        PrintStream(buffer).use { output ->
            val status = action(output)
            assertEquals(expected, status, buffer.toString())
        }
        return buffer.toString()
    }

    @Test fun publicHelpExcludesMaintenanceCommands() {
        val help = run(0, "--help")
        for (command in listOf("check", "publish", "lookup", "goal")) assertContains(help, "lymc $command ")
        for (command in listOf("check-prelude", "check-stdlib", "reads", "replay", "check-session")) {
            assertFalse("lymc $command " in help)
            run(2, command)
        }
    }

    @Test fun sessionReportRunsTwoRealChecksAndSeparatesWorkFromTimingOutput() {
        val input = source("session/Client.lymx", """
            package session
            public theorem kept(n: Nat): n == n by proof { @exact(refl) }
        """)
        val work = ByteArrayOutputStream()
        val timing = ByteArrayOutputStream()
        val args = listOf("check-session", "--module", "customer", "--timings", input)
        assertEquals(0, runMaintenance(args, PrintStream(work), PrintStream(timing)), timing.toString())
        val (first, second) = work.toString().split("\"repeat\":")
        assertContains(first, "\"first\":{\"schemaVersion\":2,")
        assertContains(first, "\"module\":\"customer\",\"rebuilt\":true,\"reused\":false")
        assertContains(second, "\"module\":\"customer\",\"rebuilt\":false,\"reused\":true")
        for (report in listOf(first, second)) {
            assertContains(report, "\"exports\":[\"kept\"]")
            assertFalse("timing " in report)
            assertFalse("declarationWork" in report)
        }
        assertEquals(2, timing.toString().lines().count { it == "timing source-check started" })
        for (phase in listOf("session-first", "session-repeat")) {
            assertContains(timing.toString(), "timing $phase finished ")
        }
        maintain(2, "check-session")
        maintain(2, "check-session", "--reads", input)
        maintain(2, "check-session", "--tactic-trace", input)
    }

    @Test fun sessionReportReplacesPinnedLibrariesAndReplaysTheSameTheoremAfterEachSelection() {
        fun rules(order: String, file: String): List<String> {
            val src = source("provider/laws/Rules.lymx", """
                package laws
                public theorem initial(n: Nat): n == n by proof { @exact(refl) }
                public theorem later(n: Nat): n == n by proof { @exact(refl) }
                public theorem guarded(n: Nat, premise: n == 0): n == n by proof { @exact(refl) }
                public rulegroup choose { $order }
            """)
            val target = root.resolve("$file.lymlib")
            val receipt = run(0, "publish", "--module", "laws", "--output", target.toString(), src)
            Files.delete(Path.of(src))
            return listOf(target.toString(), receipt.lineSequence().single { it.startsWith("sha256=") }.substringAfter('='))
        }

        val initial = rules("initial, later", "first")
        val later = rules("later, initial", "second")
        val guarded = rules("guarded", "unusable")
        val src = source("customer/client/Pick.lymx", """
            package client
            import laws.choose
            public theorem stable(n: Nat): n == n by proof { @exact(refl) }
            public theorem pick(n: Nat): n == n by proof { @solve(choose) }
        """)
        fun replace(exit: Int, before: List<String>, after: List<String>) = maintain(exit, "check-session",
            "--library", *before.toTypedArray(), "--next-library", *after.toTypedArray(), "--proof", "client.pick", src)
        val changed = replace(0, initial, later)
        val parts = changed.split("\"repeat\":", "\"replaced\":")
        assertEquals(3, parts.size)
        val types = parts.map {
            assertContains(it, "\"proofReplay\":{\"target\":\"client.pick\"")
            it.substringAfter("\"typeSha256\":\"").substringBefore('"')
        }
        assertEquals(64, types.first().length)
        assertEquals(1, types.distinct().size)
        assertContains(parts[0], "\"opaque\":[\"laws.initial\"]")
        val select = """{"module":"client","action":"elaborate","declaration":"client.pick"}"""
        val keep = """{"module":"client","action":"replay","declaration":"client.stable"}"""
        assertContains(parts[0], select)
        assertContains(parts[0], keep.replace("replay", "elaborate"))
        assertContains(parts[1], "\"declarationWork\":[]")
        assertContains(parts[2], select)
        assertContains(parts[2], keep)
        assertContains(parts[1], "\"opaque\":[\"laws.initial\"]")
        assertContains(parts[1], "\"module\":\"client\",\"rebuilt\":false,\"reused\":true")
        assertContains(parts[2], "\"opaque\":[\"laws.later\"]")
        assertContains(parts[2], "\"module\":\"client\",\"rebuilt\":true")
        assertContains(parts[2], later.last())
        assertFalse(initial.last() in parts[2])
        val failed = replace(1, initial, guarded).substringAfter("\"replaced\":")
        assertContains(failed, "\"passed\":false")
        assertContains(failed, "premise")
        assertContains(failed, select)
        assertFalse("proofReplay" in failed)
        val recovered = replace(1, guarded, later)
        assertFalse("\"repeat\":" in recovered)
        assertContains(recovered.substringBefore("\"replaced\":"), "\"passed\":false")
        assertContains(recovered.substringAfter("\"replaced\":"), "\"opaque\":[\"laws.later\"]")
        val invalid = replace(1, initial, listOf(later.first(), initial.last()))
        assertContains(invalid.substringAfter("\"replaced\":"), "\"code\":\"check.input\"")
        run(2, "check", "--next-library", *initial.toTypedArray(), src)
        run(2, "check", "--proof", "client.pick", src)
        maintain(2, "check-session", src, "--next-library", later.first())
        maintain(2, "check-session", "--proof", "client.pick", "--proof", "pick", src)
        assertContains(maintain(1, "check-session", "--library", *initial.toTypedArray(), "--proof", "other", src),
            "unknown exported declaration")
    }

    @Test fun checkingASourceIncludesItsPackageAndImportsWithoutUnrelatedPackages() {
        source("lym.project", "source src")
        source("src/support/Api.lymx", """
            package support
            public theorem same(flag: Bool): flag == flag by proof { @exact(refl) }
        """)
        source("src/sample/ZHelper.lymx", "package sample\npublic fun preferred(): Bool #total = false")
        val selected = source("src/sample/Main.lymx", """
            package sample
            import support.same
            public theorem selected(): preferred() == preferred() by proof { @exact(same(preferred())) }
        """)
        val invalid = source("src/sample/child/Invalid.lymx", """
            package sample.child
            public theorem invalid(): true == false by proof { @exact(refl) }
        """)

        val fileCheck = arrayOf("--cold", "--json", "--source-root", root.resolve("src").toString(), selected)
        val isolated = run(0, "check", *fileCheck)
        assertContains(isolated, "\"module\":\"sample\"")
        assertContains(isolated, "\"module\":\"support\"")
        assertFalse("\"module\":\"sample.child\"" in isolated)

        val whole = run(1, "check", "--cold", "--json", "--project", root.toString())
        assertContains(whole, "\"sourcePath\":\"${Path.of(invalid).toRealPath()}\"")
        assertContains(whole, "type mismatch")

        val sibling = source("src/sample/Misplaced.lymx", "package misplaced")
        val mismatched = run(1, "check", *fileCheck)
        assertContains(mismatched, "package 'misplaced' does not match a source root")
        assertContains(mismatched, "sample/Misplaced.lymx")

        Files.writeString(Path.of(sibling), """
            package sample
            public theorem invalid(): true == false by proof { @exact(refl) }
        """.trimIndent())
        val badSibling = run(1, "check", *fileCheck)
        assertContains(badSibling, "\"sourcePath\":\"${Path.of(sibling).toRealPath()}\"")
        assertContains(badSibling, "type mismatch")
    }

    @Test fun publicCheckAppliesTheRequestedTacticBudget() {
        val src = source("Budget.lymx", """
            import lym.core.*
            import lym.proof.plan.*
            @tactic public fun close(): ProofPlan = ProofPlan.sequence([ProofAction.refl])
            public theorem planned(flag: Bool): flag == flag by proof { @close() }
        """)
        run(0, "check", src)
        assertContains(run(1, "check", "--tactic-budget", "65536,4096,1", src), "execution budget exhausted")
        assertContains(run(2, "check", "--tactic-budget", "65536,4096,0", src), "three positive integers")
    }

    @Test fun tacticTraceIsOptInAndIncludesTheLastAttemptOnFailure() {
        val src = source("Trace.lymx", """
            import lym.core.*
            import lym.proof.plan.*
            @tactic public fun close(): ProofPlan = ProofPlan.sequence([ProofAction.refl])
            public theorem planned(flag: Bool): flag == flag by proof { @close() }
        """)
        assertFalse("tacticTrace" in run(0, "check", "--json", src))
        val success = run(0, "check", "--json", "--tactic-trace", src)
        assertContains(success, "\"tacticTrace\":[{\"span\":")
        assertContains(success, "\"tactic\":\"close\",\"result\":\"closed\"")
        assertContains(success, "\"operation\":\"refl\"")
        assertFalse("dependencyReads" in success)
        assertContains(run(0, "check", "--tactic-trace", src), "@close closed generation=")
        val failure = run(1, "check", "--json", "--tactic-trace", "--tactic-budget", "65536,4096,1", src)
        assertContains(failure, "\"result\":\"executionExhausted\"")
        assertContains(failure, "\"execution\":1,")
        assertContains(failure, "execution budget exhausted")
        val combined = run(0, "check", "--reads", "--tactic-trace", "--context-trace", "--json", src)
        assertContains(combined, "\"dependencyReads\":")
        assertContains(combined, "\"tacticTrace\":[{\"span\":")
        assertContains(combined, "\"contextTrace\":[]")
    }

    private val contextApi = """
        package trace
        import lym.core.*
        public interface Tag<A: Type> { context val key: Nat }
        public interface Wrapper<A: Type>: Tag<A> {}
        public interface Both<A: Type>: Tag<A> as direct, Wrapper<A> as deep {}
        public interface Box<A: Type> { context val value: Tag<A> }
        public fun wrap<A: Type>(context t: Tag<A>): Box<A> #transparent = Box.mk<A>(t)
        public fun unwrap<A: Type>(context b: Box<A>): Tag<A> #transparent = b.value
        public fun deeper<A: Type>(context t: Tag<List<A>>): Tag<A> = Tag.mk<A>(t.key)
        public fun read(context t: Tag<Nat>): Nat #transparent = t.key
    """.trimIndent()

    @Test fun contextTraceCountsOnlyReachedSearchStepsAndKeepsMergedPaths() {
        val src = source("trace/Trial.lymx", """
            $contextApi
            public fun exact(t: Tag<Nat>, b: Both<Nat>): Nat =
                withContext(t, b, instance unwrap) { read() }
            public fun merged(t: Tag<Nat>): Nat =
                withContext(b = Both.mk<Nat>(t, Wrapper.mk<Nat>(t))) { read() }
            public fun derived(b: Box<Nat>): Nat =
                withContext(b, instance wrap, instance unwrap) { read() }
            public fun explicit(t: Tag<Nat>): Nat = read(t)
        """)
        val plain = run(0, "check", "--json", src)
        assertFalse("contextTrace" in plain)
        val success = run(0, "check", "--json", "--context-trace", src)
        assertFalse("tacticTrace" in success)
        assertFalse("dependencyReads" in success)
        assertEquals(4, success.split("\"kind\":\"argument\"").size - 1)
        assertContains(success, "\"contextTrace\":[{\"span\":")
        assertContains(success, "\"bindings\":2,\"parentEdges\":0,\"rules\":0,\"attempts\":0,\"candidates\":1")
        assertContains(success, "\"result\":\"parent\",\"choices\":[\"b.direct = b.deep.super\"]")
        assertContains(success, "\"parentEdges\":3,\"rules\":0,\"attempts\":0,\"candidates\":2")
        assertContains(success, "\"via\":[\"trace.unwrap\"],\"result\":\"exact\"")
        assertContains(success, "\"via\":[],\"result\":\"instance\"")
        assertContains(success, "\"rules\":2,\"attempts\":1,\"candidates\":1")
        val text = run(0, "check", "--context-trace", src)
        assertContains(text, "via trace.unwrap exact")
        assertContains(text, "parentEdges=3 rules=0 attempts=0 candidates=2")
        val both = run(0, "check", "--tactic-trace", "--context-trace", "--json", src)
        assertContains(both, "\"tacticTrace\":[]")
        assertEquals(success.substringAfter("\"contextTrace\":"), both.substringAfter("\"contextTrace\":"))
        maintain(2, "check-session", "--context-trace", src)
    }

    @Test fun contextTraceShowsFailedPremisesAndIncompleteSearchesWithoutSelectingAnOuterValue() {
        fun fail(parameters: String, entries: String): String {
            val src = source("trace/Bad.lymx",
                "$contextApi\npublic fun bad($parameters): Nat = withContext($entries) { read() }")
            return run(1, "check", "--json", "--context-trace", src)
        }
        val missing = fail("", "instance unwrap")
        assertContains(missing, "\"via\":[\"trace.unwrap\"],\"result\":\"missing\"")
        assertContains(missing, "\"via\":[],\"result\":\"missing\"")
        val ambiguous = fail("a: Tag<Nat>, b: Tag<Nat>", "left = a, right = b")
        assertContains(ambiguous, "\"result\":\"ambiguous\",\"choices\":[\"left\",\"right\"]")
        assertContains(ambiguous, "\"candidates\":2")
        val cycle = fail("context fallback: Tag<Nat>", "instance wrap, instance unwrap")
        assertContains(cycle, "\"via\":[\"trace.unwrap\",\"trace.wrap\"],\"result\":\"cycle\"")
        assertContains(cycle, "\"via\":[],\"result\":\"cycle\"")
        assertFalse("\"result\":\"exact\"" in cycle)
        val depth = fail("", "instance deeper")
        assertContains(depth, "instance search budget exhausted (depth 32)")
        assertContains(depth, "\"via\":[],\"result\":\"exhausted\"")
        assertFalse("\"result\":\"missing\"" in depth)
    }

    @Test fun contextTraceDoesNotRecountReusedOutputInferenceAndUsesTheCurrentProgramScope() {
        val src = source("trace/Effect.lym", """
            package trace
            import lym.core.*
            import lym.logic.*
            public fun condition<A>(x: A, y: A, context choice: Decidable<x == y>): Bool #total =
                if (Eq<A>(x, y)) true else false
            public interface Reader<C: Type, out A: Type> { fun read(x: C): A }
            public fun fetch<C: Type, A: Type>(x: C, context reader: Reader<C, A>): A #total = reader.read(x)
            public fun fetchEffect<C: Type, A: Type>(x: C, context reader: Reader<C, A>): A #nothrow {
                return reader.read(x)
            }
            public fun use(dict: Reader<Nat, Nat>, x: Nat): Nat #nothrow {
                return withContext(local = dict) {
                    val y = fetch(x)
                    fetchEffect(y)
                }
            }
        """)
        val trace = run(0, "check", "--context-trace", "--json", src)
        assertContains(trace, "\"kind\":\"decision\"")
        assertContains(trace, "\"result\":\"exact\",\"choices\":[\"choice\"]")
        assertContains(trace, "trace.Reader<lym.core.Nat, _>")
        assertEquals(2, trace.split("\"choices\":[\"local\"]").size - 1)
    }

    @Test fun aSourceFreeProjectReportsThePublicTrustAndRejectsRetiredLibraryFormats() {
        source("provider/lym.project", "source src")
        val providerRoot = root.resolve("provider/src")
        val provider = Path.of(source("provider/src/api/Law.lymx", """
            package api
            import lym.logic.iffRefl
            import lym.logic.extensionality.propExt

            public theorem stable(P: Prop): P == P by proof { @exact(propExt(P, P, iffRefl(P))) }
        """))
        val interfaceFile = root.resolve("api.lymlib")
        val publication = run(0, "publish", "--project", providerRoot.toString(), "--output", interfaceFile.toString())
        val digest = publication.lineSequence().single { it.startsWith("sha256=") }.removePrefix("sha256=")
        assertContains(publication, "publication=$digest")
        val snapshot = root.resolve("api.snapshot")
        val snapshotDigest = CompilationSession().use { it.writeLocalBuildSnapshot(listOf(provider), listOf(providerRoot), snapshot) }
        Files.delete(provider)

        source("consumer/lym.project", "source src")
        source("consumer/src/client/Main.lymx", """
            package client
            import api.stable
            public theorem forwarded(P: Prop): P == P by proof { @exact(stable(P)) }
        """)
        fun check(exit: Int, library: Path, sha: String) = run(exit, "check", "--project", root.resolve("consumer/src/client").toString(),
            "--library", library.toString(), sha, "--json", "--cold")
        val accepted = check(0, interfaceFile, digest)
        assertContains(accepted, "\"trustSummary\":{\"entries\":[{\"kind\":\"axiom\",\"detail\":\"lym.logic.extensionality.propExt\"}]")
        assertContains(accepted, "\"trustedInterfacePublications\":[{\"module\":\"api\",\"sha256\":\"$digest\"")
        assertContains(check(1, snapshot, snapshotDigest), "expected a public interface; republish with this toolchain")

        val current = Files.readAllBytes(interfaceFile)
        // Reject retired headers before decoding the payload, even for a theorem-only archive.
        for (version in 0x4C594D2B..0x4C594D32) {
            val obsolete = current.copyOf().also { ByteBuffer.wrap(it).putInt(version) }
            val path = root.resolve("obsolete-$version.lymlib")
            Files.write(path, obsolete)
            assertContains(check(1, path, ArtifactIdentity.content(obsolete).hex), "unsupported logic library format; republish with this toolchain")
        }
    }

    @Test fun publishedPolymorphicInductivesKeepTheirEliminationPolicy() {
        val providerRoot = root.resolve("provider")
        val provider = source("provider/sorts/Families.lymx", """
            package sorts
            universe u

            public inductive class Choice: Sort u {
                case first: Choice.{u}
                case second: Choice.{u}
            }

            public inductive class DataChoice: Sort max(1, u) {
                case first: DataChoice.{u}
                case second: DataChoice.{u}
            }
        """)
        val library = root.resolve("sorts.lymlib")
        val published = run(0, "publish", "--source-root", providerRoot.toString(), "--output", library.toString(), provider)
        val digest = published.lineSequence().single { it.startsWith("sha256=") }.removePrefix("sha256=")
        Files.delete(Path.of(provider))

        val clientRoot = root.resolve("consumer")
        val path = "consumer/client/Match.lymx"
        val client = source(path, """
            package client
            import lym.core.*
            import sorts.*

            public theorem accepts(choice: Choice.{0}): True by proof {
                when (choice) { case Choice.first => @exact(True.intro) case Choice.second => @exact(True.intro) }
            }
            public fun read(choice: DataChoice.{0}): Bool = when (choice) {
                case DataChoice.first => true
                case DataChoice.second => false
            }
        """)
        val input = arrayOf("--source-root", clientRoot.toString(), "--library", library.toString(), digest, client)
        run(0, "check", *input)
        assertContains(maintain(0, "replay", "client.accepts", *input), "replayed client.accepts")

        for (level in listOf(0, 1)) {
            source(path, """
                package client
                import sorts.Choice
                public fun read(choice: Choice.{$level}): Bool = when (choice) {
                    case Choice.first => true
                    case Choice.second => false
                }
            """)
            assertContains(run(1, "check", *input), "expected (Pi target : sorts.Choice.{$level}. Prop)")
        }
    }

    @Test fun checkPreludeSourceRootValidatesOnlyTheListedWorkspaceSources() {
        val prelude = Files.createDirectory(root.resolve("prelude")).toString()
        assertContains(maintain(2, "prelude", "--source-root", prelude, "--source-root", prelude), "at most one")
        assertContains(maintain(1, "prelude", "--source-root", root.resolve("absent").toString()), "Prelude source root")
        assertContains(maintain(1, "prelude", "--source-root", prelude), "cannot read listed Prelude source")
        assertContains(maintain(1, "prelude", "--source-root", prelude, "--cold", "--json"), "cannot read listed Prelude source")

        val listed = source("prelude/lym/core/Eq.lymx", "package lym.other")
        val wrongPackage = maintain(1, "prelude", "--source-root", prelude)
        assertContains(wrongPackage, "lym/core/Eq.lymx")
        assertContains(wrongPackage, "must declare package 'lym.core'")
        source("prelude/lym/core/Eq.lymx", "package lym.core")
        assertContains(run(1, "check", "--source-root", prelude, listed), "reserved package 'lym.core'")
        assertContains(run(1, "publish", "--output", root.resolve("out.lymlib").toString(), "--source-root", prelude, listed),
            "reserved package 'lym.core'")

        val outside = source("Outside.lymx", "package lym.core")
        Files.delete(Path.of(listed))
        Files.createSymbolicLink(Path.of(listed), Path.of(outside))
        val escaping = maintain(1, "prelude", "--source-root", prelude)
        assertContains(escaping, "lym/core/Eq.lymx")
        assertContains(escaping, "escapes Prelude source root")
    }

    @Test fun replayFromSourceAndRejectUnequalEndpoints() {
        val src = source("Math.lymx", "theorem same<A: Type>(x: A): x == x by proof { @exact(refl) }")
        assertContains(maintain(0, "replay", "same", src), "replayed same")
        source("Math.lymx", "import lym.core.*\ntheorem wrong(x: Nat,y: Nat): x == y by proof { @exact(refl) }")
        val error = run(1, "check", "--json", "--reads", src)
        assertContains(error, "\"passed\":false")
        assertContains(error, "\"code\":\"source.check\"")
        assertContains(error, "Math.lymx\",\"startOffset\":")
        assertContains(error, "\"line\":2")
        assertContains(error, "\"dependencyReads\":[")
        assertContains(run(0, "goal", "2", "50", src), "⊢")
        assertContains(run(1, "goal", "1", "1", src), "Math.lymx:2:")
    }

    @Test fun proofGoalUsesTheLocalStateAtTheSelectedAction() {
        val src = source("Proof.lymx", """
            import lym.core.*
            theorem observe(P: Prop, Q: Prop, witness: Q): P -> P by proof {
                @intro(premise)
                @have(localFact, Q) {
                    @exact(witness)
                }
                @assumption(missing)
            }
        """)
        val nested = run(0, "goal", "5", "9", src)
        assertContains(nested, "premise :")
        assertFalse("localFact :" in nested)
        val resumed = run(0, "goal", "7", "5", src)
        assertContains(resumed, "premise :")
        assertContains(resumed, "localFact :")
        assertFalse(nested.substringAfterLast("⊢ ") == resumed.substringAfterLast("⊢ "))
        assertContains(run(1, "check", src), "no local evidence proves the goal")
    }

    @Test fun looksUpProjectExportsFromASubdirectoryWithoutARunTarget() {
        source("helper/lym.project", "source \"src\"")
        val declaration = source("helper/src/helper/Keep.lymx", """
            package helper
            public theorem keep(n: Nat): n == n by proof { @exact(refl) }
            private theorem hidden(n: Nat): n == n by proof { @exact(refl) }
        """)
        source("app/lym.project", """
            source "src"
            dependency helper project "../helper"
        """)
        val client = source("app/src/app/Main.lymx", """
            package app
            public import helper.keep
        """)
        val project = root.resolve("app/src/app").toString()

        val found = run(0, "lookup", "app.keep", "--project", project)
        assertContains(found, "helper.keep :")
        assertContains(found, "source=${Path.of(declaration).toRealPath()}")
        assertContains(found, "axioms=[]")
        assertContains(run(1, "lookup", "helper.hidden", "--project", project), "unknown exported declaration 'helper.hidden'")
        assertContains(run(2, "lookup", "app.keep", "--project", project, client), "lookup NAME [--project DIR | SOURCE]")
    }

    @Test fun looksUpDeclarationsInTheRequestedFileScope() {
        source("provider/Api.lymx", """
            package provider
            public theorem keep(n: Nat): n == n by proof { @exact(refl) }
            public theorem unused(n: Nat): n == n by proof { @exact(refl) }
        """)
        val file = source("consumer/Local.lym", """
            package consumer
            import provider.keep as retained
            public inductive class Item(value: Bool): Type
            private fun control(flag: Bool): Bool #nothrow {
                var seen = false
                seen = flag
                return seen
            }
        """)
        source("consumer/Other.lymx", """
            package consumer
            private theorem elsewhere(n: Nat): n == n by proof { @exact(refl) }
        """)
        CompilationSession().use { session ->
            fun lookup(spelling: String) = checkNotNull(session.lookupSource(Path.of(file), listOf(root), spelling, null).sourceLookup)
            assertEquals(LName("provider.keep"), lookup("retained").name)
            assertEquals(LName("consumer.Item.value"), lookup("Item.value").name)
            for (invisible in listOf("provider.unused", "elsewhere")) {
                val rejected = assertFailsWith<LogicInputError> { lookup(invisible) }
                assertContains(rejected.message.orEmpty(), "unknown declaration '$invisible' in source")
            }
        }
        val effect = run(0, "lookup", "control", "--source-root", root.toString(), file)
        assertContains(effect, ".control :")
        val identity = Path.of(file).functionName("consumer.control")
        assertContains(effect, "identity=$identity")
        assertEquals(effect, run(0, "lookup", identity.value, "--source-root", root.toString(), file))
        assertContains(effect, "#nothrow")
        assertContains(effect, "source=${Path.of(file).toRealPath()}")
        assertFalse(effect.contains("Computation"), effect)
    }

    @Test fun privateDeclarationsUseTheirFilesAndInternalDeclarationsUseTheirPackage() {
        val first = Path.of(source("shared/First.lymx", """
            package shared
            private fun hidden(): Bool #total #transparent = true
            internal fun sharedValue(): Bool #total #transparent = hidden()
        """))
        val second = Path.of(source("shared/Second.lymx", """
            package shared
            private fun hidden(): Bool #total #transparent = false
            public fun local(): Bool #total #ensures { result == false } = hidden()
            public fun sibling(): Bool #total #ensures { result == true } = sharedValue()
        """))
        val client = Path.of(source("client/Main.lymx", """
            package client
            import shared.sibling
            public fun observe(): Bool #total #ensures { result == true } = sibling()
        """))
        val roots = listOf(root)
        CompilationSession().use { session ->
            val checked = session.check(listOf(client), roots)
            fun hidden(file: Path) = checkNotNull(session.lookupSource(file, roots, "hidden", null).sourceLookup).name
            val firstHidden = hidden(first)
            val secondHidden = hidden(second)
            assertNotEquals(firstHidden, secondHidden)
            assertEquals(firstHidden, session.lookupSource(first, roots, firstHidden.value, null).sourceLookup?.name)
            assertFailsWith<LogicInputError> { session.lookupSource(second, roots, firstHidden.value, null) }
            assertEquals(first.toRealPath().toString(), checked.origin(firstHidden))
            assertEquals(second.toRealPath().toString(), checked.origin(secondHidden))
        }

        for (symbol in listOf("hidden", "sharedValue")) {
            Files.writeString(client, "package client\nimport shared.$symbol")
            assertContains(run(1, "check", "--source-root", root.toString(), client.toString()), "not exported")
        }
        source("shared/Second.lymx", """
            package shared
            public fun wrong(): Bool #total = hidden()
        """)
        val missing = run(1, "check", "--source-root", root.toString(), second.toString())
        assertContains(missing, second.toRealPath().toString())
        assertContains(missing, "hidden")
    }

    @Test fun privateFilesWithTheSameNameRemainDistinctRegardlessOfTheEntryFile() {
        fun files(base: String): Pair<Path, Path> {
            fun file(folder: String, entry: String, value: Boolean) = Path.of(source("$base/$folder/shared/Same.lymx", """
                package shared
                private fun hidden(): Bool #total #transparent = $value
                public fun $entry(): Bool #total #transparent = hidden()
                public theorem ${entry}Works(): $entry() == $value by proof { @exact(refl) }
            """))
            return file("first", "positive", true) to file("second", "negative", false)
        }
        fun identities(base: String): List<LName> {
            val (first, second) = files(base)
            val roots = listOf(first.parent.parent, second.parent.parent)
            return CompilationSession().use { session ->
                val checked = session.check(listOf(second, first), roots)
                fun hidden(file: Path) = checkNotNull(session.lookupSource(file, roots, "hidden", null).sourceLookup).name
                val left = hidden(first)
                val right = hidden(second)
                assertNotEquals(left, right)
                assertEquals(first.toRealPath().toString(), checked.origin(left))
                assertEquals(second.toRealPath().toString(), checked.origin(right))
                assertFailsWith<LogicInputError> { session.lookupSource(second, roots, left.value, null) }
                assertFailsWith<LogicInputError> { session.lookupSource(first, roots, right.value, null) }
                val output = root.resolve("$base.lymlib")
                val digest = session.writeLocalBuildSnapshot(listOf(first), roots, output)
                val input = lymc.toolchain.LogicLibraryInput.localSnapshot(output, digest)
                val client = Path.of(source("$base/client/Observe.lymx", """
                    package client
                    import shared.*
                    public theorem independently(): positive() == true by proof { @exact(positiveWorks()) }
                    public theorem distinct(): negative() == false by proof { @exact(negativeWorks()) }
                """))
                CompilationSession(listOf(input)).use { it.check(listOf(client), listOf(root.resolve(base))) }
                listOf(left, right)
            }
        }
        assertEquals(identities("one"), identities("elsewhere/copied"))
    }

    @Test fun observesAnUnfinishedProofWithinTheProjectCheckScope() {
        source("helper/lym.project", "source \"src\"")
        source("helper/src/helper/Keep.lymx", """
            package helper
            public fun keep(n: Nat): Nat = n
        """)
        source("app/lym.project", """
            source "src"
            check "src/app"
            dependency helper project "../helper"
        """)
        val selected = "src/app/Law.lymx"
        val proof = source("app/$selected", """
            package app
            import helper.keep
            public theorem unfinished(n: Nat): keep(n) == n by proof {
                @exact(absent)
            }
        """)
        source("app/src/excluded/Law.lymx", "not valid Lym")
        val project = root.resolve("app").toString()

        val goal = run(0, "goal", "4", "5", selected, "--project", project)
        assertContains(goal, "proof goal at ${Path.of(proof).toRealPath()}:")
        assertContains(goal, "n : lym.core.Nat")
        assertContains(goal, "helper.keep")
        assertContains(run(1, "goal", "2", "1", selected, "--project", project), "absent")
        assertContains(run(1, "goal", "1", "1", "src/excluded/Law.lymx", "--project", project),
            "outside the project check scope")
    }

    @Test fun looksUpPublishedTheoremsWithoutImportingProofs() {
        val worker = source("worker/Keep.lym", """
            trusted package worker
            public fun keep(n: Nat): Nat #total #transparent = n
            private theorem local(n: Nat): keep(n) == n by proof { @exact(refl) }
            public theorem verified(n: Nat): keep(n) == n by proof { @exact(local(n)) }
            public axiom witnessed(n: Nat): keep(n) == n
        """)
        val laws = source("laws/Keep.lymx", """
            package laws
            import worker.keep
            import worker.verified
            import worker.witnessed
            public theorem keeps(n: Nat): keep(n) == n by proof { @exact(verified(n)) }
            public theorem agrees(n: Nat, wanted: Nat, same: n == wanted): keep(n) == wanted by proof { @exact(same) }
            public theorem usesAxiom(n: Nat): keep(n) == n by proof { @exact(witnessed(n)) }
            private theorem hidden(n: Nat): keep(n) == keep(n) by proof { @exact(refl) }
        """)
        fun publish(archive: Path, input: String, vararg libraries: String): String =
            run(0, "publish", "--output", archive.toString(), *libraries, input)
                .lineSequence().single { it.startsWith("sha256=") }.removePrefix("sha256=")

        val workerArchive = root.resolve("worker.lymlib")
        val workerDigest = publish(workerArchive, worker)
        Files.delete(Path.of(worker))
        val lawArchive = root.resolve("laws.lymlib")
        val lawDigest = publish(lawArchive, laws, "--library", workerArchive.toString(), workerDigest)
        Files.delete(Path.of(laws))

        val lawInput = arrayOf("--library", lawArchive.toString(), lawDigest)
        assertContains(run(1, "lookup", "laws.agrees", *lawInput), "missing external interface for dependency 'worker'")
        val input = lawInput + arrayOf("--library", workerArchive.toString(), workerDigest)
        val customer = source("customer/Use.lymx", """
            package customer
            import worker.keep
            import worker.witnessed
            public theorem keeps(n: Nat): keep(n) == n by proof { @exact(witnessed(n)) }
        """)
        val report = run(0, "check", "--json", "--cold", "--work", *input, customer)
        assertContains(report, "\"passed\":true")
        assertContains(report, "\"trustedInterfacePublications\":[{\"module\":\"worker\",\"sha256\":\"$workerDigest\"")
        assertContains(report, "\"entries\":[{\"kind\":\"axiom\",\"detail\":\"worker.witnessed\"}]")
        assertFalse(lawDigest in report)
        assertFalse("\"restored\":true" in report)
        assertFalse("\"published\":true" in report)
        val lookup = run(0, "lookup", "laws.agrees", *input)
        assertContains(lookup, "laws.agrees :")
        assertContains(lookup, "worker.keep")
        assertContains(lookup, "${lawArchive.toRealPath()}!laws/")
        assertContains(run(0, "lookup", "laws.keeps", *input), "axioms=[]")
        assertContains(maintain(1, "replay", "laws.keeps", *input), "replay requires local source proofs")
        val trusted = run(0, "lookup", "laws.usesAxiom", *input)
        assertContains(trusted, "axioms=[worker.witnessed]")
        assertContains(run(1, "lookup", "agrees", *input), "expected a qualified entry")
        assertContains(run(1, "lookup", "other.agrees", *input), "from a selected logic library")
        assertContains(run(1, "lookup", "laws.hidden", *input), "unknown exported declaration 'laws.hidden'")
    }

    @Test fun anOrdinaryPropositionResultCanUseTheProofBody() {
        val input = source("ProofFunction.lymx", """
            import lym.core.Nat
            public fun identityProof<A: Type>(x: A): x == x #transparent by proof { @exact(refl) }
            theorem replayable(n: Nat): n == n by proof { @exact(identityProof(n)) }
        """)
        assertContains(maintain(0, "replay", "replayable", input), "axioms=[]")
        source("ProofFunction.lymx", """
            public fun identityProof<A: Type>(x: A, y: A): x == y #transparent by proof { @exact(refl) }
        """)
        assertContains(run(1, "check", input), "type mismatch")
    }

    @Test fun iffRewriteUsesCheckedLogicalImplicationsInBothDirections() {
        val input = source("IffRewrite.lymx", """
            package example
            import lym.logic.*
            import lym.logic.bool.boolNot
            import lym.logic.bool.boolNotTrueIff

            public theorem nested(P: Prop, Q: Prop, R: Prop, same: Iff<P, Q>, holds: Or<And<Q, R>, Q>):
                Or<And<P, R>, P> by proof { @rewrite(same) @exact(holds) }
            public theorem implication(P: Prop, Q: Prop, same: Iff<P, Q>, holds: Q -> Q):
                P -> P by proof { @rewrite(same) @exact(holds) }
            public theorem underBinder<A: Type>(P: Prop, Q: Prop, R: A -> Prop, same: Iff<P,Q>,
                holds: (x: A) -> And<Q, R(x)>): (x: A) -> And<P, R(x)>
                by proof { @rewrite(same) @exact(holds) }
            public theorem backwards(P: Prop, Q: Prop, same: Iff<P,Q>, holds: P): Q
                by proof { @rewriteBack(same) @exact(holds) }
            public theorem named(flag: Bool, proofFalse: flag == false): boolNot(flag) == true
                by proof { @rewrite(boolNotTrueIff) @exact(proofFalse) }
            public theorem reflexive(P: Prop, Q: Prop, same: Iff<P,Q>): Iff<P,Q>
                by proof { @simpOnly(same) @simp() }
        """)
        assertContains(run(0, "check", input), "exports=[backwards, implication, named, nested, reflexive, underBinder]; axioms=[]")

        val opaque = source("IffOpaque.lymx", """
            import lym.logic.*
            public theorem opaque(P: Prop, Q: Prop, F: Prop -> Prop, same: Iff<P,Q>, holds: F(Q)): F(P)
                by proof { @rewrite(same) @exact(holds) }
        """)
        assertContains(run(1, "check", opaque), "arbitrary Prop arguments require an equality")

        val dependent = source("IffDependent.lymx", """
            import lym.logic.*
            public theorem dependent(P: Prop, Q: Prop, R: P -> Prop, same: Iff<P,Q>, holds: (p: P) -> R(p)):
                (p: P) -> R(p) by proof { @rewrite(same) @exact(holds) }
        """)
        assertContains(run(1, "check", dependent), "Iff pattern did not match a supported logical position")
    }

    @Test fun aReexportedFunctionReferenceKeepsItsCheckedGenericSignature() {
        source("lib/Choice.lymx", """
            package lib
            universe u
            public fun second<A: Type u>(x: A, y: A): A #transparent = y
        """)
        source("relay/Exports.lymx", """
            package relay
            public import lib.second as choose
        """)
        val client = source("app/Client.lymx", """
            package app
            import relay.choose
            public fun applyChoice(f: (Nat, Nat) -> Nat): Nat #transparent = f(3, 7)
            public fun inferred(): Nat #ensures { result == 7 } = applyChoice(choose)
            public fun explicit(): Nat #ensures { result == 7 } = applyChoice(choose.{0}<Nat>)
        """)
        val input = arrayOf("--source-root", root.toString(), client)
        assertContains(maintain(0, "replay", "app.inferred", *input), "axioms=[]")
        assertContains(maintain(0, "replay", "app.explicit", *input), "axioms=[]")

        source("app/Client.lymx", """
            package app
            public fun guarded(x: Nat): Nat #requires { x == x } = x
            public fun missing(): Nat -> Nat = guarded
        """)
        assertContains(run(1, "check", *input), "fully applied call to establish its preconditions")
    }

    @Test fun theUnitLiteralInATypeAndAPropositionNeedsNoImport() {
        val input = source("UnitLiteral.lymx", """
            public fun keep(p: unit == unit): unit == unit by proof { @exact(p) }
            public theorem reflexive(): unit == unit by proof { @exact(refl) }
        """)
        assertContains(maintain(0, "replay", "reflexive", input), "axioms=[]")
    }

    @Test fun textLiteralsKeepUtf16CodeUnitsInProgramsAndProofs() {
        val input = source("TextLiterals.lymx", """
            import lym.core.*
            import lym.text.*
            public fun empty(): String #transparent = ""
            public fun supplementary(): String #transparent = "😀"
            public theorem emptyLength(): textLength(empty()) == 0 by proof { @exact(refl) }
            public theorem exactUnits(): supplementary() == String(['\uD83D', '\uDE00']) by proof { @exact(refl) }
            public theorem isolatedSurrogate(): charCode('\uD800') == 55296 by proof { @exact(refl) }
            public theorem isolatedString(): "\uD800" == String(['\uD800']) by proof { @exact(refl) }
        """)
        assertContains(maintain(0, "replay", "exactUnits", input), "axioms=[]")
    }

    @Test fun checkedCoreDefaultsKeepConstructorQualification() {
        val input = source("CoreDefaults.lymx", """
            public fun zero(): Nat #ensures { result == Nat.Zero } = Nat.Zero
        """)
        assertContains(maintain(0, "replay", "zero", input), "axioms=[]")
        source("CoreDefaults.lymx", "public fun zero(): Nat = Zero")
        assertContains(run(1, "check", input), "unknown logical name 'Zero'")
    }

    @Test fun importedOperatorsFollowBindingsAndKeepValueAndPropositionEqualitySeparate() {
        source("lib/Operators.lymx", """
            package lib
            import lym.math.nat.compare.natEqual
            import lym.math.nat.compare.natEqualIff
            public operator("+", infixl) fun right(left: Nat, right: Nat): Nat #transparent = right
            public operator("==", infix) fun comparison(left: Nat, right: Nat): Bool #transparent
                #ensures { Iff<result == true, left == right> } by proof { @exact(natEqualIff(left, right)) }
            = natEqual(left, right)
            private operator("*", infixl) fun hidden(left: Nat, right: Nat): Nat #transparent = left
        """)
        source("relay/Exports.lymx", """
            package relay
            public import lib.right as pick
            public import lib.comparison as compare
        """)
        val client = source("app/Client.lymx", """
            package app
            import relay.*
            import lym.core.Nat
            public fun sum(n: Nat): Nat #ensures { result == 2 } = n + 2
            public type Computed(F: Bool -> Type, x: Nat, y: Nat) = F(x == y)
            public type Stated(F: Prop -> Type, x: Nat, y: Nat) = F(x == y)
            public fun compare(): Bool #ensures { result == true } = Nat.Zero == Nat.Zero
            public theorem value(): (Nat.Zero == Nat.Zero) == true by proof { @exact(refl) }
            public theorem identity(n: Nat): n == n by proof { @exact(refl) }
        """)
        val rootOption = arrayOf("--source-root", root.toString(), client)
        for (symbol in listOf("sum", "compare", "value", "identity")) {
            assertContains(maintain(0, "replay", symbol, *rootOption), "axioms=[]")
        }
        source("app/Client.lymx", """
            package app
            import lib.*
            public fun useHidden(n: Nat): Nat = n * n
        """)
        assertContains(run(1, "check", *rootOption), "no applicable declaration for '*'")
    }

    @Test fun resultTypeDoesNotDisambiguateOperatorsWithTheSameOperands() {
        val input = source("Ambiguous.lymx", """
            operator("+", infixl) fun number(x: Nat, y: Nat): Nat = x
            operator("+", infixl) fun flag(x: Nat, y: Nat): Bool = false
            public fun ambiguous(x: Nat, y: Nat): Nat = x + y
        """)
        assertContains(run(1, "check", input), "ambiguous call to '+'")
    }

    @Test fun booleanConditionProvesTheSelectedFactForItsActualOperand() {
        val text = """
            public fun predicate(flag: Bool): Bool #transparent = flag
            private fun accepted(flag: Bool, proof: predicate(flag) == true): Bool #transparent = flag

            public fun choose(flag: Bool): Bool #transparent = if (predicate(flag)) {
                check { predicate(flag) == true } by proof { @assumption() }
                when (flag) {
                    case true => {
                        val yes = check { predicate(flag) == true } by proof { @assumption() }
                        accepted(flag, yes)
                    }
                    case false => {
                        check { predicate(flag) == true } by proof { @assumption() }
                        false
                    }
                }
            } else {
                check { predicate(flag) == false }
                false
            }

            public theorem keepsTrue(): choose(true) == true by proof { @exact(refl) }
            public theorem keepsFalse(): choose(false) == false by proof { @exact(refl) }
        """
        val input = source("Condition.lymx", text)
        assertContains(maintain(0, "replay", "keepsTrue", input), "axioms=[]")
        assertContains(maintain(0, "replay", "keepsFalse", input), "axioms=[]")

        source("Condition.lymx", text.replace("val yes = check { predicate(flag) == true }",
            "val yes = check { predicate(flag) == false }"))
        assertContains(run(1, "check", input), "no local evidence proves the goal")

        source("Condition.lymx", """
            public fun bad(): Bool = if (true) true else {
                check { false == true }
                false
            }
        """)
        assertContains(run(1, "check", input), "check failed: type mismatch")
    }

    @Test fun staticPreconditionsBindActualOperandsAndEarlierEvidence() {
        val text = """
            public fun needs(left: Bool, right: Bool): Bool #transparent
                #requires static { leftOK: left == true }
                #requires static { leftOK == leftOK }
                #requires static { rightOK: right == false }
            = left

            public fun guarded(flag: Bool): Bool #transparent = if (flag) needs(flag, false) else false

            public theorem exactCall(flag: Bool, p: flag == true): (needs(flag, false) using (leftOK = p)) == flag
                by proof { @exact(refl) }

            public fun countdown(n: Nat, flag: Bool): Bool #transparent #requires { ok: flag == true } = when (n) {
                case Nat.Zero => flag
                case Nat.Succ(previous) => countdown(previous, flag)
            }

            public theorem fromRecursion(): countdown(7, true) == true by proof { @exact(refl) }
        """
        val input = source("Requires.lymx", text)
        assertContains(maintain(0, "replay", "exactCall", input), "axioms=[]")
        assertContains(maintain(0, "replay", "fromRecursion", input), "axioms=[]")

        source("Requires.lymx", text.replace("needs(flag, false) using (leftOK = p)", "needs(false, flag) using (leftOK = p)"))
        assertContains(run(1, "check", input), "invalid using proof")
        source("Requires.lymx", text.replace("countdown(previous, flag)", "countdown(previous, false)"))
        assertContains(run(1, "check", input), "missing static evidence for precondition 'ok'")
    }

    @Test fun ordinarySourcesCanCallStaticPreconditionsButCannotSkipDynamicGuards() {
        val input = source("Static.lym", """
            public fun needs(flag: Bool): Bool #total #requires static { flag == true } = flag
            public fun entry(): Bool #total = needs(true)
        """)
        assertContains(run(0, "check", input), "entry")
        val guarded = """
            import lym.logic.bool.boolDecidableEq
            public fun needs(flag: Bool, limit: Bool): Bool #total #requires { flag == limit } = flag
            public fun entry(): Bool #total = needs(true, true)
        """
        source("Static.lym", guarded)
        assertContains(run(0, "check", input), "entry")
        source("Static.lym", guarded.replace("entry(): Bool #total = needs(true, true)",
            "entry(flag: Bool, limit: Bool): Bool #total = needs(flag, limit)"))
        assertContains(run(1, "check", input), "runtime check for precondition")
    }

    @Test fun aReexportedGhostFunctionRetainsItsStaticPreconditionsAndPhase() {
        source("ghosts/Guard.lym", """
            package ghosts
            public ghost fun keep(n: Nat, flag: Bool): Bool #transparent #requires { valid: flag } = when (n) {
                case Nat.Zero => flag
                case Nat.Succ(previous) => keep(previous, flag)
            }
        """)
        source("facade/Exports.lymx", "package facade\npublic import ghosts.keep as inspect")
        val app = source("app/Client.lymx", """
            package app
            import facade.inspect
            public fun checkFlag(flag: Bool): Bool
                #requires static { valid: flag }
                #ensures { result == (inspect(2, flag) using (valid = valid)) }
            = flag
        """)
        assertContains(maintain(0, "replay", "app.checkFlag", "--source-root", root.toString(), app), "axioms=[]")

        source("app/Client.lymx", """
            package app
            import facade.inspect
            public fun checkFlag(flag: Bool): Bool #requires static { valid: flag } = inspect(2, flag)
        """)
        assertContains(run(1, "check", "--source-root", root.toString(), app),
            "compile-time function 'inspect' cannot be used as a runtime value")
    }

    @Test fun anImportedGhostFieldRetainsItsPhaseInProjectionsAndCases() {
        source("mark/Mark.lymx", """
            package mark
            public inductive class Marked(ghost stamp: Nat, value: Bool): Type
            public ghost fun evidenceNumber(): Nat #transparent = 7
        """)
        val imports = """
            package client
            import mark.Marked
            import mark.Marked.stamp
            import mark.evidenceNumber
        """.trimIndent()
        val sourcePath = "client/Main.lymx"
        val input = source(sourcePath, imports + "\n" + """
            public fun keep(flag: Bool): Bool #ensures { result == flag } =
                when (Marked(evidenceNumber(), flag)) { case Marked(ticket, data) => data }
            public theorem readStamp(flag: Bool): Marked(7, flag).stamp == 7 by proof { @exact(refl) }
        """.trimIndent())
        val roots = arrayOf("--source-root", root.toString(), input)
        assertContains(maintain(0, "replay", "client.keep", *roots), "axioms=[]")
        assertContains(maintain(0, "replay", "client.readStamp", *roots), "axioms=[]")

        source(sourcePath, imports + "\npublic fun expose(flag: Bool): Nat = Marked(7, flag).stamp")
        assertContains(run(1, "check", *roots), "ghost field 'mark.Marked.stamp' cannot be used as a runtime value")
        source(sourcePath, imports + "\n" + """
            public fun expose(flag: Bool): Nat = when (Marked(7, flag)) { case Marked(ticket, data) => ticket }
        """.trimIndent())
        assertContains(run(1, "check", *roots), "ghost binding 'ticket' cannot be used as a runtime value")
    }

    @Test fun aGhostValueCannotEnterADictionaryCallOrAnExecutableCapture() {
        val text = """
            package phases
            import lym.core.Nat

            public interface Reader<A: Type> {
                fun read(value: A): A #total
            }

            public fun viaDictionary<A: Type>(reader: Reader<A>, value: A): A #total {
                ghost val saved = value
                check { saved == value } by proof { @exact(refl) }
                return reader.read(value)
            }

            public fun viaClosure(value: Nat): (Nat -> Nat) #total {
                ghost val saved = value
                check { saved == value } by proof { @exact(refl) }
                return { ignored: Nat -> value }
            }
        """
        val file = source("phases/Boundary.lym", text)
        run(0, "check", file)
        for ((ordinary, leaked) in listOf(
            "reader.read(value)" to "reader.read(saved)",
            "ignored: Nat -> value" to "ignored: Nat -> saved",
        )) {
            source("phases/Boundary.lym", text.replace(ordinary, leaked))
            assertContains(run(1, "check", file), "ghost binding 'saved' cannot be used as a runtime value")
        }
    }

    @Test fun checksInterfaceParentAndDependentFields() {
        val text = """
            package records

            public interface Operation<A: Type> {
                fun keep(value: A): A
                theorem fixed(value: A): keep(value) == value
            }

            public fun keepWith<A: Type>(value: A, context op: Operation<A>): A #transparent = op.keep(value)

            public interface WithDefault<A: Type>: Operation<A> as parent {
                context val defaultValue: A
                theorem defaultFixed(): keepWith(defaultValue) == defaultValue
            }

            private object KeepNat: Operation<Nat> {
                fun keep(value: Nat): Nat = value
                theorem fixed(value: Nat): keep(value) == value by proof { @exact(refl) }
            }

            public object DefaultNat: WithDefault<Nat> {
                context val parent: Operation<Nat> = KeepNat
                context val defaultValue: Nat = 1
                theorem defaultFixed(): keepWith(defaultValue) == defaultValue by proof {
                    @exact(parent.fixed(defaultValue))
                }
            }

            public theorem projected<A: Type>(box: WithDefault<A>):
                box.parent.keep(box.defaultValue) == box.defaultValue by proof { @exact(box.defaultFixed) }
        """
        val sourcePath = "records/Defaults.lymx"
        val file = source(sourcePath, text)
        run(0, "check", file)
        assertContains(maintain(0, "replay", "records.projected", file), "axioms=[]")

        source(sourcePath, text.replace("WithDefault<A: Type>: Operation<A>", "WithDefault<A: Type>: Nat"))
        assertContains(run(1, "check", file), "interface parent must be an instance of a checked record")

        source(sourcePath, text.replace("context val defaultValue: A", "context val defaultValue: A = 0"))
        assertContains(run(1, "check", file), "interface context fields require a type without a default value")
    }

    @Test fun defaultDecisionExportsFollowTheAuthorizingTypeAndCheckArgumentOrder() {
        val text = """
            package tokens
            import lym.logic.*

            public inductive class Token: Type { case only: Token }

            @decisionFor(Eq)
            public fun decision(left: Token, right: Token): Decidable<left == right> = when (left) {
                case Token.only => when (right) {
                    case Token.only => Decidable.isTrue<Token.only == Token.only>(Eq.refl<Token>(Token.only))
                }
            }

            @decisionFor(Eq)
            private fun localDecision(left: Token, right: Token): Decidable<left == right> = decision(left, right)
        """
        val input = source("tokens/Tokens.lymx", text)
        val installed = ModuleChecker(ModuleSources(listOf(Path.of(input)), listOf(root))).check("tokens").module
        val visibleThroughType = installed.defaultDecisions(setOf(LName("tokens.Token")))
        assertEquals(listOf(LName("tokens.decision")), visibleThroughType.map { it.program })
        assertEquals(LName("lym.core.Eq"), visibleThroughType.single().proposition)
        assertEquals(emptyList(), installed.defaultDecisions(setOf(LName("tokens.decision"))))
        assertEquals(emptyList(), installed.defaultDecisions(setOf(LName("lym.core.Eq"))))

        source("tokens/Tokens.lymx", text.replace("Decidable<left == right>", "Decidable<right == left>"))
        assertContains(run(1, "check", "--source-root", root.toString(), input),
            "for its parameters in order")
    }

    @Test fun importingAPropositionDoesNotAuthorizeADefaultDecisionDeclaration() {
        source("policy/Ready.lymx", """
            package policy
            public inductive class Ready: Prop { case ok: Ready }
        """)
        val input = source("adapter/Decision.lymx", """
            package adapter
            import policy.Ready
            import lym.logic.*

            @decisionFor(Ready)
            public fun decideReady(): Decidable<Ready> = Decidable.isTrue<Ready>(Ready.ok)
        """)
        assertContains(run(1, "check", "--source-root", root.toString(), input),
            "requires authority from the package defining 'policy.Ready'")
    }

    @Test fun checkAndReplayThePostconditionOfAnOrdinaryTotalFunction() {
        val input = source("Identity.lym", """
            package example
            public fun identity<A: Type>(x: A): A #total
                #ensures { result == x } by proof { @exact(refl) }
                = x
        """)
        val checked = run(0, "check", input)
        assertContains(checked, "exports=[identity]; axioms=[]")
        assertContains(maintain(0, "replay", "example.identity", input), "replayed example.identity")
        source("Identity.lym", """
            package example
            public fun identity<A: Type>(x: A, y: A): A #total
                #ensures { result == y } by proof { @exact(refl) }
                = x
        """)
        val rejected = run(1, "check", input)
        assertContains(rejected, "Identity.lym:3:")
        assertContains(rejected, "type mismatch")
    }

    @Test fun checkCallsWithInferredTypeArgumentsAndLiteralPostconditions() {
        val input = source("Wrappers.lym", """
            package example
            import lym.core.*
            public fun identity<A: Type>(x: A): A #total #ensures { result == x } = x
            public fun seven(): Nat #total #ensures { result == 7 } = identity(7)
            public fun off(): Bool #total #ensures { result == false } = identity(false)
        """)
        val checked = run(0, "check", input)
        assertContains(checked, "exports=[identity, off, seven]; axioms=[]")
        assertContains(maintain(0, "replay", "example.seven", input), "replayed example.seven")
        assertContains(maintain(0, "replay", "example.off", input), "replayed example.off")

        source("Wrappers.lym", """
            package example
            import lym.core.*
            public fun identity<A: Type>(x: A): A #total #ensures { result == x } = x
            public fun seven(): Nat #total #ensures { result == 8 } = identity(7)
        """)
        val rejected = run(1, "check", input)
        assertContains(rejected, "Wrappers.lym:4:")
        assertContains(rejected, "type mismatch")
    }

    @Test fun anApplicationRequestSelectsAnExportedOrdinaryProgram() {
        val input = Path.of(source("Entry.lym", """
            package example
            import lym.core.*
            import lym.math.nat.order.Lt
            public theorem law(): true == true by proof { @exact(refl) }
            private fun secret(i: Size, evidence: Lt<i.toNat, 2>): Bool #total = true
            public fun main(): Bool #total = secret(1, True.intro)
        """))
        assertEquals(input.functionName("example.main"), checkApplication(listOf(input), emptyList(), "example.main").sir.name)
        assertContains(assertFailsWith<LogicInputError> {
            checkApplication(listOf(input), emptyList(), "law")
        }.message.orEmpty(), "not an executable program")
        assertContains(assertFailsWith<LogicInputError> {
            checkApplication(listOf(input), emptyList(), "secret")
        }.message.orEmpty(), "unknown exported declaration")
        val bad = source("Entry.lym", Files.readString(input).replace("secret(1,", "secret(2,"))
        assertContains(run(1, "check", bad), "type mismatch")
    }

    @Test fun immutableBlocksCheckAndReplayWithLexicalTypesAndShadowing() {
        val path = "Blocks.lymx"
        val body = """
            package example
            import lym.core.*
            private fun upper<n: Size>(): Size #transparent = n
            public fun select(n: Nat, other: Nat): Nat #ensures { result == n } {
                val held = Size(n)
                val witness: True = True.intro
                return {
                    val n = upper<held>()
                    n.toNat
                }
            }
        """.trimIndent()
        val input = source(path, body)
        assertContains(maintain(0, "replay", "example.select", input), "replayed example.select")
        source(path, body.replace("Size(n)", "Size(other)"))
        assertContains(run(1, "check", input), "type mismatch")
        source(path, body.replace("Size(n)", "{ return n }"))
        assertContains(run(1, "check", input), "return only in a function's tail position")
    }

    @Test fun aClientCanComputeWithAPublishedRecordField() {
        source("bounds/At.lymx", """
            package bounds
            import lym.core.*
            public inductive class At<n: Size>(value: Size, witness: value == n): Type
        """)
        val client = source("client/Main.lymx", """
            package client
            import lym.core.*
            import bounds.*
            public fun selected(): Nat #ensures { result == 1 } = At<1>(1, Eq.refl<Size>(1)).value.toNat
        """)
        assertContains(maintain(0, "replay", "client.selected", "--source-root", root.toString(), client), "replayed client.selected")
    }

    @Test fun thePreludeIndexChecksTheActualStrictBound() {
        val imports = "import lym.core.*\nimport lym.collections.array.Index"
        val path = "Index.lymx"
        val input = source(path, imports + "\n" + """
            public fun first(): Size #ensures { result == 0 } = Index<2>(0, True.intro).value
            public fun second(): Size #ensures { result == 1 } = Index<2>(1, True.intro).value
        """.trimIndent())
        assertContains(maintain(0, "replay", "first", input), "replayed first")
        assertContains(maintain(0, "replay", "second", input), "replayed second")
        source(path, "$imports\npublic fun outside(): Size #ensures { result == 2 } = Index<2>(2, True.intro).value")
        assertContains(run(1, "check", input), "type mismatch")
    }

    @Test fun aLogicalIndexUsePointsToTheMissingSourceAtEntryPreparation() {
        val declaration = "public fun upperBound<n: Size>(i: Index<n>): Size #transparent = n"
        val input = source("Bound.lymx", """
            import lym.core.*
            import lym.collections.array.Index
            $declaration
            public theorem sizeInLogic(): upperBound(Index<2>(0, True.intro)) == 2 by proof { @exact(refl) }
            public fun computed(n: Size): Size = upperBound(Index<Size(Nat.Succ(n.toNat))>(0, True.intro))
        """)
        assertContains(maintain(0, "replay", "sizeInLogic", input), "replayed sizeInLogic")
        val program = checkApplication(listOf(Path.of(input)), emptyList(), "upperBound")
        val message = assertFailsWith<CoreKernelException> { program.prepare() }.message.orEmpty()
        assertContains(message, "Bound.lymx:3:${declaration.lastIndex + 1}")
        assertContains(message, "type index 'n' has no runtime value source")
        val computed = checkApplication(listOf(Path.of(input)), emptyList(), "computed")
        assertEquals(message, assertFailsWith<CoreKernelException> { computed.prepare() }.message)
    }

    @Test fun anOrdinaryArgumentSuppliesExactlyItsComputedIndex() {
        val input = source("ComputedIndex.lymx", """
            import lym.core.*
            private fun pick<n: Nat>(actual: Nat): Nat #transparent = n
            public fun correct(x: Nat): Nat = pick<Nat.Succ(x)>(Nat.Succ(x))
            public fun different(x: Nat): Nat = pick<Nat.Succ(x)>(x)
        """)
        val compilation = CompilationSession().use { it.check(listOf(Path.of(input))) }
        compilation.program("correct").prepare()

        val missing = assertFailsWith<CoreKernelException> { compilation.program("different").prepare() }
        assertContains(missing.message.orEmpty(), "type index 'n' has no runtime value source")
    }

    @Test fun anOpenSpecificationSuppliesTheLayoutOfALocalCall() {
        val input = source("Model.lymx", """
            import lym.core.*
            import lym.collections.NatRange
            import lym.program.iteration.*

            private fun applyModel<spec: TraversalSpec.{0, 0}<Nat>>(model: Nat -> spec.state, current: Nat): spec.state =
                model(current)

            public fun observe(range: NatRange): Nat =
                applyModel<rangeTraversalSpec(range)>({ current: Nat -> Nat.Succ(current) }, range.start)
        """)
        val compilation = CompilationSession().use { it.check(listOf(Path.of(input))) }
        compilation.program("observe").prepare().function
    }

    @Test fun propositionConditionsUseExactlyTheVisibleLexicalDecision() {
        val imports = "import lym.core.*\nimport lym.logic.Decidable"
        val guard = "Eq<Bool>(left, right)"
        val decision = "Decidable<$guard>"
        val nested = source("Remapped.lymx", "$imports\n" + """
            public fun nested(left: Bool, right: Bool, context choice: $decision): Nat =
                if (left) { if ($guard) 9 else 4 } else 0
        """.trimIndent())
        assertContains(run(0, "check", nested), "nested")

        val ordinary = source("Ordinary.lymx", """
            import lym.logic.Decidable
            public inductive class Ready: Prop { case ok: Ready }
            public fun bad(choice: Decidable<Ready>): Nat = if (Ready) 9 else 4
        """)
        assertContains(run(1, "check", ordinary), "missing executable Decidable for proposition condition")

        val ambiguous = source("Ambiguous.lymx", "$imports\n" +
            "public fun bad(left: Bool, right: Bool, context first: $decision, context second: $decision): Nat = if ($guard) 9 else 4")
        assertContains(run(1, "check", ambiguous), "ambiguous lexical Decidable for proposition condition")
    }

    @Test fun fixedDecisionArgumentsDoNotCreateFalseDeclarationDependencies() {
        val source = source("FixedDecisions.lymx", """
            import lym.core.*
            import lym.logic.Decidable
            public fun Held(A: Type): Prop #transparent = True

            @decisionFor(Held)
            private fun forNat(): Decidable<Held(Nat)> =
                if (Held(Size)) Decidable.isTrue<Held(Nat)>(True.intro) else Decidable.isTrue<Held(Nat)>(True.intro)

            @decisionFor(Held)
            private fun forBool(): Decidable<Held(Bool)> =
                if (Held(Size)) Decidable.isTrue<Held(Bool)>(True.intro) else Decidable.isTrue<Held(Bool)>(True.intro)

            @decisionFor(Held)
            private fun forSize(): Decidable<Held(Size)> = Decidable.isTrue<Held(Size)>(True.intro)

            public fun entry(): Nat = if (Held(Bool)) 1 else 0
        """)
        assertContains(run(0, "check", source), "entry")
    }

    @Test fun dependentIdentityAndInductiveEliminator() {
        val input = source("Data.lymx", """
            public inductive class Count: Type {
                case empty: Count
                case step(pred: Count): Count
            }
            public ghost fun identity<A: Type>(x: A): A = x
            theorem preserved(x: Count): identity<Count>(x) == x by proof { @exact(refl) }
            public ghost fun tag(x: Count): Count #transparent =
                Count.rec.{1}({ unused: Count -> Count }, Count.step(Count.empty),
                    { (p: Count, acc: Count) -> Count.empty }, x)
            theorem emptyTag(): tag(Count.empty) == Count.step(Count.empty) by proof { @exact(refl) }
            theorem stepTag(): tag(Count.step(Count.empty)) == Count.empty by proof { @exact(refl) }
        """)
        assertContains(run(0, "lookup", "Count.rec", input), "Count.rec")
        assertContains(maintain(0, "replay", "preserved", input), "preserved")
        assertContains(maintain(0, "replay", "stepTag", input), "stepTag")
        source("Data.lymx", """
            public inductive class Bad: Type {
                case intro(f: Bad -> Bad): Bad
            }
        """)
        assertContains(run(1, "check", input), "occurs in a negative position: function domain")
    }

    @Test fun onlyExplicitTrustedDataAssumptionsAreInstalled() {
        val body = "package demo\npublic axiom pick<A: Type>(a: A): A"
        val input = source("Trusted.lymx", "trusted $body")
        assertContains(run(0, "check", input), "axioms=[demo.pick]")
        source("Trusted.lymx", body)
        assertContains(run(1, "check", input), "trusted")
    }

    @Test fun useReexportedAliasAndRespectVisibility() {
        source("base/Facts.lymx", """
            package base
            public theorem law<A: Type>(x: A): x == x by proof { @exact(refl) }
            private theorem secret<A: Type>(x: A): x == x by proof { @exact(refl) }
        """)
        source("api/Exports.lymx", "package api\npublic import base.law as renamed")
        val client = source("client/Main.lymx", """
            package client
            import api.renamed as proofOf
            theorem actual<A: Type>(x: A): x == x by proof { @exact(proofOf<A>(x)) }
        """)
        assertContains(maintain(0, "replay", "client.actual", "--source-root", root.toString(), client), "client.actual")
        assertContains(run(0, "check", "--reads", "--source-root", root.toString(), client), "proofOf -> [base.law]")
        source("api/Exports.lymx", "package api\nimport base.law as renamed")
        assertContains(run(1, "check", "--source-root", root.toString(), client), "not exported")
        source("client/Main.lymx", "package client\nimport base.secret")
        assertContains(run(1, "check", "--source-root", root.toString(), client), "not exported")
    }

    @Test fun readsIncludeTheEquationsUsedByTheClientsConversion() {
        fun provider(helperBody: String) = """
            package api
            public fun helper(n: Nat): Nat #total #transparent = $helperBody
            public fun keep(n: Nat): Nat #total #transparent = helper(n)
            public fun unused(n: Nat): Nat #total #transparent = n
        """
        val declared = Path.of(source("api/Definitions.lymx", provider("n"))).functionNames()
        source("client/Main.lymx", """
            package client
            import api.keep as preserved
            public theorem actual(n: Nat): preserved(n) == n by proof { @exact(refl) }
        """)
        source("lym.project", """
            source "."
            check "client"
        """)
        source("excluded/Broken.lymx", "not valid Lym")
        val arguments = arrayOf("--project", root.resolve("client").toString())
        val reads = run(0, "check", "--reads", *arguments)
        assertContains(reads, "preserved -> [${declared("api.keep")}]")
        val equations = reads.lineSequence().single { it.contains("client.actual unfolds ") }
        assertContains(equations, declared("api.keep").value)
        assertContains(equations, declared("api.helper").value)
        assertFalse(equations.contains("api.unused"), equations)
        val json = run(0, "check", "--reads", "--json", *arguments)
        assertContains(json, "\"dependencyReads\":[")
        assertContains(json, "client.actual unfolds ")

        source("api/Definitions.lymx", provider("0"))
        assertContains(run(1, "check", "--reads", *arguments), "Main.lymx:3:")
    }

    @Test fun mutuallyDependentFilesHaveAnAcyclicDeclarationOrder() {
        val a = source("pkg/A.lymx", """
            package pkg
            public theorem result<A: Type>(x: A): x == x by proof { @exact(b<A>(x)) }
            private ghost fun localId<A: Type>(x: A): A = x
            public theorem c<A: Type>(x: A): x == x by proof { @exact(refl) }
            private theorem inside<A: Type>(x: A): localId<A>(x) == x by proof { @exact(refl) }
        """)
        source("pkg/B.lymx", """
            package pkg
            public theorem b<A: Type>(x: A): x == x by proof { @exact(c<A>(x)) }
        """)
        assertContains(maintain(0, "replay", "pkg.result", "--source-root", root.toString(), a), "axioms=[]")
    }

    @Test fun queriesUseTheRequestedSourceModuleAcrossPackages() {
        val api = source("lib/api/Api.lymx", """
            package lib.api
            import lib.impl.result as implementation
            public theorem result<A: Type>(x: A): x == x by proof { @exact(implementation<A>(x)) }
            public theorem base<A: Type>(x: A): x == x by proof { @exact(refl) }
        """)
        val impl = source("lib/impl/Implementation.lymx", """
            package lib.impl
            import lib.api.base
            public theorem result<A: Type>(x: A): x == x by proof { @exact(base<A>(x)) }
        """)
        val module = arrayOf("--module", "boxlib", "--source-root", root.toString(), api, impl)
        assertContains(run(0, "lookup", "lib.api.result", *module), "lib.api.result :")
        assertContains(maintain(0, "replay", "lib.api.result", *module), "replayed lib.api.result")
        assertContains(run(0, "check", "--reads", *module), "implementation -> [lib.impl.result]")
        val goal = run(0, "goal", "3", "57", *module)
        assertContains(goal, "proof goal at ${Path.of(api).toRealPath()}:3:")
        assertContains(goal, "⊢")
        assertContains(run(2, "goal", "3", "57", api, impl), "lymc goal")
    }
}
