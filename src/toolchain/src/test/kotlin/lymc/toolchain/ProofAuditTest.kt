package lymc.toolchain

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.nio.ByteBuffer
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import lymc.artifact.ArtifactIdentity
import lymc.cli.check.runLogic
import lymc.cli.check.runMaintenance
import lymc.core.CoreInterfaceEntry
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedInductive
import lymc.core.UncheckedInductiveBlock
import lymc.core.bound
import lymc.core.type
import lymc.elab.DeclarationCandidate
import lymc.elab.LogicDiagnostic
import lymc.installation.EffectProofs
import lymc.installation.EvidenceDeclaration
import lymc.sir.EffectMeasure
import lymc.sir.NominalClassRecipe
import lymc.sir.SirEffectFunction
import lymc.testing.testResource
import org.junit.jupiter.api.io.TempDir

private val multisetPublication = FixedArtifact()
private val cardOfListProof = FixedArtifact()

class ProofAuditTest {
    @TempDir lateinit var root: Path

    private fun source(relative: String, from: Path = testResource("fixtures/proofs/formalization/$relative")): Path {
        val destination = root.resolve(relative)
        Files.createDirectories(destination.parent)
        return Files.copy(from, destination)
    }

    private fun maintain(args: List<String>, expected: Int = 0): String {
        val buffer = ByteArrayOutputStream()
        PrintStream(buffer).use { output ->
            val status = runMaintenance(args, output, output)
            assertEquals(expected, status, "$args\n$buffer")
        }
        return buffer.toString()
    }

    private data class Proof(val target: String, val file: Path, val digest: String)

    private fun export(target: String, inputs: List<String>, file: String = target): Proof {
        val output = root.resolve("$file.lymproof")
        val receipt = maintain(listOf("export-proof", target, "--output", output.toString()) + inputs)
        val digest = ArtifactIdentity.file(output).hex
        assertContains(receipt, "sha256=$digest")
        return Proof(target, output, digest)
    }

    private fun publish(module: String, sources: List<Path>, output: Path): String =
        CompilationSession().use { session ->
            session.publishInterface(sources, listOf(root.resolve("provider")), output, module).sha256
        }

    private fun providerInputs(module: String, sources: List<Path>) =
        listOf("--module", module, "--source-root", root.resolve("provider").toString()) + sources.map { it.toString() }

    private fun clientInputs(source: Path, library: Path, digest: String) =
        listOf("--source-root", root.resolve("client").toString(), "--library", library.toString(), digest, source.toString())

    private fun verify(proof: Proof, vararg extra: Proof, complete: Boolean = false, expected: Int = 0): String {
        val args = mutableListOf("verify-proof", proof.target, proof.file.toString(), proof.digest)
        for (item in extra) args.addAll(listOf("--with-proof", item.file.toString(), item.digest))
        if (complete) args.add("--complete")
        if (extra.isEmpty() || !complete || expected != 0) return maintain(args, expected)
        val report = ByteArrayOutputStream()
        val timings = ByteArrayOutputStream()
        val status = runMaintenance(args + "--timings", PrintStream(report), PrintStream(timings))
        assertEquals(0, status, timings.toString())
        assertFalse("timing " in report.toString())
        val lines = timings.toString().lines()
        for (stage in listOf("proof-read", "proof-interfaces", "source-check", "proof-supplements", "proof-evidence")) {
            assertEquals(1, lines.count { it == "timing $stage started" }, stage)
            assertEquals(1, lines.count { it.startsWith("timing $stage finished ") }, stage)
        }
        return report.toString()
    }

    private fun assertReport(report: String, opaque: String, vararg verified: String) {
        val names = report.lineSequence().single { it.startsWith("verified=[") }
            .removePrefix("verified=[").removeSuffix("]").split(',').map { it.trim() }
        for (name in verified) assertContains(names, name)
        if (opaque.isNotEmpty()) assertFalse(opaque in names, report)
        assertContains(report, "opaque=[$opaque]")
        assertContains(report, "axioms=[]")
        assertContains(report, "reportedAxioms=[]")
    }

    // Give malformed evidence a correct container digest: it must fail at the proof boundary.
    private fun tamper(proof: Proof, change: (ProofAttachment) -> ProofAttachment): Proof {
        val altered = change(ProofAttachment.read(ProofInput(proof.file, proof.digest))).encode()
        val path = Files.write(root.resolve("altered.lymproof"), altered)
        return Proof(proof.target, path, ArtifactIdentity.content(altered).hex)
    }

    private fun checkDependency(client: Proof, provider: Proof) {
        assertReport(verify(client), provider.target, client.target)
        assertContains(verify(client, complete = true, expected = 1), provider.target)
        assertReport(verify(client, provider, complete = true), "", client.target, provider.target)
    }

    @Test fun workerEvidenceLinksSeparateReleasesOnlyWithTheirExplicitImplementations() {
        checkSeparateReleases("linked")
    }

    @Test fun workerEvidenceRebuildsPrivateTypesOnlyForTheOwningDeployment() {
        checkSeparateReleases("private-types")
    }

    private fun checkSeparateReleases(origin: String) {
        val fixtures = testResource("fixtures/proofs/worker-evidence")
        val libraries = mutableListOf<String>()
        val selected = mutableMapOf<String, WorkerAttachment>()
        fun command(args: List<String>, expected: Int = 0): String {
            val buffer = ByteArrayOutputStream()
            PrintStream(buffer).use { output ->
                val status = runLogic(args, output, output)
                assertEquals(expected, status, "$args\n$buffer")
            }
            return buffer.toString()
        }
        fun deploy(symbol: String, path: String, workers: List<String>): List<String> {
            val module = symbol.substringBefore('.')
            val input = source("provider/${path.substringAfter('/')}", fixtures.resolve(path))
            if (module == "origin" && origin == "linked") {
                Files.writeString(input, Files.readString(input)
                    .replace("Nat.Succ(n)", "up(n)")
                    .replace("public fun advance", """
                        private fun shift(n: Nat): Nat #total = Nat.Succ(n)
                        private fun up(n: Nat): Nat #nothrow = shift(n)
                        public fun advance
                    """.trimIndent()))
            }
            if (module == "middle" && origin == "private-types") {
                // Two entries use the same private family in the same file. The
                // second check must neither redeclare it nor re-export the first.
                Files.writeString(input, Files.readString(input) + """

                    public fun once(n: Nat): Nat #nothrow = advance(n)
                    public ghost fun other(n: Nat): LinkedComputation<Unit, Nothing, Nat> #transparent = once(n)
                """.trimIndent())
            }
            if (module == "outer") {
                Files.writeString(input, Files.readString(input) + """

                    public theorem issued(n: Nat): entry(n) == entry(n) by proof { @exact(refl) }
                """.trimIndent())
            }
            val source = providerInputs(module, listOf(input)) + libraries
            val library = root.resolve("$module.lymlib")
            val file = root.resolve("$symbol.lymworker")
            val publish = listOf("publish", "--output", library.toString()) + source
            command(publish + workers)
            val pin = ArtifactIdentity.file(library).hex
            val surface = assertNotNull(PublishedLogicLibrary.read(LogicLibraryInput(library, pin))
                .contents.modules.getValue(module).surface)
            assertTrue(surface.core.none { it is CoreInterfaceEntry.Inductives })
            assertTrue(surface.core.filterIsInstance<CoreInterfaceEntry.Definition>()
                .none { it.declaration.name.value.endsWith(".Payload") })
            assertEquals(if (origin == "private-types" && module == "middle") 2 else 1,
                surface.core.filterIsInstance<CoreInterfaceEntry.Signature>().count { it.name.value.endsWith(".\$linkedEntry") })
            maintain(listOf("export-worker", symbol, "--output", file.toString(), "--publication", pin) + source + workers)
            selected[symbol] = WorkerAttachment.read(ProofInput(file, ArtifactIdentity.file(file).hex))
            if (module == "middle" && origin == "private-types") {
                val second = root.resolve("once.lymworker")
                maintain(listOf("export-worker", "middle.once", "--output", second.toString(), "--publication", pin) +
                    source + workers)
                assertEquals(1, WorkerAttachment.read(ProofInput(second, ArtifactIdentity.file(second).hex)).steps.size)
            }
            if (module == "outer") export("outer.issued", source + workers)
            if (workers.isNotEmpty()) {
                command(listOf("check") + source + workers)
                // Successful linking must not make a subsequent interface-only check succeed.
                val absent = command(listOf("check") + source, 1)
                val missing = selected.getValue(if (module == "middle") "origin.advance" else "middle.twice")
                assertContains(absent, "missing implementation of '${missing.target}' from publication ${missing.publication.hex}")
                val altered = Files.write(root.resolve("wrong.lymworker"),
                    missing.copy(publication = ArtifactIdentity.file(library)).encode())
                val wrong = listOf("--with-worker", altered.toString(), ArtifactIdentity.file(altered).hex)
                assertContains(command(publish + wrong + workers.drop(3), 1), "wrong worker publication for '${missing.target}'")
                assertContains(command(publish + workers.dropLast(1) + "0".repeat(64), 1), "worker SHA-256 mismatch")
                assertContains(command(publish + workers + workers, 1), "duplicate worker")
                val first = Path.of(workers[1])
                command(listOf("publish", "--output", first.toString()) + source + workers, 1)
                assertEquals(workers[2], ArtifactIdentity.file(first).hex)
                assertEquals(pin, ArtifactIdentity.file(library).hex)
            }
            Files.delete(input)
            libraries.addAll(listOf("--library", library.toString(), pin))
            return listOf("--with-worker", file.toString(), ArtifactIdentity.file(file).hex)
        }
        val advance = deploy("origin.advance", "$origin/origin/Advance.lym", emptyList())
        val twice = deploy("middle.twice", "deployment/middle/Repeat.lym", advance)
        val caller = deploy("outer.caller", "deployment/outer/Direct.lym", twice + advance)
        val implementation = selected.getValue("origin.advance")
        if (origin == "linked") assertEquals(3, implementation.steps.size)
        else {
            val families = implementation.steps.mapNotNull { it.candidate as? DeclarationCandidate.Inductive }
            assertEquals(listOf("Box", "Path"), families.map { it.replayName.value.substringAfterLast('.') })
            assertTrue(families.none { it.exported })
            val aliases = implementation.steps.mapNotNull { it.candidate as? DeclarationCandidate.Definition }
            assertEquals(listOf("Payload"), aliases.map { it.replayName.value.substringAfterLast('.') })
            assertTrue(aliases.single().typeAlias && !aliases.single().exported)
        }
        assertEquals(1, selected.getValue("middle.twice").steps.size)
        assertEquals(1, selected.getValue("outer.caller").steps.size)
        val client = source("client/used/Prepared.lymx", fixtures.resolve("linked/used/Prepared.lymx"))
        val source = listOf("--source-root", root.resolve("client").toString(), client.toString()) + libraries
        val proof = export("used.prepared", source)
        val leaf = selected.getValue("origin.advance").target
        val intermediate = selected.getValue("middle.twice").target
        assertContains(command(listOf("check") + source + advance, 1), "unrelated worker for '$leaf'")
        Files.delete(client)
        libraries.chunked(3).forEach { Files.delete(Path.of(it[1])) }
        val verify = listOf("verify-proof", proof.target, proof.file.toString(), proof.digest, "--complete")
        val report = maintain(verify + caller + twice + advance)
        assertEquals(report, maintain(verify + advance + caller + twice))
        assertReport(report, "", proof.target)
        for (worker in selected.values) assertContains(report, "verifiedWorker ${worker.target} publication=${worker.publication.hex}")
        assertContains(maintain(verify + caller + advance, 1), "missing implementation of '$intermediate'")
        assertContains(maintain(verify + caller + twice, 1), "missing implementation of '$leaf'")
        if (origin == "private-types") {
            for (missing in listOf("Box", "Payload")) {
                val retained = implementation.steps.filterNot { it.candidate.replayName.value.endsWith(".$missing") }
                val changed = implementation.copy(steps = retained.mapIndexed { index, step -> step.copy(declaration = index) })
                val file = Files.write(root.resolve("missing-type.lymworker"), changed.encode())
                val incomplete = listOf("--with-worker", file.toString(), ArtifactIdentity.file(file).hex)
                assertContains(maintain(verify + caller + twice + incomplete, 1), missing)
            }
        }
        val issued = root.resolve("outer.issued.lymproof")
        val own = listOf("verify-proof", "outer.issued", issued.toString(), ArtifactIdentity.file(issued).hex, "--complete")
        assertReport(maintain(own + caller + twice + advance), "", "outer.issued")
    }

    @Test fun workerEvidenceRebuildsDirectCallsAcrossPublishedModulesInOneCodeTable() {
        val fixtures = testResource("fixtures/proofs/worker-evidence")
        val origin = source("provider/origin/Advance.lym", fixtures.resolve("linked/origin/Advance.lym"))
        val middle = source("provider/middle/Repeat.lym", fixtures.resolve("deployment/middle/Repeat.lym"))
        val outer = source("provider/outer/Direct.lym", fixtures.resolve("deployment/outer/Direct.lym"))
        val sources = listOf(outer, middle, origin)
        val inputs = listOf("--source-root", root.resolve("provider").toString()) + sources.map(Path::toString)
        fun publish(name: String): Pair<Path, String> {
            val file = root.resolve("$name.lymlib")
            val pin = CompilationSession().use { it.publish(sources, listOf(root.resolve("provider")), file) }
            return file to pin
        }
        fun issue(name: String, pin: String): WorkerAttachment {
            val file = root.resolve("$name.lymworker")
            maintain(listOf("export-worker", name, "--output", file.toString(), "--publication", pin) + inputs)
            return WorkerAttachment.read(ProofInput(file, ArtifactIdentity.file(file).hex))
        }
        val (library, pin) = publish("together")
        val advance = issue("origin.advance", pin)
        val twice = issue("middle.twice", pin)
        val caller = issue("outer.caller", pin)
        for (worker in listOf(advance, twice, caller)) {
            assertEquals(worker.target, worker.steps.single().candidate.replayName)
        }

        // All signatures are unchanged. Re-pin an otherwise well-formed submission from another publication.
        val original = Files.readString(origin)
        Files.writeString(origin, original.replace("Nat.Succ(n)", "n"))
        val (replacement, newPin) = publish("other")
        assertNotEquals(pin, newPin)
        val another = issue("origin.advance", newPin)
        val client = source("client/used/Prepared.lymx", fixtures.resolve("linked/used/Prepared.lymx"))
        val proof = export("used.prepared", clientInputs(client, library, pin))
        (sources + listOf(replacement, client, library)).forEach(Files::delete)
        fun check(vararg workers: WorkerAttachment, expected: Int = 0): String {
            val args = mutableListOf("verify-proof", proof.target, proof.file.toString(), proof.digest, "--complete")
            workers.forEachIndexed { index, worker ->
                val path = Files.write(root.resolve("item$index.lymworker"), worker.encode())
                args.addAll(listOf("--with-worker", path.toString(), ArtifactIdentity.file(path).hex))
            }
            return maintain(args, expected)
        }
        val report = check(caller, advance, twice)
        assertEquals(report, check(twice, advance, caller))
        assertReport(report, "", proof.target)
        for (worker in listOf(advance, twice, caller)) {
            assertContains(report, "verifiedWorker ${worker.target} publication=$pin")
        }
        val prefix = "dependency used.prepared -> outer.entry -> ${caller.target}.\$linkedEntry -> ${caller.target}"
        assertContains(report, "$prefix -> ${twice.target}.\$linkedEntry")
        assertContains(report, "$prefix -> ${advance.target}.\$linkedEntry")
        assertEquals(3, report.lines().count { it.startsWith("dependency ") })
        assertContains(check(caller, advance, expected = 1), "missing implementation of '${twice.target}'")
        assertContains(check(caller, twice, expected = 1), "missing implementation of '${advance.target}'")
        assertContains(check(caller, twice, another, expected = 1), "wrong worker publication")
        assertContains(check(caller, twice, another.copy(publication = advance.publication), expected = 1),
            "worker implementation differs from the publication")
        assertContains(check(caller, advance, twice, advance, expected = 1), "duplicate worker")
    }

    @Test fun workerEvidenceBindsTheActualEntryItsAccessLawAndThePinnedPublication() {
        fun fixture(relative: String) = source(relative, testResource("examples/program-contracts/user-proofs/$relative"))
        val meter = fixture("provider/act/Meter.lym")
        val sources = listOf(meter, fixture("provider/act/Entries.lymx"))
        val inputs = providerInputs("act", sources)
        val library = root.resolve("act.lymlib")
        val publication = publish("act", sources, library)
        fun worker(name: String, file: String, pin: String): ProofInput {
            val path = root.resolve("$file.lymworker")
            val command = listOf("export-worker", name, "--output", path.toString(), "--publication", pin)
            val receipt = maintain(command + inputs)
            val hash = ArtifactIdentity.file(path).hex
            assertContains(receipt, "sha256=$hash")
            return ProofInput(path, hash)
        }
        val record = worker("act.record", "original", publication)
        val clear = worker("act.clear", "other", publication)
        val actual = WorkerAttachment.read(record)
        val step = actual.steps.single()
        val name = actual.target.value
        assertContains(name, "act.record\$overload")
        val command = listOf("export-worker", "act.record", "--output", record.file.toString())
        assertContains(maintain(command + inputs, 1), "requires --publication")
        val originalCode = Files.readString(meter)
        Files.writeString(meter, originalCode.replace("m.value = n", "m.value = 0"))
        val changed = root.resolve("changed.lymlib")
        val changedPin = publish("act", sources, changed)
        assertNotEquals(publication, changedPin)
        assertContains(maintain(command + listOf("--publication", publication) + inputs, 1), "publication mismatch")
        assertEquals(record.sha256, ArtifactIdentity.file(record.file).hex)
        val other = worker("act.record", "changed", changedPin)
        assertEquals(actual.target, WorkerAttachment.read(other).target)
        Files.writeString(meter, originalCode.replaceFirst("#reads {}", "#reads {m.value}"))
        val wider = worker("act.record", "wider", publish("act", sources, changed))
        assertEquals(actual.target, WorkerAttachment.read(wider).target)
        sources.forEach(Files::delete)
        Files.delete(changed)

        val laws = fixture("proof-author/laws/Updates.lymx")
        val authorRoot = root.resolve("proof-author")
        val author = root.resolve("laws.lymlib")
        val authorPin = CompilationSession(listOf(LogicLibraryInput(library, publication))).use {
            it.publishInterface(listOf(laws), listOf(authorRoot), author, "laws").sha256
        }
        val arguments = listOf("--module", "laws", "--source-root", authorRoot.toString(), "--library",
            library.toString(), publication, "--publication", authorPin, laws.toString())
        val first = export("laws.sameReceiver", arguments)
        val second = export("laws.issuedRowsSurviveUpdate", arguments)
        Files.delete(laws)
        val client = fixture("client/thirdparty/Use.lymx")
        val target = export("thirdparty.sameEntryAndGrowth",
            clientInputs(client, library, publication) + listOf("--library", author.toString(), authorPin))
        listOf(client, library, author).forEach(Files::delete)
        val pending = verify(target, first, second)
        assertReport(pending, "", target.target, first.target, second.target)
        assertContains(pending, "pendingWorker $name publication=$publication")
        assertContains(pending, "dependency ${target.target} -> act.recordEntry -> $name.\$linkedEntry")
        assertContains(verify(target, first, second, complete = true, expected = 1), "unverified worker implementations")

        fun audit(vararg workers: ProofInput, expected: Int = 0) = maintain(
            listOf("verify-proof", target.target, target.file.toString(), target.digest, "--complete") +
                listOf(first, second).flatMap { listOf("--with-proof", it.file.toString(), it.digest) } +
                workers.flatMap { listOf("--with-worker", it.file.toString(), it.sha256) }, expected)
        val verified = audit(record)
        assertReport(verified, "", target.target, first.target, second.target)
        assertContains(verified, "verifiedWorker $name publication=$publication")
        assertFalse("pendingWorker" in verified)
        assertContains(audit(other, expected = 1), "wrong worker publication")
        assertContains(audit(record, clear, expected = 1), "unrelated worker")
        assertContains(audit(record, record, expected = 1), "duplicate worker")
        assertContains(audit(record.copy(sha256 = clear.sha256), expected = 1), "worker SHA-256 mismatch")
        // Even a rehashed attachment claiming the correct publication must replay against that release.
        fun corrupt(altered: WorkerAttachment): String {
            val file = Files.write(root.resolve("tampered.lymworker"), altered.encode())
            return audit(ProofInput(file, ArtifactIdentity.file(file).hex), expected = 1)
        }
        assertContains(corrupt(WorkerAttachment.read(other).copy(publication = actual.publication)),
            "worker implementation differs")
        assertContains(corrupt(WorkerAttachment.read(wider).copy(publication = actual.publication)),
            "worker contract differs")
        val unrelated = WorkerAttachment.read(clear).steps.single().copy(declaration = 1)
        assertContains(corrupt(actual.copy(steps = listOf(step, unrelated))), "unrelated worker implementation")
        val proofs = checkNotNull(step.effectProofs)
        val badAccess = EffectProofs(proofs.normalExits, LymTerm.Const(LName("lym.core.Nat"), emptyList()),
            proofs.postconditions, proofs.purity, proofs.publicObservation, proofs.termination,
            proofs.completionPoints, proofs.literalWorkers)
        assertContains(corrupt(actual.copy(steps = listOf(step.copy(effectProofs = badAccess)))), "#reads/#modifies")
    }

    @Test fun workerEvidenceReplaysTheActualCaptureBehindAnOpaqueEntry() {
        val source = root.resolve("provider/pick/Worker.lym")
        Files.createDirectories(source.parent)
        val declaration = """
            package pick
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public fun choose(first: Nat, second: Nat): Nat #nothrow {
                val f: fun(Nat): Nat #nothrow = { v -> first }
                return f(0)
            }
            public ghost fun entry(a: Nat, b: Nat): LinkedComputation<Unit,Nothing,Nat> #transparent = choose(a,b)
        """.trimIndent()
        val program = root.resolve("pick.lymlib")
        val inputs = providerInputs("pick", listOf(source))
        fun issue(code: String, prefix: String): Pair<String, WorkerAttachment> {
            Files.writeString(source, code)
            val publication = publish("pick", listOf(source), program)
            val output = root.resolve("$prefix.lymworker")
            maintain(listOf("export-worker", "pick.choose", "--publication", publication, "--output", output.toString()) + inputs)
            return publication to WorkerAttachment.read(ProofInput(output, ArtifactIdentity.file(output).hex))
        }
        val (pin, original) = issue(declaration, "first")
        val symbol = original.target.child("\$linkedEntry")
        val client = root.resolve("client/used/Client.lymx")
        Files.createDirectories(client.parent)
        Files.writeString(client, """
            package used
            import lym.core.*
            import lym.program.linking.LinkedComputation
            import pick.*
            public theorem retained(a: Nat,b: Nat): entry(a,b) == entry(a,b) by proof { @exact(refl) }
        """.trimIndent())
        val proof = export("used.retained", clientInputs(client, program, pin))
        val (otherPin, changed) = issue(declaration.replace("v -> first", "v -> second"), "second")
        assertEquals(original.target, changed.target)
        assertNotEquals(pin, otherPin)
        listOf(source, client, program).forEach(Files::delete)

        val partial = verify(proof)
        assertContains(partial, "opaqueDefinitions=[$symbol]")
        assertContains(partial, "pendingWorker ${original.target} publication=$pin")
        fun audit(submitted: WorkerAttachment, expected: Int = 0): String {
            val copy = submitted.copy(publication = original.publication)
            val file = Files.write(root.resolve("sent.lymworker"), copy.encode())
            return maintain(listOf("verify-proof", proof.target, proof.file.toString(), proof.digest, "--complete",
                "--with-worker", file.toString(), ArtifactIdentity.file(file).hex), expected)
        }
        val complete = audit(original)
        assertContains(complete, "opaqueDefinitions=[]")
        assertContains(complete, "verifiedWorker ${original.target} publication=$pin")
        assertContains(audit(changed, 1), "worker implementation differs")
        val step = original.steps.single()
        val receipts = checkNotNull(step.effectProofs)
        assertEquals(1, receipts.literalWorkers.size)
        val missing = EffectProofs(receipts.normalExits, receipts.dataAccess, receipts.postconditions,
            receipts.purity, receipts.publicObservation, receipts.termination, receipts.completionPoints,
            listOf(EffectProofs(null, null, emptyList())))
        assertContains(audit(original.copy(steps = listOf(step.copy(effectProofs = missing))), 1),
            "mismatched #nothrow evidence")
    }

    @Test fun workerEvidenceRequiresTheExactLocalCalleeAndAnIndependentlyReplayableSelection() {
        val source = root.resolve("provider/nested/Workers.lym")
        Files.createDirectories(source.parent)
        val declaration = """
            package nested
            import lym.core.*
            import lym.program.linking.LinkedComputation
            public class Cell(var value: Nat)
            private fun helper(x: Nat): Nat #total = x
            private fun unused(x: Nat): Nat #total = Nat.Succ(x)
            public fun leaf(c: Cell): Nat #nothrow = helper(c.value)
            public fun other(c: Cell): Nat #nothrow = 0
            public fun caller(a: Cell,b: Cell): Nat #nothrow = leaf(a)
            public ghost fun entry(a: Cell,b: Cell): LinkedComputation<Unit,Nothing,Nat> #transparent = caller(a,b)
        """.trimIndent()
        Files.writeString(source, declaration)
        val library = root.resolve("nested.lymlib")
        val publication = publish("nested", listOf(source), library)
        val inputs = providerInputs("nested", listOf(source))
        val worker = root.resolve("nested.lymworker")
        val export = listOf("export-worker", "nested.caller", "--output", worker.toString(), "--publication")
        maintain(export + publication + inputs)
        val hash = ArtifactIdentity.file(worker).hex
        val selected = WorkerAttachment.read(ProofInput(worker, hash))
        val moved = source("copy/other/nested/Workers.lym", source)
        val movedRoot = moved.parent.parent
        val relocated = root.resolve("copy/nested.lymlib")
        val pin = CompilationSession().use {
            it.publishInterface(listOf(moved), listOf(movedRoot), relocated, "nested").sha256
        }
        assertEquals(publication, pin)
        val copy = root.resolve("copy/caller.lymworker")
        maintain(listOf("export-worker", "nested.caller", "--output", copy.toString(), "--publication", pin,
            "--module", "nested", "--source-root", movedRoot.toString(), moved.toString()))
        assertEquals(hash, ArtifactIdentity.file(copy).hex)
        assertFalse(Files.readAllBytes(copy).decodeToString().contains(movedRoot.toString()))
        Files.delete(moved)
        Files.delete(copy)
        Files.delete(relocated)
        assertEquals(listOf("helper", "leaf", "caller"),
            selected.steps.map { it.candidate.replayName.value.substringAfterLast('.').substringBefore('$') })
        val client = root.resolve("client/used/Client.lymx")
        Files.createDirectories(client.parent)
        Files.writeString(client, """
            package used
            import lym.core.*
            import lym.program.linking.LinkedComputation
            import nested.*
            public theorem retained(a: Cell,b: Cell): entry(a,b) == entry(a,b) by proof { @exact(refl) }
        """.trimIndent())
        val target = export("used.retained", clientInputs(client, library, publication))
        Files.writeString(source, declaration.replace("package nested", "trusted package nested")
            .replace("public fun leaf", "private axiom assurance(n: Nat): n == n\n" +
                "private fun guarded(n: Nat): Nat #nothrow #requires static { valid: n == n } = n\npublic fun leaf")
            .replace("= helper(c.value)", "= guarded(3) using (valid = assurance(3))"))
        val changed = publish("nested", listOf(source), library)
        assertContains(maintain(export + changed + inputs, 1), "assurance")
        assertEquals(hash, ArtifactIdentity.file(worker).hex)
        listOf(client, source, library).forEach(Files::delete)
        fun check(expected: Int) = maintain(listOf("verify-proof", target.target, target.file.toString(), target.digest,
            "--complete", "--with-worker", worker.toString(), ArtifactIdentity.file(worker).hex), expected)
        assertContains(check(0), "verifiedWorker ${selected.target} publication=$publication")
        val effectsOnly = selected.steps.drop(1).mapIndexed { index, step -> step.copy(declaration = index) }
        Files.write(worker, selected.copy(steps = effectsOnly).encode())
        assertContains(check(1), "helper")
        val caller = selected.steps.last().copy(declaration = 0)
        Files.write(worker, selected.copy(steps = listOf(caller)).encode())
        assertContains(check(1), "leaf")
    }

    private inner class WorkerFixture(folder: String, provider: String, customer: String, theorem: String) {
        private val fixtures = testResource("fixtures/proofs/worker-evidence/$folder")
        private val source = source("provider/nested/$provider", fixtures.resolve("nested/$provider"))
        val original = Files.readString(source)
        private val library = root.resolve("nested.lymlib")
        private val publication = publish("nested", listOf(source), library)
        private val worker = root.resolve("nested.lymworker")
        private val command = listOf("export-worker", "nested.caller", "--output", worker.toString(), "--publication")
        private val inputs = providerInputs("nested", listOf(source))
        val selected = issue(publication)
        val client = source("client/used/$customer", fixtures.resolve("used/$customer"))
        val dependency = LogicLibraryInput(library, publication)
        private val target = export("used.$theorem", clientInputs(client, library, publication))

        fun providerProof(name: String): Proof = export(name, inputs + listOf("--publication", publication))

        private fun issue(pin: String): WorkerAttachment {
            maintain(command + pin + inputs)
            return WorkerAttachment.read(ProofInput(worker, ArtifactIdentity.file(worker).hex))
        }

        fun rejectSource(body: String, reason: String) {
            val hash = ArtifactIdentity.file(worker).hex
            Files.writeString(source, body)
            assertContains(maintain(command + publication + inputs, 1), reason)
            assertEquals(hash, ArtifactIdentity.file(worker).hex)
        }

        fun altered(body: String): WorkerAttachment {
            Files.writeString(source, body)
            val pin = publish("nested", listOf(source), library)
            assertNotEquals(publication, pin)
            return issue(pin).copy(publication = selected.publication)
        }

        fun verifyInIsolation(): String {
            listOf(client, source, library).forEach(Files::delete)
            return check(selected, 0).also { assertContains(it, "verifiedWorker ${selected.target} publication=$publication") }
        }

        fun check(attachment: WorkerAttachment, expected: Int = 1, supplement: Proof? = null): String {
            Files.write(worker, attachment.encode())
            val extra = supplement?.let { listOf("--with-proof", it.file.toString(), it.digest) }.orEmpty()
            return maintain(listOf("verify-proof", target.target, target.file.toString(), target.digest,
                "--complete", "--with-worker", worker.toString(), ArtifactIdentity.file(worker).hex) + extra, expected)
        }
    }

    @Test fun workerEvidenceRebuildsOnlyTheRequiredPublicAndPrivateLayouts() {
        val fixture = WorkerFixture("layouts", "Workers.lym", "Client.lymx", "retained")
        val selected = fixture.selected
        val client = fixture.client
        fun check(attachment: WorkerAttachment) = fixture.check(attachment)
        assertEquals(mapOf(LName("nested.Cell") to 0), selected.publicLayouts)
        assertEquals(listOf("Scratch", "Outer", "leaf", "caller"),
            selected.steps.map { it.candidate.replayName.value.substringAfterLast('.').substringBefore('$') })
        Files.writeString(client, Files.readString(client) + "\npublic ghost fun hidden(x: Scratch<Nat>): Nat = 1")
        CompilationSession(listOf(fixture.dependency)).use { session ->
            val hidden = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root.resolve("client"))) }
            assertContains(hidden.message.orEmpty(), "Scratch")
        }
        fixture.verifyInIsolation()
        val first = selected.steps.first()
        val scratch = first.candidate as DeclarationCandidate.NominalClass
        val rest = selected.steps.drop(1)
        fun ordered(steps: List<ModuleReplayStep>) = selected.copy(steps = steps.mapIndexed { i, step -> step.copy(declaration = i) })
        assertContains(check(ordered(rest)), "Scratch")
        assertContains(check(selected.copy(publicLayouts = emptyMap())), "Cell")
        assertContains(check(selected.copy(publicLayouts = selected.publicLayouts + (LName("nested.Spare") to 0))),
            "unrelated worker layout")
        assertContains(check(selected.copy(publicLayouts = selected.publicLayouts + (LName("nested.Unknown") to 0))),
            "unknown public worker layout")
        val unrelated = DeclarationCandidate.NominalClass(LName("nested.Other"), scratch.recipe, exported = false)
        assertContains(check(ordered(selected.steps + first.copy(candidate = unrelated))), "unrelated worker layout")
        // The extra field is never read. Its access policy must still match the issuance.
        val recipe = scratch.recipe
        val fields = recipe.parameters.map { if (it.spelling == "previous") it.copy(privateToOwner = true) else it }
        val changed = DeclarationCandidate.NominalClass(scratch.name,
            NominalClassRecipe(fields, typeParameters = recipe.typeParameters), exported = false)
        assertContains(check(ordered(listOf(first.copy(candidate = changed)) + rest)), "worker implementation differs")
        val exposed = DeclarationCandidate.NominalClass(scratch.name, recipe, exported = true)
        assertContains(assertFailsWith<LogicInputError> {
            ordered(listOf(first.copy(candidate = exposed)) + rest).encode()
        }.message.orEmpty(), "invalid worker declaration")
    }

    @Test fun workerEvidenceReplaysOnlySelectedMembersUnderTheirDeclaredReceivers() {
        val fixture = WorkerFixture("members", "Members.lym", "Members.lym", "inspect")
        val selected = fixture.selected
        fun check(attachment: WorkerAttachment) = fixture.check(attachment)
        val classes = selected.steps.mapNotNull { it.candidate as? DeclarationCandidate.NominalClass }
        assertEquals(listOf("nested.Vault.read", "nested.Ticket.serial", "nested.Ticket.inspect"),
            classes.flatMap { it.members }.map { it.name.value })
        val otherField = fixture.altered(fixture.original.replace("this.left", "this.right"))
        val differentAbi = fixture.altered(fixture.original.replace("number", "renamed"))
        // Logical fields have no JVM slot. A visible one changes the signed layout, while a
        // private one must still be bound by the recipe of the replayed member's owner.
        val publicObservation = fixture.altered(fixture.original.replace(
            "public fun other", "public ghost val observed: Nat = this.left\n    public fun other"))
        val privateObservation = fixture.altered(fixture.original.replace(
            "public class Vault", "private ghost fun score(n: Nat): Nat #transparent = Nat.Succ(n)\npublic class Vault")
            .replace("public fun other", "private ghost val observed: Nat = score(this.left)\n    public fun other"))
        assertTrue(privateObservation.steps.any { it.candidate.replayName.value.endsWith(".score") })
        fixture.verifyInIsolation()
        assertContains(check(otherField), "worker implementation differs")
        assertContains(check(differentAbi), "worker contract differs")
        assertContains(check(publicObservation), "worker contract differs")
        assertContains(check(privateObservation), "worker implementation differs")
        val (vault, ticket, caller) = selected.steps
        val missing = vault.copy(memberProofs = listOf(EffectProofs(null, null, emptyList())))
        assertContains(check(selected.copy(steps = listOf(missing, ticket, caller))), "mismatched #nothrow evidence")
        val owner = classes.last()
        val (serial, inspect) = owner.members
        fun replaceSerial(replacement: DeclarationCandidate.Program?): String {
            val members = listOfNotNull(replacement?.let { serial.copy(program = it) }, inspect)
            val group = DeclarationCandidate.NominalClass(owner.name, owner.recipe, owner.exported, members)
            return check(selected.copy(steps = listOf(vault, ticket.copy(candidate = group), caller)))
        }
        assertContains(replaceSerial(null), "serial")
        val helper = serial.program as DeclarationCandidate.Program
        assertContains(replaceSerial(helper.copy(exported = false)), "worker implementation differs")
    }

    @Test fun workerEvidencePreservesTheEntireRecursiveRegistration() {
        val fixture = WorkerFixture("groups", "Recursive.lym", "Recursive.lymx", "grouped")
        val selected = fixture.selected
        assertEquals(listOf(3, 0, 0), selected.steps.map { it.recursiveMemberCount })
        assertEquals(listOf("caller", "phase", "idle"),
            selected.steps.map { it.candidate.replayName.value.substringAfterLast('.').substringBefore('$') })
        val changed = fixture.altered(fixture.original.replace("case Zero => seed", "case Zero => 0"))
        fixture.verifyInIsolation()
        assertContains(fixture.check(changed), "worker implementation differs")
        val (caller, phase, idle) = selected.steps
        assertContains(assertFailsWith<LogicInputError> {
            selected.copy(steps = listOf(caller, phase)).encode()
        }.message.orEmpty(), "incomplete recursive effect group")
        fun group(vararg steps: ModuleReplayStep) = selected.copy(steps = steps.mapIndexed { i, step ->
            step.copy(declaration = i, recursiveMemberCount = if (i == 0) steps.size else 0)
        })
        assertContains(fixture.check(group(caller, phase)), "worker implementation differs")
        assertContains(fixture.check(group(caller, idle, phase)), "worker implementation differs")
        val swapped = phase.copy(effectProofs = caller.effectProofs)
        assertContains(fixture.check(group(caller, swapped, idle)), "#nothrow")
    }

    @Test fun workerEvidencePreservesTheEntireRecursiveTerminationProof() {
        val fixture = WorkerFixture("measured", "Measured.lym", "Measured.lymx", "measured")
        val selected = fixture.selected
        val step = selected.steps.single()
        assertEquals(1, step.recursiveMemberCount)
        fixture.rejectSource(fixture.original.replace("Succ(caller(k))", "Succ(caller(n))"), "actual measure decreases")
        fixture.verifyInIsolation()
        val proofs = checkNotNull(step.effectProofs)
        val wrong = EffectProofs(proofs.normalExits, proofs.dataAccess, proofs.postconditions,
            termination = LymTerm.Const(LName("lym.core.Nat")), completionPoints = proofs.completionPoints)
        assertContains(fixture.check(selected.copy(steps = listOf(step.copy(effectProofs = wrong)))), "#terminating")
    }

    @Test fun workerEvidenceReplaysTheCaughtExceptionAndTheActualRecursiveExit() {
        val fixture = WorkerFixture("exceptions", "Recover.lym", "Recovered.lymx", "recovered")
        val selected = fixture.selected
        val workers = selected.steps.mapNotNull { step ->
            val candidate = step.candidate as? DeclarationCandidate.EffectProgram ?: return@mapNotNull null
            candidate.sir.name to (candidate to checkNotNull(step.effectProofs))
        }.toMap()
        val (run, induction) = workers.values.single { (program, _) -> program.sir.measure != null }
        val (caller, handler) = workers.getValue(selected.target)
        assertEquals(setOf(LName("nested.Report")), selected.publicLayouts.keys)
        val halt = selected.steps.single { it.candidate.replayName == LName("nested.Halt") }
        assertNotNull((halt.candidate as DeclarationCandidate.NominalClass).recipe.parent)
        assertIs<EffectMeasure.Relational>(run.sir.measure)
        assertFalse(run.noThrow)
        assertTrue(caller.noThrow)
        assertEquals(LymTerm.Const(LName("lym.core.RuntimeException")), caller.sir.coreErrorType)
        assertEquals(run.sir.coreErrorType, caller.sir.coreErrorType)
        assertNotNull(induction.termination)
        assertNotNull(induction.dataAccess)
        assertEquals(2, induction.postconditions.size)
        assertNotNull(handler.normalExits)
        assertNotNull(handler.termination)
        fixture.rejectSource(fixture.original.replace("Unit, RuntimeException", "Unit, Nothing"), "type mismatch")
        fixture.rejectSource(fixture.original.replace("r.done = false", "r.done = true"), "#ensures")
        fixture.rejectSource(fixture.original.replace("run(r, k, fail", "run(r, n, fail"), "declared decrease")
        val different = fixture.altered(fixture.original.replace("RuntimeException(message)", "RuntimeException(\"other\")"))
        fixture.verifyInIsolation()
        assertContains(fixture.check(different), "worker implementation differs")
        val missing = selected.steps.filterNot { it === halt }.mapIndexed { index, step -> step.copy(declaration = index) }
        val layouts = selected.publicLayouts + (halt.candidate.replayName to halt.declaration)
        assertContains(fixture.check(selected.copy(steps = missing, publicLayouts = layouts)), "parent initializer")
    }

    @Test fun workerEvidenceChecksTheActualRelationEntryWitnessAndAccessLaw() {
        val fixture = WorkerFixture("relations", "Route.lym", "Prepared.lymx", "prepared")
        val selected = fixture.selected
        val step = selected.steps.single { it.candidate.replayName.value.substringBefore('$') == "nested.walk" }
        val candidate = step.candidate as DeclarationCandidate.EffectProgram
        val sir = candidate.sir
        val measure = sir.measure as EffectMeasure.Relational
        assertEquals(1, measure.parameter)
        val proofs = checkNotNull(step.effectProofs)
        assertNotNull(proofs.termination)
        assertNotNull(proofs.dataAccess)
        assertEquals(1, proofs.postconditions.size)
        fixture.rejectSource(fixture.original.replace("#modifies { m.count, m.light }", "#modifies { m.light }"),
            "#reads/#modifies")
        fixture.rejectSource(fixture.original.replace("walk(m, (k, !light)", "walk(m, (Succ(k), !light)"),
            "declared decrease")
        fixture.rejectSource(fixture.original.replace("Nearer, access(c)", "Nearer, access((0, false))"), "AccessibilityTree")
        val other = fixture.altered(fixture.original.replace("Succ(m.count)", "Succ(Succ(m.count))"))
        fixture.verifyInIsolation()
        assertContains(fixture.check(other), "worker implementation differs")
        fun changed(order: EffectMeasure): String {
            val edited = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, sir.blocks,
                sir.errorType, sir.arguments.requirements, coreErrorType = sir.coreErrorType, measure = order)
            val revised = step.copy(candidate = candidate.copy(sir = edited))
            return fixture.check(selected.copy(steps = selected.steps.map { if (it === step) revised else it }))
        }
        assertContains(changed(measure.copy(parameter = 3)), "fixed value parameter")
        assertContains(changed(measure.copy(parameter = 2)), "type mismatch")
        assertContains(changed(measure.copy(relation = bound(0))), "outside its authored telescope")
        assertContains(changed(measure.copy(witness = bound(0))), "type mismatch")
    }

    @Test fun workerEvidenceChecksTheDecreasingSlotAndOrderOfEachPeer() {
        val fixture = WorkerFixture("relay", "Relay.lym", "Relay.lymx", "relayed")
        val selected = fixture.selected
        val group = selected.steps.filter { (it.candidate as? DeclarationCandidate.EffectProgram)?.sir?.measure != null }
        fun measure(step: ModuleReplayStep) =
            assertIs<EffectMeasure.Relational>((step.candidate as DeclarationCandidate.EffectProgram).sir.measure)
        assertEquals(listOf(0, 2, 0), group.map { measure(it).parameter })
        val (left, right, standby) = group
        assertNotEquals(measure(left).relation, measure(right).relation)
        group.forEach { assertNotNull(it.effectProofs?.termination) }
        val first = checkNotNull(left.effectProofs)
        val second = checkNotNull(right.effectProofs)
        assertNotNull(first.dataAccess)
        assertNotNull(second.dataAccess)
        assertNull(standby.effectProofs?.dataAccess)
        // Each member stays within its own local bounds under this edit.
        // The call into right still needs its write to the other counter.
        fixture.rejectSource(fixture.original.replace("#modifies { m.left, m.right, m.last }",
            "#modifies { m.left, m.last }"), "#reads/#modifies")
        fixture.rejectSource(fixture.original.replace("#reads { m.right, m.left } #modifies { m.right, m.left, m.last }",
            ""), "access induction premise")
        val sameDistance = "right(m, (k, !light), c)"
        fixture.rejectSource(fixture.original.replace("right(m, c, (k, !light))", sameDistance), "declared decrease")
        val zero = "private type Flat(y: Cursor, x: Cursor) = Lt<0, 0>\n\n"
        fixture.rejectSource(fixture.original.replace("mutual {", zero + "mutual {")
            .replace("at, Nearer, access(at)", "at, Flat, measureAccessibility<Cursor>({ x -> 0 }, at)"),
            "same decrease relation")
        fixture.rejectSource(fixture.original.replace("import lym.math.nat.order.*",
            "import lym.math.nat.order.*\nimport lym.math.nat.recursion.natAccessibility")
            .replace("standby(at: Cursor)", "standby(at: Nat)").replace("at, Nearer, access(at)", "at, Lt, natAccessibility(at)"),
            "same decrease relation")
        fixture.verifyInIsolation()
        val swapped = EffectProofs(second.normalExits, first.dataAccess, second.postconditions, termination = second.termination)
        val forged = selected.copy(steps = selected.steps.map { if (it === right) it.copy(effectProofs = swapped) else it })
        assertContains(fixture.check(forged), "#reads/#modifies")
        fun changed(step: ModuleReplayStep, order: EffectMeasure): String {
            val candidate = step.candidate as DeclarationCandidate.EffectProgram
            val sir = candidate.sir
            val edited = SirEffectFunction(sir.name, sir.parameterTypes, sir.returnType, sir.blocks,
                sir.errorType, sir.arguments.requirements, coreErrorType = sir.coreErrorType, measure = order)
            val revised = step.copy(candidate = candidate.copy(sir = edited))
            return fixture.check(selected.copy(steps = selected.steps.map { if (it === step) revised else it }))
        }
        // The old cursor is well typed and accessible too. Its incoming call
        // still needs a proof of descent at the actual second argument.
        val access = assertIs<LymTerm.App>(measure(right).witness)
        assertEquals(bound(0), access.argument)
        val previous = measure(right).copy(parameter = 1, witness = LymTerm.App(access.function, bound(1)))
        assertContains(changed(right, previous), "type mismatch")
        assertContains(changed(right, measure(right).copy(parameter = 3)), "fixed value parameter")
        val cursor = (standby.candidate as DeclarationCandidate.EffectProgram).sir.parameterTypes.single()
        val reversed = LymTerm.Lam(cursor, LymTerm.Lam(cursor, measure(standby).goal(bound(0), bound(1))))
        assertContains(changed(standby, measure(standby).copy(relation = reversed)), "same decrease relation")
        assertContains(changed(standby, EffectMeasure.Natural(bound(0))), "same decrease relation")
        assertContains(changed(standby, measure(standby).copy(witness = bound(0))), "type mismatch")
    }

    @Test fun workerEvidenceRebuildsSimultaneousDescentForDistinctPackets() {
        val fixture = WorkerFixture("peers", "Peers.lym", "Peers.lymx", "decreasing")
        val selected = fixture.selected
        val (caller, phase, idle) = selected.steps
        val first = checkNotNull(caller.effectProofs)
        val second = checkNotNull(phase.effectProofs)
        selected.steps.forEach { assertNotNull(it.effectProofs?.termination) }
        fixture.rejectSource(fixture.original.replace("phase(m, 17)", "phase(Succ(n), 17)"), "actual measure does not increase")
        fixture.rejectSource(fixture.original.replace("caller(k)", "caller(n)"), "actual measure decreases")
        fixture.verifyInIsolation()
        fun changed(term: LymTerm?): String {
            val saved = EffectProofs(second.normalExits, second.dataAccess, second.postconditions, termination = term)
            return fixture.check(selected.copy(steps = listOf(caller, phase.copy(effectProofs = saved), idle)))
        }
        assertContains(assertFailsWith<LogicInputError> { changed(null) }.message.orEmpty(),
            "invalid recursive effect group member at step 2")
        assertContains(changed(first.termination), "#terminating")
    }

    @Test fun workerEvidenceRechecksThePhaseOrderBeforeAcceptingSameMeasureCalls() {
        val fixture = WorkerFixture("phases", "Phases.lym", "Phases.lymx", "phased")
        val selected = fixture.selected
        val (caller, prepare, finish) = selected.steps
        fixture.rejectSource(fixture.original.replace("prepare(n, 5)", "prepare(Succ(n), 5)"), "actual measure does not increase")
        fixture.rejectSource(fixture.original.replace("caller(k)", "caller(n)"), "actual measure decreases")
        fixture.rejectSource(fixture.original.replace("finish(seed, n)", "prepare(n, seed)"), "actual measure decreases")
        fixture.verifyInIsolation()
        val reversed = listOf(caller, finish.copy(declaration = 1), prepare.copy(declaration = 2))
        assertContains(fixture.check(selected.copy(steps = reversed)), "strict decrease in registration order")
    }

    @Test fun workerEvidenceRechecksFamilyOrderStaticFieldsAndTheActualIndexedCalls() {
        val fixture = WorkerFixture("families", "Families.lym", "Families.lymx", "indexed")
        val selected = fixture.selected
        val families = selected.steps.mapNotNull { it.candidate as? DeclarationCandidate.Inductive }
        fun name(input: DeclarationCandidate.Inductive) = input.replayName.value.substringAfterLast('.').substringBefore('$')
        assertEquals(setOf("Stamp", "Scratch", "Vec"), families.map(::name).toSet())
        val block = selected.steps.mapNotNull { it.candidate as? DeclarationCandidate.MutualInductives }.single()
        assertEquals(listOf("Trace", "Ticket"), block.families.map(::name))
        assertEquals(listOf("nested.Ticket.retry", "nested.Trace.extend", "nested.Vec.cons").associate { LName(it) to 1 },
            selected.constructorParameters)
        val stamp = families.single { name(it) == "Stamp" }
        val vector = families.single { name(it) == "Vec" }
        val scratch = families.single { name(it) == "Scratch" }
        val counter = LName("nested.Counter")
        assertEquals(true, selected.publicLayouts.getValue(counter) > selected.steps.indexOfFirst { it.candidate === stamp })
        fixture.rejectSource(fixture.original.replace("left(k, allowed)", "left(n, allowed)"), "does not return (nested.Vec k")
        val altered = fixture.altered(fixture.original.replace("Scratch(17)", "Scratch(18)"))
        fixture.verifyInIsolation()
        fun substitute(before: DeclarationCandidate.Inductive, after: DeclarationCandidate.Inductive): String =
            fixture.check(selected.copy(steps = selected.steps.map { if (it.candidate === before) it.copy(candidate = after) else it }))
        assertContains(fixture.check(altered), "worker implementation differs")
        assertContains(fixture.check(selected.copy(publicLayouts = mapOf(counter to 0))), "Stamp")
        assertContains(fixture.check(selected.copy(constructorParameters = selected.constructorParameters - LName("nested.Vec.cons"))),
            "worker family")
        assertContains(fixture.check(selected.copy(steps = selected.steps.map {
            if (it.candidate === block) it.copy(candidate = block.copy(families = block.families.reversed())) else it
        })), "worker family")
        assertContains(substitute(stamp, stamp.copy(ghostParameters = emptyMap())), "evaluation changes its checked value")
        val vec = vector.inductive
        val reversed = UncheckedInductive(vec.name, vec.type, vec.constructors.reversed(), vec.universeParameters, vec.parameterCount)
        assertContains(substitute(vector, vector.copy(inductive = reversed)), "worker family")
        assertContains(substitute(scratch, scratch.copy(exported = true)), "worker family")
        val name = scratch.replayName
        val negativeField = LymTerm.Pi(LymTerm.Const(name), LymTerm.Const(LName("lym.core.Nat")))
        val bad = UncheckedConstructor(name.child("bad"), LymTerm.Pi(negativeField, LymTerm.Const(name)))
        val invalid = DeclarationCandidate.Inductive(UncheckedInductive(name, scratch.inductive.type, listOf(bad)),
            false, emptySet(), emptyMap())
        assertContains(substitute(scratch, invalid), "invalid worker inductive")
        val unrelated = DeclarationCandidate.Inductive(UncheckedInductive(LName("nested.Surplus"),
            stamp.inductive.type, emptyList()), false, emptySet(), emptyMap())
        assertContains(fixture.check(selected.copy(steps = selected.steps + ModuleReplayStep(0, selected.steps.size, unrelated))),
            "unrelated worker family")
    }

    @Test fun workerEvidenceReplaysSharedTheoremsAndTheirPrivateDefinitions() {
        val fixture = WorkerFixture("helpers", "Proofs.lym", "Proofs.lymx", "prepared")
        val selected = fixture.selected
        val proofs = selected.steps.mapNotNull { it.candidate as? DeclarationCandidate.Theorem }
        val definitions = selected.steps.mapNotNull { it.candidate as? DeclarationCandidate.Definition }
        assertEquals(2, definitions.size)
        assertEquals(2, proofs.size)
        val alias = definitions.single { it.typeAlias }
        val privateProof = proofs.single { !it.exported }
        val publicProof = proofs.single { it.exported }
        assertEquals(LName("nested.removeZero"), publicProof.replayName)
        val supplement = fixture.providerProof("nested.removeZero")
        fixture.rejectSource(fixture.original.replace("plusZeroRight(n)", "refl"), "type mismatch")
        val anotherProof = fixture.altered(fixture.original.replace("@exact(preserves(n))", "@exact(plusZeroRight(n))"))
        val result = fixture.verifyInIsolation()
        assertContains(result, "verified=[nested.removeZero, used.prepared]")
        assertContains(result, "axioms=[]")
        val record = ProofAttachment.read(ProofInput(supplement.file, supplement.digest))
        val forged = record.copy(evidence = record.evidence.map {
            if (it.name == publicProof.replayName) it.copy(value = LymTerm.Const(LName("lym.core.Nat"))) else it
        }).encode()
        Files.write(supplement.file, forged)
        // Even when the worker already supplied this proof, the additional copy must be checked.
        val invalidCopy = supplement.copy(digest = ArtifactIdentity.content(forged).hex)
        assertContains(fixture.check(selected, supplement = invalidCopy), "type mismatch")
        fun replace(before: DeclarationCandidate, after: DeclarationCandidate?) =
            selected.copy(steps = selected.steps.mapNotNull { step ->
                if (step.candidate === before) after?.let { step.copy(candidate = it) } else step
            }.mapIndexed { i, step -> step.copy(declaration = i) })
        assertContains(fixture.check(anotherProof), "worker implementation differs")
        assertContains(fixture.check(replace(alias, null)), "Count")
        assertContains(fixture.check(replace(privateProof, null)), "preserves")
        assertContains(fixture.check(replace(publicProof, null)), "removeZero")
        val wrongProof = privateProof.copy(declaration = privateProof.declaration.copy(value = LymTerm.Const(LName("lym.core.Nat"))))
        assertContains(fixture.check(replace(privateProof, wrongProof)), "type mismatch")
        val fakeAxiom = publicProof.declaration.copy(value = null, trusted = true)
        assertContains(assertFailsWith<LogicInputError> {
            replace(publicProof, DeclarationCandidate.Definition(fakeAxiom, exported = true)).encode()
        }.message.orEmpty(), "invalid worker declaration")
        val equation = DeclarationCandidate.Definition(publicProof.declaration, exported = true)
        assertContains(fixture.check(replace(publicProof, equation)), "worker logic 'nested.removeZero' differs")
        val hiddenEquation = DeclarationCandidate.Definition(privateProof.declaration, exported = false)
        assertContains(fixture.check(replace(privateProof, hiddenEquation)), "worker implementation differs")
        val extra = privateProof.copy(declaration = privateProof.declaration.copy(name = LName("nested.unrelated")))
        assertContains(fixture.check(selected.copy(steps = selected.steps + ModuleReplayStep(0, selected.steps.size, extra))),
            "unrelated worker logic")
    }

    @Test fun proofGraphBoundsAndPinnedSupplementBytesAreCheckedIndependently() {
        val logic = byteArrayOf(1, 2, 3)
        val publication = ArtifactIdentity.content(logic)
        val attachment = ProofAttachment(LName("laws.first"), publication, mapOf(publication to logic), emptyList(), emptyList())
        fun read(bytes: ByteArray, pinned: ProofAttachment? = null): ProofAttachment {
            val file = Files.write(root.resolve("record.lymproof"), bytes)
            val input = ProofInput(file, ArtifactIdentity.content(bytes).hex)
            return ProofAttachment.readRecord(input).bind(pinned?.interfaces)
        }
        val encoded = attachment.encode()
        val pinned = read(encoded)
        for (version in listOf(0x4C595001, 0x4C595002)) {
            val oldFormat = encoded.copyOf().also { ByteBuffer.wrap(it).putInt(version) }
            assertContains(assertFailsWith<LogicInputError> { read(oldFormat) }.message.orEmpty(), "unsupported proof format")
        }
        val supplement = attachment.copy(target = LName("laws.second"))
        assertSame(pinned.interfaces.getValue(publication), read(supplement.encode(), pinned).interfaces.getValue(publication))
        val changed = supplement.copy(interfaces = mapOf(publication to byteArrayOf(1, 2, 4)))
        val mismatch = assertFailsWith<LogicInputError> { read(changed.encode(), pinned) }
        assertContains(mismatch.message.orEmpty(), "mismatched publication")

        // Extending the graph into the target name must fail even with a matching file digest.
        val header = ByteBuffer.wrap(encoded)
        header.putInt(Int.SIZE_BYTES, header.getInt(Int.SIZE_BYTES) + 1)
        val failure = assertFailsWith<LogicInputError> { read(encoded) }
        assertContains(failure.message.orEmpty(), "trailing core-term bytes")
    }

    private fun mathSource(group: String, side: String, name: String): Path =
        source("$side/$name.lymx", testResource("fixtures/proofs/$group/$name.lymx"))

    @Test fun proofProjectionRetainsOriginalAxiomsAndOnlyRequiredRecordBundles() {
        val file = Files.createDirectories(root.resolve("provider/laws")).resolve("Records.lymx")
        Files.writeString(file, """
            trusted package laws
            import lym.core.*

            public axiom witnessed(n: Nat): n == n
            public inductive class Box(value: Nat): Type
            public inductive class Other(value: Bool): Type
            public fun read(box: Box): Nat #total #transparent = box.value
            public theorem stored(n: Nat): read(Box(n)) == n by proof { @exact(refl) }
            public theorem uses(n: Nat): n == n by proof { @exact(witnessed(n)) }
            public rulegroup hints { stored, uses }
        """.trimIndent())
        val inputs = providerInputs("laws", listOf(file))
        val stored = export("laws.stored", inputs)
        val uses = export("laws.uses", inputs)
        Files.delete(file)
        fun read(proof: Proof) = ProofAttachment.read(ProofInput(proof.file, proof.digest))
        fun module(proof: Proof) = read(proof).interfaces.auditLibraries(proof.file).single().contents.modules.values.single()
        val selected = module(stored)
        val surface = assertNotNull(selected.surface)
        val names = selected.files.single().declarations.flatten().map { it.name.value }
        assertTrue("laws.witnessed" in names && "laws.stored" in names && "laws.Box" in names)
        assertFalse(names.any { it.startsWith("laws.Other") || it == "laws.uses" || it == "laws.hints" })
        assertTrue(surface.ruleGroups.isEmpty())
        assertEquals(LName("laws.Box"), surface.accessors.single().family)
        assertEquals(read(stored).publication, read(uses).publication)
        assertEquals(2, assertNotNull(module(uses).surface).core.size)
        val result = verify(stored, complete = true)
        assertContains(result, "packageAxioms=[laws.witnessed]")
        assertContains(result, "axioms=[]")
        assertContains(verify(uses, complete = true), "axioms=[laws.witnessed]")
    }

    @Test fun moduleProjectionsRetainTransitiveImportsAndReconstructOnlyPinnedSupplements() {
        val fixture = testResource("fixtures/proofs/proof-materials")
        val files = mutableListOf<Path>()
        fun sources(side: String, vararg names: String): List<Path> = names.map { name ->
            source("$side/$name.lymx", fixture.resolve("$name.lymx")).also { files.add(it) }
        }
        fun inputs(side: String, sources: List<Path>) =
            listOf("--source-root", root.resolve(side).toString()) + sources.map(Path::toString)
        val origin = sources("origin", "basis/Flip", "spare/Other")
        val library = root.resolve("basis.lymlib")
        val base = CompilationSession().use { it.publish(origin, listOf(root.resolve("origin")), library) }
        val flip = export("basis.flip", inputs("origin", origin) + listOf("--publication", base))
        val libraries = listOf("--library", library.toString(), base)
        val bundle = sources("bundle", "first/Invert", "second/Shift", "extra/Discard")
        val archive = root.resolve("stages.lymlib")
        val release = CompilationSession(listOf(LogicLibraryInput(library, base))).use {
            it.publish(bundle, listOf(root.resolve("bundle")), archive)
        }
        val stageInputs = inputs("bundle", bundle) + libraries + listOf("--publication", release)
        val early = export("first.invert", stageInputs)
        val late = export("second.shifted", stageInputs)
        val other = export("extra.elsewhere", stageInputs)
        val client = sources("client", "customer/Result")
        val goal = export("customer.commute", inputs("client", client) + libraries +
            listOf("--library", archive.toString(), release))
        val original = Files.readAllBytes(archive)
        (files + listOf(library, archive)).forEach(Files::delete)

        fun read(proof: Proof) = ProofAttachment.read(ProofInput(proof.file, proof.digest))
        fun modules(proof: Proof) = read(proof).interfaces.auditLibraries(proof.file).associate {
            it.publication.hex to it.contents.modules.keys
        }
        assertEquals(mapOf(base to setOf("basis")), modules(flip))
        assertEquals(mapOf(base to setOf("basis"), release to setOf("first")), modules(early))
        assertEquals(mapOf(base to setOf("basis"), release to setOf("first", "second")), modules(late))
        assertEquals(mapOf(base to setOf("spare"), release to setOf("extra")), modules(other))
        val root = read(goal)
        assertEquals(modules(late) + (root.publication.hex to setOf("customer")), modules(goal))
        val stageId = ArtifactIdentity.parse(release)
        val stageBytes = root.interfaces.getValue(stageId)
        assertTrue(stageBytes.size < original.size)
        assertTrue(read(late).interfaces.getValue(stageId).size < stageBytes.size)
        assertNotEquals(root.publication, ArtifactIdentity.content(root.interfaces.getValue(root.publication)))
        assertTrue(read(early).interfaces.getValue(stageId).size < stageBytes.size)
        val command = listOf("verify-proof", goal.target, goal.file.toString(), goal.digest, "--materials")
        val materials = maintain(command)
        assertContains(materials, "interface publication=$release sha256=${ArtifactIdentity.content(stageBytes).hex} " +
            "bytes=${stageBytes.size} modules=[first, second] packages=[first, second]")
        assertFalse("spare" in materials || "extra" in materials)
        assertFalse("declarations " in materials)
        fun declarations(vararg supplements: Proof): Map<String, String> {
            val args = command + "--declarations" + supplements.flatMap { listOf("--with-proof", it.file.toString(), it.digest) }
            return maintain(args).lineSequence().filter { it.startsWith("declarations ") }.associate { line ->
                line.substringAfter(" module=").substringBefore(' ') to line.substringAfter(" retained=")
            }
        }
        val initial = declarations()
        assertEquals(mapOf("customer" to "1 reached=[customer.commute]", "second" to "2 reached=[second.shifted]",
            "first" to "1 reached=[]", "basis" to "1 reached=[]"), initial)
        assertEquals(initial + ("first" to "1 reached=[first.invert]"), declarations(late))
        val used = initial + mapOf("first" to "1 reached=[first.invert]", "basis" to "1 reached=[basis.flip]")
        assertEquals(used, declarations(late, early))
        val sameName = tamper(flip) { proof ->
            val target = proof.evidence.single()
            val helper = target.copy(name = LName("second.inactive"))
            proof.copy(evidence = listOf(helper, target.copy(value = LymTerm.Const(helper.name))))
        }
        assertEquals(used, declarations(sameName, late, early))
        val fullSecond = tamper(late) { it.copy(interfaces = it.interfaces + (stageId to stageBytes)) }
        assertContains(verify(goal, fullSecond, early, flip, expected = 1), "mismatched publication")
        maintain(command + listOf("--declarations", "--declarations"), 2)
        assertReport(verify(goal), late.target, goal.target)
        assertReport(verify(goal, late), early.target, goal.target, late.target)
        assertReport(verify(goal, late, early), flip.target, goal.target, late.target, early.target)
        assertReport(verify(goal, early, flip, late, complete = true), "", goal.target, late.target, early.target, flip.target)
        // Even a full authentic release, an unrelated selection with the same pin,
        // or the larger projection from the root cannot replace the expected bytes.
        for (replacement in listOf(original, read(other).interfaces.getValue(stageId), stageBytes)) {
            val forged = tamper(early) { it.copy(interfaces = it.interfaces + (stageId to replacement)) }
            assertContains(verify(goal, late, forged, flip, expected = 1), "mismatched publication")
        }
        val missing = tamper(early) { it.copy(interfaces = it.interfaces - ArtifactIdentity.parse(base)) }
        assertContains(verify(goal, late, missing, flip, expected = 1), "mismatched publication set")
    }

    @Test fun proofAfterBudgetedRetryNeedsNoStrategyImplementation() {
        val strategy = source("provider/strategies/Retry.lymx", heuristicFixtures.resolve("strategies/Retry.lymx"))
        val library = root.resolve("strategies.lymlib")
        val digest = publish("strategies", listOf(strategy), library)
        Files.delete(strategy)
        val client = source("client/client/Retry.lymx", testResource("client/Retry.lymx"))
        val proof = export("client.restored", clientInputs(client, library, digest))
        Files.delete(client)
        Files.delete(library)
        assertReport(verify(proof, complete = true), "", proof.target)
        assertNoTacticImplementations(proof)
    }

    private fun assertNoTacticImplementations(proof: Proof) {
        val materials = ProofAttachment.read(ProofInput(proof.file, proof.digest))
        for ((publication, bytes) in materials.interfaces) {
            val imported = PublishedLogicLibrary.forProofAudit(proof.file, publication, bytes)
            for (module in imported.contents.modules.values) {
                assertEquals(emptySet(), checkNotNull(module.surface).tacticImplementations.keys)
            }
        }
    }

    private inner class IndependentLibraries(private val fixtures: Path, private val clientRoot: Path = fixtures) {
        private val libraries = mutableListOf<LogicLibraryInput>()

        fun issue(relative: String, target: String? = null): Proof? {
            val module = relative.substringBefore('/')
            val file = source("provider/$relative", fixtures.resolve(relative))
            val library = root.resolve("$module.lymlib")
            val digest = publish(module, listOf(file), library)
            libraries += LogicLibraryInput(library, digest)
            val proof = target?.let { export(it, providerInputs(module, listOf(file)) + listOf("--publication", digest)) }
            Files.delete(file)
            return proof
        }

        fun customers(relative: String, vararg names: String): List<Proof> {
            val client = source("client/$relative", clientRoot.resolve(relative))
            val inputs = listOf("--source-root", root.resolve("client").toString(), client.toString()) +
                libraries.flatMap { listOf("--library", it.file.toString(), it.sha256) }
            return names.map { export("client.$it", inputs) }.also { Files.delete(client) }
        }

        fun remove() = libraries.forEach { Files.delete(it.file) }
    }

    @Test fun queriedRuleEvidenceRetainsOnlyTheSelectedWitnessAfterRemovingTheSolver() {
        val issuer = IndependentLibraries(heuristicFixtures)
        issuer.issue("search/Select.lymx")
        val zero = checkNotNull(issuer.issue("zero/Choose.lymx", "zero.atZero"))
        val one = checkNotNull(issuer.issue("one/Choose.lymx", "one.atOne"))
        val (tied, fallback) = issuer.customers("client/Select.lymx", "tied", "reconsider")
        issuer.issue("planner/Schedule.lymx")
        issuer.issue("strategies/Retry.lymx")
        val retries = issuer.customers("client/Budget.lymx", "limitGeneration", "limitOutput", "limitExecution")
        issuer.remove()
        checkDependency(tied, zero)
        assertNoTacticImplementations(tied)
        for (proof in listOf(fallback) + retries) {
            checkDependency(proof, one)
            assertContains(verify(proof, zero, expected = 1), "unrelated proof")
            assertNoTacticImplementations(proof)
        }
    }

    @Test fun generatedMutualAndNestedInductionsNeedOnlyTheirPublishedComputationRules() {
        val formal = testResource("fixtures/proofs/formalization")
        val issuer = IndependentLibraries(formal.resolve("provider"), formal.resolve("client"))
        issuer.issue("companions/Induct.lymx")
        issuer.issue("trees/Tree.lymx")
        issuer.issue("paths/Types.lymx")
        val nested = issuer.customers("client/Children.lymx", "byChildren")
        val paired = issuer.customers("client/Paths.lymx", "fromLeft", "fromRight", "atZero", "atOne",
            "zeroByPlan", "unmarkedByPlan", "reversed", "onlyZero", "noReturn", "onlyZeroByPlan")
        issuer.remove()
        for (proof in nested + paired) {
            assertNoTacticImplementations(proof)
            assertReport(verify(proof, complete = true), "", proof.target)
        }
    }

    @Test fun indexedEliminationSurvivesRemovalOfTheStrategyAndTheOriginalPackages() {
        val issuer = IndependentLibraries(testResource("fixtures/proofs/indexed"))
        issuer.issue("induction/Index.lymx")
        val join = checkNotNull(issuer.issue("balanced/Tree.lymx", "balanced.join"))
        val proofs = issuer.customers("client/Mirror.lymx", "generated", "handwritten", "explicit", "nested", "generalized", "fixed")
        issuer.remove()
        for (proof in proofs.dropLast(1)) {
            assertNoTacticImplementations(proof)
            checkDependency(proof, join)
        }
        val leaf = proofs.last()
        assertNoTacticImplementations(leaf)
        assertReport(verify(leaf, complete = true), "", leaf.target)
        assertContains(verify(leaf, join, expected = 1), "unrelated proof")
    }

    @Test fun conditionalSimplificationReplaysBothTheRewriteAndItsPremise() {
        val issuer = IndependentLibraries(testResource("fixtures/proofs/simplification"))
        issuer.issue("strategy/Simplify.lymx")
        val fixed = checkNotNull(issuer.issue("guard/Fixed.lymx", "guard.fixed"))
        val box = checkNotNull(issuer.issue("boxes/Rules.lymx", "boxes.remove"))
        val (local, both, manual) = issuer.customers("client/Simplify.lymx", "localFact", "useBoth", "byHand")
        issuer.remove()
        checkDependency(local, fixed)
        assertContains(verify(local, box, expected = 1), "unrelated proof")
        for (proof in listOf(both, manual)) {
            assertNoTacticImplementations(proof)
            assertReport(verify(proof), "boxes.remove, guard.fixed", proof.target)
            for ((first, second) in listOf(box to fixed, fixed to box)) {
                assertReport(verify(proof, first), second.target, proof.target, first.target)
                assertContains(verify(proof, first, complete = true, expected = 1), second.target)
                assertReport(verify(proof, first, second, complete = true), "", proof.target, first.target, second.target)
            }
        }
    }

    @Test fun derivedSubgroupEvidenceFollowsTheMembershipProofs() {
        val libraries = mutableListOf<LogicLibraryInput>()
        fun imports() = libraries.flatMap { listOf("--library", it.file.toString(), it.sha256) }
        fun publishPackage(group: String, resource: String, theorem: String? = null): Proof? {
            val module = resource.substringBefore('/')
            val file = mathSource(group, "provider", resource)
            val library = root.resolve("$module.lymlib")
            val digest = CompilationSession(libraries.toList()).use {
                it.publishInterface(listOf(file), listOf(root.resolve("provider")), library, module).sha256
            }
            val inputs = providerInputs(module, listOf(file)) + listOf("--publication", digest) + imports()
            libraries.add(LogicLibraryInput(library, digest))
            val proof = theorem?.let { export("$module.$it", inputs) }
            Files.delete(file)
            return proof
        }
        publishPackage("polynomial", "algebra/Ring")
        val ext = checkNotNull(publishPackage("structures", "subgroup/Subgroup", "memberExt"))
        val map = checkNotNull(publishPackage("structures", "hom/Hom", "mapSubAdd"))
        val client = mathSource("structures", "client", "client/Subgroup")
        val inputs = listOf("--source-root", root.resolve("client").toString(), client.toString()) + imports()
        val cancel = export("client.cancelInside", inputs)
        val add = export("client.imageAdd", inputs)
        Files.delete(client)
        libraries.forEach { Files.delete(it.file) }
        checkDependency(cancel, ext)
        assertReport(verify(add), map.target, add.target)
        assertContains(verify(add, ext, expected = 1), "unrelated proof")
        assertReport(verify(add, map), ext.target, add.target, map.target)
        assertContains(verify(add, map, complete = true, expected = 1), ext.target)
        for (proofs in listOf(listOf(map, ext), listOf(ext, map))) {
            assertReport(verify(add, *proofs.toTypedArray(), complete = true), "", add.target, map.target, ext.target)
        }
    }

    @Test fun polynomialCertificatesRequireTheActualFactorsAndTheSameSemiring() {
        val sources = listOf("Ring", "SortedFold", "Polynomial", "Certificates").map {
            mathSource("polynomial", "provider", "algebra/$it")
        }
        val library = root.resolve("algebra.lymlib")
        val digest = publish("algebra", sources, library)
        val inputs = providerInputs("algebra", sources) + listOf("--publication", digest)
        val (agree, add, multiply) = listOf("agree", "normalizedAdd", "normalizedMul").map { export("algebra.$it", inputs) }
        sources.forEach(Files::delete)

        val client = mathSource("polynomial", "client", "client/Checked")
        val square = export("client.checkedSquare", clientInputs(client, library, digest))
        CompilationSession(listOf(LogicLibraryInput(library, digest))).use { session ->
            val header = Files.readString(client).substringBefore("public theorem")
            fun reject(statement: String) {
                Files.writeString(client, header + statement.trimIndent())
                val failure = assertFailsWith<LogicDiagnostic> { session.check(listOf(client), listOf(root.resolve("client"))) }
                assertContains(failure.message.orEmpty(), "type mismatch")
            }
            reject("""
                public theorem collision<A: Type u>(s: CommSemiring<A>, x: A, y: A): x == y by proof {
                    @exact(agree(s, normalFactor(s, 0, x), normalFactor(s, 0, y), eqRefl(normalFactor(s, 0, x).form)))
                }
            """)
            reject("""
                public ghost fun mixed<A: Type u>(s: CommSemiring<A>, other: CommSemiring<A>, x: A): Normal<A, s> =
                    normalMul(s, normalFactor(other, 0, x), normalOne(s))
            """)
        }
        Files.delete(client)
        val strategy = mathSource("polynomial", "provider", "strategy/Ring")
        val archive = root.resolve("strategy.lymlib")
        val identity = publish("strategy", listOf(strategy), archive)
        Files.delete(strategy)
        val basic = mathSource("polynomial", "client", "client/Basic")
        val automated = export("client.automatedSquare",
            clientInputs(basic, library, digest) + listOf("--library", archive.toString(), identity))
        Files.delete(basic)
        Files.delete(archive)
        Files.delete(library)
        for (proof in listOf(square, automated)) {
            assertNoTacticImplementations(proof)
            assertReport(verify(proof), "algebra.agree, algebra.normalizedAdd, algebra.normalizedMul", proof.target)
            assertContains(verify(proof, agree, add, complete = true, expected = 1), multiply.target)
            val report = verify(proof, multiply, agree, add, complete = true)
            assertReport(report, "", proof.target, agree.target, add.target, multiply.target,
                "algebra.evaluateExpansion", "algebra.evaluateSum", "algebra.orderedSumSound")
            assertContains(report, "opaqueDefinitions=[]")
        }
    }

    @Test fun abstractRingLawsSurviveRemovalOfThePublishedInterfaceAndSources() {
        val definitions = mathSource("polynomial", "provider", "algebra/Ring")
        val sources = listOf(definitions)
        val library = root.resolve("ring.lymlib")
        val digest = publish("algebra", sources, library)
        val law = export("algebra.unitLaw", providerInputs("algebra", sources) + listOf("--publication", digest))
        Files.delete(definitions)

        val client = mathSource("polynomial", "client", "client/Ring")
        val inputs = clientInputs(client, library, digest)
        val reuse = export("client.reuse", inputs)
        val inverse = export("client.multiplyInverse", inputs)
        val inherited = export("client.inheritedParent", inputs)
        Files.delete(client)
        Files.delete(library)
        checkDependency(reuse, law)
        assertReport(verify(inverse, complete = true), "", inverse.target)
        assertReport(verify(inherited, complete = true), "", inherited.target)
    }

    @Test fun foldProofNeedsOnlyTheMatchingPublicationAndNoStrategyImplementation() {
        val monoid = source("provider/algebra/Monoid.lymx")
        val sources = listOf(monoid, source("provider/strategies/Apply.lymx"))
        val library = root.resolve("formalization.lymlib")
        val digest = publish("formalization", sources, library)
        val published = PublishedLogicLibrary.read(LogicLibraryInput(library, digest))
        assertEquals(ArtifactIdentity.file(library), published.fileIdentity)
        assertEquals(published.fileIdentity, published.publication)
        assertFalse(published.contents.modules.getValue("formalization").surface!!.tacticImplementations.isEmpty())
        val inputs = providerInputs("formalization", sources)
        val provider = export("algebra.monoidFoldAppend", inputs)

        // The theorem and its type are unchanged, but the public interface belongs to another release.
        Files.writeString(monoid, Files.readString(monoid) + "\npublic fun marker(): Bool = true\n")
        val other = export(provider.target, inputs, "other")
        assertNotEquals(provider.digest, other.digest)
        sources.forEach(Files::delete)

        val fold = source("client/customer/Fold.lymx")
        val client = clientInputs(fold, library, digest)
        val application = export("customer.explicitUniverse", client)
        val computation = export("customer.selectedFoldResults", client)
        val dictionary = export("customer.abstractRightUnit", client)
        val abstraction = export("customer.everyRightUnit", client)
        val grouped = export("customer.groupedAppend", client)
        Files.delete(fold)
        Files.delete(library)

        checkDependency(application, provider)
        checkDependency(grouped, provider)
        assertReport(verify(computation, complete = true), "", computation.target)
        assertReport(verify(dictionary, complete = true), "", dictionary.target)
        assertReport(verify(abstraction, complete = true), "", abstraction.target)
        assertNoTacticImplementations(abstraction)
        val materials = ProofAttachment.read(ProofInput(application.file, application.digest))
        val stripped = materials.interfaces.getValue(published.publication)
        val imported = PublishedLogicLibrary.forProofAudit(application.file, published.publication, stripped)
        assertEquals(ArtifactIdentity.content(stripped), imported.fileIdentity)
        assertEquals(published.publication, imported.publication)
        assertNotEquals(imported.publication, imported.fileIdentity)
        assertEquals(emptySet(), imported.contents.modules.getValue("formalization").surface!!.tacticImplementations.keys)
        assertContains(verify(application, other, expected = 1), "mismatched publication")
        verify(application.copy(target = computation.target), expected = 1)
        verify(application.copy(digest = computation.digest), expected = 1)
        verify(application, provider.copy(digest = other.digest), expected = 1)
    }

    @Test fun jvmExportNamesPreserveTheProofPublicationAcrossFilePins() {
        val source = Files.createDirectories(root.resolve("provider/laws")).resolve("Pick.lymx")
        Files.writeString(source, """
            package laws
            import lym.core.*
            public fun pick(x: Nat): Nat #transparent = x
            public theorem pickEq(x: Nat): pick(x) == x by proof { @exact(refl) }
        """.trimIndent())
        val sources = listOf(source)
        val library = root.resolve("laws.lymlib")
        val (file, publication) = CompilationSession().use { session ->
            session.publishExecutables(sources, listOf(root.resolve("provider")), library, module = "laws") {
                it.recordJvmNames(mapOf(it.programs.keys.single() to ("pick\$Nat" to null)))
                it.publicationId
            }
        }
        assertNotEquals(file, publication)
        val plain = root.resolve("plain.lymlib")
        assertEquals(publication, publish("laws", sources, plain))
        assertEquals(publication, ArtifactIdentity.file(plain).hex)
        Files.delete(plain)

        val inputs = providerInputs("laws", sources) + "--publication"
        val provider = export("laws.pickEq", inputs + publication)
        val attachment = ProofAttachment.read(ProofInput(provider.file, provider.digest))
        assertEquals(publication, ArtifactIdentity.content(attachment.interfaces.getValue(attachment.publication)).hex)
        val command = listOf("export-proof", provider.target, "--output", provider.file.toString()) + inputs
        assertContains(maintain(command + file, expected = 1), "publication mismatch")
        Files.writeString(source, Files.readString(source) + "\npublic fun marker(): Bool = true\n")
        assertContains(maintain(command + publication, expected = 1), "publication mismatch")
        assertEquals(provider.digest, ArtifactIdentity.file(provider.file).hex)
        Files.delete(source)

        val client = Files.createDirectories(root.resolve("client/users")).resolve("Proof.lymx")
        Files.writeString(client, """
            package users
            import lym.core.*
            import laws.*
            public theorem usePick(x: Nat): pick(x) == x by proof { @exact(pickEq(x)) }
        """.trimIndent())
        val proof = export("users.usePick", clientInputs(client, library, file))
        val wrongPin = listOf("export-proof", proof.target, "--output", proof.file.toString())
        assertContains(maintain(wrongPin + clientInputs(client, library, publication), expected = 1), "SHA-256")
        Files.delete(client)
        Files.delete(library)
        checkDependency(proof, provider)
    }

    private inner class MultisetIssuer {
        val fixtures = testResource("fixtures/language/packages/fixture/quotient")
        val module = "fixture.quotient"
        val provider = source("provider/fixture/quotient/Multiset.lymx", fixtures.resolve("Multiset.lymx"))
        val library = root.resolve("multiset.lymlib")
        val publication = multisetPublication.write(library) { publish(module, listOf(provider), library) }
        val inputs = providerInputs(module, listOf(provider))
        val pin = inputs + listOf("--publication", publication)
        val card: Proof

        init {
            val target = "$module.cardOfList"
            val file = root.resolve("$target.lymproof")
            card = Proof(target, file, cardOfListProof.write(file) { export(target, pin).digest })
        }
    }

    @Test fun multisetComputationNeedsTheStabilityProofAndOnlyExchangeUsesQuotSound() {
        val issuer = MultisetIssuer()
        val publication = issuer.publication
        val card = issuer.card
        val swap = export("${issuer.module}.swapAdjacent", issuer.pin)
        Files.delete(issuer.provider)

        val client = source("client/fixture/quotient/client/Swap.lymx", issuer.fixtures.resolve("client/Swap.lymx"))
        val use = export("${issuer.module}.client.useSwap", clientInputs(client, issuer.library, publication))
        Files.delete(client)
        Files.delete(issuer.library)

        val axiom = "lym.quotient.quotSound"
        val computation = verify(card, complete = true).lines()
        val partial = verify(use).lines()
        assertContains(verify(use, complete = true, expected = 1), swap.target)
        val complete = verify(use, swap, complete = true).lines()
        for (report in listOf(computation, partial, complete)) {
            assertContains(report, "packageAxioms=[$axiom]")
            assertContains(report, "opaqueDefinitions=[]")
        }
        assertContains(computation, "verified=[${card.target}]")
        assertContains(computation, "axioms=[]")
        assertFalse(computation.any { it.startsWith("dependency ") })
        assertEquals(listOf("dependency ${use.target} -> ${swap.target}"), partial.filter { it.startsWith("dependency ") })
        assertEquals(listOf("dependency ${use.target} -> ${swap.target} -> $axiom"), complete.filter { it.startsWith("dependency ") })
        assertContains(partial, "verified=[${use.target}]")
        assertContains(partial, "opaque=[${swap.target}]")
        assertContains(partial, "opaque ${swap.target} publication=$publication")
        assertContains(partial, "axioms=[]")
        assertContains(partial, "reportedAxioms=[$axiom]")
        assertEquals(listOf("issuer ${swap.target} axioms=[$axiom]"), partial.filter { it.startsWith("issuer ") })
        assertContains(complete, "verified=[${use.target}, ${swap.target}]")
        assertContains(complete, "axioms=[$axiom]")
        for (report in listOf(computation, complete)) {
            assertContains(report, "opaque=[]")
            assertContains(report, "reportedAxioms=[]")
            assertFalse(report.any { it.startsWith("issuer ") })
        }

        val missing = tamper(card) { proof ->
            val stable = proof.evidence.single { it.name.value.endsWith(".sizeStable") }
            proof.copy(evidence = proof.evidence - stable)
        }
        assertContains(verify(missing, expected = 1), "sizeStable")
        val forward = tamper(card) { it.copy(evidence = it.evidence.reversed()) }
        assertContains(verify(forward, expected = 1), "circular or forward theorem dependency")
    }

    @Test fun transparentFunctionsCanRequestTheirPublishedSupportWithoutExportingThePrivateNames() {
        val issuer = MultisetIssuer()
        val module = issuer.module
        val publication = issuer.publication
        val pin = issuer.pin
        val client = source("client/fixture/quotient/client/Card.lymx", issuer.fixtures.resolve("client/Card.lymx"))
        Files.writeString(client, Files.readString(client) + "\n" + """
            public theorem usesCard<A: Type u>(xs: List<A>): card(ofList(xs)) == length(xs) by proof {
                @exact(cardOfList(xs))
            }
        """.trimIndent())
        val customer = clientInputs(client, issuer.library, publication)
        val total = export("$module.client.cardAdd", customer)
        val usesCard = export("$module.client.usesCard", customer)
        val card = issuer.card
        Files.delete(client)
        val pending = verify(total).lineSequence().filter { it.startsWith("opaque ") }.map {
            assertContains(it, " publication=$publication")
            it.substringAfter("opaque ").substringBefore(" publication=")
        }.toList()
        val hidden = pending.filterNot { it == "$module.lengthAppend" }.associateBy { it.substringAfterLast('.') }
        assertEquals(4, pending.size)
        assertEquals(setOf("leftCompatible", "appendRightStable", "sizeStable"), hidden.keys)
        val sizeName = hidden.getValue("sizeStable")
        fun denied(name: String, flags: List<String>, why: String) {
            val output = root.resolve("forbidden.lymproof")
            val error = maintain(listOf("export-proof", name, "--output", output.toString()) + flags, expected = 1)
            assertContains(error, why)
            assertFalse(Files.exists(output))
        }
        denied(sizeName, pin, "unknown exported declaration")
        denied(sizeName, issuer.inputs + "--support", "--support requires --publication")
        denied("sizeStable", pin + "--support", "exact")
        denied("$module.lengthAppend", pin + "--support", "non-exported")
        denied(sizeName, issuer.inputs + listOf("--support", "--publication", "0".repeat(64)), "publication mismatch")
        val length = export("$module.lengthAppend", pin)
        val (left, right, size) = listOf("leftCompatible", "appendRightStable", "sizeStable").map {
            export(hidden.getValue(it), pin + "--support", it)
        }
        val auxiliary = ProofAttachment.read(ProofInput(left.file, left.digest)).evidence.single {
            it.name.value.endsWith(".appendLeftStable")
        }
        denied(auxiliary.name.value, pin + "--support", "no published theorem signature")
        Files.delete(issuer.provider)
        Files.delete(issuer.library)
        // A public proof can supply the exact same hidden obligation transitively.
        assertContains(verify(usesCard), "opaque=[$sizeName, ${card.target}]")
        assertReport(verify(usesCard, card, complete = true), "", usesCard.target, card.target)
        assertContains(verify(size, expected = 1), "unknown exported declaration")
        assertContains(verify(length, size, expected = 1), "unrelated proof")
        assertContains(verify(total, left, right, length), "opaque=[$sizeName]")
        assertContains(verify(total, left, right, length, complete = true, expected = 1), sizeName)
        val complete = verify(total, size, right, left, length, complete = true)
        assertContains(complete, "verified=[${total.target}, ${length.target}]")
        assertContains(complete, "opaque=[]")
        assertContains(complete, "reportedAxioms=[]")
        assertContains(complete, "axioms=[lym.quotient.quotSound]")
        val forged = tamper(size) { attachment ->
            attachment.copy(evidence = attachment.evidence.map { it.copy(universes = emptyList()) })
        }
        assertContains(verify(total, forged, expected = 1), "certificate does not match published theorem")
        assertContains(verify(usesCard, card, forged, expected = 1), "certificate does not match published theorem")
    }

    @Test fun privateRecursorsAndMutualFamiliesAreRebuiltFromTheSelectedProofOnly() {
        val fixtures = testResource("fixtures/proofs/private-proofs")
        val provider = source("provider/laws/Seal.lymx", fixtures.resolve("laws/Seal.lymx"))
        val library = root.resolve("laws.lymlib")
        val publication = publish("laws", listOf(provider), library)
        val local = export("laws.returned", providerInputs("laws", listOf(provider)) + listOf("--publication", publication))
        val moved = source("copy/other/laws/Seal.lymx", provider)
        val same = export("laws.returned", listOf("--module", "laws", "--publication", publication,
            "--source-root", moved.parent.parent.toString(), moved.toString()), "moved")
        assertEquals(local.digest, same.digest)
        Files.delete(moved)
        Files.delete(same.file)
        Files.delete(provider)
        val client = source("client/client/Seal.lymx", fixtures.resolve("client/Seal.lymx"))
        val use = export("client.used", clientInputs(client, library, publication))
        Files.delete(client)
        Files.delete(library)
        checkDependency(use, local)

        val evidence = ProofAttachment.read(ProofInput(local.file, local.digest)).evidence
        val blocks = evidence.flatMap { it.inductives }
        val names = blocks.map { block -> block.inductives.map { it.name.value.substringAfterLast('.') } }
        assertEquals(3, blocks.size)
        assertEquals(setOf(listOf("Box"), listOf("Forward", "Backward"), listOf("Trail")), names.toSet())
        val box = blocks[names.indexOf(listOf("Box"))]
        val trail = blocks[names.indexOf(listOf("Trail"))]
        val mutual = blocks.single { it.inductives.size == 2 }
        val payload = evidence.single { it.name.value.endsWith(".Payload") }
        assertTrue(evidence.indexOfFirst { box in it.inductives } <= evidence.indexOf(payload))
        assertTrue(evidence.indexOf(payload) < evidence.indexOfFirst { trail in it.inductives })
        assertTrue(evidence.any { it.theorem && it.name.value.endsWith(".loaded") })

        fun reject(reason: String, replace: UncheckedInductiveBlock, vararg with: UncheckedInductiveBlock) {
            val altered = tamper(local) { attachment ->
                attachment.copy(evidence = evidence.map { item ->
                    item.copy(inductives = item.inductives.flatMap { if (it === replace) with.toList() else listOf(it) })
                })
            }
            assertContains(verify(use, altered, expected = 1), reason)
        }
        fun extra(name: String) = UncheckedInductiveBlock(listOf(UncheckedInductive(LName(name), type(0), emptyList())))
        reject("missing dependency", box)
        reject("missing dependency", mutual, UncheckedInductiveBlock(mutual.inductives.take(1)))
        reject("duplicate evidence", trail, trail, trail)
        reject("empty inductive evidence", trail, trail, UncheckedInductiveBlock(emptyList()))
        reject("unrelated evidence", box, box, extra("laws.Unrelated"))
        reject("cannot replace imported", box, box, extra("lym.core.Nat"))
        reject("cannot replace published", box, box, extra("laws.returned"))
        val early = tamper(local) { attachment ->
            attachment.copy(evidence = evidence.map {
                if (it === payload) it.copy(inductives = it.inductives + trail)
                else it.copy(inductives = it.inductives - trail)
            })
        }
        assertContains(verify(use, early, expected = 1), "circular or forward")
        val name = LName("laws.Cycle")
        val negative = LymTerm.Pi(LymTerm.Const(name), LymTerm.Const(LName("lym.core.Nat")))
        val bad = UncheckedConstructor(name.child("bad"), LymTerm.Pi(negative, LymTerm.Const(name)))
        val cycle = UncheckedInductiveBlock(listOf(UncheckedInductive(name, type(0), listOf(bad))))
        reject("negative position", box, box, cycle)
    }

    @Test fun privateConstructorTypesContributeTheirOwnAssumptionsEvenWhenOnlyASiblingIsBuilt() {
        val provider = Files.createDirectories(root.resolve("provider/laws")).resolve("Ticket.lymx")
        Files.writeString(provider, """
            package laws

            import lym.core.*
            import lym.logic.*
            import lym.logic.extensionality.propExt

            private theorem exchange(P: Prop, Q: Prop): Or<P, Q> == Or<Q, P> by proof {
                @exact(propExt(Or<P, Q>, Or<Q, P>, And(orComm(P, Q), orComm(Q, P))))
            }

            private type Message(h: Or<True, False> == Or<False, True>) = Nat

            private inductive class Ticket: Type {
                case standard: Ticket
                case custom(data: Message(exchange(True, False))): Ticket
            }

            private theorem issued(ticket: Ticket, x: Nat): x == x by proof { @exact(refl) }

            public theorem ordinary(x: Nat): x == x by proof { @exact(issued(Ticket.standard, x)) }
            public theorem plain(x: Nat): x == x by proof { @exact(refl) }
        """.trimIndent())
        val inputs = providerInputs("laws", listOf(provider))
        val ordinary = export("laws.ordinary", inputs)
        val plain = export("laws.plain", inputs)
        Files.delete(provider)
        val axiom = "lym.logic.extensionality.propExt"
        val report = verify(ordinary, complete = true)
        assertContains(report, "axioms=[$axiom]")
        val path = report.lineSequence().single { it.startsWith("dependency laws.ordinary ->") }
        assertContains(path, ".Ticket.custom ->")
        assertContains(path, ".exchange -> $axiom")
        val other = verify(plain, complete = true)
        assertContains(other, "packageAxioms=[$axiom]")
        assertContains(other, "axioms=[]")
        val missing = tamper(ordinary) { proof ->
            proof.copy(evidence = proof.evidence.filterNot { it.name.value.endsWith(".exchange") })
        }
        assertContains(verify(missing, expected = 1), "missing dependency")
    }

    @Test fun importedConstructorTelescopesRemainDependenciesOfProofsAndWorkers() {
        val project = testResource("fixtures/proofs/proof-materials")
        val provider = source("provider/laws/Ticket.lymx", project.resolve("laws/Ticket.lymx"))
        val client = source("client/gate/Check.lym", project.resolve("gate/Check.lym"))
        val library = root.resolve("laws.lymlib")
        val release = publish("laws", listOf(provider), library)
        val law = export("laws.exchange", providerInputs("laws", listOf(provider)))
        Files.delete(provider)
        val inputs = clientInputs(client, library, release)
        val direct = export("gate.chosen", inputs)
        val prepared = export("gate.prepared", inputs)
        val plain = export("gate.plain", inputs)
        val assigned = export("gate.assigned", inputs)
        val pin = ProofAttachment.read(ProofInput(prepared.file, prepared.digest)).publication.hex
        fun gate(proof: Proof): PublishedLogicModule {
            val attachment = ProofAttachment.read(ProofInput(proof.file, proof.digest))
            assertEquals(pin, attachment.publication.hex)
            return attachment.interfaces.auditLibraries(proof.file).single { it.publication.hex == pin }
                .contents.modules.getValue("gate")
        }
        for (proof in listOf(plain, direct)) {
            val surface = assertNotNull(gate(proof).surface)
            assertEquals(proof.target, assertIs<CoreInterfaceEntry.Signature>(surface.core.single()).name.value)
            assertTrue(surface.effects.isEmpty() && surface.workerIdentities.isEmpty() && surface.nominalClasses.isEmpty())
        }
        assertEquals(LName("gate.Desk"), assertNotNull(gate(assigned).surface).nominalClasses.single().name)
        assertEquals(1, assertNotNull(gate(prepared).surface).workerIdentities.size)
        val file = root.resolve("inspect.lymworker")
        maintain(listOf("export-worker", "gate.inspect", "--output", file.toString(), "--publication", pin) + inputs)
        val worker = listOf("--with-worker", file.toString(), ArtifactIdentity.file(file).hex)
        Files.delete(client)
        Files.delete(library)
        val axiom = "lym.logic.extensionality.propExt"
        val other = verify(plain, complete = true)
        assertContains(other, "packageAxioms=[$axiom]")
        assertContains(other, "axioms=[]")
        assertContains(verify(plain, law, expected = 1), "unrelated proof")
        assertContains(verify(assigned, complete = true), "axioms=[]")
        assertContains(verify(prepared, law, expected = 1), "unrelated proof")
        for ((target, extra) in listOf(direct to emptyList(), prepared to worker)) {
            val check = listOf("verify-proof", target.target, target.file.toString(), target.digest) + extra
            val partial = maintain(check + "--declarations")
            val declarations = partial.lineSequence().single { it.startsWith("declarations publication=$release module=laws ") }
            assertContains(declarations, "laws.Ticket.custom")
            assertContains(declarations, "laws.exchange")
            assertFalse("laws.unused" in declarations)
            assertFalse(".stamp" in partial.lineSequence().single { it.contains(" module=gate ") })
            assertContains(partial, "opaque ${law.target} publication=$release")
            assertContains(partial, "reportedAxioms=[$axiom]")
            assertContains(partial, "axioms=[]")
            assertContains(maintain(check + "--complete", 1), "unverified external theorems")
            val complete = maintain(check + listOf("--complete", "--with-proof", law.file.toString(), law.digest))
            assertContains(complete, "axioms=[$axiom]")
            assertContains(complete, "reportedAxioms=[]")
            assertContains(complete, "laws.Ticket.custom ->")
            assertContains(complete, "laws.exchange -> $axiom")
        }
    }

    @Test fun totalCompositionNeedsTheCheckedHandlerFromTheSameMachine() {
        val fixtures = testResource("fixtures/proofs/total-calls")
        val provider = source("provider/selectedhandler/Handler.lymx", fixtures.resolve("selectedhandler/Handler.lymx"))
        val client = source("client/twice/Compose.lymx", fixtures.resolve("twice/Compose.lymx"))
        val library = root.resolve("handler.lymlib")
        val inputs = listOf(provider)
        val pin = publish("selectedhandler", inputs, library)
        val law = export("selectedhandler.handlerSatisfies", providerInputs("selectedhandler", inputs) + listOf("--publication", pin))
        Files.delete(provider)
        val proof = export("twice.twice", clientInputs(client, library, pin))
        Files.delete(client)
        Files.delete(library)
        checkDependency(proof, law)
    }

    @Test fun pinnedLayoutDependenciesSurviveProofProjectionWithoutRevealingOpaqueEquations() {
        val provider = Files.createDirectories(root.resolve("provider/laws")).resolve("Cells.lym")
        Files.writeString(provider, """
            package laws
            import lym.core.*
            import lym.program.semantics.NominalSlot
            public class Cell(var value: Nat)
            public ghost fun place(c: Cell): NominalSlot<Nat> #transparent = c.value
            public ghost fun hidden(c: Cell): NominalSlot<Nat> = place(c)
            public theorem published(c: Cell): place(c) == place(c) by proof { @exact(refl) }
            public theorem unknown(c: Cell): hidden(c) == hidden(c) by proof { @exact(refl) }
        """.trimIndent())
        val sources = listOf(provider)
        val pin = publish("laws", sources, root.resolve("cells.lymlib"))
        val args = providerInputs("laws", sources) + listOf("--publication", pin)
        val visible = export("laws.published", args)
        val opaque = export("laws.unknown", args)
        Files.delete(provider)
        val report = verify(visible, complete = true)
        assertContains(report, "opaqueDefinitions=[]")
        assertContains(report, "axioms=[]")
        assertContains(verify(opaque), "opaqueDefinitions=[laws.hidden")
        assertContains(verify(opaque, complete = true, expected = 1), "unverified opaque definitions")
    }

    @Test fun exportRechecksTheEncodedProofWithoutPrivateAccessToOpaquePublicEquations() {
        val provider = source("provider/laws/Keep.lymx", testResource("fixtures/proofs/library-changes/laws/Keep.lymx"))
        val text = Files.readString(provider) + """

            public theorem stable(n: Nat): keep(n) == keep(n) by proof { @exact(refl) }
            private theorem local(n: Nat): keep(n) == other(n) by proof { @exact(refl) }
            public theorem indirect(n: Nat): keep(n) == other(n) by proof { @exact(local(n)) }
        """.trimIndent()
        Files.writeString(provider, text)
        val sources = listOf(provider)
        val inputs = providerInputs("laws", sources)
        val library = root.resolve("laws.lymlib")
        val original = publish("laws", sources, library)
        val pinned = inputs + listOf("--publication", original)
        val usable = export("laws.stable", pinned)
        val log = maintain(listOf("export-proof", "laws.stable", "--timings", "--output",
            usable.file.toString()) + pinned)
        val preflight = log.substringAfter("timing proof-preflight started").substringBefore("timing proof-preflight finished")
        assertContains(preflight, "timing prelude-reuse finished")
        assertFalse("timing prelude-install" in preflight)
        assertEquals(usable.digest, ArtifactIdentity.file(usable.file).hex)
        assertContains(verify(usable), "opaqueDefinitions=[laws.keep")
        for (name in listOf("laws.first", "laws.indirect")) {
            val failure = maintain(listOf("export-proof", name, "--output", usable.file.toString()) + pinned, 1)
            assertContains(failure, "cannot export '$name' against the published interface")
            assertContains(failure, "signature-only definitions")
            assertContains(failure, "laws.keep")
            assertContains(failure, "laws.other")
            assertContains(failure, "type mismatch")
            assertEquals(usable.digest, ArtifactIdentity.file(usable.file).hex)
        }
        Files.writeString(provider, text.replace(": Nat = n", ": Nat #transparent = n"))
        val updated = publish("laws", sources, library)
        assertNotEquals(original, updated)
        val law = export("laws.first", inputs + listOf("--publication", updated))
        val indirect = export("laws.indirect", inputs)
        Files.delete(provider)
        Files.delete(library)
        assertContains(verify(law, complete = true), "verified=[laws.first]")
        assertContains(verify(indirect, complete = true), "verified=[laws.indirect]")
        assertContains(verify(usable), "opaqueDefinitions=[laws.keep")
    }

    @Test fun privateEquationsAndLemmasAreCheckedInDependencyOrderOnlyWithinTheAttachment() {
        val provider = Files.createDirectories(root.resolve("provider/laws")).resolve("Local.lymx")
        Files.writeString(provider, """
            package laws
            import lym.core.*
            universe u
            private ghost fun localId<A: Type u>(x: A): A = x
            private theorem inside<A: Type u>(x: A): localId<A>(x) == x by proof { @exact(refl) }
            private ghost fun justify<A: Type u>(x: A): x == x = inside<A>(x)
            public theorem identityLaw<A: Type u>(x: A): x == x by proof { @exact(justify<A>(x)) }
            public ghost fun hidden<A: Type u>(x: A): x == x = justify<A>(x)
            public theorem viaSignature<A: Type u>(x: A): x == x by proof { @exact(hidden<A>(x)) }
        """.trimIndent())
        val sources = listOf(provider)
        val library = root.resolve("laws.lymlib")
        val publication = publish("laws", sources, library)
        val inputs = providerInputs("laws", sources) + listOf("--publication", publication)
        val local = export("laws.identityLaw", inputs)
        val signature = export("laws.viaSignature", inputs)
        Files.delete(provider)

        val client = Files.createDirectories(root.resolve("client/users")).resolve("Use.lymx")
        Files.writeString(client, """
            package users
            import lym.core.*
            import laws.*
            public theorem useLaw(x: Nat): x == x by proof { @exact(identityLaw<Nat>(x)) }
        """.trimIndent())
        val use = export("users.useLaw", clientInputs(client, library, publication))
        Files.delete(client)
        Files.delete(library)
        checkDependency(use, local)
        assertContains(verify(local, complete = true), "verified=[laws.identityLaw]")
        val opaque = ProofAttachment.read(ProofInput(signature.file, signature.digest))
        assertEquals(signature.target, opaque.evidence.single().name.value)
        assertContains(verify(signature), "opaqueDefinitions=[laws.hidden")
        assertContains(verify(signature, complete = true, expected = 1), "laws.hidden")

        val evidence = ProofAttachment.read(ProofInput(local.file, local.digest)).evidence
        assertEquals(listOf(false, true, false, true), evidence.map { it.theorem })
        val (id, inside, justify, target) = evidence
        fun reject(reason: String, change: List<EvidenceDeclaration>) {
            val altered = tamper(local) { it.copy(evidence = change) }
            assertContains(verify(use, altered, expected = 1), reason)
        }
        reject("missing dependency", evidence - id)
        reject("circular or forward", listOf(id, justify, inside, target))
        reject("duplicate evidence", evidence + id)
        reject("unrelated evidence", evidence + id.copy(name = LName("laws.extra")))
        reject("cannot replace imported", evidence + id.copy(name = LName("lym.core.Nat")))
        reject("cannot replace published", evidence.dropLast(1) + target.copy(theorem = false))
        reject("cannot replace published", evidence + id.copy(name = LName("laws.hidden")))
        reject("type mismatch", listOf(id.copy(value = id.type), inside, justify, target))
        reject("universe", listOf(id.copy(universes = emptyList()), inside, justify, target))
    }

    @Test fun sharedTheoremIsDischargedOnlyByItsOwnerAndReportedAxiomsBecomeChecked() {
        val provider = root.resolve("provider/laws/Rules.lymx")
        Files.createDirectories(provider.parent)
        Files.writeString(provider, """
            package laws
            import lym.core.*
            import lym.logic.*
            import lym.logic.classical.excludedMiddle
            private ghost fun decide(P: Prop): Or<P, Not(P)> = excludedMiddle(P)
            public theorem first(P: Prop): Or<P, Not(P)> by proof { @exact(decide(P)) }
            public theorem second(P: Prop): Or<P, Not(P)> by proof { @exact(first(P)) }
            public ghost fun hidden(x: Nat): Nat = x
        """.trimIndent())
        val sources = listOf(provider)
        val library = root.resolve("laws.lymlib")
        val digest = publish("laws", sources, library)
        val supplement = export("laws.second", providerInputs("laws", sources))
        val client = root.resolve("client/users/Proofs.lymx")
        Files.createDirectories(client.parent)
        Files.writeString(client, """
            package users
            import lym.core.*
            import lym.logic.*
            import laws.*
            public theorem useBoth(P: Prop, f: (Or<P, Not(P)>, Or<P, Not(P)>) -> True): True by proof {
                @exact(f(check { Or<P, Not(P)> } by proof { @exact(first(P)) }, second(P)))
            }
            public theorem usesSignature(x: Nat): hidden(x) == hidden(x) by proof { @exact(refl) }
        """.trimIndent())
        val inputs = clientInputs(client, library, digest)
        val proof = export("users.useBoth", inputs)
        val signature = export("users.usesSignature", inputs)
        val partial = verify(proof)
        assertContains(partial, "opaque=[laws.first, laws.second]")
        assertContains(partial, "packageAxioms=[lym.logic.classical.excludedMiddle]")
        assertContains(partial, "axioms=[]")
        assertContains(partial, "reportedAxioms=[lym.logic.classical.excludedMiddle]")
        val complete = verify(proof, supplement, complete = true)
        assertContains(complete, "verified=[laws.first, laws.second, users.useBoth]")
        assertContains(complete, "opaque=[]")
        assertContains(complete, "axioms=[lym.logic.classical.excludedMiddle]")
        val helper = ProofAttachment.read(ProofInput(supplement.file, supplement.digest)).evidence.single { !it.theorem }
        assertEquals("decide", helper.name.value.substringAfterLast('.'))
        assertContains(complete, "laws.first -> ${helper.name} -> lym.logic.classical.excludedMiddle")
        assertContains(complete, "reportedAxioms=[]")
        assertContains(verify(signature), "opaqueDefinitions=[laws.hidden")
        assertContains(verify(signature, complete = true, expected = 1), "laws.hidden")
    }

    @Test fun treeProofCanBeCompletedWithTheNestedInductionAndItsPrivateLemmas() {
        val tree = source("provider/trees/Tree.lymx")
        val library = root.resolve("trees.lymlib")
        val digest = publish("trees", listOf(tree), library)
        val inputs = providerInputs("trees", listOf(tree))
        val provider = export("trees.mapSize", inputs)
        val evidence = ProofAttachment.read(ProofInput(provider.file, provider.digest)).evidence
        assertEquals(listOf("mapSizeConsStep", "mapSizeNodeStep", "mapSize"),
            evidence.map { it.name.value.substringAfterLast('.') })
        val unrelated = export("trees.mapNode", inputs)
        Files.delete(tree)

        val client = source("client/customer/TreeProofs.lymx")
        val proof = export("customer.preservedSize", clientInputs(client, library, digest))
        Files.delete(client)
        Files.delete(library)

        checkDependency(proof, provider)
        verify(proof, unrelated, expected = 1)
        val missing = tamper(provider) { it.copy(evidence = it.evidence.drop(1)) }
        assertContains(verify(proof, missing, expected = 1), "missing dependency")
        val circular = tamper(provider) {
            val target = it.evidence.last()
            it.copy(evidence = listOf(target.copy(value = LymTerm.Const(target.name, emptyList()))))
        }
        assertContains(verify(proof, circular, expected = 1), "circular")
        val wrongLevels = tamper(provider) {
            it.copy(evidence = listOf(it.evidence.last().copy(universes = emptyList())))
        }
        assertContains(verify(proof, wrongLevels, expected = 1), "does not match published theorem")
    }
}
