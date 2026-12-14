package lymc.toolchain

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import lymc.artifact.ArtifactIdentity
import lymc.core.LName
import lymc.elab.LogicDiagnostic
import lymc.frontend.TacticLimits
import lymc.installation.PublishedModuleInterface

internal class RuleGroupTest : ReplayCacheFixture() {
    private val roots get() = listOf(root.resolve("sources"))
    private val laws = """
        package laws
        universe u
        public theorem same<A: Type u>(x: A): x == x by proof { @exact(refl) }
        public theorem alternate<A: Type u>(x: A): x == x by proof { @exact(refl) }
        public theorem conditional(x: Nat, premise: x == 0): x == x by proof { @exact(refl) }
        public fun ordinary(x: Nat): Nat #total = x
    """

    private fun publish(file: Path, vararg inputs: LogicLibraryInput): LogicLibraryInput {
        val module = file.parent.fileName.toString()
        val destination = root.resolve("$module.lymlib")
        val publication = CompilationSession(inputs.toList()).use {
            it.publishInterface(listOf(file), roots, destination, module)
        }
        Files.delete(file)
        return LogicLibraryInput(destination, publication.sha256)
    }

    private fun CheckedCompilation.used(name: String): Set<LName> {
        val replay = selectExport(name).owner.replayDependencies(LName(name))
        assertEquals(emptySet(), replay.axioms)
        return replay.opaqueTheorems + replay.certificates.keys - LName(name)
    }

    @Test fun independentProviderReexportAndStrategyKeepOriginalTheoremsInFirstOccurrenceOrder() {
        val strategy = publish(source("plans/Solve.lymx", """
            package plans
            import lym.core.*
            import lym.proof.plan.*
            private fun choose(group: ProofRuleGroup): ProofPlan = ProofPlan.sequence([ProofAction.solve(group)])
            @tactic public fun fromGroup(group: ProofRuleGroup): ProofPlan = choose(group)
            @tactic public fun retry(failed: ProofRuleGroup, selected: ProofRuleGroup): ProofPlan =
                ProofPlan.firstPlan([choose(failed), choose(selected)])
        """))
        val rules = publish(source("laws/Proofs.lymx", laws))
        val collection = publish(source("catalog/Groups.lymx", """
            package catalog
            import laws.same as primary
            import laws.alternate
            import laws.conditional
            public rulegroup generic { primary, alternate }
            public rulegroup special { conditional }
        """), rules)
        val api = publish(source("api/Select.lymx", """
            package api
            public import catalog.generic as ready
            public import catalog.special
        """), rules, collection)
        val inputs = listOf(strategy, rules, collection, api)
        val client = source("client/Use.lymx", """
            package client
            import api.ready as chosen
            import api.special
            import plans.*
            import laws.alternate as other
            private theorem same(n: Nat): n == n by proof { @exact(refl) }
            public theorem direct(n: Nat): n == n by proof { @solve(chosen, other, chosen) }
            public theorem reversed(n: Nat): n == n by proof { @solve(other, chosen) }
            public theorem generated<A: Type 1>(x: A): x == x by proof { @fromGroup(chosen) }
            public theorem fallback(n: Nat): n == n by proof { @retry(special, chosen) }
            public theorem conditional(n: Nat, h: n == 0): n == n by proof { @fromGroup(special) }
            public theorem local(n: Nat, chosen: n == n): n == n by proof { @solve(chosen) }
        """)
        val original = client.readText()
        CompilationSession(inputs).use { session ->
            fun check() = session.check(listOf(client), roots)
            val checked = check()
            for (name in listOf("direct", "generated", "fallback")) {
                assertEquals(setOf(LName("laws.same")), checked.used("client.$name"), name)
            }
            assertEquals(setOf(LName("laws.alternate")), checked.used("client.reversed"))
            assertEquals(setOf(LName("laws.conditional")), checked.used("client.conditional"))
            assertEquals(emptySet(), checked.used("client.local"))
            fun reject(before: String, after: String, reason: String) {
                client.writeText(original.replaceFirst(before, after))
                val failure = assertFailsWith<LogicDiagnostic> { check() }
                assertContains(failure.message.orEmpty(), reason)
            }
            reject("@retry(special, chosen)", "@fromGroup(special)", "premise")
            reject("@solve(chosen, other, chosen)", "@solve()", "no local evidence")
            reject("@fromGroup(chosen)", "@fromGroup(0)", "integer literals require")
            reject("@solve(chosen, other, chosen)", "@apply(chosen)", "requires @solve")
            reject("@solve(chosen, other, chosen)", "@exact(chosen)", "is not a term")
        }
        // Importing just a group authorizes the proof reference without bringing the member spellings into scope.
        val alone = """
            package client
            import api.ready
            import plans.fromGroup
            public theorem only(n: Nat): n == n by proof { @fromGroup(ready) }
        """.trimIndent()
        client.writeText(alone)
        CompilationSession(inputs).use { session ->
            assertEquals(setOf(LName("laws.same")), session.check(listOf(client), roots).used("client.only"))
            client.writeText(alone.replace("@fromGroup(ready)", "@exact(same(n))"))
            assertContains(assertFailsWith<LogicDiagnostic> { session.check(listOf(client), roots) }.message.orEmpty(), "unknown")
        }
        client.writeText(alone)
        val limit = assertFailsWith<LogicDiagnostic> {
            CompilationSession(TacticLimits(execution = 2), inputs).use { it.check(listOf(client), roots) }
        }
        assertContains(limit.message.orEmpty(), "execution budget exhausted")
    }

    @Test fun groupsCheckTheoremIdentitiesAndVisibilityWhenDeclared() {
        val rules = source("laws/Proofs.lymx", laws)
        val consumer = source("client/Groups.lymx", "")
        CompilationSession().use { session ->
            fun check(text: String): CheckedCompilation {
                consumer.writeText("""
                    package client
                    import laws.same as first
                    import laws.same as second
                    import laws.ordinary
                    private theorem hidden(n: Nat): n == n by proof { @exact(refl) }
                    internal theorem internalProof(n: Nat): n == n by proof { @exact(refl) }
                    $text
                """.trimIndent())
                return session.check(listOf(rules, consumer), roots)
            }
            fun reject(text: String, reason: String) {
                val failure = assertFailsWith<LogicDiagnostic> { check(text) }
                assertContains(failure.message.orEmpty(), reason)
                assertEquals(7, failure.span.start.line)
            }
            reject("public rulegroup batch { }", "at least one checked theorem")
            reject("public rulegroup batch { first, second }", "duplicate theorem")
            reject("public rulegroup batch { ordinary }", "expects a checked theorem")
            reject("public rulegroup batch { absent }", "unknown logical name")
            reject("public rulegroup batch { hidden }", "less visible")
            reject("public rulegroup batch { internalProof }", "less visible")
            reject("rulegroup batch { hidden }", "less visible")
            reject("public rulegroup batch { batch }", "expects a checked theorem")
            reject("public rulegroup batch { batch2 }\npublic rulegroup batch2 { first }", "expects a checked theorem")
            val checked = check("private rulegroup batch { hidden }\n" +
                "public theorem ok(n: Nat): n == n by proof { @solve(batch) }")
            assertEquals(1, checked.used("client.ok").size)
            val forward = check("public theorem later(n: Nat): n == n by proof { @solve(rules) }\n" +
                "rulegroup rules { delayed }\ninternal theorem delayed(n: Nat): n == n by proof { @exact(refl) }")
            assertEquals(setOf(LName("client.delayed")), forward.used("client.later"))
        }
    }

    @Test fun replayTracksGroupOrderAndMembershipEvenWhenTheoremsAreUnchanged() {
        val rules = source("laws/Proofs.lymx", laws + "\npublic rulegroup enabled { same, alternate }")
        val client = source("client/Use.lymx", """
            package client
            import laws.enabled
            public theorem use(n: Nat): n == n by proof { @solve(enabled) }
        """)
        fun compileBoth() = compileClient(client, rules)
        val original = rules.readText()
        val cold = compileBoth()
        assertEquals(setOf(LName("laws.same")), cold.used("client.use"))
        assertNull(cold.selectExport("laws.enabled").owner.typeOf(LName("laws.enabled")))
        val replayed = compileBoth()
        assertEquals(setOf("client", "laws"), replayed.restoredModules.toSet())
        assertEquals(setOf(LName("laws.same")), replayed.used("client.use"))
        rules.writeText(original.replace("same, alternate", "alternate, same"))
        assertEquals(setOf(LName("laws.alternate")), compileBoth().used("client.use"))
        rules.writeText(original.replace("same, alternate", "conditional"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileBoth() }.message.orEmpty(), "premise")
        rules.writeText(original)
        assertEquals(setOf(LName("laws.same")), compileBoth().used("client.use"))
    }

    @Test fun replayReadsOrderedCandidatesAndEquationsEvenOnUnsuccessfulSearchBranches() {
        val original = """
            package laws
            import lym.logic.Exists
            public fun position(): Nat #transparent = 1
            public theorem earlier(P: Nat -> Prop, p: P(position())): Exists<Nat, P> by proof {
                @exact(Exists(position(), p))
            }
            public theorem later(P: Nat -> Prop, p: P(0)): Exists<Nat, P> by proof {
                @exact(Exists(0, p))
            }
            public rulegroup active { earlier, later }
        """.trimIndent()
        val provider = source("laws/Proofs.lymx", original)
        val client = source("client/Use.lymx", """
            package client
            import lym.logic.Exists
            import laws.*
            public theorem group(P: Nat -> Prop, p: P(0)): Exists<Nat, P> by proof { @solve(active) }
            public theorem direct(P: Nat -> Prop, p: P(0)): Exists<Nat, P> by proof { @solve(earlier, later) }
            public theorem applied(P: Nat -> Prop, p: P(0)): Exists<Nat, P> by proof { @apply(later) @assumption() }
        """)
        fun check(text: String, replayed: Int, group: String, direct: String = group) {
            provider.writeText(text)
            val checked = compileClient(client, provider)
            val work = checked.moduleWork.getValue("client")
            assertEquals(replayed, work.replayedProofGroups, text)
            assertEquals(3 - replayed, work.elaborationAttempts)
            assertEquals(setOf(LName("laws.$group")), checked.used("client.group"))
            assertEquals(setOf(LName("laws.$direct")), checked.used("client.direct"))
            assertEquals(setOf(LName("laws.later")), checked.used("client.applied"))
        }
        check(original, 0, "later")
        check(original + "\npublic rulegroup idle { earlier }", 3, "later")
        val applicable = original.replace("= 1", "= 0")
        check(applicable, 1, "earlier")
        val reversed = applicable.replace("earlier, later", "later, earlier")
        check(reversed, 2, "later", "earlier")
        check(reversed.replace("P(position())", "P(1)").replace("Exists(position(), p)", "Exists(1, p)"), 1, "later")
        provider.writeText(original.replace("earlier, later", "earlier"))
        assertContains(assertFailsWith<LogicDiagnostic> { compileClient(client, provider) }.message.orEmpty(), "premise")
    }

    @Test fun aRehashedInterfaceCannotSubstituteFunctionsOrDuplicatesForCheckedTheorems() {
        val input = publish(source("laws/Proofs.lymx", laws + "\npublic rulegroup enabled { same }"))
        val contents = PublishedLogicLibrary.read(input).contents
        val published = contents.modules.getValue("laws")
        val surface = checkNotNull(published.surface)
        val group = LName("laws.enabled")
        val client = source("client/Check.lymx", "package client\nimport laws.enabled")
        fun reject(members: List<LName>, reason: String) {
            val invalid = PublishedModuleInterface(surface.core, surface.effects, surface.signatures, surface.accessors,
                surface.ghostParameters, ruleGroups = mapOf(group to members))
            val modified = root.resolve("modified.lymlib")
            Files.write(modified, LogicLibraryCodec.encode(contents.copy(modules = mapOf("laws" to published.copy(surface = invalid)))))
            val illegal = assertFailsWith<LogicInputError> {
                CompilationSession(listOf(LogicLibraryInput(modified, ArtifactIdentity.file(modified).hex))).use {
                    it.check(listOf(client), roots)
                }
            }
            assertContains(illegal.message.orEmpty(), reason)
        }
        reject(emptyList(), "distinct, nonempty theorem references")
        reject(List(2) { LName("laws.same") }, "distinct, nonempty theorem references")
        reject(listOf(LName("laws.ordinary")), "expects a checked theorem")
    }
}
